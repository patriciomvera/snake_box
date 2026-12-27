import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001443) (lf 57349) (lf 57349)) (lf 10920940892388331913224) (lf 1630279) (lf 16712130743)) (node (node (lf 11342651529) (lf 126458065109076) (lf 11342651529) (lf 11342651529)) (lf 35737416605713) (lf 15101206735) (lf 3416479)) (node (lf 47832447000599) (lf 105015777091735) (lf 15101305051) (lf 3424567)) (node (lf 1319057) (lf 16980091067) (lf 16175177933) (lf 3539303))) (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 1613961) (lf 1135045110511911098)) (node (node (lf 11745239183) (lf 15772418144) (lf 11745239183) (lf 11745239183)) (lf 132503030833321) (lf 1728595) (lf 3440913)) (node (lf 7896026202252887867526) (lf 106115288719529) (lf 1576329145255411790) (lf 3547567)) (node (lf 1466531) (lf 69823350956087) (lf 69826438291503) (lf 3359091))) (node (node (node (lf 4764803079) (lf 123157516910646) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 5436448837) (lf 1139548160517701820)) (node (node (lf 1204243) (lf 16644964464) (lf 1204243) (lf 1204243)) (lf 12282405043) (lf 14295916741) (lf 3211553)) (node (lf 14698111123) (lf 9150418326558640242840) (lf 129757540286628) (lf 3342667)) (node (lf 11611185285) (lf 35738356162593) (lf 13577312605488510992432) (lf 3441023))) (node (node (node (lf 13745036271621) (lf 12885934144) (lf 13745036271621) (lf 13745036271621)) (lf 12819243183) (lf 663631) (lf 1157563659344281824)) (node (lf 29138736029701) (lf 101716973625493) (lf 2039961) (lf 3260715)) (node (lf 10403111055) (lf 1548349) (lf 62129454243881) (lf 3318163)) (node (lf 127004935774343) (lf 9445602263833815416992) (lf 811059) (lf 10201096216)))) (node (node (node (node (lf 1204357) (lf 15436374118) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 12027736546106338197510) (lf 17249018103)) (node (node (lf 11611021453) (lf 138552693194836) (lf 11611021453) (lf 11611021453)) (lf 62125695639569) (lf 123709085573265) (lf 3514795)) (node (lf 10256777044238822162438) (lf 100617327796375) (lf 16980386013) (lf 3391803)) (node (lf 15100813465) (lf 12953559213) (lf 132507057627309) (lf 3309929))) (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430754) (lf 12175328519692063703106) (lf 1711436586065690684)) (node (node (lf 13892968591) (lf 15033417824) (lf 13892968591) (lf 13892968591)) (lf 106114751733905) (lf 5839151123) (lf 3522835)) (node (lf 18143619751945) (lf 136901614297241) (lf 6510321697) (lf 3260741)) (node (lf 29139809902597) (lf 11732417495893935570990) (lf 132507191861423) (lf 3187075))) (node (node (node (lf 10134560903) (lf 16644489270) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488437388) (lf 7315497029) (lf 8523735103)) (node (node (lf 10403094675) (lf 2031742) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 5839052823) (lf 3195173)) (node (lf 12684845197) (lf 4228358203) (lf 57731273252903) (lf 3424597)) (node (lf 30239724216359) (lf 1441187619047604256) (lf 141303419363565) (lf 83572547584016))) (node (node (node (lf 92918464454791) (lf 15033172035) (lf 92918464454791) (lf 92918464454791)) (lf 11745419407) (lf 16040730831) (lf 1157561459784024256)) (node (lf 99516071190675) (lf 846776247694688404) (lf 745555) (lf 3408175)) (node (lf 855771900466610318) (lf 35738221977645) (lf 909419) (lf 3473761)) (node (lf 127005875298439) (lf 811075) (lf 2023651) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (lf 828759099802173576) (lf 14430036103) (lf 2056315)) (node (node (lf 13758734477) (lf 14362173526) (lf 13758734477) (lf 13758734477)) (lf 106114751783081) (lf 14027432081) (lf 3408135)) (node (lf 100615582834823) (lf 9076653869361651925142) (lf 9298167940976811344076) (lf 3277119)) (node (lf 12953329809) (lf 139100905971885) (lf 139104127393965) (lf 3285391))) (node (node (node (lf 13221601413) (lf 12080472116) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 1925325) (lf 141304224768189)) (node (node (lf 82209907429036952849072136) (lf 138553901154406) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8855301943827497320616) (lf 14430134419) (lf 3408153)) (node (lf 1261025489527685128) (lf 101716973658265) (lf 1153045214430625952) (lf 3227975)) (node (lf 99517413531813) (lf 106115691372719) (lf 1080995317913600174) (lf 3416479))) (node (node (node (lf 11208351879) (lf 117660629778496) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 14832738501) (lf 141304224751809)) (node (lf 14161207443) (lf 33538661834789) (lf 1761493) (lf 3408169)) (node (lf 14832279693) (lf 12819341499) (lf 13208364209916567142438) (lf 3359063)) (node (lf 56627600613383) (lf 141300197728441) (lf 1153054011731837104) (lf 117657408552976))) (node (node (node (lf 11342520455) (lf 2031683) (lf 11342520455) (lf 11342520455)) (lf 8781505959783715618958) (lf 16040714383) (lf 3227907)) (node (lf 12147925125) (lf 34638307680279) (lf 1810525) (lf 3375413)) (node (lf 104464343285902) (lf 11658630518499585720364) (lf 1958123) (lf 3228003)) (node (lf 1384489) (lf 1859779) (lf 2056403) (lf 131951596797976)))) (node (node (node (node (lf 873787397950718084) (lf 100066832859176) (lf 873787397950718084) (lf 873787397950718084)) (lf 483375) (lf 1630405) (lf 8523833403)) (node (node (lf 1216014783430647814) (lf 138552827412566) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132504104607919) (lf 16175079633) (lf 3293453)) (node (lf 12282159239) (lf 106115288719541) (lf 8523620439) (lf 3440961)) (node (lf 417827) (lf 1564735) (lf 62129856897103) (lf 3441009))) (node (node (node (lf 7231862348606289805445) (lf 12080627764) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686309) (lf 1794243) (lf 139104127525053)) (node (node (lf 7674638247921714299016) (lf 2031723) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959857203) (lf 1531274456545771588) (lf 3522841)) (node (lf 155037179789339) (lf 136902151184553) (lf 15906414757) (lf 3195211)) (node (lf 12148088997) (lf 12819292335) (lf 62129856913457) (lf 3539325))) (node (node (node (lf 13356032135) (lf 15772155968) (lf 13356032135) (lf 13356032135)) (lf 4228243471) (lf 14832738445) (lf 141303956250849)) (node (lf 1220629) (lf 11363464594523139899412) (lf 1843413) (lf 3522857)) (node (lf 990895282853200020) (lf 16845889723) (lf 1108016365720846502) (lf 3490135)) (node (lf 96218610196615) (lf 9445602264933595545776) (lf 1007715) (lf 10939990040))) (node (node (node (lf 11342520453) (lf 1032259) (lf 11342520453) (lf 11342520453)) (lf 35737416622097) (lf 62128917192781) (lf 3293443)) (node (lf 30238247673875) (lf 1396149973036613654) (lf 68725987057749) (lf 3506485)) (node (lf 53328528744465) (lf 12953559227) (lf 68727060930605) (lf 3408231)) (node (lf 10920688686960707141640) (lf 1679557) (lf 1728691) (lf 11275624488))))) (node (node (node (node (node (lf 155653) (lf 14362632278) (lf 155653) (lf 155653)) (lf 101716168335525) (lf 56630687948871) (lf 16577781975)) (node (node (lf 1155085) (lf 15772319828) (lf 1155085) (lf 1155085)) (lf 62126769446957) (lf 16174948559) (lf 3449251)) (node (lf 47832446984211) (lf 135802505339063) (lf 14832853205) (lf 3473719)) (node (lf 1581217) (lf 106115557138605) (lf 16175177901) (lf 3178857))) (node (node (node (lf 4630814725) (lf 11275165736) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 1712265) (lf 2072701)) (node (node (lf 13892722831) (lf 131956428636256) (lf 13892722831) (lf 13892722831)) (lf 106114751766673) (lf 5839167571) (lf 3457297)) (node (lf 1253401) (lf 136902151184567) (lf 1576329144852725838) (lf 3178821)) (node (lf 1859747) (lf 69823350956079) (lf 110620845065368920025317422) (lf 3391859))) (node (node (node (lf 2617434119) (lf 12214689846) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 6241787981) (lf 1153060608667254972)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 12550840499) (lf 14832804037) (lf 3277089)) (node (lf 12550627475) (lf 9150449853405433495704) (lf 15839297700) (lf 3178833)) (node (lf 12148056197) (lf 35738221944865) (lf 13577312605488510795824) (lf 3473791))) (node (node (node (lf 22541666164741) (lf 14228676692) (lf 22541666164741) (lf 22541666164741)) (lf 11879702671) (lf 647239) (lf 1157563659344281792)) (node (lf 46730922074117) (lf 846777897163571364) (lf 1117015867253227672) (lf 3309867)) (node (lf 12819062935) (lf 35738222026805) (lf 197919610052710) (lf 3375457)) (node (lf 100617059360903) (lf 565315) (lf 679987) (lf 13087473688)))) (node (node (node (node (lf 1335429) (lf 16107462768) (lf 1335429) (lf 1335429)) (lf 828759099802173604) (lf 14430101703) (lf 16712130745)) (node (node (lf 13758505101) (lf 14228111444) (lf 13758505101) (lf 13758505101)) (lf 62126769446929) (lf 132505178595473) (lf 3547567)) (node (lf 100615582834835) (lf 135802505322663) (lf 139103053717709) (lf 3178813)) (node (lf 12953329809) (lf 139101174472877) (lf 16980484301) (lf 3178861))) (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 1695949) (lf 1711436586065559612)) (node (node (lf 927837190414786694) (lf 15435915366) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607913) (lf 14698586323) (lf 3277079)) (node (lf 10330320810210796666888) (lf 106115288703145) (lf 1585320401323032608) (lf 3293509)) (node (lf 29140078338053) (lf 11732696719620923932718) (lf 131407143362735) (lf 3219847))) (node (node (node (lf 11208302727) (lf 138550679928886) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 7315628109) (lf 1720444884832075838)) (node (node (lf 12013707411) (lf 16912466044) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 1540278906820018198) (lf 3227941)) (node (lf 14832328845) (lf 4094124083) (lf 13208364209916567371846) (lf 3473749)) (node (lf 56628003282983) (lf 1441187618913386528) (lf 141303419363505) (lf 10939924496))) (node (node (node (lf 9731907719) (lf 15033983072) (lf 9731907719) (lf 9731907719)) (lf 16040452263) (lf 14027448463) (lf 3162371)) (node (lf 12147925139) (lf 846777897163456660) (lf 745499) (lf 3457327)) (node (lf 87971266216078) (lf 68723839311925) (lf 876643) (lf 3490145)) (node (lf 6715398561535624495238) (lf 1614019) (lf 2023635) (lf 126454038577176)))) (node (node (node (node (lf 1597575) (lf 1032227) (lf 1597575) (lf 1597575)) (lf 828759099802157192) (lf 15503777927) (lf 8523849851)) (node (node (lf 918828891648401540) (lf 15772336214) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318524493969) (lf 132506252353741) (lf 3178761)) (node (lf 118209782161559) (lf 9076626847213796245654) (lf 6510305367) (lf 3350935)) (node (lf 15100813457) (lf 16980091061) (lf 9298240007368015970476) (lf 3342703))) (node (node (node (lf 11074183301) (lf 131953475846196) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 1695939) (lf 139105067049149)) (node (node (lf 82209907429036952849055752) (lf 15436071014) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855234388183685070992) (lf 14698569875) (lf 3424537)) (node (lf 1261025489527668744) (lf 136901614280873) (lf 1859683) (lf 3293511)) (node (lf 95119098552453) (lf 12953575607) (lf 1076488969238724782) (lf 3441021))) (node (node (node (lf 13355835527) (lf 123158187999296) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 15906480325) (lf 141304224686305)) (node (lf 12013756563) (lf 1387141674136125476) (lf 1843415) (lf 3424553)) (node (lf 14832607381) (lf 12685107355) (lf 127008828350631) (lf 3408215)) (node (lf 56628540203047) (lf 141300197728433) (lf 1085498367919390896) (lf 123154966773776))) (node (node (node (lf 92918464454789) (lf 2031811) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 1071971074416623758) (lf 3252619)) (node (lf 14295670933) (lf 1396149973036711974) (lf 53332555817045) (lf 3391797)) (node (lf 104463940632718) (lf 11658900736126696767532) (lf 2056427) (lf 3309923)) (node (lf 22542605918217) (lf 1613893) (lf 2056371) (lf 16644243480)))) (node (node (node (node (lf 1089541) (lf 105564391079976) (lf 1089541) (lf 1089541)) (lf 876591) (lf 1712327) (lf 16980599003)) (node (node (lf 9731956871) (lf 14362329174) (lf 9731956871) (lf 9731956871)) (lf 132503030849681) (lf 15101206673) (lf 3211535)) (node (lf 14429642887) (lf 101717107974313) (lf 8523620431) (lf 3473729)) (node (lf 811043) (lf 35738356244535) (lf 62129856897071) (lf 3457393))) (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 1925339) (lf 1153060609606910172)) (node (node (lf 7674638256168252850316) (lf 2031851) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557187603) (lf 1531274456545771540) (lf 3195163)) (node (lf 1269907) (lf 136902151184537) (lf 15839543492) (lf 3244363)) (node (lf 11342749829) (lf 864796144299327662) (lf 62129856716849) (lf 3359103))) (node (node (node (lf 1122313) (lf 131954281152576) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 15906480269) (lf 141303956250817)) (node (lf 29138736029715) (lf 1387141674136010772) (lf 2040021) (lf 3162411)) (node (lf 990895282853200012) (lf 12550824091) (lf 1071983720075411622) (lf 3539287)) (node (lf 127005338443943) (lf 9445602264933595545760) (lf 1007699) (lf 92369177608216))) (node (node (node (lf 92919001391241) (lf 1597566) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446959) (lf 53331750395921) (lf 3318163)) (node (lf 47830433718291) (lf 11437260579116744491030) (lf 68725987057741) (lf 3522869)) (node (lf 53330676293657) (lf 139101174472891) (lf 13429734148749316948012) (lf 3424615)) (node (lf 10920940892388331929636) (lf 13758931077) (lf 1126035161941164210) (lf 12080930868))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033172003) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716705222823) (lf 56630687883271) (lf 16577781943)) (node (node (lf 1207006484530069517) (lf 131955623329876) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 35737416572945) (lf 14027448465) (lf 3457285)) (node (lf 47832446984199) (lf 101717107859607) (lf 16980353243) (lf 3506487)) (node (lf 1843361) (lf 12953559221) (lf 139104396091597) (lf 3211625))) (node (node (node (lf 78582687194285503361908741) (lf 16644374568) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1532079) (lf 114362498449544) (lf 68726792364093)) (node (node (lf 11745222791) (lf 16644833376) (lf 11745222791) (lf 11745222791)) (lf 132504104607917) (lf 6107603027) (lf 3522833)) (node (lf 13745439023113) (lf 101717107875993) (lf 1843297) (lf 3195205)) (node (lf 1351717) (lf 69823216705591) (lf 132507192058063) (lf 3252619))) (node (node (node (lf 4765048839) (lf 15772074038) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 7315529805) (lf 8523833455)) (node (node (lf 82814444134824463330082835) (lf 16107159664) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170899) (lf 990909030104334484) (lf 3326241)) (node (lf 10805797013) (lf 9150449853405299277976) (lf 1892455) (lf 3375445)) (node (lf 6641602578041397330052) (lf 1441187619047702576) (lf 13577312605488242360368) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 909391) (lf 1157563659344150720)) (node (lf 46732801155093) (lf 846777897163571348) (lf 1794139) (lf 3326251)) (node (lf 12819062927) (lf 68723839311931) (lf 197919140266024) (lf 3408225)) (node (lf 127005875364007) (lf 581699) (lf 1666398938913718322) (lf 116558433779736)))) (node (node (node (node (lf 1597573) (lf 2031651) (lf 1597573) (lf 1597573)) (lf 792726454291169416) (lf 15503843527) (lf 17249018041)) (node (node (lf 11610988677) (lf 123159664394326) (lf 11610988677) (lf 11610988677)) (lf 91882494582086001678942224) (lf 15101206733) (lf 3358983)) (node (lf 10268893319) (lf 7010591510958326464662) (lf 16980353237) (lf 3277117)) (node (lf 15100813457) (lf 16980123837) (lf 16980484269) (lf 3309933))) (node (node (node (lf 10000375941) (lf 117659824472116) (lf 10000375941) (lf 10000375941)) (lf 3288703013) (lf 1679555) (lf 1711436585126035516)) (node (node (lf 44532435656713) (lf 131956831289446) (lf 44532435656713) (lf 44532435656713)) (lf 132503030800529) (lf 14295916691) (lf 3293463)) (node (lf 1261025489527685140) (lf 106115288703129) (lf 17248821469) (lf 3162439)) (node (lf 10773096719422698307588) (lf 106115691405495) (lf 1080995317913796814) (lf 3375485))) (node (node (node (lf 13355786375) (lf 12214845494) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 14832771277) (lf 141304224751857)) (node (lf 14161191059) (lf 6863008549520194945170) (lf 14430036119) (lf 3309861)) (node (lf 10805747853) (lf 8254890043) (lf 13208364209916567371814) (lf 3490133)) (node (lf 30239321546759) (lf 106115691389105) (lf 141303419347121) (lf 105562780467216))) (node (node (node (lf 92919001325703) (lf 15436636262) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 16040714439) (lf 3187075)) (node (lf 12147957909) (lf 1499191) (lf 14698569883) (lf 3178801)) (node (lf 104464343318678) (lf 68723839311917) (lf 1007723) (lf 3514795)) (node (lf 8486285992611741450374) (lf 1630403) (lf 2023603) (lf 10201423896)))) (node (node (node (node (lf 1335443) (lf 1335422) (lf 1335443) (lf 1335443)) (lf 385069) (lf 127008023044231) (lf 8389615707)) (node (node (lf 1216014781417381894) (lf 131955757547606) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 132503030849705) (lf 123709085556881) (lf 3211529)) (node (lf 12282159251) (lf 9076653869361651826838) (lf 8523620443) (lf 3375425)) (node (lf 15101075617) (lf 16980091053) (lf 1957999) (lf 3375473))) (node (node (node (lf 13221666949) (lf 16644472884) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 1794255) (lf 141304224653533)) (node (node (lf 6493974569610265067656) (lf 16107044971) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 8043744303020015894674) (lf 3473689)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 13060772241828601151522) (lf 3342663)) (node (lf 11611218085) (lf 12953575599) (lf 1974385) (lf 3473789))) (node (node (node (lf 11208417415) (lf 126456722931776) (lf 11208417415) (lf 11208417415)) (lf 3154436111) (lf 13758931085) (lf 141304224686273)) (node (lf 14161240211) (lf 1387141674136125460) (lf 2040023) (lf 3457321)) (node (lf 846764701211852940) (lf 16845873339) (lf 131407143297191) (lf 3424599)) (node (lf 56628540137479) (lf 141300197695665) (lf 1153054011731607728) (lf 16644177936))) (node (node (node (lf 9731907717) (lf 16912449603) (lf 9731907717) (lf 9731907717)) (lf 35737416622121) (lf 1712209) (lf 3260675)) (node (lf 7822230218758660702340) (lf 1396149973036711958) (lf 68725718605909) (lf 3424565)) (node (lf 1318945) (lf 11658900734477227950124) (lf 1941613) (lf 3342691)) (node (lf 57727112241189) (lf 46734412128261) (lf 1859795) (lf 138548666662936)))) (node (node (node (node (lf 2483101701) (lf 116559507521576) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609442) (lf 1630345) (lf 16980598971)) (node (node (lf 96216999387271) (lf 126458870415456) (lf 96216999387271) (lf 96216999387271)) (lf 106114751766697) (lf 16174948497) (lf 3260687)) (node (lf 14429905047) (lf 101717107974297) (lf 8523571287) (lf 3506497)) (node (lf 1351843) (lf 69823350956091) (lf 69826572574767) (lf 3482023))) (node (node (node (lf 1543577607) (lf 116560447045686) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 1053962173398220994) (lf 1153060609606910140)) (node (node (lf 7674638256168252850312) (lf 1032299) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959873587) (lf 1531270608053633044) (lf 3277083)) (node (lf 1532059) (lf 136901614182553) (lf 15839543460) (lf 3260747)) (node (lf 99517413499013) (lf 1581121) (lf 62129722695729) (lf 3383707))) (node (node (node (lf 13745036271623) (lf 16644571200) (lf 13745036271623) (lf 13745036271623)) (lf 91277957943850287122137102) (lf 8707854109071898083468) (lf 141303956119745)) (node (lf 46730922074131) (lf 101716973740197) (lf 2040033) (lf 3195179)) (node (lf 990895282450497676) (lf 16845856923) (lf 1108012517094375590) (lf 3277149)) (node (lf 100616656707719) (lf 9445602264933595480224) (lf 1007667) (lf 100065759117336))) (node (node (node (lf 10268844169) (lf 117661971955796) (lf 10268844169) (lf 10268844169)) (lf 35737416605737) (lf 62128917192721) (lf 3326211)) (node (lf 30238247673863) (lf 101717107957927) (lf 68725718556749) (lf 3359031)) (node (lf 53330676293649) (lf 12685107381) (lf 13429788191944845393964) (lf 3457383)) (node (lf 10920940888539839889416) (lf 1745093) (lf 16712130791) (lf 12215148598))))) (node (node (node (node (node (lf 1106053) (lf 15033720928) (lf 1106053) (lf 1106053)) (lf 101716705222821) (lf 12027664488512300269574) (lf 16577650871)) (node (node (lf 9731940485) (lf 16644735060) (lf 9731940485) (lf 9731940485)) (lf 62126769446953) (lf 132506252353743) (lf 3482023)) (node (lf 10256777027746147745798) (lf 135802102669463) (lf 15101305037) (lf 3522871)) (node (lf 12953329817) (lf 139101174472885) (lf 139104396091565) (lf 3228009))) (node (node (node (lf 10000343173) (lf 11275321384) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 745549) (lf 1711436586065690716)) (node (node (lf 13892706439) (lf 138553498501216) (lf 13892706439) (lf 13892706439)) (lf 132503030833297) (lf 5704933395) (lf 3358995)) (node (lf 18143619768329) (lf 136901614297257) (lf 6510321745) (lf 3227973)) (node (lf 29140078370853) (lf 69823216672815) (lf 132507192058031) (lf 3449251))) (node (node (node (lf 79187223900077411688054791) (lf 131953610063926) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906218125) (lf 6241755205) (lf 8523833407)) (node (node (lf 10134659219) (lf 16913465468) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 1761367) (lf 3178789)) (node (lf 10403094669) (lf 1531963) (lf 57731273482279) (lf 3391829)) (node (lf 1368103) (lf 1441187619047702560) (lf 13577312604388730732592) (lf 3539327))) (node (node (node (lf 9740061023700435124228) (lf 14362894422) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226791) (lf 647183) (lf 1157563658807279808)) (node (lf 46732801122309) (lf 828761849185206420) (lf 761947) (lf 3359023)) (node (lf 12819030159) (lf 68723570860085) (lf 893035) (lf 3440993)) (node (lf 127005338427527) (lf 680003) (lf 2056439) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 2031779) (lf 1204359) (lf 1204359)) (lf 828755251310133384) (lf 15503909063) (lf 140754200477880)) (node (node (lf 13758472325) (lf 126458199326806) (lf 13758472325) (lf 13758472325)) (lf 91882494649641645491191824) (lf 16174948557) (lf 3383707)) (node (lf 12282175639) (lf 9076653869361651925158) (lf 16980353229) (lf 3309885)) (node (lf 15101075617) (lf 12685058221) (lf 15906480301) (lf 3342701))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (lf 4094042157) (lf 1794253) (lf 141304224768237)) (node (node (lf 44533509398537) (lf 16644882534) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607889) (lf 14698602707) (lf 3375385)) (node (lf 1261021641035644936) (lf 136902151184565) (lf 15101304993) (lf 3211591)) (node (lf 10773132750418740527108) (lf 12953575611) (lf 1080995317913796782) (lf 3391869))) (node (node (node (lf 10134610055) (lf 116561118134336) (lf 10134610055) (lf 10134610055)) (lf 4228259887) (lf 15906513101) (lf 141304224751841)) (node (lf 10403111059) (lf 1482805) (lf 1108003719927611542) (lf 3375401)) (node (lf 14832378005) (lf 94905178124558541550665754) (lf 13208337187768711561254) (lf 3539285)) (node (lf 56628540153895) (lf 106115557171377) (lf 1153054011731837136) (lf 13087408144))) (node (node (node (lf 10268778631) (lf 16107724912) (lf 10268778631) (lf 10268778631)) (lf 16040452239) (lf 13893165199) (lf 3195139)) (node (lf 99516071190661) (lf 34638307680295) (lf 1126020867820241050) (lf 3211569)) (node (lf 104464343318670) (lf 68723570810925) (lf 1941739) (lf 3539297)) (node (lf 8486322024707295297670) (lf 1728707) (lf 2056419) (lf 15771828248)))) (node (node (node (node (lf 1597587) (lf 98967321215016) (lf 1597587) (lf 1597587)) (lf 483373) (lf 14027382981) (lf 8389615675)) (node (node (lf 1216014783430656015) (lf 16644751446) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 106114751783057) (lf 132505178579089) (lf 3293449)) (node (lf 14429642899) (lf 9076653868811560468630) (lf 6510272591) (lf 3408193)) (node (lf 303139) (lf 9298023808194401697964) (lf 69826572574823) (lf 3408241))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 1925327) (lf 141304224653501)) (node (node (lf 7674566190327676371080) (lf 16108052592) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691421747) (lf 1744981) (lf 3490073)) (node (lf 155037179535378) (lf 106115288604825) (lf 1892579) (lf 3162443)) (node (lf 99517145063557) (lf 12819325111) (lf 62129856946225) (lf 3506557))) (node (node (node (lf 13355901063) (lf 12885778496) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 15906611405) (lf 141304224555201)) (node (lf 7748434236364146507923) (lf 1387137825643986964) (lf 1761433) (lf 3506473)) (node (lf 990879889287708812) (lf 12819325083) (lf 1108016365720846534) (lf 3473751)) (node (lf 100617059377319) (lf 7121298999747529801888) (lf 1153054011597390000) (lf 9664708624))) (node (node (node (lf 92919001325701) (lf 16913031292) (lf 92919001325701) (lf 92919001325701)) (lf 62125695688745) (lf 62128917192783) (lf 3285391)) (node (lf 1237015) (lf 1396146124410372118) (lf 53332555767885) (lf 3473717)) (node (lf 35736342700049) (lf 106115557187765) (lf 68727060930637) (lf 3359079)) (node (lf 57727112224777) (lf 1459208065340948484) (lf 1859763) (lf 10201579544)))) (node (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 1712325) (lf 16846119099)) (node (node (lf 113809185431687) (lf 15033262176) (lf 113809185431687) (lf 113809185431687)) (lf 97318390276241) (lf 132506252353681) (lf 3326223)) (node (lf 118209782145159) (lf 136901614297269) (lf 8523538511) (lf 3522881)) (node (lf 1368227) (lf 35738356211759) (lf 69826438291535) (lf 3539313))) (node (node (node (lf 2617319431) (lf 117659958689846) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 1679437) (lf 1153060609606779068)) (node (node (lf 7674638256168252833928) (lf 1925246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 1531274456545656852) (lf 3293467)) (node (lf 1794203) (lf 7084382990303170461848) (lf 15168209060) (lf 3293515)) (node (lf 12148121765) (lf 35738356260897) (lf 13577312605488510992464) (lf 3408255))) (node (node (node (lf 22541666164743) (lf 138551351017536) (lf 22541666164743) (lf 22541666164743)) (lf 11879702695) (lf 1695823) (lf 141303419248833)) (node (lf 46732801122323) (lf 103916265447589) (lf 1843353) (lf 3244331)) (node (lf 990895282853150860) (lf 9224227824150620029082) (lf 1108016365720617126) (lf 3211615)) (node (lf 127005875314855) (lf 9445602264933327044768) (lf 811091) (lf 105563317338136))) (node (node (node (lf 11342585993) (lf 123159530176596) (lf 11342585993) (lf 11342585993)) (lf 62125695672361) (lf 12396716465226540220432) (lf 3350935)) (node (lf 47830433718279) (lf 105015777091751) (lf 12839492374438441861196) (lf 3408183)) (node (lf 1297089473536073744) (lf 139100906021045) (lf 16980517101) (lf 3506535)) (node (lf 10920940892388331929608) (lf 1613957) (lf 16712130775) (lf 14228414548))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc3618685ed0629 0x1acc18ac7a70ecd 0x6f41c782ea919b 0xb0418841bd81e2) (w 0x3c40db82ea919f 0x189c2ed84b891a3 0x5c402b847291a7 0x24a46ac26104ca)) (q (w 0x39416a445588aa 0x1d4246cc2b711af 0x1ef437e48db8f7a 0xbd446fc6af11bb) (w 0x394470c2b7025a 0x23963d887ae91c7 0x18c00248e78eca 0x72417948e980be))) (q (q (w 0x1b7c0d6821d074e 0x19c433686730d8e 0x2aa475c0050cd6 0x17dc2ac48ed84de) (w 0x40409648ef8bda 0x23ce2cb864a91e3 0x1aba47ac57f0c75 0x177417a48f791b6)) (q (w 0x23ee15b82f491f3 0x1eea47ec4a30975 0x3ac0aa48ff8f7a 0x23943cb49018276) (w 0x206a481c5bf0c4e 0x20da40dc85d067a 0x214a41bc8330afe 0x217a482c6510c9e)))) (q (q (q (w 0x241e48288a70cba 0x8a2484c5e70c75 0x213a485c3af076a 0x2292427c85d09b6) (w 0x1fa2486c4e109be 0x243e48687f309ba 0x2446452818f10b9 0x206a489c7b10e2d)) (q (w 0x194443049158676 0x1eac39c49179196 0x245419b88249233 0x1e842f243379036) (w 0xcd441247a18d1e 0x1e9c37a43358662 0x245648b88c89037 0x246e3be879d0ead))) (q (q (w 0x1d1a48ec8dd0de1 0x24863b2891f8f62 0x1daa491c40f0ab9 0x249638e876b8eda) (w 0xc42493c9130de5 0x1bcc16b49298c0e 0xce43f9492b8d02 0xcde19b87db0fbe)) (q (w 0x20d2496c7a70e91 0xcd619a8817067a 0x1c5219ec6770d39 0x1eac35d46778f7a) (w 0x1aee46e87148d3b 0xb92497c3c905e6 0xa7411449318bda 0x96412a82f29267))))) (q (q (q (q (w 0x24d615b82d684ab 0x24de27885750c81 0x190a2ffc5ff1135 0x19ec35649398afe) (w 0x24ee0dc82e28d5b 0x1cfa49ec7b10f2d 0x87421486e30ec2 0x250616282e4927f)) (q (w 0xbaa4a1c4110031 0xe1c31f49458362 0x87433f86e4928f 0x25261c9863e8dcb) (w 0x8a24a5c61d0451 0x1ec4379494d8472 0x203c4398018929f 0x143c2c2864290e7))) (q (q (w 0x1d343b686f892a3 0x255625e82d712a7 0x255e26b84e1112d 0xb924acc9210a55) (w 0x75c186495b8726 0x19de33b87ba92bb 0x256425f47bb8792 0x257e3b6874c92b3)) (q (w 0x250a4b0c3330c1d 0xaac109494387da 0x6740cf820e92c7 0x259e2ba864292cb) (w 0x10f23bbc7bd0eed 0x178c25e49698a0a 0x25b6371821c92d7 0x25224b7c1e10421)))) (q (q (q (w 0x50427749718a12 0xa8410941418966 0x25d633b88f292e7 0x6843fe86070625) (w 0xb044ad4977833e 0x25e6155821092b7 0xf1a4bdc3a105f1 0x206c3d9497d8d76)) (q (w 0xe8444d497f8c56 0xa1c4974981878e 0x193444d88950742 0x26162ba853c9307) (w 0x1ebc169862d034a 0x260438b86810de6 0x260c44c84f906d6 0xe841794987856e))) (q (q (w 0x99c12f83d69313 0xe844be82f29317 0x244e48987ae92fb 0x114c2c9498d878e) (w 0x26461fe853e931f 0xb524c9c61f0bf5 0xbfc0b949958bc6 0x1d563d38754932f)) (q (w 0x1c063e087a70e01 0x1b7c4ccc7a50ce1 0xfcc29d499b800a 0x164a4cfc575133b) (w 0x268629d853f0486 0x1b4a1c8c3910451 0x26963cc89a38f4e 0x1cea1c8c37f0721)))))) (q (q (q (q (q (w 0x266621480051332 0xbda4d3c6d303f1 0xb9a4d4c68f0dfa 0x15d429d49ab8582) (w 0x24be1d0892e935b 0x26be09f850509dd 0x14f24d8c58b0a75 0xadc17949b38b16)) (q (w 0x26de0df82e2936b 0x26e61c083950451 0x11724b4c50f12d1 0x8a400c8591006a) (w 0x4fc09e80c9087a 0x25a44dc815f02b6 0x6430d81408193 0x3240458087087a))) (q (q (w 0xeea4ddc18112d2 0xd5e0b8816b06ae 0x35a1ddc67f0cf9 0x17344c7467d858a) (w 0x14f4109853f047a 0x189a33fc3330372 0x8fc1144985930a 0x233c17382e5076e)) (q (w 0x3ac00c498f8582 0x26fe16385fa937b 0x12e24e0c3b30621 0x236c3d6499d933a) (w 0x271628c87f69387 0x1c144e3c76d0eb1 0x19b439183f69393 0x272e21487370e47)))) (q (q (q (w 0x1f9a4e6c4191359 0x274620789cf938a 0x5c40b780cf0241 0x25060758940819f) (w 0x256a4e9c8d10032 0xb1c11449d581d6 0x2766078895a93af 0x14fa4edc3a11369)) (q (w 0x177c25e49dd834a 0x10f42c8822893bf 0x190c31f861b0c3a 0x14fa2c8c9691372) (w 0x184c31549e187e6 0x27960c1817093c7 0xf6a473c8e70a55 0x106429f49e7875a))) (q (q (w 0x1a0c3d9862693d3 0x27b625d89eb8e92 0xf1a4f7c98d0c55 0x27c616a8927924e) (w 0x1eb434786fd1369 0x27cc207882c93e7 0x23f24c2c4f9130a 0x136c43e49f381ca)) (q (w 0x27de14383c893eb 0x27e612f820503d5 0xf2c4fdc9130c51 0x272417b49fd86d6) (w 0x280626d888a93ff 0x15e43144a038a32 0x280428c89f4940b 0x1ae634586b8940f))))) (q (q (q (q (w 0x242a503c40f140d 0x60c1f083df0712 0x282e2fe860e9413 0x20ac28c83a11309) (w 0x184c30783390406 0x71c2fe88291072 0x1eca415c1df0aa6 0x189c25f8985925a)) (q (w 0x14f429f857507e6 0x154c507c613141b 0x12ea508c0e509f2 0x1ecc3a6862b0bb6) (w 0x1bd437c86830d12 0x21841b588d91427 0x20ac07284f91422 0x183c101833912c2))) (q (q (w 0x283c4264a118bfa 0x154c30782031422 0x20ac07281df09f2 0xf6a415c5fd12c2) (w 0x19c40024a0f8306 0x283250ac6731423 0xb6c2ee8a17834a 0x13e41b58a1305aa)) (q (w 0x1a0c3a484ba9433 0x18ac16a87b30bc6 0xc8c3074a1b9426 0xadc50fc84d143b) (w 0x189c4cf84be9443 0x1a0c34487b30e9a 0x285c16b86f50df2 0x267e07285fd1442)))) (q (q (q (w 0x1be416b81a513d1 0x177425d874d0d12 0x2864430899f0bb6 0x274407284f90aa6) (w 0x2874428499f940e 0x27a615b8519107e 0x1a0c37a8a1705ad 0x13e44d686270f66)) (q (w 0x12fc1f986f58c26 0xb5c37c86890e9a 0x17f420789e9142e 0x184c50d836b0aa6) (w 0x2744072899f09f2 0x6441ee499f940e 0xb5c2f184ba93d3 0xf7250bc6f30e8e))) (q (q (w 0x5b250cc26704be 0xd843154a21827a 0x289628c882c9447 0x27dc40f4a27881e) (w 0x27de0bd85190742 0x4c2514c5dd05ed 0x1abc3eb8a2b80ca 0x1d4422d868f0172)) (q (w 0x4042ea84cb0b26 0x9a412f817b0946 0x218444d853b043e 0x107420d81eb109a) (w 0xc7c197840f0832 0x100441388bf1072 0x154c2aa8059033e 0x5ca516c5fd0c1e))))))) (q (q (q (q (q (q (w 0x18842fd80d101aa 0x70c2c98019085e 0x14ec29f85d505ba 0x188c1f684190836) (w 0x89c134826704be 0xc7c0f5821f044a 0x267c3078a2d144e 0x67c2fe8a071056)) (q (w 0x27442a9855500b2 0x12bc4c942278c46 0x3941b58a1a85bb 0x11d42ba85d29057) (w 0x1ecc4cfc52b0c4e 0x1d2434086830eca 0x267a503c4f90e8e 0x267e27c87630f5a))) (q (q (w 0xf22513c4490c4d 0x267e38a899f04e6 0x1cdc336878b0af5 0xcc4de4a2d8852) (w 0x7944eb8310937b 0x36425f4a2f833e 0x28ce16082e29463 0x1b6218ac3150da5)) (q (w 0x28d60ff86d98d16 0x62383c68b0e0d 0x28de17288d1058a 0x192a51cc1db0451) (w 0x9cc2db83d70732 0x28f607289349477 0x872345c68b0df5 0x15d431346fb9336)))) (q (q (q (w 0x28fe0df8a329337 0x2782520c0e5142d 0x1d1c52084bf034a 0x284c16a49e181ca) (w 0xdac0728a418bba 0x1b7c10e482b9056 0x29162f082f29487 0x1eb425d85db0c4d)) (q (w 0x178c4f64a478e8a 0x1cec2144a498bba 0x29361c289d29497 0x8a2527c3770451) (w 0x28dc528c38f06fa 0x244c3164a378666 0x1e6e3ce879a94a7 0x14ac2e38a558ed2))) (q (q (w 0x232c32688c494af 0x25242f982e894b3 0x29760ed859094b7 0x297e37987b10d61) (w 0xb92530c03305c9 0x39416b4a63847e 0x299e19c860e94cb 0x34c1664a698ca2)) (q (w 0xb36044824881a7 0x1902535c31f1465 0x1c641e44a6d8b1a 0x29c618f88ce94df) (w 0x4ca539c58d0a79 0x29d607289b511be 0x237e17c88df0261 0x12f453bc91f0d61))))) (q (q (q (q (w 0x19b4335800494f3 0x274e19989d294f7 0x12ea53ec13b02d9 0xb9253fc6810e8e) (w 0xc7c5288a6b137a 0x236c37849bd8582 0x2a0e3ce86d49503 0x4cc0fc8a858d6a)) (q (w 0x1cec339867111d2 0x14644654a878852 0x14391866a9513 0x1c8e47b84ca8cd7) (w 0x23de251810111e2 0x2a2e2078a891131 0x132a546c519122d 0x40415b89ff93fe))) (q (q (w 0x2a4628c884c951f 0x24fa549c4a3151e 0x189c3158567046e 0x6642ee82bd073e) (w 0xf8c28b85130882 0x12e429582f705f2 0x1d143b187ad0e0a 0x1d443ac868f0d12)) (q (w 0x128c27c81010996 0x7944de419982f6 0x22fc41c884d152b 0x67c20083ed0332) (w 0x4b20ccc059038e 0x20e254bc4bb14ee 0x12ea4dec8bf137a 0x7944de4a9994ee)))) (q (q (q (w 0x288c17249bd833e 0xbdc06c82b50bba 0x1d143d687050976 0x1d443ac868f0d12) (w 0x213419781010996 0x6644de88611072 0x128c02c81c707da 0x66628c840109f2)) (q (w 0x17ea4dec5531399 0x6421e82c90966 0xffc2b7840d07f2 0x17f41f6853d0a7e) (w 0x6942a98059033e 0x29243138a650c22 0x1a243d986f9137a 0x12ec3a4874d0d06))) (q (q (w 0x128c0cc80e51526 0x66627c81c70802 0x10644d68a490de9 0x13e444d80e50aa6) (w 0x1bd64e8840f0332 0x1d26199819f1499 0xe844c488dd133d 0x2144292889b0cce)) (q (w 0x226a3a6c85102f6 0x26b4524499f8c26 0x10643a4899f0e9a 0x155402c81c707da) (w 0x1bd441684f90aa6 0x103c54582270332 0xbc41e4474993a2 0x1ac438b8287025a)))))) (q (q (q (q (q (w 0x1d1c5038681112a 0x13e42ee85e30976 0x267c3a642f182f6 0x1f42178c85105e2) (w 0x5d40c5813300ca 0xbdc35880f702e2 0x1a3c3d786fd0d02 0x26b45238a490c4e)) (q (w 0xbc444d86130832 0x207c134826704be 0x67c41f874903d6 0x154c2aa8059038e) (w 0x2a2c113819909f2 0xfb454a89d1081e 0x20b44498059033e 0x103c54581990dea))) (q (q (w 0x67c54a422793a2 0x67c51b81ea85e3 0xa14497889a8e93 0x60c4c5474d82f2) (w 0x2e43e8874d10a2 0xad41628019005e 0x71c0cf82e505d6 0x18b23a6c25f04d2)) (q (w 0x1c5c34087af135a 0xe14428817b1302 0x107420c874d06c2 0x1d3602c83ed0836) (w 0x26724c5c3f30971 0x18b431585750bb6 0x262a4cec7af0e8e 0x111421489ad094a)))) (q (q (q (w 0x189a4c5c89110ca 0x14ac233898b1452 0x1a3437e8767008e 0x1abc359868f0d06) (w 0x23a400280fd0262 0x19cc33d86710e7e 0xd9410e86df0dc6 0x1d1c3d7899d06da)) (q (w 0x2244400886509f2 0x3f4098446782f6 0x19c447480050cf7 0xd9410e86df0ce6) (w 0x1ac438b898106da 0x21440bd84670d02 0x76c40f874d065e 0xbc441f87490496))) (q (q (w 0x89c06c80dd01c6 0x224444986f5105a 0xfb40cc88651002 0x154c02c81c70802) (w 0x2a2c27c840f13a2 0x89e0c583d68333 0x103c42886231519 0x1f42233c1990ca2)) (q (w 0x14ac03284751376 0x1a0435887650266 0x79440f840d13c2 0x1640cf83ed03be) (w 0x224c072817b0aa6 0x19b434980668d1b 0x87450b86db003a 0xda4145827b0d02))))) (q (q (q (q (w 0x24bc37f80fd06c6 0x262453a88e312fa 0x20fc1d082b7130e 0x200444888950d1a) (w 0x19342a981c70a32 0x1f5a336c0e502f6 0x19423a840d1376 0x1ac43b281330a56)) (q (w 0x77c0f28681104e 0x23dc25d884d0e8e 0x19b444d88bf0946 0x1640cf840107da) (w 0x10a2336c0e502f6 0x19c4339873b0a2e 0x4b409980fb11d2 0x204c45e817b0d62))) (q (q (w 0x145c543468d90f2 0xfcc4ee8a650576 0x1a043798747097a 0x77c41382870d1a) (w 0x22f44098879109a 0x188c2a981c714b2 0x128c33684f309ee 0x1004072817b11ee)) (q (w 0x74508468d8a32 0x1bc436f8a3d0ce6 0xda413d868f043a 0x1bf407c80fd06c6) (w 0x29d4471897d125e 0x1b7e1d082b71312 0x56c248813f0879 0x3264dc81810192)))) (q (q (q (w 0x1c64371c7a70d65 0x3223a6c12d0deb 0x224c0608019010e 0x1cec28d84288193) (w 0x32447486710ce6 0x22441f680650fa2 0xd7a064c8651002 0x10f4114813f058e)) (q (w 0x14f44d98a730c5e 0xf240fc8399034a 0x1a0c34387190daa 0x32409986b30d6a) (w 0x207c4dc8287081a 0x1b7c41f81df03ca 0x2244449889b112a 0x13cc34688651002))) (q (q (w 0x39433684f109ee 0x1640e3819f07da 0x3260bd864d0aa6 0x20b42a9c5191071) (w 0x27544ec80188cdb 0x1640cf83ed063e 0x1f5c0c080ce8ce3 0x1a3c357813100ca)) (q (w 0x209c08084cb0ea2 0x5ec2008519109a 0x7ac1348267019f 0xfb4338839313a6) (w 0x3243368059033e 0x2744207819908ce 0x128c26546718946 0x1940d281f88ce7)))))))) (q (q (q (q (q (q (q (w 0x6040a287d105d2 0xbe407b817102e6 0x1a3c34186fd0da6 0x99c38a8719056a) (w 0x27dc143898304d2 0x274c1d0881f03d6 0x22541788393107e 0x19b433888931136)) (q (w 0x1934233817b0192 0x1640e3819f07da 0x3264e8840f0332 0x1a0c03281a5134d) (w 0x51438c87d105d2 0x5c40b989f70302 0x25a431f85f31136 0xa1c44983ed0726))) (q (q (w 0x7ac1348267103e 0x1640e3819f12c2 0x51452e833e828b 0x67c1f681011126) (w 0x664064840d0c1e 0x27441de840f0bfa 0x2a4441f414581ee 0x516207814505e3)) (q (w 0x211a233c19f13f1 0x119c2ea88950202 0x27442aa8059028a 0x17f4064841b0c1e) (w 0x224c2c84145881e 0x19c645f85908cdb 0x67c1f6866d0a32 0x324206814503ca)))) (q (q (q (w 0x16420a2c40f0332 0x224c0cf866d83ca 0x1a0c4bd883e8d07 0x1a0e0e383ed0a32) (w 0x51434186731135 0x103420086fd0ea2 0x51620781990192 0x21340cf81e50ce1)) (q (w 0x99c0ed80ce8ce3 0x2114251859104d2 0x1640cf83ed107e 0x164428c88928ce7) (w 0xfb4338867303ca 0x664064840d033e 0x20b22c8c9d1081e 0x225436f89f70666))) (q (q (w 0x146443288011122 0x9a4067467182f6 0x22fc41c89610e92 0x1a2438282f90732) (w 0x2a3c26580d90eb2 0x226c251810111e2 0x19c4357817b07da 0x16417684670baa)) (q (w 0x1c542c885550836 0x32430781450d1e 0x71c4e8840f0bfa 0xcbc43040cf8802) (w 0x226c2518a8f1072 0x20fa0a2c60f038e 0x2182233c8510646 0x20ea0a2c145143e))))) (q (q (q (q (w 0x16460cf88590cda 0x7ac1c681831431 0x164453483230cdb 0x164307819f07da) (w 0x29a433645918bfa 0x2142336c2ed033e 0x164433686718a32 0x32420680cf028a)) (q (w 0x17f4200840f0332 0x27d2064c9d100b2 0x222a067c0c9081e 0x280c06741458a32) (w 0xadc17b40c98192 0x6661fc853a819f 0x132a2c8c51910f9 0xe844f7466d8bc6))) (q (q (w 0x60c0af46738c26 0x1a1e309888a8d07 0x2ea344c0e10265 0x1774315468d8112) (w 0x1bcc3d7868f85aa 0x1c5c1e346818d02 0x1b4e15380ba8d67 0x1b5640f8519104d)) (q (w 0x1a3a36fc13b01ad 0x14aa347c7b70df2 0x138406446f3924a 0x1bf43de86ce8193) (w 0x1cee09f81588dfb 0x17ea3a4c92705a5 0x18a21aec35d06b6 0x1d7a3a8c57906de)))) (q (q (q (w 0x148e29184291232 0x2aa1a9c353072d 0xa141e540ab84d2 0x1d9e4e484ca872f) (w 0xe0c52742fb85f6 0x20b60e182e68f5f 0x183a422c91d05a9 0x13744544859863e)) (q (w 0x14f248cc0c911d3 0x249629f891d88a6 0x5ca3a6c74d0795 0x249e1db81150286) (w 0x25a6194810f0621 0x152a4bdc9850c55 0x1eba4bec4cb0bbe 0x26061ef83db052e))) (q (q (w 0x2f24bdc97b0975 0x196430749838142 0x17f429b855c930f 0xb045308a6a9313) (w 0xde41c482289317 0x4ae54c812a933b 0x132a392c7ab0e49 0x1de24cfc5511236)) (q (w 0x16418949a78f62 0x11b42d849ad80ae 0x167c2d0893e9367 0x26ee2ef854e8b3f) (w 0x1e624dec5370ab1 0x15343bd85c10f4e 0x1db43bf854e9393 0x26723acc7590bc2)))))) (q (q (q (q (q (w 0x1dfe1ef83e10762 0xa64114899d13cd 0xbea4e6c77f054a 0x242a17dc4cb0eb2) (w 0x1d661ed83e1054a 0x1d1a3bec79d0ef9 0xbaa4d3c54f134e 0x97c1ef49d181da)) (q (w 0x274e1c187af1216 0xf6c1f082a31215 0xa5c050827093ab 0xe0c3d789d31216) (w 0x3dc18849d393aa 0x197450549dd8732 0x26ee4dd84ca93c3 0xd7a4f3c5090c7d))) (q (q (w 0xa417549ef827a 0x4f40ac49f7804e 0x281e2bf863c93f3 0x284644084a3111d) (w 0x15724a6c2611299 0x27ac25c404d809a 0x285e2fb82e293d7 0x1250cc5f705cd)) (q (w 0x8f42a043bb8776 0xd841cc83da943f 0x231414487d69453 0x29260508170946f) (w 0xc3a526c09b0179 0x99c1894a4f84d6 0x233a52ec2c1119e 0x24f43a34a618c0a)))) (q (q (q (w 0x298c17347478b82 0x298e2cb85c0927b 0x5c238fc7210e3d 0xee41868a6984d2) (w 0x2a1e24f80be94eb 0x263a545c2390561 0x28c239498f94ba 0x12c02880b4951b)) (q (w 0x2a4e02a830e951f 0x6623bdc7a70ef5 0xdec11441998b02 0x14dc2ab47a78716) (w 0x2a6e309864a952b 0xf8254ec5771395 0x150254fc383054a 0x11c447645418bde))) (q (q (w 0xc6018845491db 0x1882055c0510155 0x15c42d944558ae6 0x16b62b885ac8ae7) (w 0x12d22d7c5710b5d 0x67c0f544b587de 0x7be0cf81ee83d7 0x16c20f6c19f03d9)) (q (w 0x15bc2c945b18ae2 0x7160ce81c48adf 0x34a2c9c60114e1 0x180442c40d386b6) (w 0x16ce0ce894c86b7 0x15f22b8c5711365 0x159c2bd457d8ace 0xfde1f183f68af7))))) (q (q (q (q (w 0x1022203c3e5080d 0x15a42d1440987ca 0x14d62b585348b47 0x6ba0d6c1970359) (w 0x1c44b741af832e 0x216618f898a8c43 0x28ba4a6c60112d1 0x62c4ea49698c0a)) (q (w 0x262e2b38a9c92df 0x274a2cfc5690b3d 0x98c46a49b38316 0x65e0cb88ea91ab) (w 0x1233cc6790009 0x19d4002466f8cde 0x963428024800b 0x312023c691008d))) (q (q (w 0x1aa406246758d4e 0x1a1636d821c818b 0x872348c6dd0439 0x1b9c12e421d8dc2) (w 0x1aa6375825c8d4f 0xd3a12ec6e904b9 0x1cdc214434f8e12 0x1b7639c84288db7)) (q (w 0x10a2370c73d0851 0x1d0421446e78e7e 0x1ba63b885348853 0x14d2375c7750a69) (w 0x1e8c2f245358ee6 0x19d63de86748bcb 0xd3a353c7bd0d4d 0x1ec42f2434f8f62)))) (q (q (q (w 0x1a8e3ce86a28bcb 0x1aa2012c79d0049 0x1db435b46a98f3a 0x1a9639086a48d6f) (w 0x1cb2062c7210189 0x1ea434247098f52 0x1b6e3d486da8d0b 0x19ba364c7ab0d91)) (q (w 0x1eac348466f8f56 0x1b763d586dc8d23 0x1c9a365c7a50d95 0x1e9439847218f4a) (w 0x1cb63d287868e4f 0x1ca2374c7a50dd1 0x1e4400247298f22 0x8763c8821c800b))) (q (q (w 0x1a5a370c7910dc1 0x1d8434c46978ec2 0x1afe3b086be8d33 0x1cca395c7610e55) (w 0x1d8433c47318ec2 0x1b9e3b086e68cf3 0x1b1234fc7130d3d 0x10cc00c46c58e26)) (q (w 0xfbe1f780188867 0x621f5c3eb0031 0xfc400c43ed87da 0x10b6216801887e3) (w 0x6221cc4390031 0x21dc00c471390c6 0x1cde43d80188e67 0x6239cc86f0031))))))) (q (q (q (q (q (q (w 0x21b400c473d90ce 0x1d063f180188e7f 0x623b0c86b0031 0x5c21e40198f9e) (w 0x36006843c802f 0x34a009c0130879 0x68c1f840d38342 0x10f60cd86ea87e3)) (q (w 0x1ba229ac19b0a69 0x1ffc389419b8336 0x1bae40887328dd3 0x1ce2389c8150e6d) (w 0x200c39e47339016 0x1ce6404873e8e6f 0x1d8239ec7d90e81 0x1f2c00c473f900e))) (q (q (w 0x1d064b4830c8033 0x1bea3b0c3e31315 0x6a43b6c2bb0572 0x21ca3b8c2db05aa) (w 0x22ec0068013002e 0x44408588728ee7 0x446302855c8217 0xb14173477583be)) (q (w 0x6dc17347878372 0x1e760ef85588f23 0x11f410089a50b8d 0xbd23d1c28900ca) (w 0xcc17147a5856a 0x129c25289988f53 0x4cc53b84be8f57 0x247c4b582d48f63)))) (q (q (q (w 0x8f44a547bd929e 0x286a3e5c6430c7e 0x74437d47cf9482 0xa5c11441d18396) (w 0x3e450a46fb8546 0x20261cc83d68fc7 0x218e23b84790851 0x219e29589370b8d)) (q (w 0x1712435c2c313dd 0xa1c1e5486d8c92 0x186c25789ae90df 0x21ee35c879e90ef) (w 0xb14258811701ad 0x1f5206bc0eb0276 0x23ae40788bb0df6 0x1aaa436c79f10d9))) (q (q (w 0x15f249bc109000a 0xbd22bec6e70f1a 0x27024a5c0f9057e 0x181c1608319023a) (w 0x13cc25c49699092 0x262e1d9884c92d7 0xbd24ccc3191465 0x87438649a58bc6)) (q (w 0x6043e6437586ea 0x1f3604380be8e1b 0xbda4d7c5dd05e5 0x4c38949d3839a) (w 0x2fa4eac8bf001a 0x293250dc08700ea 0x121405f4a2f80d6 0x293604480b49483))))) (q (q (q (q (w 0x1f8a538c4790a55 0x23fc35747e381fa 0x2a8627c852a953b 0x1a14551c70b06e1) (w 0x1b6c5514aa5869a 0xeac10e8710954f 0x15b455243ab8692 0x189a552c62d0c4e)) (q (w 0x185c3154aa98ada 0x286c51788729557 0x45c08d8872955b 0x93c128864a955f) (w 0xba416083429563 0x26bc5584ab385d6 0x1bb2126c24f049a 0x1d0a147c28f0d0a))) (q (q (w 0x2aa223fc47f0db6 0x8bc31647438ace 0x26be1b28aaa845f 0x2aa603180e30265) (w 0xf1a55ac40f0aad 0xdc1f54ab7873a 0x2aee06c82e89573 0x12ea33dc05f0cf5)) (q (w 0x8ba061c0dd0186 0x7cc17b422f8462 0x4cc5428200957b 0x2ae60ce8ab8957f) (w 0x2ea30cc6190c95 0xfb2560c0a30916 0x11144694ac3802e 0x1e4c2d148d38882)))) (q (q (q (w 0x189c2ba85d68b47 0x2b1630e89ee8f27 0x25b255bc365156d 0x1562563c27504fa) (w 0x1cda564c5a703ca 0x224c00b800d0026 0x2ab60c08aac9127 0xf1a565c36113c5)) (q (w 0x4ca566c6e30e32 0x14143b94acf8dea 0x18743204ad18a1e 0x2b5630d877295a7) (w 0x1dca4f4c2af13d1 0x2ea56bc483091e 0x26344f14ad9810e 0x2b6e30e863c931b))) (q (q (w 0xf2256ec5a70abd 0x2a140fe4acf959e 0x2b860098ab895bf 0x1b9a571c7070f01) (w 0x292a572c51b0a2a 0x12f2573c51b0a2a 0x12944b54ae9923e 0x22fc00b89d492d7)) (q (w 0x19341c9895093ab 0x260413687ae95d7 0x26060c5896f1366 0x8a24d9c47b0a55) (w 0xb8a576c2a50532 0x1572577c1a1033a 0x2bba578c4cf0bea 0x10445614af3870a)))))) (q (q (q (q (q (w 0x4c39944118816 0xbd2561c8b7002e 0xf2a57ac71511ba 0x294e1b6857914a6) (w 0x7aa57bc9130795 0x2be62ae855704d6 0x18b2537c6e314dd 0x1ea41724afb86c2)) (q (w 0x2bf647f864a8f53 0x25d630989750791 0x1e9257fc4f11291 0x28405d47a58e0e) (w 0x29441724b018536 0x11a42d84b0381e6 0x4b41b08aba960b 0x1142034abb878e))) (q (q (w 0xfdc395878c960f 0x75417b4b098af6 0x25b452186790fc6 0x2c3614083ca9617) (w 0x1562587c5950a99 0x18a248cc5571232 0xd6422a4b1186d6 0x2c5606884b49627)) (q (w 0x17ea0a8c151016d 0x12c0264b17896a 0x2c662c085d6809b 0x7b258dc58d0c79) (w 0x155602c826b0aaa 0x14aa58ec0a102d1 0x14fa52ac5c514aa 0x239c3164b1f9432)))) (q (q (q (w 0x2c862f4853e91cf 0x14f2591c1bf05d5 0x1312592c583037e 0x3242ac45398a72) (w 0x14dc29e40c98aae 0x2ca629b853a964f 0x2d2595c3f30aea 0x293a596c0a104be)) (q (w 0x7a44c44a4f84da 0x18045498592965f 0x19343074a938582 0x2cce02a81ec9663) (w 0xde61bc86fb1411 0x32259ac2730b81 0x2cc259bc5fd0a6e 0x153a484c57f1212))) (q (q (w 0xde44b7491b9236 0x25be078882c86f3 0xf5a1c1c383136d 0x25f24dbc18b0df6) (w 0x7b24bec8db0eee 0xe3c51f4b3984be 0xdb411783ca947f 0x139c27484ba845f)) (q (w 0x2cee08084ca89d3 0x18fa59ec2b705a9 0x5ec0964b3f871a 0xf9c1f28b3a9683) (w 0x2d164a982d49687 0xba25a3c26f02e1 0x70c1744a239446 0x2d2e20685569693))))) (q (q (q (q (w 0xbaa5a6c0a902e1 0x180c55a4b4f8372 0x7125a8c537156b 0x3c45a44b538486) (w 0x2d5638f83ca9693 0x279a5abc4d510c9 0x1bc416a49e78c9e 0xcbc1724b598f42)) (q (w 0x2d7657a83c696b7 0xadc2f24b5f86d6 0x2d8e1b588d896c3 0x133a5b2c2ad0419) (w 0x15fc29e4b678236 0x2dae16f853c96d3 0x18fa5b6c90b07ad 0x29c0b84b6f8be2))) (q (q (w 0x2dc60868134814f 0x2b6a5b9c4990a61 0x91c2b74adb8afe 0x2dde29b853e96eb) (w 0x12f25bcc657128d 0x253c16a4b45968a 0x180c207855e96f7 0x28161b68a0496fb)) (q (w 0x2dfe15b83a105e9 0x9142b74b818202 0x13be28084ee9707 0x21a25c2c4dd10e1) (w 0x2e1643c8b850a32 0x2d5a5c3c2870b89 0x1e6c2e14b57970a 0x17b430582e4970b)))) (q (q (q (w 0x125c04580be9713 0x2e2e53b812e892f 0x24e25c6c32f0c1d 0x11a42e84b8f8726) (w 0x16a42e84b918bae 0x2d5e5ab88709727 0x2d4e29f8b530a75 0x194c49c4b958bea)) (q (w 0x2e663038316972f 0xc4a5cdc4e110e1 0x3a41734b9d83be 0x9040e24b9f8372) (w 0x50e0a1835e9743 0x2e8e18d81b91355 0xf1a5d2c079041d 0x3944784ba786d6))) (q (q (w 0x3400b86e89753 0x16c2441c8830026 0xb0c1714bab84ca 0xa444994bad8372) (w 0x76c14a82109267 0x2ec6302830e975f 0x2ece22584e70851 0x24fa4dfc605137d)) (q (w 0x7125dac3a5074e 0x14ec11f8bb7806e 0x18ec2f78bb98a7a 0x2eee326857f1272) (w 0x2a325dec5370ee9 0x26e45694a8d890a 0x39c1dd4ad38452 0x5c39e4bbf81be))))))))) (q (q (q (q (q (q (q (q (w 0x1fbe3f7800d0026 0x2f06240848d0025 0x22de45b800d1585 0x82601980270411) (w 0x4d23b6c76d05a9 0xe3431e407d80fa 0x2b340964ac38bde 0x200428c8812959b)) (q (w 0x200626e880509aa 0x20160328285159d 0x53605e814d0171 0x83a400c8011019) (w 0x26f20dbc1b7004e 0x194099480d83ca 0x24ee1c3893a9027 0x192a4dec1bf14e5))) (q (q (w 0x2f0e1d08acf8e02 0x2cea5e2c0d91419 0x13e447e4bc78ea6 0x2b760ed8adc91fb) (w 0x2db25e4c0f7099d 0xddc5d64b6d830e 0x6ec1094bcb8656 0x2f3e32988f4979b)) (q (w 0x183a538c4f714e1 0x13125e8c601064e 0xa4c4c144c58be2 0x2036302880c97a7) (w 0x1f3a5eac2c713dd 0x11a42b94bd789f2 0x281a234c5d10bae 0xe344a84573871a)))) (q (q (q (w 0x4fc22a85fa8ba3 0x1f824a8c35d01a6 0xfa429a47e19736 0x66e1f4819a8a6b) (w 0x2dd21f4c3e90879 0xc7c549443d88b6 0x2a4e5a187e088b7 0x3222e8c6550ba1)) (q (w 0x193448440c98bfa 0x2d0e2b38bb29213 0x15f25bac331173d 0x5dc402457d8ace) (w 0x294e1418a52900b 0x156e2ad85e90abd 0x234a2afc2c516e9 0x1fc3ea48d389fa))) (q (q (w 0x1c44394b75904a 0x13dc2144b9b904a 0x14245c74b9f89e6 0x296c2f885389767) (w 0xe4c286863f0c86 0x5c570453981e6 0x2f661f487a095c3 0x175a335c8010cd5)) (q (w 0xb6a5edc587054e 0xd8425d895392a6 0x2f7631d863d09e2 0x2f7e30d85051291) (w 0x190a5f0c4d510a1 0x3ec2654be388a6 0xd2c1794be58952 0x29142a64be78692))))) (q (q (q (q (w 0x1b743af8520948b 0x10a427a84b88a43 0x1d7e40083bb0cd6 0x2fa608182bf05ed) (w 0x247c27e8a270971 0x8b40d74beb91ca 0x2fbe284864097db 0x16fc2e282310af9)) (q (w 0x2fce1b6862a97e3 0xf12586c1771619 0x2bd61d082b715ea 0xbd41798043020d) (w 0x2fd60c6816a820f 0x24fa39ac7350811 0x2fde400851d0a3e 0x3246bc2b911ad))) (q (q (w 0x167a5fcc4950912 0x20043b8459f9002 0x74640081d08ee3 0x1253dc80114f5) (w 0x200433740059002 0x1eae40087aa8cdf 0x28521ddc8010775 0x200433c4a159002)) (q (w 0x25b6400896c8cf3 0x290a372c8010dc9 0x20043424a439002 0x1a4640086908d0b) (w 0x2a9210ec8010439 0x200449b4aa59002 0x24fe400893e926f 0xa3a563c801158d)))) (q (q (q (w 0x20041ba428f9002 0xeae40083aa86eb 0x2c2a3f1c8010fc5 0x20045da4b0b9002) (w 0x1db6400876c976b 0x2f42400c801177d 0x19e44b64bbf8c9a 0x11fc140893e97f7)) (q (w 0x2ff647783128503 0x1e725ffc0e513e1 0x75c114479d8a6e 0x179c2f9861d0626) (w 0x19c53d86929803 0x6b433c86cc8d27 0x30165e8884c9807 0x1cfa603c5fd1165))) (q (q (w 0x228400b800d0026 0x302e1dd84289813 0x1fbe28785050fdd 0xf1c1e5839b158d) (w 0xbdc2f0854c981b 0x30463838c0f8eee 0x16841d38acf1369 0x11445f14acf83a6)) (q (w 0x844014820a97c7 0x91c122815e9827 0x156c0cf8a38848f 0x305618e8a5c9473) (w 0x28ca60bc1c10a85 0x144c5254c198636 0x75c4eb4c1b8a2e 0xc9c300830d0622)))))) (q (q (q (q (q (w 0x3bc18e882c93af 0x2e763028b9c983b 0x307e15b810105e9 0x1022610c6050f39) (w 0x2d9a611ca4b0e4e 0x73c4da4415882a 0x309e30988f2984b 0x30a628c84d51125)) (q (w 0x30a2615c579127d 0x22ec21d84370862 0x10c426e88a08863 0xc3c59983108863) (w 0x10ee200855a886f 0x1cd2450c06503fd 0x178c59d47358776 0x2edc29d4b3385ee))) (q (q (w 0x1540f54c298a7a 0x30be1b082e8985b 0x14e02b805306ad 0x30c61b183690dc9) (w 0x562218c431117d 0x74245fc15b005a 0x20aa619c2b90576 0x4144dd4c3589f2)) (q (w 0x5ec1e449bb880a 0x30e63658a42986f 0x30ee30a84f50c4d 0xb8a61ec1cf05e5) (w 0x166c49f4c3f8bda 0x309c33b83c49883 0x31163f18a429887 0x4ba623c2bd05e5)))) (q (q (q (w 0x10a2624c0fb01ba 0x1f8c0964c4b8a3e 0x313e0618936989b 0x314652181cd1429) (w 0x314e07d80ff0775 0x24fc30b83670c51 0x315e27b893e98ab 0x13fa5d3c17b174d)) (q (w 0x111c62cc6e10eba 0x2cca62ec46318b7 0xfe0808041007e 0x171a599c49b0a61) (w 0xe744b64c5f8886 0x10c445d4c618746 0x22ee2518bea8863 0xdca631c5d90a99))) (q (q (w 0x26ca385c6850e16 0x7544dd49b389f6 0x41c00286aa9377 0x41e16486de800b) (w 0x1aae02f80ff025d 0x118623284610b89 0x314c1dd84050995 0x25c632989708dbf)) (q (w 0x3196212849909c5 0x4ba633c0650401 0x194c5d94c6980be 0x31ae1f1866a9767) (w 0x192a636c28703fd 0x2fb40ff4c6f8742 0x111c3354bed83fa 0x118c00f89ca8cd7))))) (q (q (q (q (w 0x5a2638c4cb025e 0x13a46384c73827a 0x128c25d84bd088e 0x184c45d842898e3) (w 0xfaa63ac51d0a3e 0x15fc2eb4c7787fe 0x3b418e895a98f3 0x1e84398853498f7)) (q (w 0x1cac1fb47318812 0xd361a687a098fb 0x8a263fc1e90ab9 0xc4c1d683b1033e) (w 0x1e82640c4310622 0xb6a641c56d0ad6 0x65a642c1a706d2 0xfa20cbc2b7034e))) (q (q (w 0x19ac25e4c878776 0x1ca41fb466b8976 0x13fe22384ff0eba 0x292a394c5350f41) (w 0x150a3aec4fd09ea 0x6a449a4c898afe 0x322e12c8098926b 0xbaa2b9c5731065)) (q (w 0x6145b94c8d865a 0x31642258c5e991f 0x2e860178ba098bf 0x317e23084e718bd) (w 0x32460d0819f061d 0x2f62649c23d07ad 0xbdc17a81cf0c8e 0x32560e7855097b3)))) (q (q (q (w 0x191632285970e51 0x712394c5ef0a75 0x73c2044c978b1a 0x8a621882289933) (w 0x1d02485c4311215 0x10c44c747418862 0x28262188a08931f 0x26e233fc4310cfd)) (q (w 0x10c452849b98862 0x268621889a094a3 0x26723d7c4310f5d 0x10c43bf499d8862) (w 0x1d6621887588eff 0x1e9a2d9c4310b65 0x10c41c847a78862 0x36218800c8723))) (q (q (w 0x1bea3e5c4310f95 0x10c400946fb8862 0x5e21880168027 0x2602581c4311605) (w 0x10c457649818862 0x273621889cc95db 0x26da208c4310821 0x10c41bc49b78862)) (q (w 0x24ce218893286f3 0x2b4a5e0c4311781 0x10c45fc4ad38862 0x2db62188b6c97f3) (w 0x275a570c43115c1 0x10c451c49d78862 0x10c62188c009473 0x6ba1a6c2bd0699))))))) (q (q (q (q (q (q (w 0x8dc2bd4c01846a 0x327660081fa9937 0x25b264fc1190619 0x1a145514ca1873e) (w 0x5c00987389547 0x60c3864739801a 0x6d42c185428e1b 0x15d457d82e89947)) (q (w 0x2bee29f85430bee 0x242c652c93307ad 0xf6c1d68932994f 0xe4c5a74ca987c2) (w 0x21c01c4b4f81b2 0x32b602084ca9957 0x25b258fc1b9163d 0x32c61b18caf86d2))) (q (q (w 0x32ce3f480e5105d 0x32d60d0819d05cd 0x109265bc1d9041d 0x6e460c4cb9881a) (w 0x32f60dc8b769977 0x139c27c84fd0a41 0x33065de889c997f 0x330e14a82a10451)) (q (w 0x8a21e1c3c318bd 0x5640448c5f827a 0x31c2662c9b902be 0x331e35c891f11b6) (w 0x33261dc83b70451 0x19aa652c13d1949 0x6c460c4ccb8046 0x333622784249833)))) (q (q (q (w 0x333e07580f10e79 0xb5a668c5f70a79 0xb6a669c4bd1996 0xda46014ccb9996) (w 0xeb41144c038046 0x335648f8cd2875b 0x8a266bc59b0b89 0x1dd24fcc9b913f2)) (q (w 0x329a66ccb9d0bee 0x336e0ac8ca7827a 0x24a66ec3d7053a 0x5541eb84590552) (w 0x1166653890b19b6 0x84266dc1dd193d 0x24cc1094cdf9986 0x2dc25e5c1b91796))) (q (q (w 0x1874114406d80da 0x338614e890a96e3 0x1cfa1d6c3b10759 0xeea671c1150232) (w 0x272a672c0dd01c6 0x16743254ce787c6 0x33ae1dc895c99d3 0x18145de85710f39)) (q (w 0x10741638cde8f3b 0x337e0ef8cd9173a 0xf12676c23505a5 0x1d44630864b0b6e) (w 0x33be309836b0c52 0x121e32984870a61 0x8a24e6c65f1399 0x3292678ccc91442))))) (q (q (q (q (w 0x2ac41e24ca5933a 0x4ec664816c99e7 0x16742e04cf59946 0x33e62bf872899ef) (w 0xf7267dc2330359 0xa444ce4cfd95da 0x1dfe654877f19ff 0x32a608c811510e5)) (q (w 0x1562680c4dd1069 0x10f401c4d038ae2 0xe61ff81bb0a86 0x23bc186826d0ae1) (w 0x2e760ef8cd9173a 0xee46648a511831 0x203c654830d1833 0x3ac078887303ba))) (q (q (w 0x30641874cd99746 0x18041608a5103ae 0x146426e873e9833 0x3c40758c190022) (w 0x341666c8ba31976 0x341440a8c191975 0x19645e84c1999b2 0x341628c882e99b3)) (q (w 0x20e441a8d0789ba 0x337c2b84c199832 0xc34477877504da 0x337e30083130bee) (w 0xc32684c4dd105d 0x83c1308b9b018e 0x2e8c0f881b70416 0x32ec1c881d70372)))) (q (q (q (w 0x29ca0dbc80f118e 0xc6c41a4ba3836a 0x306660c8d0b864e 0xe14468894508b1) (w 0x34362808772928b 0x1dca687c0eb1735 0x23c2688c489092a 0x29de25184bd14ee)) (q (w 0x2ab23abc79b0ead 0x21ca689c49b053e 0x5b40b8813b014a 0x246e48d8b3a9a2b) (w 0x614463865316e5 0x8a414f80bc9a2f 0x346e0bc87d49a33 0x2dd268ec0bd0fa9))) (q (q (w 0x347e02d88df02ee 0x347c690c3a11191 0xa54109820b038e 0x347e40781f114a2) (w 0x84c105804b10e5 0xbac4688cc301d6 0x137c3f98d1f175a 0x150a68fc1b9101e)) (q (w 0x14c4246841f0ade 0xef43118663030a 0x22940dc838f1a47 0x1adc4e38c709a4b) (w 0x349e37f8705123e 0xad46938d2105e9 0x349417582e301b2 0x13c468f84df0fe6)))))) (q (q (q (q (q (w 0x22940dc884916ae 0x1ee43d282e69a4b 0x348c1d089e302a6 0x6e41c783611192) (w 0x15dc29041539092 0x18ac31684610c2a 0x1edc1d083c1077e 0x1d2c4af82f50f36)) (q (w 0xad425d8a971a4e 0x54c17582e301b2 0x137c3f98d1f1182 0x21245ab84a31a4a) (w 0x21ca0a9c8a50372 0x3b4036813500ee 0x4043f981890abe 0x2124452815301ee))) (q (q (w 0x1de28c88c880db 0x2f2a036cc1900da 0x234440781f11736 0x6e41c282eb01d6) (w 0xbd2036c06d10ba 0x2de442e83a11a4e 0xad42f988c90fe6 0xbac17180d901da)) (q (w 0xb8a0a9c5090726 0x2d5c0a94189856a 0x54e46381b91092 0x8a21e0c39313a1) (w 0x6e41e044618b1a 0x157e03b88a48783 0x29cc114415382a6 0x4041e087f28f4b)))) (q (q (q (w 0x212403688c702a6 0x285c3d2406d9832 0x84c12f8391175a 0x6e40408153841e) (w 0x8a45cd8cb68103 0x29cc162803507d6 0xbac50b82e30a7e 0x6e440781f1175a)) (q (w 0x10a44dd83ba806b 0x114c2b743c18a2e 0xbaa3d2c53f0a7a 0x306a4e8c0ed14a2) (w 0x13840364b79942a 0x6e44b28152975b 0x32de132855a82a7 0x1cd267bcab119ed))) (q (q (w 0x4e40624045808a 0x349653788f09a3f 0xbee20281d505f5 0x23fc17a85dd0c95) (w 0x2ebc20e8adc9a53 0xb0c0d8822895bb 0x29445d7c2e505d6 0x236c3bb83c09a57)) (q (w 0x34b601f81308783 0x5ba697c4f9152d 0xfe45c14d318276 0x108433f4d338a7a) (w 0x6e458f8a190cff 0x19fc65e4d3592c2 0x15dc615467f8a6e 0x13744e287e89857))))) (q (q (q (q (w 0xb9c2f68d349a6f 0x29440c44d358372 0x83c0e381d905ee 0x3ac078873f00e2) (w 0x210440381011a4e 0x2a440c4c0d916ae 0x34e60dc84dd1a6a 0x40428c8d2f1195)) (q (w 0x34dc0c4817b1a72 0x36426e81b90946 0x3ac39e41899a6a 0x1f7c5e5807100f2) (w 0x1cfa69bcd350fb2 0x2f2c038807901d6 0x1baa69cc80710a6 0x2f2c468894100e2))) (q (q (w 0x13e4408885f070a 0x34d45488d3891a3 0x5e43eb4d3b89ba 0x2f2c02d807f0256) (w 0x40428c881510c2 0x34dc69c88d11a76 0x137469a80d90312 0x1b45d68c190946)) (q (w 0x1cfc07587868257 0x2c7c3c383ea8313 0x3ac3894787996a 0x1e1e3c388d18a32) (w 0x1c403c84dd0312 0x1b6036812b02a6 0x4ae2808507002d 0x20ba58fc06d1a01)))) (q (q (q (w 0x1b458f8bad8aa6 0x12f400e8b8a80db 0x95e12b864a963f 0x1dca5c5c5091a2d) (w 0xdf41744bcb827e 0x160c4398a39058a 0x14f41ff84190b92 0xbec4578537197a)) (q (w 0x61450a8b730076 0x404251851f0eba 0x37406c84f10372 0xccc46487f301c6) (w 0xba41238cd09473 0x91e691838f030a 0x21740dc80d91472 0x13c419988a50656))) (q (q (w 0x1f545ba8b649473 0x1e46874b6583e2 0x10041b08c6505d2 0x29dc47b8acd07e6) (w 0x131c25b8b6502ee 0x1fcc0dc810103e2 0x31962ad88ae959b 0x14c40e98053160a)) (q (w 0x8ac0c286e510e6 0x10a407580f1043e 0x147c12386631a46 0x212442e862316ae) (w 0x71c27a84fd09e2 0xad415e8acd1192 0x349c17c82f5038e 0x6e40808b571472)))))))) (q (q (q (q (q (q (q (w 0x21243f9832b10ba 0x21746908333114a 0x14e19988490656 0xad45b281771575) (w 0x1c7c17c82f5038e 0x832123c6b90e0e 0xf140bb827316ea 0x4c251cc1f1078e)) (q (w 0x17745114a6f94de 0x30bc51c4a23856a 0xbe417a81c7056a 0x2bea55dc71f0e0e) (w 0x1d3c3dc84b907e6 0x348a55dc1b91576 0x126c04d8d1302a2 0x5d40bb82470faa))) (q (q (w 0x2a5c5cd88730e9e 0x36407580f10976 0x4040f884a31576 0x1fcc195885d0372) (w 0x22940298d210666 0xccc424832b10ba 0x34bc06c8aba80a7 0x13e408084a302f6)) (q (w 0xfc5858734848f 0x4c459d8a23045e 0x1c1c35c88db0f6e 0x1d3c3a2895f0e3e) (w 0x30bc473403f8202 0x14fc22084490bee 0xfc25c83f31396 0x145c123839b073e)))) (q (q (q (w 0x34bc06c80dd01c6 0x14c0bd84f90a26 0xcac42e8b570946 0xccc42487f30202) (w 0xa4c018403f8372 0x6140ec820d02be 0x8a41ff88731736 0xb0c1628a730a7e)) (q (w 0xe4c28482e90bee 0x6e440781f101b2 0x1e6c1e18a388063 0x1d3c3a581c70e3e) (w 0x349c25e8a7705f2 0x316422381010946 0x2e5c46088c90a3e 0x229446381b90726))) (q (q (w 0xc43f984e709e2 0x22ba029c8c7114a 0x23cc59d85950876 0x177446d88ff0c96) (w 0xbe417a8745038e 0x4042518d270976 0x14245cb88c11192 0xc402982478726)) (q (w 0x348445288c70fe6 0xf0e29284e280a7 0x2174424803f00a6 0x131c25b832b0666) (w 0x1b419a8c1916ae 0x342441a403f83e2 0x10144cf4053807e 0xfc2a9805280db))))) (q (q (q (q (w 0x14e0ca877e807f 0x242a19ac5071a19 0x10ee31e83db0b1a 0x132c28f80411845) (w 0x128c3588753025e 0x1dfe1d18cf289cf 0x312a473c5251219 0x139e25184e70dbe)) (q (w 0x337a4cfc5950ab5 0x236c2734a2383be 0x24fc34588d689cf 0x147c115827b0f8e) (w 0xe646648c43184e 0x20ac27a84fd06d6 0x4046938c1e9473 0x84c2e685429577))) (q (q (w 0x2b3603c81bb07fe 0xab43a681770fa9 0x10844b94afb84e6 0x33c44b9cca3036a) (w 0x2b34654818514ea 0x2d9640783bd0cc6 0x2e5e0dd83ff0a85 0x2bec03c81bb0419)) (q (w 0x1fcc07b83051952 0x29f44394afb864a 0x33c260cc1dd05fe 0x2e6a617c2950542) (w 0x3064106842119ea 0x2e6e4078c2f03e2 0x83465181d719e1 0x30bc5cd807907fe)))) (q (q (q (w 0x4ec4394b9b901e 0x332468a8cf09833 0x203c5cd81bb036a 0xef43318afb030a) (w 0x2d9419287f301ca 0xc9601f88c706d6 0x20023ccc81b0f31 0x1b9c16a85351376)) (q (w 0x179445d877d138e 0x147c28e894f18ea 0xbd437f87030e0a 0xdac25186130742) (w 0x239c3f94801856e 0x1adc4af8c709037 0x239e37886f911b6 0x2bee07289bb91b2))) (q (q (w 0xdac43884df0fe6 0x2d94080890e96cb 0xfc46383251092 0x261458843258a4a) (w 0x14f41f98575097a 0x1ac409749858a7e 0x2d96011801d0f7a 0x1b9a4ebccc913ad)) (q (w 0x1c5c3dc8cef0a3e 0x1bc44a7868b11fe 0x285401187bc9737 0x147c2a5875d0ef2) (w 0x4044dd4c2f8992 0x137419249bb81ca 0xbdc2318044864b 0x1992022c4a30996)))))) (q (q (q (q (q (w 0x269a332c325077a 0x118c65f49a7838e 0x199c5668ce29897 0xc943328327077a) (w 0x199c4b989d6959b 0x201c1938973877a 0xc4c4d384bc98e3 0x150c2fb853307e6)) (q (w 0x2b3463849a78a7a 0x1992566c3250cca 0x14643fb8c7189c2 0xfc5668c75986a) (w 0x328e47382d4959b 0x1fa416a810111cd 0x210415b890d1966 0xfc1b58325059e))) (q (q (w 0xfc63a8acd16ae 0x31d60e382f6959b 0x1baa65fc4e11389 0x272c00d81150232) (w 0x247c25e88750a2e 0x2a5c09684f70d62 0x1bae07284a301ee 0x1bac193881112e5)) (q (w 0x31c43fa817b0a26 0x2b344538665007e 0x8c4e54665864a 0x2a5c28b8a3d09ee) (w 0x40453b851311ce 0x31c43fa80e502f6 0x229c43a86651096 0xc9401f84a3159a)))) (q (q (q (w 0xa744ce83d6864b 0x192a332c9d712ba 0x58c0ac46eb976a 0x1c07a416399ba) (w 0xe2003c0c70242 0x56a01ccca900f2 0x48614e83d3194e 0x8241eb81d71339)) (q (w 0x82429681208413 0xecc6548039005a 0x307a01cc65f101e 0x14742bb8bb50e0e) (w 0x27b422f874f0413 0x58c27883350976 0x1c57d836106de 0x184c48880391092))) (q (q (w 0x197c07288c11192 0x21c4407885d0fe6 0xb3c25184c7096e 0x3dc4868325007e) (w 0x13f427a893e8073 0x1d3c28f82088a5b 0x82627884bb13da 0x29e201cc4dd0071)) (q (w 0x16c0d6812f0046 0x694342820d0d8e 0xbdc51e83a7038e 0xdbc69388e7183e) (w 0x212415b8afb06ce 0x21741ea83211192 0x39407b84a310e2 0x183401f81f1066e))))) (q (q (q (q (w 0x304a01cc3250072 0x25ce1e9899d03ae 0x58c1eb802d0241 0x27b40c184f112e6) (w 0x48667183b3100e 0x338c0908575172d 0x60c10481628243 0x210457d836106de)) (q (w 0x228c3098121000e 0x1fa419c865b1152 0x21a440388531966 0x12dc07b8039114a) (w 0xfc16784a3098e 0x5b2003c90d064a 0x6541d9895d194a 0x8c58f40398642))) (q (q (w 0xe9c34286c7035a 0x349c4738c1f147a 0x40457d836706de 0x232401c81219092) (w 0x203c42e87f301ca 0xfc0f884a310e2 0x199201cc32509ba 0x5b20b1c3390766)) (q (w 0xe641eb829d194e 0x2bec6938361183e 0x60c0b188410202 0x214c65987e90672) (w 0xe44528869100e 0xfc167890d000e 0x241c4634007864a 0x2022003c325000e)))) (q (q (q (w 0x94c1d5403986c2 0x82603b800682c7 0x2182332c4e10fbd 0x1c19287df8a32) (w 0x25ce27087f692bb 0x272e0038cbf0411 0x23123fac4e10fe9 0x11f42954a798a32)) (q (w 0x10842a14acd82f2 0xb640d2821315f7 0x18b431585750bba 0xbb44c583d706c2) (w 0xe446c4b1f8672 0x62c58f884d183e 0x146456687d70552 0x1a2c3b287b714f2))) (q (q (w 0x1d3c48f895f0e0e 0xce425184f90976 0x146448a403981ca 0x257432d89cb0072) (w 0x8240038325007e 0xe603b890e800f 0xfc41584f1191d 0x1eb447284e68413)) (q (w 0xb542ba82bb1622 0x32a400d88e7172e 0x21c407b88011092 0x13f430980e506d6) (w 0xc9601f882b09ea 0xc5a273c5e91309 0x77c3ce895d8772 0x71c0368a149397))))))) (q (q (q (q (q (q (w 0x28e428f83170eba 0x139c4e588af0b2e 0x6945b282b50576 0x21c447382db05aa) (w 0x184c072836b101e 0x128c464803f1056 0x6ec439406d9182 0x272c20982c9130a)) (q (w 0x184c3028bbd0a6e 0x178461744e79192 0x165c5cd82db05aa 0x3ec07f84e7115e) (w 0x3941b5887100da 0x20ac27a84fd0946 0x1b6460803f1192 0xc9403689bb1091))) (q (q (w 0xdac43888c90412 0x231c00388a5007e 0xe461a885d0072 0x1b6463803f10ba) (w 0x2324090832100a5 0x203c43881f10946 0x231c003803f01ca 0x14e2af803900da)) (q (w 0x243a036c00717a2 0x40440041218a4a 0xc9626e80528413 0x257c59d8c4b0975) (w 0x128c37886f911b6 0x200627087e889cf 0x23624c2c053197e 0x30d4420820909ce)))) (q (q (q (w 0xfc1b5898501ca 0x8260368b57064a 0x139e104866500a5 0x199617b836f02c5) (w 0x1464383868f183e 0x40425d874f12be 0xadc27c84e701ca 0x1b4104883b10a6)) (q (w 0x1b6192803f0946 0x82603687f500a5 0xda41b1839f18ad 0x238c54b84630a26) (w 0x404273c8f71376 0x3940bd8bd11096 0x229c43a885f0412 0xfc251832500da))) (q (q (w 0x82a036c053000e 0x2362104c19d033e 0xadc0808c1f0cca 0xc963a7868b0e0e) (w 0x77c3ba841d0421 0x1a3e28c890e8ccb 0x1fd6029877592e6 0xbd41b08399141d)) (q (w 0xadc0808d271376 0x261626e884090bf 0x1c5e88b5710be 0x394029806d0672) (w 0xf6a42fc03f0fea 0x283e1b0839902ea 0x12ec28c83251809 0x1fd4072885f09f2))))) (q (q (q (q (w 0xef4003803f0946 0x2362192c05300da 0x212c60f8ba9141e 0x1c1c35c868b17a2) (w 0x299242fc3390e9e 0xadc08081a511ce 0x2f44307884b1642 0x128c42f84bd07e6)) (q (w 0x14c0368339000e 0x1fd4072832510ea 0x100c6054007807e 0x14644524053880a) (w 0xc964a78cd480db 0x1fd60be828b0791 0x22ba42fc0a30179 0x8c27f4875933e))) (q (q (w 0x247c16b84bd0976 0x128c17a86ff129e 0xa4c114499f856e 0x2f4c68c4a0f853e) (w 0x245432b806c9473 0x4ba48ac62310ba 0x3fc3588753195a 0x6b43648694963f)) (q (w 0x4bc0bb801d00ce 0xc27f4695825a 0x247c19284bd0976 0x29941b486950d62) (w 0x39447384a305aa 0x32a45e5816c89ff 0xfe41ff8399151a 0x2f4c21288f30b5e)))) (q (q (q (w 0x1f545de849b115e 0x132c0bb805b0802 0x236c47f812d025e 0x23243a787450d72) (w 0x12ea34ac1851182 0x2e6e25e86c998b6 0x177415b88490d2a 0x188c0f884a309fe)) (q (w 0xe448a80e510e2 0x147428f8653007e 0x30be00388a51192 0x33c42c6829f0599) (w 0x1f545ba849b17a6 0x312e0c2880f03e2 0x18462bc67918c1 0x5dc14581330792))) (q (q (w 0x1a2c53281a51896 0x2d143a7836106d2 0x2d160728871097a 0x39416a8c0314c9) (w 0x1be44af86c89807 0x1c5c3588b451806 0x188c0f884a3064a 0xfc48a80e510e2)) (q (w 0x147428f86531182 0x3dc00388a51192 0x30bc080884901f6 0x2f4c4dc46c98072) (w 0x1f545ba8c4b0936 0x69400e813302ee 0x24560c2880f03e2 0x2e6a4e5c6051395)))))) (q (q (q (q (q (w 0x152c3bc8b45923e 0x17844e588af0b2e 0x132442486c9056a 0x128c61780f70202) (w 0xe407288710c46 0x147c32988c1007e 0x1c45288c90a3a 0x1b245a28b1e8d93)) (q (w 0x128c464851f0a3a 0x1c07288710c46 0x2de2364c03f0072 0xf0c36449cb94e2) (w 0xe409184c7096e 0x48c26383c28d93 0xe6c65043c3896e 0x14741d0899e96f3))) (q (q (w 0x2f3c2498ad4933f 0x18746614493890e 0x15fc2498bcf0bae 0xd840af4493901e) (w 0x26e46618b9295ab 0x330c5c843818702 0xe062bf838115b6 0x124e0c285090925)) (q (w 0x17141b08b550f3d 0x22bc30d85970c7e 0x5dc1458bbd0ee6 0x11d420d8481091a) (w 0x142459985310faa 0x232424988c1030a 0x1c42480390d92 0x332c3de4b55914a)))) (q (q (q (w 0x1c5c5c8c94f123e 0x1ca431d4bcf8796 0x2d52394c58b07f2 0x31725aac0390786) (w 0x29dc47b8a9709ca 0x123424081770ee6 0x128c59985310faa 0x61408088710c46)) (q (w 0x3944528509114a 0x1b941b488d89807 0x2e7c1cd839f129e 0x30be4718a970d62) (w 0x300c273c17b09cd 0x1c2518b550202 0xe407286c910e2 0x186c59f4b55807e))) (q (q (w 0x14c424684810ee6 0x229428488a5031e 0x1c2e119870a9807 0x21743648c03000d) (w 0x3302364c07716aa 0x132c2df84010b2e 0x1d143a588db0f36 0x316425e84430896)) (q (w 0x147c43484a318b6 0x13841678cb30a3a 0x193c32688a31152 0xfc00386230d92) (w 0xaec5b286928b7f 0x21a40f882d505b6 0x4bc48f8b1f0d16 0x12ec3f4874f0d72))))) (q (q (q (q (w 0xfc16784e11966 0x128c36480070c9e 0x13fc2ee88f28d27 0x100434983bf1982) (w 0x236c47f8b1f0996 0x16fc25d8745123e 0x147443481f10946 0x1fa40bb82cf1966)) (q (w 0x193445188a909c2 0x193c01f8623120e 0x84a2dfc6c9000e 0xa7c0da869380fe) (w 0x1f4c2df80f713ae 0x1fa4193880702ee 0x1b24483864f09c2 0x2ba22dfc0070c46))) (q (q (w 0x4b454b86b118b6 0x6d42c689a695d3 0x288c4eb889d134f 0x201c25180f70992) (w 0xb3c6598601064e 0x1c364864f09c2 0x16fc5744b65807e 0x147428f88690946)) (q (w 0x13843f482cf1966 0x188c364864f1152 0x16fe5b2803f000e 0x1b24003864f1001) (w 0x394080899e9003 0xfc2df88411002 0x193c4548623120e 0x32ba2dfc6c9000e)))) (q (q (q (w 0x334c5c8859b0572 0x2ef400180011166 0x1c842008bf107ee 0x306c37384bd0996) (w 0x253c48f88db0f36 0x1abc35a84f70a4e 0x128c0968a970d62 0x21e452c85130a2e)) (q (w 0x32fc0bd80e5109a 0x1b2428c8917007e 0x166e2df80070c46 0x288c4eb89a71165) (w 0x128c2cd80f70992 0x21343008327102a 0x16fc65f80e50a32 0x166e01f80070d92))) (q (q (w 0x1c863648cbf0b7d 0x4040bd8c2f1681 0x21e42cd872101ca 0x128c28c8517122e) (w 0x1b240038623007e 0x29fc37f40078b7e 0x16fe072868e8b37 0x228a364cbd11309)) (q (w 0x13843f5472189ba 0x25f4357812c8fd7 0x2c5a400c0ff080a 0x139a069c0d30276) (w 0x4040728b570946 0x60c48583da89cf 0xf6a48bc7d9071a 0x25f60c18a0919c2)))))))))) (q (q (q (w 0x1464430838d102a 0x269c19c87de934f 0x2d961c6897c9447 0x2ef600384dd100e) (w 0x2ef4617c4dd10a5 0x21025dec0071446 0x288c6174c4b97a2 0x288e5de8339000e)) (q (w 0x245a0cbc1a9032d 0xe3430785e71636 0xf6c13087ca922f 0xe344f347cb9412) (w 0x2c6e505889c93cf 0x1d14383834d032d 0xb5c0d48c870e9e 0xadc3a7868b05aa))) (q (q (w 0x2ef6485816c869b 0x155c0e3840113fd 0x11c41ab4c5b8ab2 0x9b45a343578b56) (w 0x28aa1abc3570b62 0x5e44094a2b82f2 0x31c648583dc98bb 0x2622643c0e51575)) (q (w 0x1aba647c401038e 0x7cc372812f17b2 0xe9c17b8a3d034e 0x321c69388e7074a) (w 0x3942518101056e 0x13745ab884117b3 0x1943 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,51509329287318229683920247373133037572),(3,9482387620504831451221),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(18,128450877253388956818538501),(24,9335169517711827214357),(26,9335169497371063525545),(28,16643711000),(31,6235476935654773530676),(34,465557787601701690339386409654765251346436),(35,125730867955240634914242567),(38,1108012517093875847),(41,2150190460839210870385628521054212),(54,136354475270231),(59,16643792983),(62,6789122479188201341073),(64,9334881263145614327961),(83,932349587208978567),(85,113260906021007),(97,12544200348019135275027),(98,130869245464505973024653331),(100,1121527164602957921),(103,1396146124611698710),(105,5071211535724598565611629631144091),(107,14429888659),(131,945856537129287827),(133,1116993323170717828),(136,1040455772025577638),(144,1843224),(149,123709890871443),(160,137453719216275),(161,9224227824150620029075),(162,116554742816852),(166,7674638250120938897544),(168,66800826099900788803485832),(169,1139511872942579848),(177,38085074315869460290175015),(196,67706635115482809178816608),(203,421971238626495623837783361260723659489286),(204,16175087821),(205,26643054691),(214,1315075283132653572),(215,1315079681447600132),(219,9150413823508835803260),(222,101167217877125),(226,810742502202318980),(232,2150190453584585897409895756611588),(245,819750800968704134),(246,1035923583082487942),(247,1035927981531652230),(260,101166882300067),(270,1806001728584532012),(275,7121298999747529801873),(276,102266259734690),(279,114859759342597481028755488),(291,23112760238983726353777792936632024259835614928916),(294,14094708658021262041135),(298,1396146124410445839),(299,14093884496541143916583),(302,125732343802867218601263118),(320,152464114477142015958780054190553332850734),(327,277330607695589446404865884176),(358,8707709976289488437393),(366,9076816018191838306482),(376,117659958779958),(381,257522661221316971963724513287),(390,855785096552431766),(394,2892073),(402,8457975279314839592468633763332102),(410,136354543149262),(411,101709120864280),(414,3285263),(422,3802449937406207035343102894352375037837852678),(423,126035017979635242799349786),(425,9298023808193998979227),(427,72544367760982062902018198),(429,140754199961781),(430,1108009767241474203),(442,37480611392548597437677612),(444,1153027619828285585),(448,9445872508950059229346),(449,869295895300423853),(456,1139514621721690274),(459,11806208974137992675345),(469,38085074315869460290191404),(470,869299743725289634),(477,1842008532686258180),(480,4605248180502201430216288426319477242811531268),(481,1116946039740997657),(500,27381252195),(501,887298196832829572),(502,896305396087570564),(503,950348591616016516),(504,124804368744580),(507,178125984538628),(515,1468220762757849094),(516,1468229558850871302),(520,8043748802220791185540),(522,1108012516356276359),(532,15053020595190753755202),(534,923326993851793540),(536,626473526762809309505936179350),(537,932334193106534532),(539,609136019573626447386241253544),(540,986377388634980484),(541,633901773896446660992952451232),(542,138554573168781),(554,138555311210682),(556,3914970574576477838236887897243780),(557,1121500773102297223),(560,1139541010336301218),(563,9187442420738211446838),(564,9445818463007295275182),(575,277330608654923736974124138512),(579,9335137992517053178016),(585,9445872512800632086697),(587,8892253978219376681096),(602,981902380739747986),(610,1130524467044843668),(627,262472607989742583567708758041),(628,186923084324884),(631,1126023616599310490),(639,92797499469769967341388713117072109306662948857626630),(656,38085074459999492914118722),(657,38085074432975696126640194),(662,2535563671855448907461402672087084),(666,27112816739),(668,140754468642997),(672,138004548583588),(681,98962556772404),(682,131404995559591),(685,130857387475110),(687,16644833367),(695,1135039063399170220),(696,131957435981998),(697,77380587633843586009530420),(701,1639371844329504812),(702,37480722203628425615786028),(712,963886877013450836),(713,1121500773102297238),(717,1400670067352027156),(719,314470321470415540720478142508),(721,15053047628335000698926),(726,131957436235982),(727,131957436235950),(728,131957436039342),(729,105015844151461),(735,572004987136548885),(744,139104395829441),(754,1878068121400131634),(767,136905774579798),(780,1720444884026376251),(784,1040432680804884615),(802,124836496416441302138896434),(818,8523413676736950698153),(821,841824919413288674461464182788),(822,1540278906014556182),(823,1769950938648330244),(824,963875881897173056),(825,38388006873149807557795872),(826,124824616366432827151122451),(827,3137857),(828,1823994134176776196),(829,10330424401798990340103),(830,7748447747163028619411),(831,9482761497897508184233),(832,15385147558008749203476),(833,990898033511268492),(834,1751958533056086060),(835,116556622159956),(836,10330415389651463372805),(837,3547445),(838,7674638263316085088398),(839,8523538456),(840,1769972931565568044),(841,828759099802157201),(842,31151019264727946735067377187078380122495101616148),(843,3318025),(844,3318029),(846,3219739),(847,3350799),(849,3481873),(850,3547409),(851,124825649438156246720233486),(852,128452426897000134244352014),(853,10330568516986596392967),(854,3318039),(857,1873533183275270176),(859,3514649),(860,3547417),(861,2629943),(863,3318043),(866,3350817),(868,1153058405146689590),(869,3252517),(873,72845455256526777146785932),(874,117659019255848),(876,3547433),(877,14352044320389790793794),(878,14499618272979467206722),(879,8296352310013454361379438493581316),(880,14794766178158820032578),(881,3449113),(882,1842030525603495980),(883,14942340130748496445506),(884,954843394345042004),(885,519972560624353408205520308518363897192492),(889,1445708812874547232),(890,2629913),(893,869296994543485073),(894,2548009),(896,3137847),(899,3547447),(900,3187015),(901,37480611406061045989883941),(902,10805051408),(905,80273342496894),(911,3547457),(912,136905304703072),(913,1265559329550417942),(914,3219781),(915,3252551),(916,140754468700365),(917,3318085),(918,3252585),(920,1022575348450727482348416679942),(921,1080944183911415920),(922,30830486412040401280090116),(923,963850593599782998),(924,1035947774888738918),(925,990912327162527892),(926,684627416702812184),(927,1008886589873487968),(928,8523251547150365327510),(929,208915598762076),(931,12581188425508195205168),(932,19647332235247982129479712),(934,19647258394216945212899348),(936,14020088513050473570349),(938,3449175),(939,3023191),(940,77380144655277889709949088),(942,119688268305299409180672066),(943,462804790350056342200316504162916678811652),(944,37783101318059662709923844),(947,1400667318371532822),(949,3514721),(950,51177427936563469212387987540404125700),(952,51177427936563469212387987541813526534),(953,136354073264332),(954,16710819864),(955,3383655),(957,3449191),(958,3481959),(959,115464222261428487545389103),(963,55617266184809638058008663),(968,6789217068525546537093),(969,940911810001611834206425399388),(972,3023157),(973,3481969),(974,1080990916444274857),(976,1860053722890649650),(977,279807093712985176152765308945),(978,1135039062660710564),(979,1139516821281816738),(980,846777897163571333),(981,262468981064678267941168398340),(983,869298644079460514),(984,27808430103891370167140360),(989,1724914395571945504),(990,15384967400829514850324),(997,633901772789642016570379354272),(998,7674638256168252801157),(999,4612100396326377136148),(1007,105559626539072),(1008,548888),(1009,14647012062339038109700),(1013,136904633532440),(1015,1139532215585275928),(1018,11806425167262682431505),(1024,272378244514514750781962485767),(1026,2398355975300804935697),(1028,7121289990348714803263),(1030,130857387352239),(1033,10330361346455935025169),(1037,16644841496),(1045,4612100396326712680473),(1046,828761849185075333),(1051,1067452076055724084),(1058,1400652473018236948),(1063,12885590080),(1068,1121499673590669445),(1071,7674777876553801015432),(1073,123314603042287727034376258),(1075,500954135271504611083693451522241779335200),(1077,1126004373065261237),(1078,130568674500338610961113136),(1079,11806425149670160670752),(1081,136349240836228),(1082,1117001570380013670),(1083,16980336855),(1085,3023129),(1089,981901280825409620),(1097,981902380337037398),(1104,89464347790445215167488017),(1115,1080983771162443888),(1117,15385147574503235821645),(1119,990895282853200005),(1126,2892057),(1127,9076653869361651949718),(1128,6678392464703474114647),(1129,14021056788617746849869),(1130,7674777877104563585159),(1131,11363577188362718978073),(1132,11363577188362450542617),(1133,3383639),(1134,3383607),(1135,18740379517029239962648584),(1136,18740379584583234373206036),(1137,25691961310803128658108438),(1138,3416445),(1139,765078984022701108640138575892),(1140,16711139424),(1141,1116998822943662096),(1142,131401304367238),(1143,130857387319462),(1144,10330568524683647590420),(1145,14093884496544566927422),(1146,1153060609606951132),(1147,26297272838392927807021076),(1148,1396183508611162134),(1149,1396149973036736534),(1150,12544348973408069525524),(1151,3383679),(1152,846776246486589580),(1153,309521886228302930912586989648),(1154,1157564209166024768),(1155,1157562001754161216),(1156,1139547611097432248),(1157,106115691282594),(1158,1253472),(1159,786456),(1160,136350247157824),(1161,3121473),(1162,3122448734760243094170376207780773687495655429),(1163,77380587629339986650923032),(1164,9187586565073077551230),(1165,2109625644049759195788039638269977),(1166,124258572869796),(1167,3416405),(1168,2892117),(1169,1108012517094514854),(1170,15168282788),(1171,102816619323534),(1172,7932955736791659724950),(1173,1878030185027371028),(1174,3449173),(1175,38385793097219529056239648),(1176,1112492474403037332),(1177,869296994543542434),(1178,11363442076524398936069),(1179,25994340335139282386731012),(1180,1153060609002799292),(1181,9334921797192333541545),(1182,828761849185280148),(1183,262470492037476332793191841836),(1184,103366442524819),(1185,968383332164452484),(1186,58337460013469434954121364),(1187,9445872513898734166197),(1188,1153060609606779061),(1189,1396149973036507155),(1190,1121500773102272665),(1191,3416373),(1192,76171403451734879827820699),(1193,1535760461839237140),(1194,25692699239112873404039188),(1195,1253462),(1196,29319845709414273399390228),(1197,1139511873076895892),(1198,9076622340865188479126),(1199,3514709),(1200,1153058410314768553),(1201,8892199939422498881672),(1202,101166412488840),(1203,1153060607593250925),(1204,1117010918041362486),(1205,1531277205727518788),(1206,1819512527466643500),(1207,101167217918085),(1208,1139548160853287093),(1209,16711139352),(1210,314474553079777614144353992736),(1211,968375085894385718),(1212,8892199939422498898056),(1213,37783433282889047305846804),(1214,9445602263833815359650),(1215,1391681012522254396),(1216,9445602261634590720145),(1217,7674638264415596716168),(1218,136901412257846),(1219,1121531563320549560),(1220,136904701427878),(1221,106115690905654),(1222,38388006873149807692054560),(1223,74355727132377067843403924),(1224,15168348324),(1225,9076816018191502762162),(1226,1387154318989631508),(1227,6826119557823899811982),(1228,869298094457921700),(1229,1711498158918287452),(1230,106115557081250),(1231,21104009689587177105089394252821217300),(1232,1135039062660972740),(1233,3449129),(1234,1396161518378606614),(1235,77380587336592810893303872),(1236,1860016886029533206),(1237,828762948898160788),(1238,9076694401758298259591),(1239,1711436584052072507),(1240,139103389196484),(1241,12987070831176427241489),(1242,1396149973036736550),(1243,58337681405932864185581713),(1244,139100905914530),(1245,262469585601320999558234677273),(1246,139103388999853),(1247,9224412492627606724791),(1248,9076667380160534036630),(1249,3121495),(1250,83569393983512),(1251,3514711),(1252,279807698323500495343442067494),(1253,479136350120297423145107462616279142154244),(1254,72846082535910472508784800),(1255,117657945514008),(1256,6789217066326187851929),(1257,11437229051169969717255),(1258,119860593524862),(1259,9187302802008508219542),(1260,1139511873076895877),(1261,11437553318590417379366),(1262,9076626847213795401751),(1263,1531278304836354068),(1264,1121523315909337272),(1265,1711437685778513980),(1266,106115623993486),(1267,1139548161390158017),(1268,9445818439365111021713),(1269,37783433354950489835978820),(1270,37783433354950489835978772),(1271,1126004373065261234),(1272,19647332235247982129446932),(1273,12544200349122673680409),(1274,136903559659604),(1275,846777897163235461),(1276,76472675441738631538278548),(1277,1445724208050831420),(1278,37783433354935644281241632),(1279,26297162157928486757777430),(1280,16711139412),(1281,136895707930708),(1282,14020088513050473668653),(1283,1153060609606951100),(1284,1153027619828400290),(1285,140754200355000),(1286,68310359903299754909147156),(1287,837766848812695697),(1288,1035945576267300947),(1289,11400650838089163833364),(1290,1787965337157812228),(1291,1022420481855627428),(1292,1022418282630906004),(1293,936845490254913669),(1294,1153058410314866871),(1295,1017921279804940452),(1296,104466155307158),(1297,626472921746150365419855847488),(1298,963869284827406388),(1299,14020088513049064480837),(1300,9445602261633180622909),(1301,10330613552982870114321),(1302,277331515939624790701357154348),(1303,936845490254913671),(1304,1531305793096949828),(1305,846777897297813668),(1306,15975348768584749072392),(1307,1080943083862237225),(1308,515039277629059442638784151688),(1309,63474551769304308966083993069517905969),(1310,11363577185613537116185),(1311,101167352160429),(1312,7637744768020833730696),(1313,1783483730447679532),(1314,886458763938104537795170590758),(1315,15200680126069894455316),(1316,855780147206471825),(1317,14610298737421724516418),(1318,6494033124651959435400),(1319,9076874545743393079471),(1320,103915996954786),(1321,4612194975767178092576),(1322,279807698175895011507852148768),(1323,279807093712985204193264795680),(1324,1157562001888608368),(1325,77380587498732848476881044),(1326,9076626847213997645974),(1327,2531609),(1328,8523251547150365401238),(1329,111225861386506744800010288),(1330,11363577184513824161817),(1331,1153058410314866857),(1332,855780147676315798),(1333,1121499673590669476),(1334,1139548159443697837),(1335,19647332181193240051105800),(1336,12987016787981436035104),(1337,139103388934308),(1338,828762948495474838),(1339,26297272829385728552280084),(1340,131948912320599),(1341,1751936540138848260),(1342,104464343285907),(1343,1878051627853299732),(1344,2810165),(1345,3481897),(1346,2433305),(1347,72846082459336082153635976),(1348,138546787393623),(1349,8855301943827497287845),(1350,130855776862353),(1351,6494006103054195196039),(1352,100062068400182),(1353,188022327369783),(1354,135255904018630),(1355,27808430166941764950343700),(1356,1265562078530912276),(1357,1720444885033402430),(1358,3137817),(1359,77380144655275690485457056),(1360,12987070831176964505632),(1361,32038895677780574549164076),(1362,940872212773663052359887339564),(1363,17614096554156082120664081284723015724),(1364,10330559509787811454981),(1365,1711436584052031547),(1366,1117007068609527953),(1367,136353871487108),(1368,1720444884831576111),(1369,614076294861681134167680811156),(1370,130857387704535),(1371,11806488233050628382752),(1372,108312969494662),(1373,2150150845246021637388257730961428),(1374,93693780387184392930508809),(1375,257506036793989633953746812936),(1376,8892262985418631422092),(1377,1153060608667312321),(1378,1139515171947372722),(1379,14905446628855839596585),(1380,9076883578784056795311),(1381,1711471770773463132),(1382,12987016787981905371153),(1383,4686022490505305563183),(1384,139104865722574),(1385,9335115471767049961634),(1386,990879888884990013),(1387,136355616866513),(1388,7674638256168252850309),(1389,1153060609002537147),(1390,9076883578781238157481),(1391,10367538566328553340936),(1392,981897982156251301),(1393,2941239),(1394,14942434715138039316546),(1395,14610393321811267387458),(1396,1382790497985034689441634664727666757965365268),(1397,1139547611097309365),(1398,1085473625552068770),(1399,103366442524835),(1400,9076838533989810880662),(1401,106115221594275),(1402,38385793119740276307787798),(1403,1715907196182986784),(1404,74357461319984127709347974),(1405,15839035529),(1406,1860056473280561214),(1407,1153060609606459485),(1408,8892267488468502978700),(1409,7859141737249454276770),(1410,131957436063918),(1411,1468220762757849127),(1412,4132561606656395673604),(1413,3456759802610970293228846808983953707041439748),(1414,11806208974138261053457),(1415,13208945174268498165798),(1416,14020088513050138124341),(1417,138555311210687),(1418,981902380739747991),(1419,619044376919506660841263349906),(1420,1153054009718317232),(1421,9445854485204156858464),(1422,7010550965915685666961),(1423,15348082927575582801927),(1424,16577495204),(1425,846777897163530388),(1426,132506319233197),(1427,15839584420),(1428,15839584452),(1429,15503040581),(1430,6457112614906776092808),(1431,1121523314097315975),(1432,1139547611433148600),(1433,1153045214430232721),(1434,13577600837514064396392),(1435,136905171460193),(1436,1035925232349929606),(1437,12617964804669589348377),(1438,1387141674270367764),(1439,1153060609606779073),(1440,10330613566177009647636),(1441,1837528577592639554),(1442,69288524561551898551211666176337264660),(1443,1076464776291549334),(1444,103366241173637),(1445,1108016365720846543),(1446,932349588215693462),(1447,1139511872942579733),(1448,15973802199),(1449,1017921280006226052),(1450,74959636293042663605313601),(1451,67),(1452,36875853429412795251048468),(1453,9187347846801680384148),(1454,19647332235249081641074710),(1455,309504657153557798708773650454),(1456,15385134050509878386741),(1457,93091900179186579986096153),(1458,9445872482560236658850),(1459,1108003719927611527),(1460,139104396001444),(1461,1062973769558466741),(1462,58337607600936672474448025),(1463,1153060607593439420),(1464,1139548706112372898),(1465,1153054010859290784),(1466,136348636086288),(1467,15503753380),(1468,14905446628856175190060),(1469,1878034033519509524),(1470,130857387614374),(1471,11437553318590417379350),(1472,93696436884977388666396697),(1473,1135039063399170237),(1474,15680241429891399680048),(1475,111225344864159681416273961),(1476,1121532109519233172),(1477,1139547061341659260),(1478,1153058410314866869),(1479,1153060609002799285),(1480,8457975279314839623995480422367238),(1481,9445818463005751771311),(1482,950367285595668612),(1483,15839076485),(1484,7932955736241568268438),(1485,56494705102122083274512523221138948116),(1486,8855477588061859422358),(1487,123314344747336099095494722),(1488,98967322140813),(1489,139103388934313),(1490,828755251310133381),(1491,96718677692073663508422681),(1492,84628017489329076144701465),(1493,131957436039345),(1494,123157382619188),(1495,56826302738953897734586516),(1496,8523251547150365376678),(1497,139104395993269),(1498,2576128490155799620174094440783916),(1499,887308094182588581),(1500,1062973769558425768),(1501,9335174030110164943016),(1502,7121217920658975178902),(1503,1139547611097129129),(1504,123709689569415),(1505,11474446838077608960055),(1506,68310360011387797246804053),(1507,15348082927578602987545),(1508,1108003719927611415),(1509,136353267941531),(1510,828759099801927813),(1511,115709630678875857147204843247051011670022),(1512,140754199961769),(1513,7674633757517434462344),(1514,1126004373065261239),(1515,4612122914324513988628),(1516,2576128489249363464838110234615833),(1517,9445872508950126370961),(1518,5192923331761277002917761473871892),(1519,140754468692149),(1520,136902083264576),(1521,1153060606586691772),(1522,1540278906014343187),(1523,1396149423549374502),(1524,1396163716931960851),(1525,15385147574503101579341),(1526,732948758678933967724783665156),(1527,1139548160517742780),(1528,61147003104704681136571173945312116802),(1529,14020088513049064382509),(1530,1013394588621217934),(1531,314468809722782156182425813036),(1532,1013429776952729733),(1533,262463237744553761983627837444),(1534,74357719596911461265621142),(1535,210469454010749894714980565017),(1536,1315111018065862660),(1537,1153060609472340064),(1538,1153058405146935350),(1539,136905774579814),(1540,1008926177124515936),(1541,262470492037476332790507159556),(1542,1000352269719158943043713048608),(1543,1022632168259496368033604354070),(1544,1072180899670766655730818007062),(1545,828759099802173573),(1546,9076622342514455814294),(1547,129755526832261),(1548,136349844816004),(1549,14610298741270619193410),(1550,824258249557745797),(1551,11437373172956055117849),(1552,130857387352233),(1553,262474119257666047147430658054),(1554,11437445230550093045801),(1555,14093884498193834369086),(1556,1062973768954380456),(1557,2535581007852476998544656895000622),(1558,819750800968704151),(1559,136902083346496),(1560,15089914069593136472110),(1561,2150190453584401461496005454520324),(1562,4612122914324849532953),(1563,11806353092076257017881),(1564,1319612968828518444),(1565,1711436585126027349),(1566,11437445230550093021225),(1567,1112492474403037348),(1568,18777597050402363529304283675741339692),(1569,314474553079777614144354091056),(1570,2150098843603716468584700197396484),(1571,1396149973305188390),(1572,10330568541175852195848),(1573,9445854485203150176310),(1574,983009018435182895615164186628),(1575,56494056015493839418056447216622551044),(1576,17613609726801645310645872814238875652),(1577,15089828501747556081668),(1578,517249969098023311461261407400700556984364),(1579,2576128482901765028581510140182532),(1580,307041169819187842248950251586),(1581,4990062091780815168226278605471766),(1582,10330613552982870097937),(1583,95669055668379),(1584,14905541226988472623148),(1585,13208422760010325221414),(1586,1117023562760503398),(1587,89464347790445215033270289),(1588,10330361342607443001351),(1589,342311506039324676),(1590,89464680084053315413131272),(1591,14093884496544365289527),(1592,77378373745322217581068448),(1593,855786744276238478),(1594,1396207697397170198),(1595,108312768168070),(1596,1153060609002700976),(1597,139100503318681),(1598,222656205463556),(1599,9076838540037124972679),(1600,74356059178275094828253334),(1601,227056332455986),(1602,11363487112520941248532),(1603,262469585601321000657746305049),(1604,139104395755684),(1605,1216014784571498502),(1606,7121289988698641997972),(1607,136904700387367),(1608,1107989974287311011),(1609,71635976111166526131118240),(1610,108202919607636518030991401),(1611,9335119953376042066052),(1612,98530332310453589293457414),(1613,1639371844329504829),(1614,6004316232610902849048475720794116),(1615,855785096552431751),(1616,41375913081822181203021252701083475993),(1617,17614035724255409179688622188675645460),(1619,477901681466855204862901354651),(1620,136351724003460),(1621,7231862348606625349765),(1624,14905446628856040955950),(1625,8264952076524132671509),(1626,101167217795220),(1627,1040440377453437094),(1628,1040445877025013896),(1629,103366375415977),(1630,127006747828393),(1633,1085469776657326242),(1634,76472675441733133845823633),(1635,71952924059233806561545548960616333332),(1636,105015642783906),(1638,1067465824917815432),(1639,815235105438089240),(1643,111225344837137533896097839),(1644,1121528813467394217),(1645,855785096552456327),(1649,1008906931979452512),(1650,15089819494548301324294),(1651,3911115110478942609412),(1652,14093884496544566591535),(1653,828762948495548566),(1654,11363685274753373192237),(1656,6752292051881731293334),(1659,945897415875457571913424764975),(1660,139105067212996),(1661,1315084628981489668),(1662,633898145016045481903791554720),(1663,869298643810984098),(1665,74357793383910846921818278),(1666,1008905281101029428),(1667,1121495271785291828),(1668,136901278040116),(1669,101717107875892),(1672,1117016417277452433),(1677,1116971878934913049),(1678,74961075454363176883257360),(1679,8782981583767186716637715365003283),(1682,215421214167868895066453123092),(1683,770030744179842629739735072788),(1684,124833028428553792187195414),(1685,6789217066326523396244),(1686,6937351691901245574968838457573383),(1687,309514329408786528776199782420),(1688,104464343261326),(1689,9298240001318218866852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3284652c4dd1041 0x32b43288a1c995b 0x19445c6882e995b 0x288c28c8cad09ba) (w 0xe2c5db4cad8eea 0xe2e503853b0a7a 0x18046504caf8afe 0x32863ba8519195a)) (q (w 0x26ec1b0860b0875 0x1fe44108819031e 0x19443ba8a231942 0x32b43008b570bce) (w 0x2b7c478460b8a32 0x10ec3e9817500ca 0xb8c06c81a51302 0x73c197838716b6))) (q (q (w 0x1944403889d105e 0x251c297843a905f 0x20ba4a3c32f070e 0x17f42f685e709ba) (w 0x21043fe8946905f 0x19443ba882f1052 0x146465686010bce 0x251c41048298c16)) (q (w 0x182c41488170ff2 0x288c65685e70a32 0x69c1d5460b8ca2 0xbd44dd8a3d0392) (w 0x2d5c69388e705ee 0xeae0728101056e 0x194450e87f9909a 0x209c414c7750c16)))) (q (q (q (w 0x2e32417c60b1446 0x26ee41c89478ca2 0x20be4178a1d8c16 0x28dc62e8a8503f5) (w 0x69406c89810fae 0xe1c61f8b5b140e 0x73c1d58839065e 0x301c4138815109a)) (q (w 0x20bc2f385ed0c02 0x182c32887751446 0x1dd64148a1c8757 0x20a615b8d2705ed) (w 0x279c454482f8202 0xeac30587750bce 0xeae511860b104e 0x182e3b8824b1371))) (q (q (w 0x1dd628c83ab185d 0x21824c0c519185d 0x20ba1d5c3ab0eea 0x146445e477581ca) (w 0x2af451e482f8756 0x1abc37886ff025e 0x210c15b8c830bca 0x15b419c83231046)) (q (w 0x227a411c0e50ad6 0xeac41789e789ba 0x20be2d2855a8757 0x14ec576841f0bad) (w 0x28762bf8adb1586 0x1fdc19187f9104d 0x183c19c833b0a32 0x1fe628c89bb0ca2))))) (q (q (q (q (w 0x19924ddc9ef0451 0x54a511c79d04ca 0x28de1998cbd0842 0x34223fcc7f90fbd) (w 0x32945ab898517b2 0xc8c19c8b8d121e 0x2a163fc89050c1e 0x28f255eca5f025d)) (q (w 0x4043ba88e703ea 0x2d5c42681f581ca 0x243c54288270646 0x1fe4482860f0672) (w 0x24145c688390756 0x1fe46178a850ff2 0x1fae2fe87ea8eeb 0xcdc2b08caf0fe1))) (q (q (w 0x179c19783390676 0x245a19bc6510bd2 0x1fac19b84e10ca2 0x301a19bc7750756) (w 0x137444e47eb8a32 0x1fae2fe87eb0ff3 0x179c482ccaf108d 0xcbc32886010bd2)) (q (w 0x20dc1c549178672 0x158448b81f51066 0x2d5c2f485e70c46 0xce419787eb0ca2) (w 0x151c5b08bc68717 0x307c17b86470a92 0x40407282b71a4e 0xe2c4138819102e)))) (q (q (q (w 0x2d5c251832f0672 0x24121c5c7eb0c02 0x19445ab82cf03ea 0x179c2b941f583e2) (w 0x146445145478ca2 0xe1c50388c509ba 0x7d432885e70a8e 0x18042f485e70ac2)) (q (w 0x5d447b41f58fd6 0xd841cc854907b6 0x239c16a8c1f05ee 0x39408082b71a4e) (w 0x20644d389848a8f 0x1fac3008b570a8e 0xcdc0fa86510716 0x20822a3c3ab0eea))) (q (q (w 0x131c2b9c4dd0daa 0x19443fd8b648c8f 0x191e2f686471276 0xcdc1c581f50a8e) (w 0x281a0fac7750756 0x260443043379772 0x40441141f583ea 0xe2e19188311086)) (q (w 0x128c2fe8a0b171a 0x128c197838a8a8f 0xbdc2a48b3a8717 0xadc5b086ff0ea6) (w 0x22d236ac1010946 0x191c1c38561140e 0x180442186d51062 0x22ac1c5860f0bce)))))) (q (q (q (q (q (w 0x194427087ed0a8e 0x7d42b6856b10ae 0x16942ea41f58756 0x2960528228870f) (w 0x14fa037c06f0269 0x14fa1c5c53b192e 0x15721d5c3ff0386 0x6ec5bb454780aa)) (q (w 0x7d401c456b87fe 0x191e132880c8adb 0x300a36acd030ab9 0x7944dd477580ee) (w 0x8a23f5c605062e 0xb1c17e88ef168e 0x1dcc2428aac8fdb 0x57c09f813b0116))) (q (q (w 0xebc43547fb82b2 0x1dd60fa8774902f 0x195c45283c30ad9 0x31e21e1c1f50eea) (w 0x33ec46c456d8932 0x20663638775947a 0xb6a411c3b31921 0x13c454c483194be)) (q (w 0x20be206882e9067 0x26c241bc0f702e5 0x120c1c3484387f2 0x17bc5d18430870f) (w 0x7d41e1885c8863 0xf0e66487ea83eb 0x2ff23f5c29b1305 0x16945a548578c0a)))) (q (q (q (w 0x24165ea822890d7 0xcfe30784e1067d 0x18e45ee80e50fed 0x173a31cc63b0946) (w 0x8e42eb463b8b52 0x30a429e841f122f 0x260629b8b291277 0x260e326857f1166)) (q (w 0x260c28c89810ff1 0xcda3fcc64d0afe 0x19342bf85e70bd2 0x12745ed8c28866f) (w 0x15fc31e87d70bde 0x16542e749818c9a 0x17842a1854d083e 0xb540d281f303ee))) (q (q (w 0x26041b086330c72 0x15fc0bd8c5d0266 0x1d3c34586b903ea 0x128c25d87450eee) (w 0xca43268bbb09e2 0xca43fb83371662 0x18ce28c83371662 0x182a31cc93b0a75)) (q (w 0x18e42f78a0706c2 0x13744348807113e 0x1aac642864d0afe 0x1ae43458633121e) (w 0x13c425184bb0e9e 0x182e0fa87f91776 0x173c50385a91371 0x1fbc31c84830bde))))) (q (q (q (q (w 0xca430580e50fb2 0xcdc5988bbb0afe 0x7d41de833f0c9a 0x2eb2194c64d066e) (w 0x14f2194c32909ba 0x17bc56b8c29122e 0x15fc321863d0a0a 0x30a411c853c866f)) (q (w 0x2b5c31d8772867f 0x17bc47a850f0a0a 0xcdc1ca89b91852 0xcde194880f0afe) (w 0x182e30d85050c81 0xca419b86530abd 0xca42b988248653 0x2246644329898e))) (q (q (w 0x15ce6428770866f 0x2722319c485016d 0x98c158463b838e 0x1d02131c0bf016e) (w 0x33243f647ef9992 0x24fa1e1c3c30fde 0x2754114845f0496 0x190c30d861d0b1a)) (q (w 0xd841b483630c7e 0x205443c88bd179e 0xf8c3de87168fdb 0x1fb21f1cbcf0796) (w 0x7d425180ff01f6 0x1d9455489ca8fdb 0x247c07f80fb0d72 0x128c25d8a970e9e)))) (q (q (q (w 0x118630e84608ff3 0x32c431f86430496 0x1b9c3f6874d06c2 0x1fe427884f70e52) (w 0xa1c40a8879117a 0x145c0fa817b0a26 0xca447488c512e6 0x3fc07d83e28fdb)) (q (w 0x24121f1c4a30e9a 0x2416320858d1992 0x1e6c61b825b0b85 0x12f43a7874b0e3e) (w 0x17bc317853b07e6 0x1b942be824b120a 0x2e7c27884f70a4e 0xda41b185170ff2))) (q (q (w 0x144c42683e306c2 0x22a4251817b09ce 0x22f443c88150c9e 0x7d43118a59050e) (w 0x25ca12dc7ed12e6 0x96e413825b01ca 0x315a3f6c6e718c1 0x1c7c14383c91552)) (q (w 0x3ec65147f98d72 0x17bc19f48798576 0x52c2c680bb0c7a 0x28c0b8816b1992) (w 0x143c2828c09090a 0x203444e433f900e 0x192c47982290b2a 0x190c308861d0b1a))))))) (q (q (q (q (q (q (w 0xefc3e9833f0c7e 0x1fe447f817502ee 0x201c434874f0e8a 0x97219fc361113e) (w 0x165c0e8825d812a 0x19bc39a8cb10d36 0xefc265801b0cf2 0x1fe407b8ce302ee)) (q (w 0x210414384a3067e 0xda444f886917b2 0x247c3a781f506c6 0x9720e8c74511b6) (w 0x1afc19e821d0c8a 0x7cc09c83bf0d7a 0x19416b80c515d2 0x74462482bb01f6))) (q (q (w 0x247c35c868b163e 0xd8c5cd874f0e8a 0xa1c31184a306d2 0x147c44f886903ea) (w 0xe8c3b841d18a3a 0x1a2c58f83c5190a 0x2e6c3a7891f0e3e 0x227c28f851d03a2)) (q (w 0x1c8414384dd10d2 0x14640fa86230946 0xca412d8519121e 0x16fc12d8519194a) (w 0x18ec18b41d184b6 0x69453983c2843b 0x14dc2ee861105ae 0x19e40d481f884bb)))) (q (q (q (w 0x16742ac8cb1038e 0x49c12e864b0b2a 0xd8414380f701f6 0xaec68f425d8a6e) (w 0x18c39787350d3a 0x974265812f0812 0x1b6435c83630a8a 0xa1c38f83c90d16)) (q (w 0x1704222857c84bb 0x15842cb833d970e 0x1e6c58f825d113a 0x1d2c48f88db11fe) (w 0x2e6c0c0874f0e8a 0x21a431184a306d2 0x1f4c143889f100e 0x1c5a12ec1f5100a))) (q (q (w 0x128c12e83c5168a 0xa1c44f88690c46 0x3ec3fc425d83ea 0x2e6c574874f01fe) (w 0x188c2518369077e 0x2c7c2b9433f83ea 0x2e6c3a7891f0d16 0x1fa412e83a3067e)) (q (w 0x188c251860109c2 0x9760fa889f10d2 0x1bfc612834d1735 0x267c0818105064a) (w 0x97442082b70742 0x21a444f851f0a3a 0x128c28c88a31042 0x16fc32781f50c46))))) (q (q (q (q (w 0x40e194825b03a2 0x17c09841d19072 0x40c68381d084b7 0x74615c893e8207) (w 0x26e431f84610c85 0x1e6c642833c84bb 0xa1c3a7874b0d16 0xc9628f851d1736)) (q (w 0x253219ec1e512b9 0xcfe6648229058e 0x9721a6c27b1961 0x166462043bf8a12) (w 0x1244045845c8787 0x11862c583f90a1e 0xb4a2b9c1031191 0x17cc52742d3834e))) (q (q (w 0x14241df863f101a 0x4ec07a45998c0a 0x704120815f02b6 0xad4532424194e6) (w 0x14fc4068a4f034a 0x18bc47383ff120a 0x1fbc61480f71952 0x212430285990482)) (q (w 0x12dc3f9834517b2 0x203c43888b9077a 0x61428483610a6e 0x7d42b98519114a) (w 0x24340818835104a 0x9022ccc5730a32 0x191c1584241872a 0x9043f78ca91436)))) (q (q (q (w 0x5dc3ea85090936 0x2f641f1884902ea 0xef425b87f3068a 0xa1c40788711172) (w 0x15cc28c88a51182 0xca441a882503ea 0x24342cc81030a6e 0xc92120c5730a32)) (q (w 0x22e40fa86230946 0x158441a851910e2 0x9044578597104a 0x15cc19481031182) (w 0xee42ba821c8483 0x17dc299890517de 0x87628485e90bde 0x39448785190ae5))) (q (q (w 0x90608188350482 0x12d2192c6050679 0xd7c194c0d509da 0x307219ec2c7137e) (w 0x194c2b643458582 0xf8e3028ac886bf 0x2bc21f3c3e70f55 0xf9439a44ed8c06)) (q (w 0x15ce0ca89cc8adb 0x34aa040c3310101 0x2bbc5d74331996a 0x16fe65a898e8b33) (w 0x6da317c3e51845 0xcac4a241b78636 0x19162b38c2a8c77 0xbea029c3e500a5)))))) (q (q (q (q (q (w 0x15a41e142fb820a 0xf960c18ca68787 0x1fea22cc18308b1 0xf9c3af46bf8302) (w 0x11654980448e43 0x18ea39ac3931281 0x26e4482463b8306 0x1dc62fe8b308ebf)) (q (w 0x1c4c3d5c9ad165d 0xc7c2fe89d90e6a 0x29da3f7c1030582 0x2fa4317856d07ea) (w 0x262457c81c70076 0x144c357840111ba 0x5ec47888f70a2e 0x137427088a90fee))) (q (q (w 0x15140fa884d117a 0xfd63f785370bfa 0x1cd43898cc908b5 0x205418f89d9147e) (w 0x13c45c7445b8206 0x2964474817b152e 0xf023f7c623118a 0x2fa40ff8a7100c6)) (q (w 0x1ae446e8a830ede 0x2d0428986af0d6a 0x73c45e88a902f6 0x137414385610202) (w 0x7d425181010fde 0x22cc413884d12e6 0x40c1fa845b16ae 0x338c66485928783)))) (q (q (q (w 0x201c18f89d9147e 0xfd4327835a87eb 0xfd61e081030a32 0x116e26e85191081) (w 0x1fbe2bf8b6b140d 0x186c3fdc3f915c1 0x1fbc4358b29164e 0x17f43268b310afe)) (q (w 0x1541ab49058a6e 0x1034546898915f2 0x5aa1abc5370bfa 0x104c04d898900aa) (w 0x141409f81410872 0x6041ab8c090c36 0x15626e880708c2 0xeac48288050fa6))) (q (q (w 0xe841de84dd0a6e 0xd5e0fa845b0a32 0x175c2e782650451 0x73c69382f8920b) (w 0xe8444e889f121b 0x13740fa81010a32 0xd5e22d8b5706ae 0x17bc24189bd1209)) (q (w 0xfd41ab868e920b 0x20821abc1030782 0x34a21fac4dd0a32 0xd5c1fa491791ba) (w 0xc9c42643578782 0x308429b8a228783 0xf043b8884d07eb 0x25163268c049277))))) (q (q (q (q (w 0x2564546847d0fad 0x143c1f9841913aa 0x1d7c2a1860b09e2 0x87c0da858d0b5e) (w 0x10c640a89d70862 0x6c48f8ce70979 0x2a5c38986b109ee 0x3dc08a8119025a)) (q (w 0xe54218494d917a 0x145c4a6881513ae 0x22a43fb817b0a26 0x188c6028a59109a) (w 0x251449d81f50946 0x1b221e0c4e10782 0xf04218c64f0a4a 0x139c45443c186ae))) (q (q (w 0x25cc0fa88bd1072 0x17521e0c3c109ba 0x116a241c4830b52 0x16ac5d5445b864e) (w 0x2ec416388ef0452 0x2e9460981b31992 0x201c0ef8b9d19c6 0x1f4c0bb83c889cf)) (q (w 0xe641098a8d04e6 0x150c18884210832 0x2e8c0da85af0bee 0x302467189d7043e) (w 0x18d42878505172e 0x2efc2738601100e 0x3dc15a84fe89cf 0xee40eb89d7061e)))) (q (q (q (w 0x16be30081f1043e 0x17bc30e8ba30451 0x139c2d786358ebe 0x1d3c48f871f163e) (w 0x188c28e851f1736 0x227c40388690946 0x14644208c4b03ea 0x1a3c22d84311a0a)) (q (w 0x267a22dc3c106ae 0x3424273c1010a32 0x1a3c0fa86230a32 0x2bea1e0c3c108b6) (w 0x32ec0a981b90c6e 0x1c403c878688b7 0x312a2d7c33302a6 0x10c42d7884108b6))) (q (q (w 0x10c61ab83c10666 0x25842f38aff152d 0x159222dc62314b2 0x234417345af83e2) (w 0x6e415a807100f2 0x16bc2a482f702a6 0x116c5388c1b0e5a 0x1abc35c88dd0ede)) (q (w 0x4040bd8b4111ee 0xfc2188b570946 0x137445482cf117a 0xd5c0fa83c10666) (w 0xfc04087f6807f 0xfe1ab83c1102a 0x54c03880790311 0xfc28c833309ba)))))))) (q (q (q (q (q (q (q (w 0x34a01fc3570782 0x12dc2714081827e 0x124a069c03f098e 0xfc12080d30ca6) (w 0x179c2f983168313 0x5b40548bca86af 0xd5c5f7858b02e2 0x61431a81d70772)) (q (w 0xf0640783610a12 0x1a5458f85dd09fd 0xf045cd80f7123e 0x22e40f888710946) (w 0x188c27388490a4a 0xf0601f81f51192 0x24543ea8b0d0ed9 0x1a2c0b882db0142))) (q (q (w 0x18d43a7824b0772 0x188c28481851736 0x149440788711172 0x3fc5c887170d62) (w 0x212443884a301ee 0xfc0fa862309ce 0x1a52218c51f0a3a 0x239c16a8b9b0bba)) (q (w 0x147c1e088790862 0x232427388490a3a 0x149443884a30c46 0x34c01f88b903ea) (w 0x62441a87f30482 0x17bc3204189807e 0x10c601f855e8783 0x62621884df0311)))) (q (q (q (w 0xfc42480d318f6 0x10c63118b8a81a7 0x281c11485ef1379 0x173c132839115b6) (w 0x203c24c835f0afe 0x34c3298189007e 0x8a430e833c86bf 0xc944de83911992)) (q (w 0x19aa1c8c2c10a6e 0xf2c55482370e8e 0xa1c38f86b90ff2 0x2afa22dc5610b2e) (w 0x12f43358023003e 0xa1c2b0845b0e9e 0x33245248cf088b7 0x158410e89bd0927))) (q (q (w 0x203c1c888af0b2e 0x2d24654421d8726 0x5dc3ea8393043a 0x138e14382c102ea) (w 0x200425180fb08b5 0x1fb207dc5610b2e 0x17041e48445046e 0x1adc3cd871d170e)) (q (w 0x3ec096874d0d6a 0x147c14385970ac2 0xeac65440fb8a3a 0x3ec45785370722) (w 0x131c0db882509c6 0x21c445c84b70c46 0x23240c481f5101e 0xd7c46080d31092))))) (q (q (q (q (w 0x34a07dc03f0fe6 0x2292069c0fb09be 0xfc46485190862 0x104c0f38cb681f7) (w 0xeac4de88730562 0x243445741b78a6e 0x126c4a08aad036e 0x20941a188050faa)) (q (w 0xbb41de88711172 0xe4c28c88a50742 0x62446481f501f6 0x34c01f87f30202) (w 0x1abc2dc8916836f 0x4041d088f11a4a 0x2cec3ab85c286bf 0xec2ad84090b2a))) (q (q (w 0x2ab44398273040a 0x8a416182e901d6 0x1e0c4de84190e12 0x159429b856b197a) (w 0x6e40f8880f115e 0x331c3ca4035806a 0x816080879f0f2e 0x9cc35f80eb1559)) (q (w 0xd42cb82050b86 0x2f4c62c84430896 0x2dd428482470936 0xd7c0ba81770faa) (w 0xe4c0db81f116aa 0x147c28e80fb1182 0x188c3f98519114a 0x62443888b90946)))) (q (q (q (w 0x23240fa80d30742 0xfc03b4035807e 0xd601a8123121e 0x7ea01fcae30a9d) (w 0x26a435740d38ac2 0x6260d482d681f7 0xd406c831f12b5 0x14644ea41b78206)) (q (w 0x15fc56d8904840b 0x2f7c1028247940e 0xd7e326839315d6 0x2bac5ef82471811) (w 0x91e326835f0726 0x91c40385191029 0x18741618b16848f 0x16ac57c8229001e))) (q (q (w 0x26f44218205081a 0x12dc2638537166e 0x2f7c40a80d91712 0x81628c83930c1a) (w 0x40448d85e113fd 0x295c36c8c9c86bf 0x11e427b86cd0ede 0x1014029867914e2)) (q (w 0x73c2b0851306be 0x2d5c25182051166 0xb3c06e817b01c6 0x23144138287117a) (w 0x7d41238a910a32 0x104c0f38988840b 0xbdc37e81fa83cf 0x79c45981cf0ac2)))))) (q (q (q (q (q (w 0x6fc0e182290e26 0xbac15a82c3034a 0xa1c102894105ca 0x14644138815118a) (w 0x3641c98a910202 0x8164e281f5048e 0x5dc4c481c711bd 0x30243e9840d00ca)) (q (w 0x14dc1d5884300aa 0xe841de87e91042 0x6ba02ac9851152 0x1c540fd83c50466) (w 0x1c0c46e86cd1506 0x158417d82f90cf2 0x2f7c02a889d039e 0x2d5c16784a30c1a))) (q (q (w 0xe844518821050e 0x7d43f489850202 0x73c2b640559152 0xf2409481f9039a) (w 0x2a0c4e387151676 0xbd4381870511ba 0xb9417582b5034a 0xa1c1d0851f00aa)) (q (w 0x38c06e81010726 0x261441088a91146 0x6dc12382050fd2 0x36425181f50206) (w 0x5dc5374055806a 0x138402a410380ca 0x1bcc3fa40558abe 0x18ca0dbc17d08fa)))) (q (q (q (w 0x61429842058146 0xbee2448530848f 0x5c21c8c4dd00a9 0x61466480a91952) (w 0x162c17287730686 0x296c32185f30386 0xef41c9894917be 0xefc0fa8835043e)) (q (w 0x3643f980e50a12 0xe444078055006a 0x48c090805483eb 0x2fba0fac1f50243) (w 0x8741ab80930b16 0x203c6548cc903c6 0x1dca10ec1850726 0x1f5423086bf11aa))) (q (q (w 0x21241d081010206 0x21cc1148bc1043a 0x57c09f813b027a 0x203c263818502b2) (w 0x70c1c98509050e 0x1fcc1c98ab3037e 0x232401a80d9096e 0x2304412865710ba)) (q (w 0xe4402a81f50ca6 0x23ca02ac1210482 0x1b8c696412198c6 0x1c5438c88dd11b6) (w 0xd4072855283eb 0x8441638a0e843b 0x8744e24241861e 0x138426e80351966))))) (q (q (q (q (w 0xccc5a78034843b 0x157c10ec055043a 0xa0c13d86e48723 0x20d4072881a877f) (w 0x10c61c8821d006a 0x15421880310721 0x1e72018c21d006a 0x137443f403584da)) (q (w 0x18e210ec88700ab 0xe4629b864d0afe 0x872218c0311405 0x876018843109b6) (w 0x221c03b84d91149 0x4b210ec21d0062 0x13644434431919a 0x6840cf831288b7))) (q (q (w 0xf1c1a683c88343 0x2fe405b434d98c2 0x5c20b0c13f02c2 0x98411444898146) (w 0x138e3288a0a84c3 0x3082273c28318c1 0x8fc1144035806a 0x21c0c2816089ff)) (q (w 0xf1c27383ca82c3 0x139c10a8cb089cf 0x1a7409c434d869a 0x152615c82d489cf) (w 0xda416d822d0795 0x116e26e845a845b 0x15b202bc0570619 0x318461b454f8082)))) (q (q (q (w 0x96e07f825a8aa7 0xf2c1e3839d158d 0x5060a080168b5f 0x153e26585170a9d) (w 0x26d22dcc1811989 0x2da2f0c3a70392 0x4144e946338136 0x168e37285a2820b)) (q (w 0x4ca31bc3ad0e81 0x143459f464f9062 0xbdc2ef803e8caf 0x31d42ae403f93fe) (w 0xd7c2f1803e8cd7 0x330c5c98228807f 0x15fc2f7861d1746 0xfe080803e86bf))) (q (q (w 0x2daa347c845183d 0x242449c8bbb0bde 0xf2234ac57f11ea 0x8a235fc3a304ea) (w 0x18c62946c98536 0x1a2603186888dfb 0x19aa384c31d0b7d 0x217a264c4010992)) (q (w 0x2a4138466b890a 0x68c4c842718b52 0xa246334747833a 0x1d5e3088ce88e9b) (w 0x1d7e326865510b9 0x1a1614686850dd9 0x22e4376c4d51121 0x1e0e2d28a948edb))))))) (q (q (q (q (q (q (w 0x12ea3c3c3231381 0x33ac31a479d932a 0x39409647ed864e 0xaf432286288ff3) (w 0x206e0e48c509003 0x8a2418c4490af5 0x1640f54845854e 0x2bb202cc5590aae)) (q (w 0x634599437786ee 0x21e626e888690bf 0x56c0ac802d0125 0x224c0188882805b) (w 0x4cc00f84be9107 0x247c3b786b901c6 0x101401f48d18eca 0xd945fb403f83aa))) (q (q (w 0xa9c05f41d586da 0x17f454a48d5893a 0x23be1d9892891cf 0x50e30e837b0285) (w 0xdee301840d0f05 0xf9a169c36f05a5 0x12fc25d803d003e 0x11fa479c12d0266)) (q (w 0x20f223fc27904f6 0x215a47bc83f0062 0x87c0f2874104da 0x24161b583c48e83) (w 0x1a3a1cbc177072d 0x68c2ae468f856e 0x200c301840f033e 0x82615582089213)))) (q (q (q (w 0x67411086230f49 0x138440747a58346 0x15fc59347d98fb2 0x37c0738004921b) (w 0x196c3074005856e 0x68c0ce892481bf 0x2e62073c53d0ade 0x8840734915823a)) (q (w 0x1862073c1a3033a 0xe9c3224221874a 0x1534583854a8c33 0x5400588728a97) (w 0x16d43d249178022 0xc426a87368f4b 0x2c00a89910ffe 0x68e0d1819d0022))) (q (q (w 0x1e963d289171022 0x2c01884db0dd1 0x1ba648b8011002a 0x2422073c1a301cd) (w 0x68c48b46e98dd2 0x39e07389168347 0xf2a48bca811675 0x204a48dc28b02ee)) (q (w 0x2b54314481382ee 0xc5a492c575087a 0x24a6303811d0766 0x2de249dc11d0925) (w 0xadc5af494586da 0x256e26a8872929b 0x257606e80e30cf1 0x145428d86450c4d))))) (q (q (q (q (w 0x155c13585b09303 0x16d44d049838aba 0x5524c7c3eb07e2 0x136c43949918112) (w 0x2654441898e932b 0x10cc216843912b6 0x17f457c498f8f4a 0x267e11c8a1e932b)) (q (w 0x10924d3c5db0995 0x90c22781c50052 0x263a4d4c9a10a76 0x5c45b89ad801a) (w 0x18ca246c48d1782 0x245c46c49b180d6 0x244c43749178946 0x178c4bd462d8c5a))) (q (q (w 0xb6650982d90bba 0x232e01884f91195 0x18c62f9863105c9 0x11a2489c4db1191) (w 0x25ee10f82390486 0x33a489c9131115 0x64452040cf839e 0x180419180de9377)) (q (w 0x26f62c0853a81bf 0x1d22069c28701a5 0x269c313474986d6 0x1bc434588db0f72) (w 0x282467f897c934f 0x3204163822892fb 0x151e2a38af8937f 0x18ba4e0c90b07ad)))) (q (q (q (w 0xd4c0af49c588c6 0x301c48c415782ae 0x9d461b43538a6e 0x2466572896c84eb) (w 0x102c00649c78d7e 0x9b4114440b8822 0x1d042b888568823 0x1dec52244cd899a)) (q (w 0x914208477b8e0e 0x10461a885d70baa 0x1eb22eac99d07b9 0xd722ebc7b91822) (w 0xaf440d48578652 0x148e23b85229393 0x2a8a450c2891141 0x1f024e5c3a5074e))) (q (q (w 0x1dee32587c70ef6 0x2736300811d0f0d 0x26724e9c13f02dd 0x60c14cc7590532) (w 0x135451249d59412 0x20d468488351072 0xca61948950906b 0x2ca2247c48f1631)) (q (w 0x10c429548398b02 0x47430384ce92a3 0x4740c1816c93b3 0x272e1d089ca93ff) (w 0x133a010c02119cd 0x1572184c5f90612 0x180c207853704d6 0x31ba2d6c5ad0b62)))))) (q (q (q (q (q (w 0x4e433a48f991f2 0xfec047845c8273 0xfee0c0893a811f 0x12e23e6c0730f99) (w 0x211249dc0e307ce 0x21160438ad91602 0x16c2507c09b0175 0xe841e44a1384da)) (q (w 0x318422586e6943f 0x192c314862b0a3e 0x1a2c47f87b90a3a 0x982511c6130de2) (w 0x26c2130c3510476 0xebc6394a258922 0x31fa520c1810df6 0x264a522c6050826))) (q (q (w 0x284c2ac49938966 0x181419e82e505fe 0xc1433e4a498582 0x292233ec2c105ca) (w 0x11b41a880170332 0x14dc3028111062e 0x12c425685f10582 0x292625980d1019a)) (q (w 0xb041a882ff05c9 0x15bc435801685ff 0x21ae29f853d08a6 0xcf4530837f05be) (w 0x17c411185370c0a 0x12cc06884b1095a 0xbfc5248558867b 0x14dc30280cd067a)))) (q (q (q (w 0x15c40cc8016819b 0x187c088855908da 0x14dc16080cd0bf6 0x21aa17fc2250c0a) (w 0x19f40638a6105c2 0xd5430f835905fe 0x3342fd835d0c3a 0xb0429b86050446)) (q (w 0x91407582e8819b 0x79411481bf0a7a 0x33400a82c10a6e 0x14f42c18a1285ff) (w 0xc5c189822905c2 0x5416080c7064a 0x1564088846d019a 0x446302853705fe))) (q (q (w 0x6fc29e824505d1 0x8a408a832485c3 0x54066811105c2 0x2912066c2c10a6e) (w 0x1ba440841118a6e 0x7a41d583ec85ff 0x18142ac8557033e 0x21ca0cfc0cd0a6e)) (q (w 0x260c29d85c906b6 0x4441f6843307d6 0x67c06685370c0a 0x203a066c5370756) (w 0x202c29e85c906b6 0x67c066819d0f4a 0x263c39940cd8a6e 0x67e09f8bf48223))))) (q (q (q (q (w 0xcf622a84350b61 0x22521aac50b0c81 0x26621acc81f18da 0xdfe1d687af037e) (w 0xeb607580f10221 0x12b63f280310fcd 0x12c640e8031103d 0x12ce4438031112d)) (q (w 0x104c1fc8ccd1651 0x142e29b85fd009a 0x19f62b8822508a9 0x70c17282c5131d) (w 0x24ec25f473385d6 0xf1411886288f4b 0x254c25e480b86da 0x4043b382f89023))) (q (q (w 0x4f40b747678946 0x82610480e690d7 0x12221a9c54506a5 0xce44b1418d831a) (w 0x1e1e30087869277 0x50a477c11d11dd 0xec41bf4143875e 0xe060d1838086ff)) (q (w 0xd7a1d7c6551439 0x984208435f8346 0x10461d989fe8763 0x124a2b4c5690b45) (w 0x259412044938302 0x40e14281028483 0x18d22d1c1a30fd9 0x86c23f46358346)))) (q (q (q (w 0x1f84002421b8502 0xb242b58110800b 0x12ec3a180208503 0xfe441c40218972) (w 0x91e280824688ff 0x174c2ac825f00b1 0x1d0e45d80208ba7 0x33923f0c65b1719)) (q (w 0x162422e47ed81fa 0xe4c0af40918122 0xffc29f445d8a12 0xd2c1a482f48b13) (w 0x180c29b89228697 0x15fc2a08a069073 0x22c51249238caa 0x258e044815a92a7))) (q (q (w 0x155c0dc84170ba5 0x2ca459385370c06 0x13d40e789c4882f 0x41417b8b3b09fa) (w 0x247c46e88db0976 0x40425186b10d5e 0x2cea2e9c0e5056e 0x25141e44965938a)) (q (w 0x23c44ae8ac7181a 0x96e35c871f04b6 0x23c603180e3025d 0x1774177880b1035) (w 0xbd417c82bf057a 0x1a4a40dcb570742 0x15dc55346938552 0x18ac313834b046e))))))))) (q (q (q (q (q (q (q (q (w 0xbd451482d4928b 0x1f0c47c498f856e 0xe843c0877d0e0e 0x5dc1458a1e8f03) (w 0x73c2cb877a8f87 0x26662b08a6291f3 0x2684004842f0969 0x1e42004c5f5172a)) (q (w 0x13ba18dc2c10636 0x24cc33244b5827e 0x13be19385f7058e 0x20a23c8c4dd118d) (w 0x18e2414c101039e 0x2a2445349338b06 0x30942b147918f22 0x4c406e854e938b))) (q (q (w 0x40425188f11682 0x19fc50549ff82f6 0x178c61e467f8666 0x4b437e8132943b) (w 0x28960bd8aa08dfb 0x28a61b282bd16b9 0xbd20fac10103e9 0x19b646e88db0cda)) (q (w 0x1442364c2a70d91 0x12e2288c42b086a 0x1b4a524c4f90946 0x195467e46d38112) (w 0xabc24e8a2e94af 0x298e03c8bcc945f 0xf7a3acc38d0eb1 0xdde32d83db06ee)))) (q (q (q (w 0x289a262c4c50cad 0x1ebc5914657888e 0x2c923d7c3b51216 0x5245804a278a6e) (w 0x526050818102de 0x1cea384c5eb0e11 0x33a451645038a06 0x1cee3258465127e)) (q (w 0x2c4423285b71459 0x1c5c3dc864b078a 0x1bc44a7868b11fe 0x16de1da899c88cb) (w 0x1bec151890b10d5 0x77c01a8bb094df 0x29de0668834806b 0x22524e4c2bf1391))) (q (q (w 0x29e444a4a8189aa 0x1e4444c4a799146 0x2a7c4858376950b 0xcbc579832f0cb6) (w 0x137426a8a7886ef 0xdde41a837714f3 0x12ea4c7c101131d 0x99c27f4a8989f2)) (q (w 0xec421189791276 0x8241ef83e106a2 0x82632d83390556 0x196c1ef85b707c1) (w 0xec60728bd686a3 0xa6632d829906a1 0x263c3fe86011045 0x23f43a787070d16))))) (q (q (q (q (w 0x200c07280310f22 0x136c26a82990ffe 0x320c0b143518cb6 0x307c1b7851905ee) (w 0x128c15b8b3d0202 0x1d143a7868b0e0e 0x2a440b1c0e511fa 0x20c425f43e1877a)) (q (w 0x1bfc46e891f148e 0x1b943f1878f05ee 0x223c0e78acf1486 0x226c3098a0d0a6e) (w 0xb4c1b381a50352 0x13e40728b3d147a 0xadc104881f1122 0xabc24e87928847))) (q (q (w 0x317425d87d10bb6 0x1a2c35b895f0f72 0x207c23384230df2 0x196c1de84f907c2) (w 0x3941918b570412 0xc440183ae87c3 0xf861f08a85071a 0xf84211c5911115)) (q (w 0xddc53c84db06a2 0x160c234435189aa 0xf361e6890b076a 0xd441f0c4d5139d) (w 0x37c4c2435189c2 0x19ba27fca7906a2 0x286c360873f0182 0x5fc157849d145e)))) (q (q (q (w 0x1aac09780650fa6 0x229c2e988f11752 0x21fc08080e50062 0x208426a84db111a) (w 0x2d5c27f84dd113e 0xd4448783bd0412 0x7ba104c37714f2 0x60c104426784ce)) (q (w 0x1ac42f1892a8413 0xd4607287f91a5e 0x1aa21bbc59f0ad1 0x9542d081d3049a) (w 0x94c3854255874e 0xd2e17b82f50696 0x269227fc4491611 0xc6441a45698e0e))) (q (q (w 0x16de10488c08633 0x12602580490619 0x2be22e9c40b099d 0x90c007853b0832) (w 0x17f401981c501ea 0x196c2d8400f8a6e 0x16c4238868c8d53 0x55a360c21f160a)) (q (w 0x15bc316845702ea 0xdac6148575087a 0x60405d462d906a 0xbc626a82f08177) (w 0x26123c7cc350fb9 0xd8c46b479385e2 0x1afc65885ae8fbb 0x1ff626a8a848b5f)))))) (q (q (q (q (q (w 0xc9c5e885cb0cc9 0x15c59746658a6e 0x1d2455c839903d2 0x33441a82b50592) (w 0x17f43d54057834a 0x2e9c57e871483d3 0xfac08a83110732 0x244c309805703d2)) (q (w 0x183429d853d006e 0x3242ca85fd0b92 0x20d40bd8c350a6e 0x199431c4037819a) (w 0x15e29b80c9019a 0x8a463b8993002d 0x17f402b85830b02 0x14dc06485a507c6))) (q (q (w 0x15e01b8537148a 0x187c2fd84ab0b21 0x244c006822905ba 0x2ca45a989bd0b06) (w 0x16941f185fd00ae 0x30d429b80c90cca 0x8a202bc0cd106a 0xdc02b82c71266)) (q (w 0x14dc064866507c6 0x1d1c3ff4037819a 0x33441a8c35006e 0xde27087fd07c2) (w 0x265a02bc56f1851 0x10642d8855d08e2 0x34406a8009064a 0xb2429b80c90bfa)))) (q (q (q (w 0x199c5e88a0b09b6 0x3341de8525006e 0x260c215805681ab 0x17ec22a867d0446) (w 0x32406685fd01aa 0x199c5e882c90a6e 0x3561de8525006e 0x10bc4c184191341)) (q (w 0x291408880d5086a 0x135401b85370bfa 0x230c61a888481ab 0x30d434389fc83d3) (w 0x7a43f842dd82f6 0x30d431687da83d3 0x10be41a83bd09f2 0x1f9440e828705b9))) (q (q (w 0x7040198575085e 0x16240f48a851652 0x136c2b584d507fe 0x14dc01b80d509c2) (w 0x170a01bc0cd106a 0xa1c23e881310f6 0x3540c087d081ab 0xef420d826301ca)) (q (w 0x21f407280d50fa2 0x12142d842dd8b2a 0xb742ae842503ca 0x21f407280d50fa2) (w 0x15d426a84b1095a 0x2ca45d081c10052 0x16542fe83ff0b12 0x14dc01b821d0192))))) (q (q (q (q (w 0x15f20e0c0cd106a 0x35428a89590896 0x8e405d87d108fa 0x8a41158a731742) (w 0x2c1422f8471124e 0x39408a83250b62 0x21f4432889b02f6 0x165429b84b1095a)) (q (w 0x20d410e86e90c46 0xfcc26a82c9019a 0x3340e0838b0222 0x14dc52280370192) (w 0x2ec19383f48177 0x3562aa84cc8177 0x2a020e0c17519e1 0x1e4c01b821d0176))) (q (q (w 0xe4205dc4db09c2 0x33401b80bb177e 0x39447e40378f26 0x218426a86708177) (w 0xdc3c980df0473 0xde01b823885bb 0x21f43e8817906a1 0x13e44d38a64864b)) (q (w 0x69405c8325028a 0x13345bb8a85083a 0x114c227843d0802 0x262415a80f70aea) (w 0x293c3a08c2900ae 0x87c32381e504de 0xc8c50586510bfa 0x32426d80cd106a)))) (q (q (q (w 0x3443c340b98a6e 0xffc21982c90bf6 0x88c19e85370bfa 0x10ac59780571342) (w 0x33405c86a90ae2 0xb7407385370192 0x1e4c1918a0b0ca2 0x13bc01a40b9806e)) (q (w 0x1e1a068c32301ce 0x17ec4e68325962a 0x10d402b8223067a 0x17f452786a90856) (w 0x32406884db019a 0xc8c50586510a6e 0xfd627089ce8717 0xfd406a83090ab9))) (q (q (w 0xc8c06880b90716 0x17f406482dd006e 0x57201bc7930a6e 0x8a40e2835d0066) (w 0x2422b843d0b1e 0x10645948b771342 0x17f44068557133a 0x37c07380cd0a6e)) (q (w 0x261918a0b0ca2 0x132c0c189c31249 0x71420080f70066 0x115c2c789a90c6e) (w 0x14dc5948b771342 0x282c32880df01ce 0x17ea05cc0cd0646 0x10d4164833d064a))))))) (q (q (q (q (q (q (w 0x260c088821f0446 0xfe420c83ff00ae 0x128c52280090172 0x37c29b85fd10fe) (w 0xef448386130ca2 0x1974454888d019a 0x135426d83231416 0x1c5c2ee8b7a8013)) (q (w 0xa1c43780b993fa 0x177458840c986d6 0x14f416a857501a3 0x257c0d2868b0f6e) (w 0x128c25e88110e9e 0x32206ac36b01ca 0x2ddc2ba82430382 0x21fc20c8cb31652))) (q (q (w 0x199c58d830509b6 0x137441088a310a6 0x20d400480e70a8a 0x15642ab880d019a) (w 0x229a064c5370bfa 0x98c3e940df89ba 0x27f40ba8177083a 0x15c2ba843d089e)) (q (w 0x14dc2b8821f1852 0x228c4108287106a 0x37c454861310a6 0x21fc26085fa82bb) (w 0xfcc11180d5067a 0xbf421589a100ae 0x5742ae898303ca 0x214c3f486671636)))) (q (q (q (w 0x17f42a280c909ba 0x20d400480df0a6e 0x15e3c98037019a 0x15c064c4dd1119) (w 0x15e270803709aa 0x3220aec0311119 0x135402b81c1843a 0x3341c84057806e)) (q (w 0xb6c19f8cb2838b 0x184c58887b90d16 0x214c454887f06d6 0x11bc3c141e5906a) (w 0x14bc280886b001a 0x98c0c2815684c7 0xcc11481e51992 0x160c0ce81a51742))) (q (q (w 0x2ddc5a989bd0aea 0x2406685fd1652 0x71406f853707c6 0x354487403389b6) (w 0x214c29b887f111a 0xfcc00484db09ba 0x20d40e280df0066 0x1e4c02b84d5019a)) (q (w 0x29141404009806e 0xc9c6108665006a 0x2629b87930012 0xb52019cae50699) (w 0x1a2c3db803581a2 0xde1b5874f12be 0x1fe202bc3b3193d 0x18ea066c0f702ea))))) (q (q (q (q (w 0x248447e40d1902a 0x16643eb80d9159a 0x1e441e982a90522 0x34206ac8cb0062) (w 0x346505865b075a 0x2a5c06c8add0661 0x344430866702f6 0x232c01884a30bfa)) (q (w 0x1fdc08084dd1152 0x346505800909c2 0x1e440abcc3502c5 0x7163fb81638062) (w 0x172c46280d50ccd 0x104c0f086210ab6 0x1fdc0188a0b01a2 0x137445481c5106a))) (q (q (w 0x20d4199800909c2 0x137427088a9038a 0x15b2068c89b0012 0x2cec23184c9057e) (w 0x1ae446d86ab11e2 0x349c25e874f0e8a 0x4042518b570a8a 0x5ec4d7825a81ab)) (q (w 0x1e4445e8b571196 0x1d4c472875b0062 0x132c26e88a903cb 0x40406888270946) (w 0x24fa131c0091136 0xe6c1178a2511a6 0x247c472876f073e 0x1ae40e681f511be)))) (q (q (q (w 0x27fc2b6854f0d62 0x79423180e301ba 0x232c0bd8a970a26 0x2d5c2a284dd1152) (w 0xc43c884a3117a 0x226c08080d1104e 0x7964b982630012 0x1120fac5fd0fc1)) (q (w 0x118c28989450bba 0x23c447e8b3b01ba 0x1ae448f88e511b6 0x1dbc3b287630e0e) (w 0xc43c884a316ae 0x1b0448540458202 0xb0c62d86fb136e 0xe145ad82b50bee))) (q (q (w 0x128c40a85fd01b2 0x1fdc0c5810103ea 0x1cba131c32f0012 0x15b420480c509ce) (w 0x1aac59d85dd0c2e 0x236c3db894511e2 0x144c28b87070d72 0x2a243a7874512be)) (q (w 0x11456687d704c6 0x282c32e88a91196 0x128c45e8b570a8a 0xcbc16780310f22) (w 0x79443081f5118a 0x13843fb889b0202 0x11606888270012 0x20d444d81c511d1)))))) (q (q (q (q (q (w 0x13542708009008a 0x172429e40459226 0x3465638c36818b 0x31520e2c39b1451) (w 0x146402241e58ea2 0x12140c7e704c7 0xadc17a82f30086 0x3dc0e384ec800b)) (q (w 0x21fa021cb7f13b6 0x272417c415d82ba 0xa02164cb5705ea 0xa0648784e109aa) (w 0x26b216ec91d16ed 0x2002179c8b70026 0x23fc47282f519d2 0xf1438a871711ba))) (q (q (w 0xbd61d0861316ae 0x1abc38388f11035 0x19b43ad87150f5a 0x128c1d081011676) (w 0xb2647882c885fb 0xbca17ac28705e9 0x4ae283812b0a02 0x302a179c01705e5)) (q (w 0x9f44e3430994e2 0x23fc38e8221186e 0xe845ab86af0d6e 0x323c59d432582f6) (w 0x1f04383875505f2 0x4041d08c6f0f8e 0x1f1a198c0090502 0xe8463783310ad2)))) (q (q (q (w 0xcc600482810202 0xcc216ec53705b9 0x1e442ca80450c26 0xcf633f88348663) (w 0x239c1a9840105f9 0x227c19e88210662 0x21fc3c882810012 0x214c446815d09ba)) (q (w 0x2fea198c4d509ba 0x1afc4a5867b1552 0x1c7c38386b9156e 0x258219fc3a116ae) (w 0x136c19843538bfa 0x18a41b089408663 0x2ca43a9857511ca 0x100420c81110996))) (q (q (w 0xcf40f389950756 0x7d419782ed0a6e 0x184c25180090202 0x1e4441a8281008a) (w 0x136c0ae833110fe 0x1ebc4f241e7898e 0xfcc06a835d81b2 0x2c140268051084a)) (q (w 0x1640f58c2d0ae2 0x14dc19e86d51042 0x7d4073832f05da 0x240ae887f113e) (w 0xcc4263828109b6 0x1360f388350bfa 0x278402684d51119 0x13641a8331065e))))) (q (q (q (q (w 0x14dc0dc80c5166d 0x17f441a8961009a 0x316131804c80b3 0x79e26d84d510fa) (w 0x289c3f785a716e1 0x193429b8b3705fe 0x188c0188a810ee2 0x7ae0f3804d106a)) (q (w 0x192c1b6833f0f8d 0x1141d086130ce6 0x2cdc02c8595103e 0xa040bd800909f2) (w 0x1340f381eb0ffa 0x31426a88911502 0x1354131885080b3 0x166026820900b2))) (q (q (w 0x192a0f3c6230679 0x1edc3e286270c32 0xf9a0f5c61316ae 0x1b8c010867b1552) (w 0x30dc38b871911ca 0x5ec5ab86e716f2 0x15dc5c287688043 0x31320faca7108f2)) (q (w 0x2d5c33d8aa919ca 0x257c11081ea85ff 0x1140f5c74511fe 0x2cdc2ca800900b2) (w 0x7d40104331809a 0x860bd828714a6 0x1441f9835d097d 0x142c4c485471342)))) (q (q (q (w 0xe144a081110826 0xcc40108851065e 0x17f426a83ab103e 0x16d4073883505da) (w 0x24140862300b2 0x79c59b85950a6e 0x8606286ed009a 0x27aa0fac4d5103d)) (q (w 0x7f439285bd07ee 0x25c0d2869b03f2 0x11c179825905ba 0x2be417c840108da) (w 0x407e805f039a 0x16d417685fd0076 0x7d459b85370012 0x139421380c503ce))) (q (q (w 0x1bfc0108615094a 0xa043b28acd0da2 0x1c82023c04d00b2 0x2a2404bc0dd01c6) (w 0xdc41cf827484b3 0x19d213ac70f12da 0x19e415f80f909d6 0x11215fcb5704ea)) (q (w 0xb762ca80090442 0x21415f80630049 0x109c56682750d32 0xb7413a895d034a) (w 0x15e4594853d07e6 0x1edc61d862b0aea 0x9643a2874b12be 0x1c5c3b287bf008e)))))))) (q (q (q (q (q (q (w 0x24140805916ae 0x1bb40268b370a6e 0x109c06281e703ea 0x960108615094a) (w 0x23944b58b2b1875 0x1340108025123e 0x9620c89888043 0x134010851b0089)) (q (w 0x136c26a887c8043 0x11c27c8020808f 0x24fa010c04d018a 0xa0c13d85bb0442) (w 0x29c42958a1f0a36 0x1c5c5ab817b0a2a 0x1e92042c7bf0eca 0x19ec5548a7118d6))) (q (q (w 0x2374371876b1296 0x1c5438c871d0a36 0x5ec0fa8287143e 0x2144042891f0742) (w 0x17f441a84d5128e 0x843fe80310dda 0x24140804d00b2 0x21403f8152810b)) (q (w 0x1141d081b70fa2 0x214400480590c1a 0xc42fe8835128e 0x13426a80210ffa) (w 0xd4c042804480b3 0x11a02cc83500b2 0x166026805904c6 0x21641a832f09c5)))) (q (q (q (w 0x146c57382ff173d 0x21442ca817b064a 0x7d427b84d5166e 0x2d5c28c86ed008e) (w 0x13402c82810012 0x11441a8a37010a 0x92010c0210ffa 0x15fc4868b290406)) (q (w 0x8416787710722 0x5cc066816e804b 0x69451e86f90d6e 0x284c20c826f16ee) (w 0x186c04089830b62 0x2417685fd1126 0x2cdc10e804709b6 0x9429b88430382))) (q (q (w 0x84167828109aa 0xe6407b89e4804b 0x276c4da82f710a2 0x13615b86f111ba) (w 0x26d417b8399106d 0x176c3754059856e 0x25ac25f84bd09ee 0x1bfc383891f0f8e)) (q (w 0xfcc114885700b2 0x8cc0d28b7714e6 0x71c02688d914ca 0x103423885ab1312) (w 0x2cdc2ca802508be 0xadc5ab85fd0a6e 0x11c07286ed09b6 0x8744018009008a))))) (q (q (q (q (w 0x8414084d50382 0x141428782f2804b 0x1661b189f0809b 0x2dfa040cc3510f9) (w 0x1322042c6131786 0x245c46c86f111ba 0x111c4b240c5856e 0x13a444f89550976)) (q (w 0xadc0ab84a3020a 0x1bc446d88dd01ca 0x33651e86f912be 0x2b340d286930fa1) (w 0xce43458765147a 0x21443a7891f0412 0x13e461a80e51512 0x24446887d103e))) (q (q (w 0x135426d84dd0502 0x41601080250ffa 0x136c26e826310fd 0x1cb42b2800682e7) (w 0xd9c4298a4314ce 0x94c062836b06de 0x349c55d853705ee 0x3940ab889f1042)) (q (w 0x17f42a2810102e6 0xa0400482b716ae 0x8401287fd09ba 0x3d4063816c800f) (w 0x6d422c890b07ca 0xec4506818306c2 0x15ac2ed88510672 0x13e461a80e50a6e)))) (q (q (q (w 0x223443e881f020a 0xb3c09180071212 0x136c26e82810042 0x1e01287fd09aa) (w 0x2e84007832902a9 0x1143098183141a 0xb3c09182ed0bfa 0x39427c800703e2)) (q (w 0x21441d883610a6e 0x1ff426e888d186a 0xa040048021004a 0x3e26a84db10fa) (w 0x2ddc29b83f301a9 0x3340ab81a5113e 0x842fe854501ca 0x1ff426e82810012))) (q (q (w 0x1e0078007004a 0x137443f8263001d 0xa62003c4db000e 0x10c455040098306) (w 0x31744668acc801f 0x1c5c3dc880a8043 0x13d44a7868b08ca 0xdac5ab88d909fa)) (q (w 0x18a2012c3a10c26 0x20d2022c36f19da 0x110c1e140c58666 0x2532063c5c10b8e) (w 0xe844f840cd8742 0x73c06940d5856e 0x3d611e8c1681a7 0x822082c3851069)))))) (q (q (q (q (q (w 0xcbc41a41578b6a 0x208428c81f482e7 0x205a0f3c82709ba 0x247c3a141f5870a) (w 0x20d2101c4a311ca 0x1fb4214421d8f52 0x3ce079883484b3 0x20d2076c0ed1069)) (q (w 0xb1441a42638b26 0x8b40e882d484df 0x7461e383cb049e 0x20d2127c8591069) (w 0xe3c41a4275865a 0x6c60d888348503 0x20d2141c2e31069 0x6f441a429985ce))) (q (q (w 0xafe4678834837b 0x20d2162c2e51069 0xba441a42dd863e 0xb96175883485c7) (w 0x20d2173c9011069 0x3ac41a40f181e2 0x3a6074883481d7 0x20d2077c0ef1069)) (q (w 0xc7441a42e98656 0xb06160883485d7 0x20d2161c2c31069 0x6e441a431d86fa) (w 0x6fe0df88348373 0xd020e1c1c31069 0xb7c41a431f859e 0xc961c9883485bf)))) (q (q (q (w 0x20d2194c9491069 0x29ac41a432b9466 0xcbe2df8834865b 0x20d2198ca511069) (w 0x27dc41a433386b6 0xd0649e8834867b 0x20d21a9ca5d1069 0x285c41a435b905a)) (q (w 0xdc650c883486bb 0x20d21bec9691069 0x2acc41a40d781ae 0xe2e52d8834870b) (w 0x20d21c7cb031069 0x2d6c41a4391947e 0xe6e4b788348727 0x20d21cfc2cf1775))) (q (q (w 0x2ecc41a43c39356 0xf8e29c8834878b 0x20d21f2c2cf176d 0xd1441a4409982a) (w 0x10364b88834868b 0x20d2167c2cf1965 0x333c41a441394c2 0x10764a088348837)) (q (w 0x20d2212ccbb1069 0x274441a44279262 0x54e0a988348857 0x20d2217c7351069) (w 0x323441a43ab8756 0x10d631888348863 0x20d21bfc37f1069 0x2c9441a42e185c2))))) (q (q (q (q (w 0xeb61d68834887b 0x20d2221c7331069 0x117441a4417882e 0xc6e18d8834888f) (w 0x20d2227c7091069 0x289c41a44558f5e 0xe0e1c1883488af 0x29920fac1f51069)) (q (w 0x7c00e84bd0bc6 0x221c003888088b3 0x119607e8c6888bb 0x792236c5370b11) (w 0x267c1eb446f99ee 0x12ae29b86370712 0x195a256c1a705b5 0x12fc2538c6b0bb6))) (q (q (w 0x45439b44b18976 0x236423344c18232 0x3112264c3bd02e6 0x133615b82f70bc2) (w 0x119a271c5df0a99 0x207c0b983bd126a 0x33e450344e58672 0x13a65f384cc89cf)) (q (w 0x247c3be84e30975 0x165c27486ff0e06 0x248c44d88950ac2 0x28f411984e5034a) (w 0x143443e84c901ca 0x5cc432889109e2 0x207c1de8467039e 0xe34003888f0672)))) (q (w 0xb5c110870a8993 0x224438387c705aa 0x9741258623056e 0x139c44a85971006) (w 0x19441de846702e6 0xe3444d8007111e 0x9c7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,767548819398283230912360677397),(3,2040039),(4,1121528811319918754),(6,119860593524869),(7,309514329408777521576945041428),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(16,34155733486817281222803473),(18,2576175536713549185937114946510873),(22,66498447197157976790220944),(24,16979255381),(25,53171695977222787670022513672038293536),(26,940927521757171778295085572116),(27,12581242467601325924372),(28,16643711000),(31,3837386685925652897799),(33,767592647756010249516973744181),(34,114859316620756203868667949),(35,16710811732),(36,855785096552194183),(38,139104328851662),(41,262474421489161483201370275844),(42,136903425523796),(43,869295895434543239),(44,19647332230744382502076436),(54,136354475270231),(55,6789122479188201341063),(59,16643792983),(62,6789122479188201341073),(64,529902414494705247877689942041),(66,38388006954214600514904086),(71,1062970472298815621),(72,8892321549808993599661),(75,56494725384528361937416607972834058246),(82,837764099563708551),(83,932349587208978567),(85,113260906021007),(92,6510963000425403027725480324497428),(93,102763306790158905553362969),(97,12544200348019135275027),(98,136901614182452),(99,500914421643819640010615308132436888911916),(100,136903559741526),(102,38388006751547119590703126),(103,11437445226701668032534),(104,8194885793540530675556662273974297),(105,89464680079549716725309476),(106,38385793119740276307656724),(107,14429610036),(111,138555176222816),(115,1966243),(116,84122639949876),(117,10000425012),(118,10268876852),(119,84122639835188),(120,10000310324),(121,14295408692),(122,107764019208325),(125,1265541735216627734),(129,2398355975300804952081),(130,12953559092),(131,945856537129287827),(133,1116993323170717828),(136,131951194325124),(144,7748766872050630666602952947908646),(149,131956496638158),(156,8377333391694153308158770339282963),(160,1126020866947776659),(161,1139516821147631763),(162,116554742816852),(164,8892267496716786589841),(166,7674638250120938897544),(168,66800826099900788803485832),(169,1139511872137003060),(171,16712081601),(174,1139533865390080096),(176,8301732974134400450693),(177,3579060210200169848857),(185,136902151184436),(196,11363433067675876753413),(198,1013423728363749521),(203,421971238626495623837783361260723659489286),(204,16175087821),(205,26643054691),(207,1013430322749120654),(208,1107986675685154966),(209,2072739),(214,1315075283132653572),(215,1315079681447600132),(216,95119098552372),(219,4169401060404111065105),(220,11342749748),(222,101166680678452),(223,11611185204),(224,139104932773984),(225,11074052148),(226,4611978784842451255318),(232,3568538477255042852988783921808678113652244500),(234,2576175536713327784476384212525102),(242,4237311749177297981555786200275051154778791982),(243,16711483432),(244,623994323171112632275012427829),(245,6916616149398299423720199720386615),(246,1035923583082487942),(247,1035927981531652230),(250,137451907014708),(257,1032479776197290041062290268238),(258,932333093527847048),(260,16711688304),(269,18611342099260499994968268333807779889),(270,846777896961876020),(272,1720444884026351671),(275,7121298999747529801873),(276,102266259734690),(278,96725429056282854917668884),(279,114859759342597481028755488),(284,136902083354688),(288,609123930094064860912965263496),(291,140752589643984),(294,14094708658021262041135),(295,1121499673590276148),(298,1052364497245899770231578312751),(299,14093884496541143916583),(300,17614096571487847502513097820594167829),(301,4828281494279376103629624057510669823911395353),(302,1153060607593136290),(304,105016045478050),(305,1121500773102043188),(307,1035932929870848134),(311,12013690932),(312,8892262993116286804134),(314,106115288473652),(320,12684992564),(321,846777896962129972),(327,277330607695589446404865884176),(332,828760198978109492),(351,9076653869361651695668),(352,12282388532),(353,12550823988),(354,846777896961998900),(356,51513264173823492832552645276297535510),(358,8707709976289488437393),(359,8264825944947502260245),(361,11363757328498919055401),(364,37782326446705681499455508),(366,136901614297140),(367,103916265316404),(368,1017911383931650100),(369,846774597487591476),(370,846777896022474804),(371,846764700742025268),(372,106115288604724),(373,101717107744820),(376,136901412266038),(377,131956026753228),(378,21104030014087648528573044235503476758),(381,9445746396615620690065),(382,21104029996755581542489947193884352537),(383,1012754948353597334298070089753),(388,3925084980185476497832361012339828235668865028),(390,855785096552431766),(394,2892073),(396,106115288719412),(397,824251650474549300),(398,12685107252),(399,9150418326557834805301),(402,16980090932),(404,1153060609606778932),(405,846777897297674292),(406,1121499673590530100),(407,9076626847211917049908),(408,103915527094324),(409,140754199961652),(410,136354543149262),(411,860288145014530189),(414,846777894210412596),(415,589390163537062173694906462883213234929689),(416,828760199582089268),(418,100615582687284),(421,6287854018300656283510748028903446),(422,1000352270494138392211066626080),(423,126035017979635242799349786),(424,309514329408655926586499080214),(425,9076626847213594787892),(426,9335178530960543686844),(427,1130507972356915350),(428,6004187518583481351833409825325064),(429,828760197904244788),(430,1022420481855488052),(431,9445872514449899380905),(440,1022418281489924148),(442,37480611392548597437677612),(443,21103766337811040899765554716277588012),(444,1153027619828285585),(445,132506655056079),(446,1117010918040322100),(447,869299743725207604),(448,1153060609002692777),(449,869295895099056180),(450,614076294861622585172696399924),(451,1153054011261837488),(453,77380587498732847335899188),(455,7859141735599918301236),(456,101167352094772),(457,9187347846801478811700),(459,11806208974137992618001),(461,101167016222772),(463,9335174030110164844597),(469,15167692852),(470,131951395651636),(471,1139543209829433506),(472,4612122914324513988633),(477,1842008532686258180),(479,15089945617330784911409),(480,1139540463332327612),(481,828762947757178932),(482,139104395993140),(486,77380144821913825171677346),(496,136899399000088),(497,140754468642868),(498,887303695867617333),(499,32039670540121858879045636),(500,27381252195),(501,887298196832829572),(502,896305396087570564),(503,950348591616016516),(504,124804368744580),(506,136903559749656),(507,178125984538628),(509,968374536742650001),(515,1468220762757849094),(516,9076622339214444511284),(517,981902929958592674),(518,1139548160853286964),(520,118210453495962),(521,8523251547150365147188),(522,1108012516356276359),(523,72846562344937013604958260),(525,684629065969598488),(526,103366442246196),(529,117661972045908),(530,103366375317556),(531,1112492474402766900),(532,15053020595190753755202),(533,6789185535631103828020),(534,923326993851793540),(535,139100570148916),(536,7121289979352054923316),(537,932334193106534532),(538,9482766002593492795444),(539,609136019573626447386241253544),(540,986377388634980484),(541,633901773896446660992952451232),(542,132506319167540),(545,6936804515419081547828),(547,9335065899184054960180),(551,7785350241959946649652),(554,7121303501146657292340),(555,132506654711860),(556,841892317138354110433968857093),(557,1843284),(558,14227914836),(560,16980222097),(562,10330424401798520537095),(563,9187442420738211446838),(564,9445818463007295275182),(566,15503491205),(567,2341937569817591202135650259245628383423595000802405007413),(575,16175128781),(577,1153054009650970799),(579,9335137992517053178016),(580,932349587208978577),(582,1080987620258488526),(583,140753663271088),(585,824253300681654417),(587,8892253978219376681096),(597,4685721949276617124916390436012182),(598,11363464594522804396052),(600,940937193163656648726876831748),(601,139104865665236),(602,137454054760658),(608,963870935705747542),(610,77380587498746593379098772),(612,51180409903909925591156190826975641625),(614,3456788386828252150479121295461361217783930884),(625,423362444859551358171797712932289337016340),(627,1153060609002602684),(639,504463086280081412),(641,986405429000274068),(648,1135030266232471759),(656,38085074459999492914118722),(657,2555863416549102262868704546619458),(662,2535563671855448907461402672087084),(666,27112816739),(672,138004548583588),(676,1387141674538803220),(677,886463599641382996314285588558),(681,8194885799887723414043628885344281),(687,16644833367),(694,3763487110841554223108),(695,1135039063399170220),(697,8892344059559383851170),(701,1639371844329504812),(708,15167946885),(717,1400670067352027156),(719,314470321470415540720478142508),(721,9335174018562809733270),(726,131957436113102),(727,1000352270494106844472881258528),(728,131957436039342),(729,105015844151461),(731,16107708528),(732,9335043388883439091857),(744,139104395829441),(745,74356981655105213906043030),(746,77378373754329416970027168),(747,115154243070420634778779670),(752,11437553313092724973609),(754,1878068121400131634),(767,136905774579798),(773,139104060399804),(791,32040297760945562395926534),(793,7674566190327542120583),(794,1139531664286138537),(802,309519165997544756919495245870),(807,18135842811238431282331656),(811,1711436586065436741),(821,932341890627543176),(822,15237402456538739040278),(823,1769950938648330244),(825,38388006873149807557795872),(827,3137857),(828,1823994134176776196),(829,10330424401798990340103),(832,15385147558008749203476),(833,990898033511268492),(834,277330607474187983474303238160),(836,10330415394599735599109),(837,3547445),(838,7674638263316085088398),(839,26296424243129542303227924),(840,1769972931565568044),(842,9445872513350387859624),(843,3318025),(846,3219739),(847,3350799),(849,3481873),(850,3547409),(851,124825649438156246720233486),(853,10330568516986596392967),(854,3318039),(857,1873533183275270176),(859,3514649),(860,3547417),(861,2629943),(863,11806488200064071442464),(864,8855513612460160712849),(866,3350817),(868,1085469776657268881),(869,3252517),(873,8892267487368991350926),(874,9076879075184429351078),(876,3547433),(877,14352044320389790793794),(878,14499618272979467206722),(879,8296352310013454361379438493581316),(880,14794766178158820032578),(881,3449113),(882,1842030525603495980),(883,14942340130748496445506),(889,1445708812874547232),(890,2629913),(893,869296994543485073),(894,1012719580152844817852717539348),(896,3137847),(899,3547447),(902,10805051408),(905,80273342496894),(911,3547457),(912,56494725384528361937416607972364173316),(913,1265559329550417942),(915,3252551),(916,140754468700365),(917,3318085),(918,3252585),(920,1022575348450727482348416679942),(923,963850593599782998),(924,1035947774888738918),(925,519972560624350932325441728745117017653292),(926,684627416702812184),(927,1008886589873487968),(934,89464680084040120937947153),(936,14020088513050473570349),(939,14094442945647139602479),(940,77380587593311189632041120),(942,119688268305299409180672066),(943,141304224686144),(944,37783101318059662709923844),(947,26297272838396777641328665),(949,3514721),(950,876630),(953,136354073264332),(954,762659318920820336917485920260),(955,3383655),(957,314473646274736963220564008998),(958,3481959),(959,115464222261428487545389103),(960,13245334262553636167702),(961,1108018014988132550),(967,450656118093146690296769593397),(968,16912449623),(972,3023157),(973,3481969),(974,102770058275970783923052564),(976,1860053722890649650),(977,279807093712985176152765308945),(978,6896281736338326593711902633959430),(979,1139516821281816738),(984,27808430103891370167140360),(989,1724914395571945504),(990,15384967400829514850324),(993,96718751551107551914565649),(997,633901772789642016570379354272),(998,7674638261117061832837),(999,4612100396326377136148),(1004,1335320),(1006,11363577191111498047513),(1007,105559626539072),(1009,14647012062339038109700),(1013,8892267488468502978696),(1018,11806425167262682431505),(1020,10330559516384881221654),(1021,119860593467557),(1026,2398355975300804935697),(1028,7121289990348714803263),(1032,25692699239116721896062996),(1033,10330469437794794242065),(1036,960734560909759639418044620804),(1044,17614360247766570382570033666983141396),(1045,4612100396326712680473),(1047,132506654990502),(1049,1265632997030903828),(1052,15503909030),(1058,596749969941091719748711989381),(1063,12885590080),(1071,140752589652113),(1073,123314603042287727034376258),(1075,500954135271504611083693451522241779335200),(1077,104466155307150),(1078,130568674500338610961113136),(1079,11806425149670160670752),(1081,136349240836228),(1082,1117001570380013670),(1083,16980336855),(1084,15101231188),(1089,9335034403677772824780),(1097,981902380337037398),(1104,89464680084040121072164881),(1117,15385147574503235821645),(1119,990895282853200005),(1128,13023815693936053395461),(1129,14021056788617746849869),(1130,8892109854234201129096),(1132,11363577188362450542617),(1133,3383639),(1134,3383607),(1135,18740379517029239962648584),(1136,18740379584583234373206036),(1137,25691961310803128658108438),(1138,3416445),(1140,16711139424),(1141,1116998822943662096),(1142,131401304367238),(1143,968380035106267314),(1144,10330559509787341668357),(1145,56497869158019043824780075127055523860),(1146,1153060609606951132),(1147,1139528367697477686),(1148,314473646385417427662821318697),(1149,1396149973036736534),(1151,3383679),(1153,309521886228302930912586989648),(1154,11806479192865823432752),(1157,106115691282594),(1159,786456),(1160,136350247157824),(1161,1032276),(1162,968378385771675814),(1163,26297272838395678129823769),(1164,314468810091717037656616845356),(1165,11806425149670160539665),(1167,3416405),(1172,968380035039117478),(1174,3449173),(1175,38385793097219529056239648),(1179,25994340335139282386731012),(1180,1153060609002799292),(1183,262470492037476332793191841836),(1185,968383332164452484),(1189,1396149973036507155),(1191,3416373),(1192,29319845686869884097708052),(1193,112710680453255),(1194,25692699239112873404039188),(1195,1253462),(1196,29319845709414273399390228),(1197,118207298977924),(1198,14942245541958624911366),(1199,3514709),(1201,8117414164280642846865),(1203,1153060607593250925),(1206,1819512527466643500),(1210,314474553079777614144353992736),(1211,968375085894385718),(1213,1153054011194450085),(1214,1153027619828342946),(1215,1391681012522254396),(1216,63140905975325053953319051983017426990),(1218,136901412257846),(1219,1121531563320549560),(1221,106115690905654),(1222,38388006873149807692054560),(1224,6936754982421592703121),(1228,111225861386506744732450857),(1229,1711498158918287452),(1230,106115557081250),(1233,3449129),(1239,1711436584052072507),(1240,936836693155217543),(1241,12987070831176427241489),(1242,1396149973036736550),(1243,58337681405932864185581713),(1244,139100905914530),(1245,7637821338010592051336),(1247,609124836788429574634028155030),(1248,58337607600936672474448032),(1250,891410524169037516248774516777),(1253,38387305766268418042265644),(1255,117657945514008),(1257,120409275236494),(1258,1153054008711512226),(1259,9187302802008508219542),(1260,118211594469559),(1262,9076626847213795401751),(1263,1531278304836354068),(1265,1711437685778513980),(1267,16710983776),(1268,9445818439365111021713),(1270,37783433354950489835978772),(1271,1126004373065261234),(1273,12544200349122673680409),(1274,136903559659604),(1276,76472675441738631538278548),(1277,1445724208050831420),(1280,16711139412),(1281,136895707930708),(1282,14020088513050473668653),(1283,1153060609606951100),(1284,1153027619828400290),(1286,68310359903299754909147156),(1287,7674638256168252833927),(1288,1035945576267300947),(1290,1787965337157812228),(1293,936845490254913669),(1294,11437445242095434915881),(1295,11806488200064608370720),(1296,104466155307158),(1297,51344007512730298545539453113579569196),(1298,106390084249001693230407705),(1301,10330613552982870114321),(1302,277331515939624790701357154348),(1303,1085473623806976135),(1304,1531305793096949828),(1306,15975348768584749072392),(1308,515039277629059442638784151688),(1309,63474551769304308966083993069517905969),(1310,11363577185613537116185),(1312,7121240438656440869006),(1313,1783483730447679532),(1314,127008761110663),(1315,15200680126069894455316),(1316,12544348973408069525572),(1317,14610298737421724516418),(1318,6494033124651959435400),(1322,279807698175895011507852148768),(1323,626470504780333200254396809376),(1324,1157562001888608368),(1327,2531609),(1329,101166882300037),(1330,11363577184513824161817),(1332,855780147676315798),(1334,1139548159443697837),(1335,7121240438657111957646),(1336,12987016787981436035104),(1338,828762948495474838),(1339,15503646772),(1341,1751936540138848260),(1342,104464343285907),(1343,1878051627853299732),(1344,136905304703062),(1345,3481897),(1346,16913186940),(1347,72846082459336082153635976),(1348,12544348973407935283220),(1349,8855301943827497287845),(1350,130855776862353),(1351,6494006103054195196039),(1355,27808430166941764950343700),(1357,1720444885033402430),(1358,3137817),(1360,12987070831176964505632),(1362,940872212773663052359887339564),(1364,10330559509787811454981),(1365,1711436584052031547),(1366,1117007068609527953),(1367,136353871487108),(1368,1720444884831576111),(1370,130857387704535),(1371,11806488233050628382752),(1374,1391626030229389320),(1376,8892262985418631422092),(1378,1139515171947372722),(1379,14905446628855839596585),(1381,1711471770773463132),(1382,12987016787981905371153),(1383,4686022490505305563183),(1384,139104865722574),(1385,9335115471767049961634),(1387,136355616866513),(1388,7674638256168252850309),(1389,1153060609002537147),(1394,14942434715138039316546),(1395,14610393321811267387458),(1398,1085473625552068770),(1402,38385793119740276307787798),(1403,1715907196182986784),(1408,8892267488468502978700),(1413,3456759802610970293228846808983953707041439748),(1414,11806208974138261053457),(1415,13208945174268498165798),(1416,14020088513050138124341),(1417,138555311210687),(1420,1153054009718317232),(1422,7010550965915685666961),(1424,16577495204),(1427,15839584420),(1430,6457112614906776092808),(1432,1139547611433148600),(1434,13577600837514064396392),(1436,1035925232349929606),(1437,12617964804669589348377),(1438,1387141674270367764),(1440,10330613566177009647636),(1441,1837528577592639554),(1446,932349588215693462),(1448,15973802199),(1451,67),(1452,36875853429412795251048468),(1457,93091900179186579986096153),(1459,1108003719927611527),(1460,139104396001444),(1462,58337607600936672474448025),(1463,1153060607593439420),(1465,1153054010859290784),(1466,136348636086288),(1468,14905446628856175190060),(1470,130857387614374),(1472,93696436884977388666396697),(1473,1135039063399170237),(1474,15680241429891399680048),(1475,111225344864159681416273961),(1484,7932955736241568268438),(1487,123314344747336099095494722),(1498,2576128490155799620174094440783916),(1502,7121217920658975178902),(1506,68310360011387797246804053),(1508,1108003719927611415),(1520,136902083264576),(1521,1153060606586691772),(1522,1540278906014343187),(1524,1396163716931960851),(1525,15385147574503101579341),(1526,732948758678933967724783665156),(1528,61147003104704681136571173945312116802),(1529,14020088513049064382509),(1531,314468809722782156182425813036),(1535,210469454010749894714980565017),(1536,1315111018065862660),(1543,1022632168259496368033604354070),(1548,136349844816004),(1551,11437373172956055117849),(1554,11437445230550093045801),(1555,14093884498193834369086),(1559,136902083346496),(1560,15089914069593136472110),(1561,2150190453584401461496005454520324),(1562,4612122914324849532953),(1563,11806353092076257017881),(1564,1319612968828518444),(1569,314474553079777614144354091056),(1571,1396149973305188390),(1575,56494056015493839418056447216622551044),(1577,15089828501747556081668),(1582,10330613552982870097937),(1583,95669055668379),(1584,14905541226988472623148),(1585,13208422760010325221414),(1586,1117023562760503398),(1591,14093884496544365289527),(1592,77378373745322217581068448),(1598,222656205463556),(1601,227056332455986),(1602,11363487112520941248532),(1603,262469585601321000657746305049),(1604,139104395755684),(1605,1216014784571498502),(1609,71635976111166526131118240),(1610,108202919607636518030991401),(1612,98530332310453589293457414),(1613,1639371844329504829),(1620,136351724003460),(1621,7231862348606625349765),(1624,14905446628856040955950),(1628,1040445877025013896),(1636,105015642783906),(1643,111225344837137533896097839),(1644,1121528813467394217),(1645,855785096552456327),(1649,1008906931979452512),(1650,15089819494548301324294),(1651,3911115110478942609412),(1653,828762948495548566),(1656,6752292051881731293334),(1669,101717107875892),(1672,1117016417277452433),(1677,1116971878934913049),(1678,74961075454363176883257360),(1683,770030744179842629739735072788),(1687,309514329408786528776199782420),(1688,104464343261326),(1689,9298240001318218866852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6407b81831699 0x139615b89b505ee 0x36407284c510f9 0x162c44984e509c6) (w 0x190c31f861b04ba 0x73c0b988030992 0xce440f83bd08ce 0xe343288007111e)) (q (w 0x132607289f4898b 0x12f402344e382e6 0x15842cb854d0bbe 0x1c447839f112a) (w 0x1bfc48f83f3103e 0x21f2274c7030efa 0x13c428684eb897e 0x73c0b9889b09d2))) (q (q (w 0xce440f83bd08ce 0x138c1f98007111e 0x1332274c6ff123e 0x7ec0fe827f00c6) (w 0xb6c37b8a8309db 0xd8444d83a5032e 0x3e44da88651122 0x73c27482f701fa)) (q (w 0x138c1cf88950ac2 0xef42338173056e 0xce440f8007111e 0x8a4272889289df) (w 0x18fc2c6861b0c3a 0x200c2778be30c86 0x73c0b984e90ca2 0x1c4478339103e)))) (q (q (q (w 0x21f2272c3bd08ce 0x119c0b98a3d0a1a 0xff427544ef877a 0x138c27786f912be) (w 0xff627284f107e6 0x226c271c3a5032d 0x3e407e83fd09cb 0x224427489b505ee)) (q (w 0x73c0b982b710ca 0xce440f83bd08ce 0x13121fec007111e 0x13a61fe86ff129e) (w 0x13b21fec3fd0989 0x1bdc54182090ac2 0x3e407e819707fa 0x13a44da82f7074a))) (q (q (w 0xadc43288911136 0xef423381cf02e6 0x1c4478339103e 0x223427c82d887fb) (w 0xd2426d84dd10fa 0x9dc09280631616 0x15840fd81fd04fe 0x226443288910412)) (q (w 0x26d437b8a8307fa 0x1bc446e82f701f2 0x207c0e78173056e 0x119c003888f0672) (w 0x13944da4125877a 0x3f4092889110ca 0x1bc446e82f701f2 0xce440f81cf056e))))) (q (q (q (q (w 0xef42338007111e 0x384585412582e6 0x178427183a505ae 0x3e40e782b7136a) (w 0x119425841fd81fa 0x1c1448f88e50d6e 0x7f444d42d98dfe 0x223427c82d905ee)) (q (w 0x39451e81a909ba 0x219444884db10fa 0xb4c003888f039e 0x22640928339103e) (w 0x119c0b982b707fa 0x3840c44125877a 0x2e0c649856e8313 0x17a4590853d08a6))) (q (q (w 0x184c3bd83990306 0x6940e781250c46 0x17fc2cb85610b6a 0x13320fec007111e) (w 0x6a40d389b5074a 0x73c1cc877a85a7 0x1c44785970ac2 0xb6459a83d885b3)) (q (w 0x17641c6863d0aea 0x1c0c3be879b0a9a 0x7f444c865105a6 0x22442f385ff0b2e) (w 0x15840e7812510ca 0x240a0fec007111e 0x24fc431864509f6 0xe9428a851b0dca)))) (q (q (q (w 0x184c2cb877b159e 0x197444c888d1136 0x73c43288910ca2 0x1c4478561034e) (w 0x7f609281fd0c1e 0x7f4169c0091129 0xb4a0fec1251006 0x28f402342d39006)) (q (w 0x207c62e8a5f03fa 0x22341bc897d0fa2 0x494401860909ba 0x9ec49741fd8992) (w 0x234453842d983a6 0x19e428d8ae5173e 0x3e407e8cb11862 0x11c1a4c8e317fe))) (q (q (w 0xff638f803287b3 0x114e22e8031111d 0x246a232c4810919 0xdac0bb828b0172) (w 0xb0c18e82e28173 0x12060c28d3088cf 0x64c12f82690179 0xdc429f448d8662)) (q (w 0x11d423e8d1c8963 0x15e461c8c00898b 0x253c47280348993 0x13362db885a806b) (w 0x1e42271c13b0221 0x17b414c44e58062 0x1f544758a4c89d3 0x247c3ce44eb8446)))))) (q (q (q (q (q (w 0x1342dc44ed929e 0x1cc05a846b0142 0x11ae0c080870f9a 0x4ec4eb83951321) (w 0x200c23587370982 0xcec3f3446b8302 0x112c2bd4125824a 0xcee1b5862b1622)) (q (w 0x112e4478007112d 0x318a277c6550eb1 0x13ee381877b0efa 0x14060e783a10ef5) (w 0x3092285c0d909d1 0xb4a27dc1cf09f6 0x335a169c851024a 0x1dc44b452f84ee))) (q (q (w 0x136445284d10a73 0x31922a6c4db0a8f 0x11ca2a7c1c7039e 0x121417940a98152) (w 0x7cc61982d68aab 0x155e0df82e285af 0x29a2acc80911f5 0x1ee43a840a78236)) (q (w 0x184c3458a230237 0x15a632686948ab7 0x57a0f3c1e71049 0x122b5c08701e2) (w 0xe44664400581ca 0x11040718ce68ae3 0xb8a25cc4b90976 0x80c272457d9462)))) (q (q (q (w 0x160630e81f48407 0x163e32983250c85 0x16463b980070e71 0x237447f82571369) (w 0x19e42d74257874e 0x87443945938d12 0x203c6758331083a 0x8766858cdb0582)) (q (w 0x87465480f10635 0x78c1dc8b98843b 0x23fc090411f823e 0x79a090c5970eee) (w 0x3f453d431b884a 0x13e422e442581f2 0x11762a28007118e 0x166644580311135))) (q (q (w 0x1096212868b1031 0x2d5c295800f0ede 0x3324188400f81ca 0xcac12781bf0982) (w 0xb7430088030582 0x48436745a5864a 0x34e1d0856101a6 0x106420f85a90151)) (q (w 0x186c11483f91106 0x19345038adb09ce 0x6940df80d3112a 0x2a600384531006) (w 0x193429e85ef0c79 0xfe619280d38afe 0x287c1ac81270f01 0x140438a86cf18c6))))) (q (q (q (q (w 0x158414385970242 0x1f9c003888f112a 0x4860f883a112ae 0x34c273897b07c9) (w 0x7c41b0864d000e 0x384031864e81a7 0x21f4286839e81c3 0x255c0f887e701ca)) (q (w 0x13dc1fb895486b3 0xaec06184a70e56 0x17c07085930b5e 0x253c38b895f0c9e) (w 0xb6c37c86b7025a 0x2244023889b02f6 0x1f9c26e888d10ca 0x3861ac80d312ae))) (q (q (w 0x7dc0f98b0f0b9d 0x13b43d8841f0ef2 0xfcc261853310fa 0x15a42a1853d09e2) (w 0xd6407081a50afe 0x1934003888f01a6 0x7c426e888d02f6 0xfe4069c9570fce)) (q (w 0x226c19280a881c3 0xccc41f81cf0a9a 0x1c447864d01a6 0x6e40f340a981c2) (w 0x2da43fd853a81a7 0x19342f7861b06be 0x81c59840e18afe 0x322429d8b190bd2)))) (q (q (q (w 0x15fc3268451089a 0xe04282889283e7 0x193407088f503e6 0x16d416980a903ce) (w 0x109c0a7843a8153 0x179c300883f03fa 0x19444ab87e70c1e 0x3860928803071a)) (q (w 0xe3407081830f95 0x38609286511006 0x149c5c383fd0f3d 0x165c0bd856109ee) (w 0x247c37188f2829f 0x11dc01987170e32 0x3940a78a5508f2 0x226c2cb80470b4a))) (q (q (w 0x223c2b088651122 0x22540f38287000e 0x255c3f3817b0152 0x32606480e110a2) (w 0x20fc0e781211135 0x79c07088510192 0x3260548007111e 0x54c1ae84210a7d)) (q (w 0xc9406480c50372 0x219444883d88243 0x48415b82d90742 0x1f9c26e888d02f6) (w 0x2254070885112ae 0x226c003888f0152 0xb641d08348829f 0xc420a9c17b056e))))))) (q (q (q (q (q (q (w 0x1304088846b0196 0x9cc3e88a6319b6 0xf1c1e5891b0732 0x20fc193860102f6) (w 0x214426e888d029e 0x2a444a80c901c2 0x28e2065c9570fce 0x13424280a310d6)) (q (w 0x180412081d70c6a 0x6e60c0807f064e 0x7ce0da829f0425 0x1fc0f98cc90371) (w 0x11245c241b9864e 0x2e7c53889590ed2 0xe8c618851b0066 0x1f4423e828b0fea))) (q (q (w 0x165c40180cb0372 0x20fc02380e502f6 0x214426e888d029e 0x32444d812101c2) (w 0x255c3f380a9112a 0x22444328007111e 0x24dc27880c28153 0x3dc01e84590b46)) (q (w 0x247c37187f90266 0x2a438b8719129e 0x53c41f804701ca 0x219426e888d02f6) (w 0x48407088510192 0x79a054c9570fce 0x70c21840c98426 0x9bc16240cb81de)))) (q (q (q (w 0x17dc16240e181d2 0x44e089840881d3 0x1ba090ca4909c9 0x173429d406f821a) (w 0x4441f58b6d07b6 0x61c03781bf08aa 0x10c40ce827501d2 0x1be065827501c2)) (q (w 0x1ba065c547110d 0x22a2037c0ed020a 0x83c0f340e18cba 0x43607882e281d3) (w 0xf2c1ce827d0dc9 0x53e35f8c31078e 0x5c40b6809b1831 0x4541cd873c830f))) (q (q (w 0xd04664419d8232 0x10aa0dcc2c10092 0x4d401484e90812 0x1f64175817501de) (w 0x1cfa077c10f0246 0x4d422781b9020e 0x48c3ec82eb01da 0x7de300832e83e7)) (q (w 0x43c26f817503e5 0xbac03e41f381de 0x6e4083801880fb 0x3b409a844f00fa) (w 0xbac0ba81f302fa 0x3bc08781230fb2 0x51c24a863280fb 0x12c0c681690026))))) (q (q (q (q (w 0x17ac2f384b50616 0x5840aa40ef8136 0x1f4a087c087067a 0x1fa209ac7c902f6) (w 0x2a3a0a3c17702fa 0x22439f832d0b66 0xedc07880eb0662 0x7dc18983531992)) (q (w 0x201c452860104c6 0x15c413141558582 0x5ec0b0c7d90fe6 0x51c09a817502aa) (w 0x2cb4187415580fa 0x21c66483310052 0xa61a082c50532 0x1fcc20d873d0c02))) (q (q (w 0xa20b4c2c10fb2 0x2294671860101e2 0x4540b4817b100e 0x51c09a81550232) (w 0xa603e81750582 0x556050849b15b1 0x97c0aa84dd1951 0x18041cd8ca882d3)) (q (w 0xb041dc8169061e 0x43e078810e82d3 0x17ec4418b13086d 0xfc4003860119b2) (w 0x4441f7842d0866 0xcc40878ca90872 0x46408e82c1071e 0x1374407410f822a)))) (q (q (q (w 0xa40ba8169021e 0x1f4160819c821f 0x4541cd801882d3 0x43c0b481770232) (w 0x6842b840198582 0x5dc3ea860104c6 0x6403e81610032 0x2a2c19b80b4821f)) (q (w 0x444025805103ba 0x3ac0788175077a 0xd4c4c38331065a 0x98c0fb81a10626) (w 0x6401482c10c02 0x1b4c2494161821e 0x127c407809b02d3 0x2c040458772833b))) (q (q (w 0x179c2f581ed096a 0x104c186818d043a 0x6e60ce849f057e 0xcc40de841d10e5) (w 0x6e40dec3b91992 0x6f20cec80f033a 0x55443941b9901e 0x17ac0f68b39020e)) (q (w 0xafc209830d043a 0x41e0ce83ad0372 0x124077848d084d 0x34442b882bf061a) (w 0x203c083809b033e 0xa400c810f02c2 0x1f43f9401982ea 0x16e2014c01905ba)))))) (q (q (q (q (q (w 0x134c3ea84b301e6 0xa40bb801905ba 0xd52077c21f0a12 0x78c17983570b16) (w 0x3cc28189f9169a 0x46428483250966 0xbc27140f39992 0xeb4223838502b2)) (q (w 0x33c2017c509064a 0xbc08c80f3023e 0xfb44ec402f8582 0x3444180170026) (w 0x17c430d858507c6 0x10342c78653090e 0x5d41de80ef005e 0x6416e8d0b00fa))) (q (q (w 0x6416e880f0a12 0x59419a815a805f 0x22415386d31582 0x127c1dc8cc90662) (w 0x15ac654818680fb 0x52419840ef80fa 0x21ac42240f3893e 0xcd40c680a31952)) (q (w 0x3ac0ac4107893e 0x41c077410f8276 0x1f63ea807d01e6 0x3be0b7830102d5) (w 0xb74014817700f9 0xb7440781750032 0x1d4219407d8032 0x4ec0a580b71362)))) (q (q (q (w 0x126c05182fb01de 0x2dc0958530816f 0x198c07381750936 0xbc00c82dd00fa) (w 0x6416e87d5077a 0x5ec452802902ee 0x6600c82dd0052 0x22ca014c49908c9)) (q (w 0xb2c0a1402f800e 0x2de08e84c080fb 0xeba073c1470269 0x62c51740ef8346) (w 0x41e0c0895281e7 0x139205dc0bb09c9 0x6844df41359176 0x51e2b0852e8287))) (q (q (w 0x29ba0a4c5671459 0xdac01a414b8306 0x5562b384c8806b 0x11620acc6130efd) (w 0xa740f3416181c6 0x5ae14f81e682cb 0x79a0b7c2a103cd 0x6c40f341878366)) (q (w 0x67614881e6831b 0x79a0cfc2a903cd 0xc9c0f341a18556 0x6c619c81e68347) (w 0x79a0d9c32103cd 0xab40f341b985d2 0x7ce14a81e6837b 0x79a0fbc29303cd))))) (q (q (q (q (w 0x1fc0f3407b80f6 0x1ce03981e680ff 0x79a034c06903cd 0x342c0f3407180e2) (w 0x75e0eb81e683fb 0x79a0ecc1d903cd 0x7840f341db83b6 0x77e0ef81e683c3)) (q (w 0x79a0dac1b503cd 0x1e40f341bb8376 0x7760ee81e680f3 0x79a062c0c503cd) (w 0x8440f342078416 0x79e10681e68417 0xd0a0f6c1f103d9 0x7c4159420d83e2))) (q (q (w 0x8460f882b0841f 0x1cea0f8c1f1063d 0x34c29f42138ace 0x9060eb899c843b) (w 0xecc4bb830d07ae 0x9d617681b3023a 0xa2e0d081b307bd 0xa4630081a30c1d)) (q (w 0x137439f85190e25 0x2a8422080528527 0x1d6c3b781211676 0x96c06e80e30e9e) (w 0x144c25181c51a5e 0x21ca029c17b0202 0x256c39b41218526 0x2ac434241218242)))) (q (q (q (w 0x6f40c98a868527 0x10642674193810e 0x2abc2a1853d0bd2 0x22aa14ac54307fe) (w 0x8a214ec8b9000e 0x24e20b7c16f03e6 0x26c0f641f38ebe 0xa862a6887e853f)) (q (w 0x482154c7bb0c95 0x5c409d813d014a 0x165c2ad40a582da 0xab606983c28557) (w 0x132a158c3670a91 0x2de462342b388c6 0x229213ec27d158e 0x168454d42bf89c2))) (q (q (w 0x2af416d42c58746 0x101439186aa8597 0x61c0f340ff81fe 0x8a40c680c8830f) (w 0x482025c1d90096 0x360068013002e 0x81a009c1950ba9 0x28414f40178096)) (q (w 0x2240b582488097 0x6d429e418d836a 0x90c06441d98b1a 0xefc214423d847a) (w 0x22c04f82f28487 0x3204fca0f017a 0xaf41a7429f8146 0x1a7434881370c2e)))))))) (q (q (q (q (q (q (q (w 0x48209bc28d0dde 0x2e00a800b0022 0x32aa008c58d0319 0x17dc2be401587fe) (w 0x6362a1853d07e6 0x67c50d809f12b5 0xa342488554851b 0x89e0cf8226851b)) (q (w 0x1fc11382410415 0x1fa2105c1b3033e 0x6ec2364241857e 0xafe3c78840857b) (w 0x2fa169c2c30505 0xb660c0808902d6 0x2d9a174cacd0fa1 0x44600581111286))) (q (q (w 0x110a140c2810aad 0x1d400a42f3875a 0x41417940158386 0xbee02881ec80eb) (w 0x2d02180c3671555 0x2d5c33c895d01f2 0xc2e06981e681f3 0xc4e03c81bb0191)) (q (w 0x60424b829f0179 0x3218fc1bd053f 0x6f424b829f0916 0x67408e81428643) (w 0xf045b4432782ca 0x2c1ca83fa865b 0x122c05181688667 0x5a60058181023a)))) (q (q (q (w 0x146c294814f173d 0xcde63e84bc829f 0x60c1c68a2114ad 0xae402c43398016) (w 0xcf626b87f280b3 0x8c673434189aa 0xd0e4a787bd05b6 0xd2638f868b0459)) (q (w 0x1adc4a7871d03a1 0x1aec00241d18d62 0xc82002c3a1078e 0x5f43ea807b10ee) (w 0x255c3f9407b82ea 0xc862f9864082fb 0x1ee0bd807b0fe5 0xa7e5ba829f0fa9))) (q (q (w 0x1c5c1e58b0d04e6 0x2e7c49f8c310686 0x21c445c84f709e6 0x21dc28d8ad701ca) (w 0x30c41a186b2869f 0xd4e27b84f3173e 0x9e414f43558a36 0x76213ccad704e6)) (q (w 0x15fc3208ad30bde 0x766125800b1372 0x24fa002c00501a9 0xa7e27b84f30a36) (w 0x2b5c5ba831f0fa9 0x1ec1ce834e863f 0x22e41aa83411192 0x394464807b10e2))))) (q (q (q (q (w 0x1ee27881d90682 0x7661b18369053d 0xf2438d85271709 0x15d40ec827b0b3a) (w 0xe8400283610c86 0x1643888b909e2 0x1e6c4dc89670b85 0x90c38d824b0b3a)) (q (w 0x146c293803306a6 0x13dc27984f100b2 0x17e45cc40338016 0x97439481d70ba6) (w 0x2c08e88770c0e 0xd0407280330732 0x232433480051092 0x14941de84f1098e))) (q (q (w 0x1ec46088711172 0x140bd833c800b 0xce065800589aa 0xcc00284c7008d) (w 0x231c27c80ca800b 0x1626a80050067 0x332411482c70621 0x135406540478016)) (q (w 0x9720ecc4f900f7 0x2d4441c826b0cd2 0x231c4578525077a 0x97600584f103b2) (w 0x21dc23f87830019 0x482135c40f0c06 0x41c047815b0276 0x6043b985850116)))) (q (q (q (w 0x32045c49d10ee 0x23e2bf847f0c16 0x231c12e826b115d 0x254353410783b2) (w 0x24fc630805f05ae 0x4cc409859f158e 0x1a7c3ee8c850d12 0x1c645cf894f0dc6)) (q (w 0x146c57287150e2e 0x22e400288c9029e 0x13dc279817b10e2 0x41c2a3888701ca) (w 0x42002c4d5067a 0x1bd41cb4011872a 0x6ec2c440959026 0x1426988a4820f))) (q (q (w 0x1e645f8400589aa 0x22c427c8880829f 0x324034826683b3 0xd840d28227040e) (w 0x1a60cf88d9147a 0x2cf4158836f127d 0x9761b784ac844f 0xf72133c4d50a8d)) (q (w 0x292135c183076a 0x1f4114427b9216 0x1e9c53640a18142 0x17cc16381d70452) (w 0xecc08e88ef061a 0x1fe20ebc00b0366 0x9a40b880f701f6 0x88207dc2b7038e)))))) (q (q (q (q (q (w 0x741b98133153a 0x236451e87750466 0x9a638786cd01ca 0x1f8c115801b04f5) (w 0x8843fc896d01ee 0x237447f86b704aa 0x9a437886f70df2 0x2c0c182b70b2e)) (q (w 0x16540a7826884ab 0x954457856516a2 0x146c5728ae70f12 0x22e4002885d0a4e) (w 0x230427b84f310e2 0x221c3f986230a52 0x53e26a88a504ce 0x13c40a781d71091))) (q (q (w 0x53e26a800510ba 0x2ad447185f51791 0x103c30185950c92 0x131416c80a083af) (w 0x1f545ba819f155a 0x2c0c1847508fa 0x956044827a8143 0x28f40c487e30695)) (q (w 0x1abc4a788dd11b2 0x2b9c5cf82ff0d62 0xadc27b85290a36 0x1fcc31188711172) (w 0x339c4ef4269910e 0x247c3bb8aa90a96 0x1e7c3cb87950d72 0x9ee2cb856117e2)))) (q (q (q (w 0x22bc5a884710b59 0x21c445c84c704f6 0xecc08e81711182 0x146c57387270306) (w 0x21c445c85270a52 0x39427b84f30c46 0x212442e88870fe6 0x2294133814f04d2)) (q (w 0x1dca0a7c4d5000a 0x21dc1d9811d0912 0x7cc0a742678322 0x135442e838d09e2) (w 0xcc26a88c9000a 0x2ed2002c4d5114a 0x60c13a403386de 0xe240c88962829f))) (q (q (w 0x16269800484d3 0xac0af83d10955 0x50a013c00b004e 0x2fc14b82a307aa) (w 0x21c0ca8531004e 0x1626b80048057 0x2abc04380731375 0x67c0c180a302e2)) (q (w 0x1dbc468842480e7 0x21e072852b12a2 0x9a4114890b1639 0xa3408b813b00fa) (w 0x21c0bc87d516ea 0x140c188770142 0x229400588c110e2 0x1f63f984d1110e))))) (q (q (q (q (w 0x1cc485807f09d5 0x21c0bc87d50146 0x21c400281830142 0x229426888871182) (w 0x2c03e8ad10fe6 0x21e08b84ce80fb 0x6cc3038327029d 0x1f603e80a19092)) (q (w 0x29c4007c8d1001d 0x50e28a8ae510c6 0x23fc1248575148d 0x242c61381b50112) (w 0x1f540cf83dd0732 0x1b944b6814302f2 0xec41b0836706de 0x2b3c2a3888701ca))) (q (q (w 0x21c445c8005115e 0x2c0c186131182 0x3e0078aa08287 0x2dd40cf82d918e1) (w 0x3c23a847d0faa 0x2c1d883610306 0x17d40b384ce801f 0x103c5ba8ab5016a)) (q (w 0xf7448586c10112 0x3c0bc87d5033e 0x134444383b106c2 0x19840c181430c06) (w 0x230403e88c7000a 0x3e00587f3114a 0x232203ec479127d 0x11a2007c0a1001e)))) (q (q (q (w 0x1dcc4858587070e 0x60c43b826b07ba 0xef43af838d0342 0x2d6005800f0ba2) (w 0xd420a1c97f1679 0x9c20a7c01b035a 0x317c01640fb81f6 0x1e40c3402d8016)) (q (w 0x2abc53e812080f3 0xb405381ef00f2 0x221c176851101f6 0x3dc0a78aae805b) (w 0x1dcc039802c80f3 0x60c0d0816d027e 0x2dd416c402d89a2 0x2a844d984750faa))) (q (q (w 0x242c47087e311a2 0x2b9421f802d0732 0x25b41b0887100f2 0x2b3c1b78a430d96) (w 0x184c0a18367115e 0x231c00288a51192 0x2c26888871172 0xb6408b8bbc805b)) (q (w 0x2dd424e8aad027e 0xb40bc87d5063e 0x3c0d088a50fe6 0xb60058183016a) (w 0x105405588ed16f9 0xdec00684af13a6 0x29fa039c6030306 0x192c26787bf0942))))))) (q (q (q (q (q (q (w 0x184c47081d701ee 0x292053c40f0c06 0x1b2c50d82d900f2 0x1cc521849d00fe) (w 0x22e40538399074e 0xdbc1b381830342 0x229446486130286 0x2c44388c7000a)) (q (w 0x24641d380a680e7 0x21c445c8073087e 0x184c0a1836f06ce 0x231c00288a51192) (w 0x12bc0434073910e 0x1f5418f849d155a 0x1344207807302f2 0x22943f9802d0c06))) (q (q (w 0x3e05a800f0342 0xb61b3836f1485 0x3c07284d1110d 0x166a007c0a10fe6) (w 0x103c26780430942 0x238445780f70c06 0x22e400283a102a6 0x394460817b10e2)) (q (w 0x1fcc2a388871192 0x10e452800f10ba 0x1dbc1a68a7115c9 0x1ce35b86b90e3a) (w 0x19c48f87651599 0x1ab408480030186 0x313a001c03d0d2e 0x1c5c4a7891f02c2)))) (q (q (q (w 0x1fe401e8003069a 0x3940bd80730266 0x14ac25285228007 0x247c3b784bb14e2) (w 0x313a033c6b10d72 0x1e63b288d1123e 0x1f5423a82d90925 0x16c03c8acd0a56)) (q (w 0x19c3fc8133007a 0x22e400284c7023a 0x2c072884910e2 0x10c2a388870006) (w 0x22e400284c71182 0x3c42e817b10e2 0xf9a001c8a50fe6 0x12fc29580230882))) (q (q (w 0x247c3b78a3d0976 0x39435886b9129e 0x11ec3798c36807b 0x1f8c5218a4b04f2) (w 0xc7c01e813300c2 0xda443b80fd0a36 0x35428a88e300b2 0x21c445c80050742)) (q (w 0x30d446380e502f6 0x2b9410d8552807b 0x14ac28a851b0882 0x1dbc11687dd097e) (w 0x1ae44a7891f0e3a 0x3940bd86b10d6e 0xd2457285528087 0x1d3c23d80af0e3e))))) (q (q (q (q (w 0x24dc03c80c30a56 0x1fe4099805d00c2 0x131c43b831f0086 0x5ec43888b9000a) (w 0x30d446380e50b6a 0x134444388c9007a 0x22943f9800310ba 0x1a344e04003801e)) (q (w 0x7c405184850296 0xe340c882670ee6 0x1f54230800b10ee 0x1444380e50042) (w 0x21742a388a51182 0x7b2007c7f30006 0x26c2d8892916a2 0x290414b82c70146))) (q (q (w 0x4741d983dd0df6 0x2c0c8837903e2 0x231c33083b106c2 0x39401087d5001e) (w 0x22944608005110e 0x1fcc001885d0a8e 0x2241368210801f 0x11cc1028171017a)) (q (w 0x1dcc20580a3090a 0x118443b800b0302 0x1fe409980f700b6 0x21c445c88c900e6) (w 0x1f5461a88c7077a 0x22940bd80e50042 0x221c00180051182 0x3e00787f30a8e)))) (q (q (q (w 0xf642481f10ab1 0x7c41d9811d0671 0x10e005818309de 0x1454220851b0291) (w 0x1dbc25f86270a56 0x1ac435c891f11ca 0x286c12a40598c26 0x16c24e82af017e)) (q (w 0x317409980f70faa 0x2c0c180e50ff2 0x16d4438800500b2 0xec41b788c901ca) (w 0x178c0c484fe80b3 0x239425d84bf0c4e 0x176072894f123e 0xe6439689c50401))) (q (q (w 0x49c0cb8a43051e 0xf407e85e107ae 0x21c445c884903e2 0x1b44208885d0fe6) (w 0x1fcc002805d0dfe 0x10c46386130b6a 0x4ec06081831192 0x127442e82af155a)) (q (w 0xd8402c81790faa 0x231c1d8836706de 0x229400780030086 0x21743f98547110e) (w 0x10e1c680ee807b 0x5a402ccad10115 0x25442487d50666 0xa5202ec8c901aa)))))) (q (q (q (q (q (w 0x178c2508a65034a 0x144a7891f0976 0x5a4424400581ca 0x290c3ea87e300b2) (w 0x1afc55487f918ba 0x21c445c87170d62 0xd8c1b483611192 0x5ec61a88c700ba)) (q (w 0x15fc002405d81ca 0xf461a88c700ba 0x1fcc0078547110e 0xe2698003114a) (w 0xc4c2a180f50add 0x8a2002c3ff0376 0x2c485400f8016 0x1760058a08807b))) (q (q (w 0xcc2030c00b1371 0x2c4ce40678016 0x1e600586fa80e7 0x102a043c00b15d9) (w 0x2c4db408b8016 0x29e0058ad28143 0x15ca057c00b1991 0x2c67840b58016)) (q (w 0x2fe0058492817b 0xdfa061c00b07f5 0x2c52040d58016 0x3ee005826081df) (w 0xf32084c00b0d91 0x2c4ea41178016 0x53e0058454824f 0x220a5c00b0295)))) (q (q (q (w 0x2c05240098016 0x54e005820a814b 0x5ba009c00b0025 0x2c00b415f8016) (w 0x5e0f881268017 0xa0b0c03d07b5 0x5940b0400389ae 0x21fa0b0c05d0306)) (q (w 0x8c3ba41679056 0xe26a80028047 0x25b425f865715c9 0x1a2c12b895f0f72) (w 0x184c5ab86f10df2 0x1f8c2eb898082d3 0x73c5ab82b70312 0x15842cb84fb074a))) (q (q (w 0x184c5678143005a 0x146c07e840682df 0x23743bb80cf192a 0xb4393816f0de2) (w 0x50c56785970ac2 0xafc42540cf8c26 0x30d445840fd907a 0x12c0b841439102)) (q (w 0x151c259404b860a 0x61e001816f918e 0x46a0c4c0030a71 0x321c1138bb50d16) (w 0x46e0728613159e 0x239447f879b08dd 0x184c35886af0d6a 0xac41d48c26832f))))) (q (q (q (q (w 0x1ee43d6868b11fe 0x1b84388861303ca 0x32a409e88be833f 0xf5c0b280bd001e) (w 0x6b61d981b300e6 0x67453a83131951 0x21240d6c1b3035a 0x22e4438811b036b)) (q (w 0xc44b88c909e2 0x221c0ca84f509fa 0x147c452885d0a9a 0x46e4648003112e) (w 0xadc643803316b1 0xce25180e50c26 0x21c4525819b036a 0x153444388c91172))) (q (q (w 0x65428f8003112e 0x225c2a6888709fa 0x229446484f10006 0x1c0454d41b58312) (w 0x46c0da41bb983e 0x23040c3885d0312 0x13d4065411b8fe6 0x28d208dc1870236)) (q (w 0x31c0bf879f00ca 0x85413b81cb0dfa 0x15840cf81970432 0x31e37086c30852) (w 0x5fc67381a90e99 0x1adc4af86fd097a 0x39437b86f91506 0x1b8436184290946)))) (q (q (q (w 0xaec0d48a14832f 0x18940cb82d505b6 0x20a428c8561018e 0x292c25180e501fe) (w 0x147c063c4fd09ea 0x22e4438854d110e 0x22bc4648003112e 0x9745fb40ff9182)) (q (w 0x7943dc868b0562 0x32e405541978c26 0x234298802b004e 0x4fc439802907fe) (w 0x5c405e816d0276 0x14dc5228605032a 0x4f400740278766 0xf5c1ff88bf01ea))) (q (q (w 0x1b5401383051952 0x18140ca853700e6 0xae45ac40278766 0x92c0cb86250c8a) (w 0x184c27888c1004e 0xc44b84a31192 0x292c0cd845d114a 0x13f443888b909ea)) (q (w 0x1514311854d110e 0x292c0cd80331092 0x151446488b910e2 0x13f4001889701ca) (w 0x147c2a6888709ea 0x3fc4648003112e 0x1fcc42e81870236 0x6ac3a986de804f))))))))) (q (q (q (q (q (q (q (q (w 0xaec6218c610686 0x1f7416a82db0486 0x128c072836b0556 0x1f52014c4290dce) (w 0x229407280b910be 0xae3f98887186a 0x90c10986771209 0x66c6308b590572)) (q (w 0x1b9c014802b0af2 0x128c27e84f50eba 0x21c42a6888701ca 0x198c30984f11172) (w 0x23241b583bd0c46 0x61c3f98003112e 0x232428f88c1004e 0x221a013c003112e))) (q (q (w 0x16740dd402b93e6 0xd9c28f8bf7176a 0x18c1dd403386de 0x1b540ef86ab03f2) (w 0x1e8430282bb05a2 0x2ac40cd82531092 0x10a410980330496 0xc04315893f1496)) (q (w 0x23fc3db85370a3e 0x1d144af86b90db2 0x27b425d85790e9e 0x153444380e50946) (w 0x225c3f988b910e2 0x184c46080270006 0x23645788c9030e 0x221c07284a313d9)))) (q (q (q (w 0x225c04685770a9a 0x230401387f30006 0x147446481870c26 0x2364648003112e) (w 0x1ecc496854d0055 0x32a2015c003112e 0x141c0b280bd000a 0x160d981ad07ae)) (q (w 0x1bf40ff80ad02fd 0x142b081470157 0x92c55882530d86 0x1b8421483991092) (w 0x147c61380330c8a 0x1ae436c88ff0f36 0x24443a787450e96 0x146425184bb114a))) (q (q (w 0x15dc2a6888701ca 0xc04315862706c2 0x1fcc45c88710056 0x23442e86130c46) (w 0xc44b8027030e 0x225c28e88c11192 0x278a002c8c90006 0x61c002836b0056)) (q (w 0x163f988c9004e 0xdac48b84030a41 0xacc673402789ca 0x1ac43a9812f003e) (w 0x39401b8035097a 0x20ac27a84fd0946 0x1cc1eb402b89ca 0x288404340338306))))) (q (q (q (q (w 0x32a01bc1830766 0x225c3f9884902c6 0xcd45b9408d8006 0x68432f80130906) (w 0xe6464340ad800a 0x21c42a68887015a 0x21243f988971172 0x244432f80170006)) (q (w 0x2174002808d114a 0xf5c56588c8802f 0x2ec4af87b70306 0x153444384e509f2) (w 0xc44b81a10366 0x5c1d980050fe6 0x32a453e408d90ba 0xabc0c58a1b155a))) (q (q (w 0x1ae462e87d5093a 0x221c07280bb0e9e 0xecc002808d0a9a 0x225c3f9885d002e) (w 0x120c3b9408d8006 0x4e32f8013091e 0x32a40978833117d 0x4f4032803701ee)) (q (w 0xabc04383cf0faa 0x126405a82470026 0x3941d9865f0516 0x1426c88870946) (w 0x24443f98003112e 0x217400b808d114a 0x2d0c11886e48027 0x18a41628ab70796)))) (q (q (q (w 0x239447f871d13c6 0x184c35886af0d6e 0x36c0228136802f 0x1a3c128894f11ca) (w 0xe8457a80850dfe 0xdac15b81011702 0x56437240378c26 0x1c741588b43046a)) (q (w 0x253c340803511fe 0xb2c35886af0d6e 0x1ac201ac36b025e 0x11607281330686) (w 0x2042042c36b03a1 0x4b4629801d003e 0x3941b58045010a 0x20ac27e84290946))) (q (q (w 0x91411f8540803b 0x4ec048815b0282 0x23545608aad0842 0x212405f8089054e) (w 0x20ac27880f70202 0x221c00e81770faa 0x229424c818509b2 0x5bc28e851f0a32)) (q (w 0x22e40018897000a 0x7e00987f310e2 0x21240578ca902d9 0xdc16c8193027e) (w 0x5dc3ea85b5063e 0xd402d851d003a 0x221c072851f003e 0x229424c818509b2)))))) (q (q (q (q (q (w 0x140b788970a32 0x22e43f980130006 0xd1c09c404590e2 0x2ab416a81090de2) (w 0x18c50a80c10576 0x7c01a804500be 0x1af400e81770faa 0x20ac27e875d0dc2)) (q (w 0x136444380e50946 0x147428f88a50932 0x225c45c88710a32 0x140b7836b0fe6) (w 0x1646480130006 0x1740b0819d00e5 0x7e4f7800e8027 0x1201ac03d0149))) (q (q (w 0x160c488a509be 0x1f9a022c09b01dd 0x147c322405d92ae 0x1474110862900c7) (w 0x1bc434588ff0f72 0x165c15b8acf05aa 0x137400240738c26 0x2260548898810b)) (q (w 0x32046c4db0009 0x14642cc400d890a 0x22427288890123 0x23443f8003000a) (w 0xc002808909ca 0x2b627080048153 0x2a600284dd0151 0x29d40198165008d)))) (q (q (q (w 0x7b2019c3b30306 0xda05ac30f0232 0x404066851d02ee 0x222c0b188a8806f) (w 0x206040888c8173 0xba205ec1431139 0x247c345876500d2 0xc09280070e9e)) (q (w 0x8a034c2ed000a 0x5a40168a650d96 0x223c448889b159e 0x3940018005000e) (w 0xdbc1b382b709f2 0x2a2425f85db0762 0x21f427c80e500d2 0x8e00180a9011a))) (q (q (w 0x189c05b801b0ec1 0x146c28a88e50066 0x11f456689590eca 0xecc0a987d102f2) (w 0x180444d84f90c26 0x3940548023107e 0xc092808d10fa 0x2d40234023800a)) (q (w 0x88c112802d858e 0x20fc30083b30142 0x1f441b0889b019e 0x49401180210762) (w 0x21f442880e509f2 0xc4468891111e 0x2340548005000e 0x21340a987d68047))))) (q (q (q (q (w 0x1d9456688611316 0x146405d84f9123e 0x2a40028a0302c6 0xa8c01640698046) (w 0xf5c3eb80a1052e 0x262c42686010646 0xd8443080070306 0x39427c83b10042)) (q (w 0x1a40a281630a32 0x8c04680a9000a 0x1a627e8bf6805b 0x27b405ac57717ed) (w 0x2b3c1b3836f00d2 0x1ce251861300e6 0x21a403980e10025 0x227409182cf113e))) (q (q (w 0x7a039c1b1000e 0x17dc0ce83d302ca 0x4c08383130bde 0x6c40198ce30362) (w 0x1cc42083b30c02 0x10a436280aa8027 0x2fdc28e85c50396 0x1b6447f879b1476)) (q (w 0x15dc1b083670d72 0x1d3c3a2874b0af2 0x31c25d89ed0f9e 0x184c2cb81830a3e) (w 0xc8c45485610946 0xb3c00988291082 0x21a444f887f10a6 0x48c011802d113a)))) (q (q (q (w 0x2340548005000e 0x1400183f48027 0x512009c0130482 0x2040548c35011a) (w 0x2a4009808d0006 0x13f428f8028803f 0x21fc454882b09ea 0x2f400f8869113e)) (q (w 0x1400380030102 0x2a4009808d0c46 0xc4e782408027 0x4e00284e10026) (w 0x2b40f4401f899a 0x2a431188a3003e 0x4e0428013011a 0x2d5c3788c83004d))) (q (q (w 0x13f425182b716c6 0x266200fc82b09ea 0x1ed43cd851d00c6 0x214409280088047) (w 0x2600280130006 0x9e001808d10f9 0x22400484dd0101 0x9c25b8003000a)) (q (w 0x4c0ab80048013 0x243ef8852804f 0xa82013c085004e 0x222a014c0090a32) (w 0xa60428029011a 0x2f444f8037003d 0x12dc00985b51082 0x9c2728c350062))))))) (q (q (q (q (q (q (w 0x21400280070012 0x2774096401f8052 0xb638b86b1078e 0xc60028291003d) (w 0xc432680031509 0x22019c0050026 0x147c00e40378a32 0x136c43f816709ea)) (q (w 0x9c01b8869113e 0x4c00280310cb2 0x11a00ec0330012 0x286c16c87eb19c6) (w 0x39c0de849d00fe 0x48c00e817502f6 0x4c0188659004e 0x1400f81a30c02))) (q (q (w 0x22a461a8a00803b 0xc432c801d14b2 0x4c2da8005004e 0x20ec0b1884e803b) (w 0x4c2da80050412 0x824617401f8012 0x16d4002801f0063 0x70406f401f8026)) (q (w 0x21fc01281668067 0x23426e889f1082 0xc00f80370066 0x2e40044025800a) (w 0x3f2012c08d004a 0x48c001802511ee 0x1426e808d003e 0x9601d8120803f)))) (q (q (q (w 0x1400985b50061 0x1540024031806e 0xcea019c037011a 0x2fc345822b0f72) (w 0x6c0d48ce305b6 0x69c2bd401b86d6 0x339c62988110056 0x1b6c3c584290946)) (q (w 0xdac3e784f509fa 0x1f4c00d84e501ca 0x1b6c3c580950b6a 0x13d4309851f09fa) (w 0x1394072836b0f9e 0x7c009800509ba 0xcc018801d006e 0x137443440138012))) (q (q (w 0xdc00289e70026 0x4c47480048027 0x9c00484e5186a 0x146412040098052) (w 0x1374001800900ba 0x2b400487f7000a 0x1632f81268007 0x23a004c4910019)) (q (w 0x11f4059400d86f6 0x4e03281790512 0xabc0798a1b0241 0x1ac04f401b8316) (w 0x6a00eca1b0242 0x2400e401b893a 0x7e2f584b4803b 0x183a013c19d001d))))) (q (q (q (q (w 0x3a014c003018a 0xd7429e402b88ce 0xce2cb85008063 0x2fa45f282b31931) (w 0x2d5c3938a150952 0x11140a440378202 0x18e557803480ab 0x81c07480fb0091)) (q (w 0x12600181dd03fa 0x282039c8dd181d 0xca040c3930586 0xc9443340338ac2) (w 0x78409040858006 0x8f4018408d857a 0xc06980c90476 0x1de03b817c8063))) (q (q (w 0x442035c06b0299 0x2dbc1c585e701e2 0xc06b83250652 0x544132802a811f) (w 0x2454680a30cd6 0x143c00881810116 0x1fc0698877009a 0x145402a40098006)) (q (w 0x2b9a008c51b0a56 0x1602015ca2b0fc6 0x35c00e404d8006 0x13403c800310ee) (w 0x2aa4015401d8316 0x9a015c4f702f2 0x1c416180c90062 0x34c08280750506)))) (q (q (q (w 0xcb2013c0030372 0x13e4463857f064a 0x34c2a6888709e2 0x266c0c6404d8006) (w 0x156001891f11ca 0x934149847b06ed 0x1efc50f8a2518de 0x15438b86ff0eca)) (q (w 0xd941b685150a36 0x34c0bd867306c2 0x2f1203cc0030c26 0x6e404ac2e506ba) (w 0x184c03c885d020a 0x34c45c854d110e 0x232400188c1009a 0x2da42fa8294809b))) (q (q (w 0x231c44b809f8afe 0x221c069804d09ca 0x13600188c10a9a 0xa6c04e8ad700d5) (w 0x48440280a70faa 0xa0c1cd80d9037e 0x190419083a1086a 0x10bc464860b0c86)) (q (w 0x13e4463857f064a 0xc2a6888709e2 0x46008862680d7 0xdb419f876f0f72) (w 0x2760bd86130ce6 0x232204ac0030129 0xef4106806b013a 0x153444388b90246)))))) (q (q (q (q (q (w 0x21245ab8077009a 0x2de406840a19182 0x19ec07c89af045e 0x234438f86b911ca) (w 0x29e0bd876f0eca 0x11ec08182591009 0x4242e58ada8153 0x2ab404580a308e6)) (q (w 0x2a43ea846100b2 0x145445c852b0a36 0x153444388c90742 0x15fc3058ad702f6) (w 0x9f202cc003064a 0x1ae450f867b01f2 0x1dbc468871f0e0e 0x3445781cf00b2))) (q (q (w 0xc940bd88b9110e 0x10bc001854d1192 0x28427288c7112e 0x221c1de820d00d6) (w 0x212402688c10a9a 0xc03b812316ae 0x13e40f988c6801b 0x1662a6888709e2)) (q (w 0x23943138c9b0c55 0x10a43c682ff0d62 0x1f544d98ae715ca 0x146c44b80d70036) (w 0x230445c85150a32 0x346a035c0030c26 0x35c460806b0036 0x1640268519112e)))) (q (q (q (w 0x231c460885d020a 0x2324001854d110e 0x2fac50e88ae8037 0x146c2ca8149082e) (w 0x8dc4e585151536 0x189c31588970aea 0x16445c86130a32 0x231c460885d020a)) (q (w 0x1dbc383854d110e 0x1d8c47f876511ca 0x2124026800d0036 0x23240018b5700ee) (w 0x2304006885d0086 0x13e404788c6801b 0x225c292866909e2 0x6e2a688870a32))) (q (q (w 0xc0698009011d 0x17d408681108013 0xc06b85e90bee 0x287c53882428087) (w 0x146c02a87170eca 0x184c339836106ca 0x6dc3ea8009118e 0x19a406988b90036)) (q (w 0x146444b85250b6a 0x153444383a10a2a 0x26001885d02f6 0x232200dc5b5004d) (w 0x2124006801b0012 0xc22004cb5700ee 0x1dac4a5851b1552 0x1c7401d88dd0dc6))))) (q (q (q (q (w 0x145417987150e32 0xa1c1d0820d143e 0x221c5ab83bd02f6 0x342da88b90a9a) (w 0xc42480770246 0x2646458756804f 0x2abc01a803b14da 0x20c34180f1075a)) (q (w 0x1a8c34d80b30162 0x1ad428d86dd11fe 0x13c427984f70d5e 0xa2423e802118ba) (w 0x743ea817900ca 0x22e42a688870306 0x13600183250b6a 0x4c35086e30055))) (q (q (w 0x4e27886830106 0x8540e481af03f1 0x1a0c568845f0132 0x19bc04186cd0d36) (w 0x19ec05980b112ba 0x1dbc35c86d90d4a 0xa2423e8013159a 0x743ea817900ca)) (q (w 0x13406c80e301ba 0x225c192802710ba 0x221c5ab84e5118e 0x16d442488b90a9a) (w 0xc03b8009001a 0x9c1b0898c8027 0x1dc424817b0742 0x762a6888709f2)))) (q (q (q (w 0x484557804507b9 0x4140df81c3007a 0x9e001818101ae 0x283400181050085) (w 0x8444b87d5004e 0x221c27c80770a32 0x188c33086130a9a 0x2174292800d0b6a)) (q (w 0x860048013003a 0x17e400183ab0221 0x16d417185ed0bee 0x9e00180d7020a) (w 0x9c0df81c300c5 0x36444b80030306 0x7442e80210a32 0x2324004800d0026))) (q (q (w 0x241f084e10013 0x4e2c182cc801b 0x222426a80910111 0x1354044401d8a9a) (w 0x7600e802189ca 0xc7416940278012 0x1354211402b8006 0x224403c40438a9a)) (q (w 0x482022c4f90a32 0xa64189800b04de 0x2a5c01580d902be 0x11444d81010946) (w 0x13e406980c509aa 0x2e001817b0086 0x13e428c876d0139 0x14c26a889a808b)))))))) (q (q (q (q (q (q (w 0x11400388bd1166 0x82411c80430016 0x1161b080948017 0x2c026c2f10011) (w 0x9c004800d16ae 0x184c02286728017 0x15340108884804f 0xdc469984b0808b)) (q (w 0x128c54b80d905ca 0x31426a88950202 0xc2a6888501a6 0x1640298a8080b3) (w 0x5ec022862309f2 0x1c45688b5099a 0x2c423854d110a 0x2e0048b57001a))) (q (q (w 0x1c421083ad0961 0x24ba022c00301a6 0x73c14380330bba 0x2b3418a88a080b3) (w 0x56001801480c7 0x9a035c0430011 0x5ec28c808909f2 0xa42858d2e804f)) (q (w 0x2a1433381010946 0x14942a685991136 0x314069817b077a 0x97c00740298006) (w 0x114064803101d2 0xc600180d30056 0x31403580270051 0x3426a85b501a6)))) (q (q (q (w 0x9e00180090016 0xa60bd80591225 0x22f444d80531509 0x139404440458b32) (w 0x164022802880a7 0x13540bd854d004e 0x2d5c004800b001a 0xc0628030804f)) (q (w 0x28943a784b88053 0x145c01480a704b6 0x7640808513038a 0x114c4478a1100a6) (w 0x1354013829d1102 0x240038b570a9a 0x34005817b0b6a 0x2c2da8028804f))) (q (q (w 0x9c17840298012 0xc06b40278012 0x1f4404d814a808b 0x1d40c184d507ae) (w 0xe645f08173020a 0x13e430980630ef6 0x158428c8597003a 0xc02185b5039e)) (q (w 0x135428c888e803b 0x218400ec007003a 0xbe40a5880880b3 0x4040c881051a4e) (w 0x53c040406b8006 0x226c04d806b01b2 0x1d426a88bd0fae 0x18c02c8173020a))))) (q (q (q (q (w 0x13e42da81cf0ac2 0xc021801d0042 0x2d5c014801d005e 0x9c006800b0012) (w 0xc0b94009809a 0x3600183188017 0xb9a00ec00305c5 0xc13740218006)) (q (w 0xa600182c0804f 0x6fa017c003035d 0xc0e140438006 0x16600182de809b) (w 0x98a031c0030655 0xc197406b8006 0x19e001806680e3 0xd6a03bc003049d))) (q (q (w 0xc1be40798006 0x20e00183748103 0xe42045c0030209 0xc1cd408f8006) (w 0x25600183c48123 0x2fb204cc0030689 0xc1d5409b8006 0x2860018aa4813b)) (q (w 0xb82053c00301a9 0xc21e40a98006 0x2b60018a768157 0x3aa058c00308ad) (w 0xc1c140b38006 0x2ee00181f48173 0xb7205ec00305d5 0xc07640bf8006)))) (q (q (q (w 0x33600183ac818f 0x119a067c00301e1 0xc0aa40d18006 0x31600180c481ab) (w 0x1ba069c00301a5 0xc087406f8006 0x66001801881af 0x44a06dc00303f9)) (q (w 0xc18d40df8006 0x39600182ac81c3 0x632074c0030439 0xc03a40eb8006) (w 0x3b6001828080eb 0x243a001c0030615 0x135445240f18012 0x1fc07340f38012))) (q (q (w 0x81c02d81c711be 0x22a40af83a10192 0x48c06980c50056 0x2fac04b402b8202) (w 0x101437f8d27123e 0x184c17e82f90a3e 0x73c25181010742 0x227c5ab802b1152)) (q (w 0x2443f8007113a 0x824429402b8a9a 0x3cc029888d0056 0x153443f88a3114a) (w 0x152015c0f10012 0x15630988e51596 0x2a1203fc4d30055 0x4d40ea4095812a)))))) (q (w 0x147c30986b1002e 0x3440af8002802f 0x4b409880d900b6 0x34c0e381d3002e) (w 0x178202 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,96768164429864),(2,132506252222648),(3,2040039),(4,1491041),(5,16711688377),(6,12953526455),(7,12483674284),(8,517287686327816542312690665535412298416160),(9,8892177417026583953553),(10,9933299845),(11,180349212096721958672215970717444054558063991955128345),(12,12281454625),(13,12952936488),(14,103366039732372),(15,137455531204827),(16,103364831633548),(17,518611431217524309896052434413621493481513),(18,9798975495),(19,1466515),(20,1499315),(21,123157517041719),(22,69124845709195373082523225809890779156),(23,160531650748420),(24,16107634728),(25,38387896287281848531738665),(26,869289296821141636),(27,8052963457331545359738197434744836),(28,16643711000),(30,12953575596),(31,3837386685925652897799),(33,1417381),(34,1761427),(35,9076626847213527859350),(36,851280945893924904),(37,569509848873826179163698110505),(38,1351813),(41,136903559970901),(42,15385323217640032534613),(43,869295895434543239),(44,12685090981),(46,14362001432),(48,16980091054),(49,103366442541220),(51,1548462),(52,21104029996757395005073899976852357164),(53,136901949841558),(54,136354475270231),(55,1581209),(56,1107986675685048468),(57,124825649627337668176429078),(58,1080970025790128241),(59,136901815623813),(60,101167016345733),(61,1761364),(62,18777495616067495222860172621615841324),(63,118209714716727),(64,136353871831094),(65,4575269945379467411500),(66,61151627840759837453125275979012767776),(67,132504104681649),(68,136903559970902),(69,1581245),(70,127004801384488),(71,12349530285),(72,12349489285),(74,132506252394620),(75,56494725384528361937416607972834058246),(76,12282175621),(77,89471284018418509091504132),(78,1851525),(79,1139547061341577380),(80,114852565035847540571226156),(82,855778497939030148),(83,12953575607),(84,124256760733844),(85,16175087789),(86,1892535),(87,12819292332),(88,16175128749),(89,1220755),(90,21104030014093391959332964342356623404),(91,100615448461398),(92,106115221569709),(93,16778797243),(94,12416639129),(95,16711622839),(97,118209782317201),(98,16711622696),(99,1253525),(101,2031700),(102,16107348102),(103,1220741),(104,12550701204),(105,1351720),(106,37783101318042068376133636),(107,120958896832659),(109,12416639016),(111,1108003718115483801),(112,12617965608),(114,101167351889960),(116,15168208936),(117,12544848922999654154325),(118,11946795156),(119,869292044929081486),(120,1490968),(121,15034146998),(129,2398355975300804952081),(133,1116993323170717828),(139,9445818459706277486777),(143,968374537145409671),(144,9798992004),(149,131956496638158),(154,1878068120661958733),(174,1139533865390080096),(181,97318390079528),(204,16175087821),(222,132503030603816),(237,127005338427432),(243,792724804889280552),(245,6916616149398299423720199720386615),(251,97318524297256),(257,126035018114759726174216270),(260,16711688304),(263,8855234388183684874281),(288,15033171992),(334,876646),(340,38387896273750158727315488),(345,1540278906820091926),(356,51513264173823492832552645276297535510),(378,21104030014087648528573044235503476758),(381,1035923583015182377),(382,21104029996755581542489947193884352537),(383,1012754948353597334298070089753),(410,136354543149262),(411,122416283404802379837767684),(459,11806208974137992618001),(500,27381252195),(532,15053020595190753755202),(549,14362132566),(557,1843284),(575,16175128781),(576,123707810013326),(601,139104865665236),(604,6896281736338511092681136528801817),(626,8322211925),(662,2535563671855448907461402672087084),(666,27112816739),(678,213),(679,9150657026126594252839),(687,16644833367),(694,3763487110841554223108),(695,1135039063399170220),(712,119860593524838),(719,314470321470415540720478142508),(747,115154243070420634778779670),(754,1878068121400131634),(791,32040297760945562395926534),(802,309519165997544756919495245870),(822,15237402456538739040278),(828,1823994134176776196),(860,3547417),(869,3252517),(877,14352044320389790793794),(878,14499618272979467206722),(881,3449113),(902,10805051408),(911,3547457),(912,56494725384528361937416607972364173316),(920,1022575348450727482348416679942),(942,119688268305299409180672066),(947,26297272838396777641328665),(949,3514721),(950,876630),(955,3383655),(973,3481969),(977,279807093712985176152765308945),(978,6896281736338326593711902633959430),(993,96718751551107551914565649),(1026,2398355975300804935697),(1047,132506654990502),(1071,140752589652113),(1077,104466155307150),(1078,130568674500338610961113136),(1079,11806425149670160670752),(1082,1117001570380013670),(1084,15101231188),(1104,89464680084040121072164881),(1129,14021056788617746849869),(1133,3383639),(1134,3383607),(1138,3416445),(1144,10330559509787341668357),(1148,314473646385417427662821318697),(1151,3383679),(1159,786456),(1160,136350247157824),(1162,968378385771675814),(1167,3416405),(1189,1396149973036507155),(1199,3514709),(1206,1819512527466643500),(1210,314474553079777614144353992736),(1218,136901412257846),(1222,38388006873149807692054560),(1228,111225861386506744732450857),(1233,3449129),(1268,9445818439365111021713),(1277,1445724208050831420),(1282,14020088513050473668653),(1290,1787965337157812228),(1298,106390084249001693230407705),(1313,1783483730447679532),(1322,279807698175895011507852148768),(1332,855780147676315798),(1336,12987016787981436035104),(1345,3481897),(1346,16913186940),(1357,1720444885033402430),(1364,10330559509787811454981),(1366,1117007068609527953),(1378,1139515171947372722),(1403,1715907196182986784),(1427,15839584420),(1437,12617964804669589348377),(1451,67),(1465,1153054010859290784),(1466,136348636086288),(1524,1396163716931960851),(1529,14020088513049064382509),(1555,14093884498193834369086),(1563,11806353092076257017881),(1591,14093884496544365289527),(1620,136351724003460),(1650,15089819494548301324294),(1651,3911115110478942609412),(1683,770030744179842629739735072788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613087 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x349c48f8135012d 0x1d9c17c84050dfe 0x6f4001405b8202 0x5c0bb87d516ea) (w 0x184c1d0805b038e 0x1534443851f1172 0xcd42e68b72802f 0x2c9c26e882f0006)) (q (w 0x2cc068400381a6 0x34c0ed808d001e 0x25c2108002812f 0x22bc29b80b101d2) (w 0x137444b8185002e 0xac03f809516ae 0x73c02d400381e2 0x16442f3801e802f))) (q (q (w 0x26a00fc82f0aba 0x1e14363805f0ac6 0x38c36e86db0c5e 0x1c0c69381351506) (w 0x7c0e382f90dfe 0x5c457853708fe 0xbf4200851d0a3e 0x2d5c45c88970202)) (q (w 0xc43c86130742 0xac03f80950a9a 0xe01584dd01e2 0xac00184dd1191) (w 0x5e26e885c8007 0xd4435804f0241 0x2740cc80930042 0x21c15280bb0bde)))) (q (q (q (w 0x197c04583dd13d2 0x24440028117003f 0x151400b865f0412 0x5e01580030012) (w 0xd642a800710b9 0x2c4488803d003d 0x5c01a8209115e 0xe01580030012)) (q (w 0xac00184dd1181 0x5e4c288488007 0xc2001c0090006 0x229406280030b6a) (w 0x3544cc401f8012 0xf5a015c56103f6 0xac38682730116 0x1b3c3ca88f11142))) (q (q (w 0xe9c00580730d5e 0x16c4298399074a 0x165c2b080330a3e 0x2294003889d039e) (w 0x2a140808613003e 0x3cc0ae888d0482 0x2d5c2a6887f113e 0x134c003c0030012)) (q (w 0x1d742bc86268017 0x7e33c8a1512da 0xc654280530965 0xe846378c2710e9) (w 0x23fc33684010c26 0x15bc07540358742 0x5ac278850700ce 0x1f540f3885f03ee))))) (q (q (q (q (w 0x1c543a287c316ea 0x188c33180d3006a 0x40400d885d0b6a 0xd644b854d0062) (w 0x25c06c80270151 0x22bc6938537011a 0xd40e3805b05f2 0x6c42e83a10a3e)) (q (w 0x2d5c44b88b90202 0x2c018861301e2 0xc003845b0a9a 0xb2200dc00709ba) (w 0xdb410186ff0d62 0x1f5442f82f509e2 0x404081851d0a3e 0x16d40048663121e))) (q (q (w 0xa741d083bd0c46 0xc430980330896 0x2c00d845b0a9a 0x1c26e8003000e) (w 0x30424d8aac804f 0xac00f87d504e6 0x1b3c3ca88f11142 0x1cc1d283a70d5e)) (q (w 0x23e428f85d7007e 0x184c0e785970ac2 0x225c08088b90062 0x10042ca854e8057) (w 0x23fc33682f91536 0x85c050403391ba 0x1c8400f875d0aee 0x349c4a54035942a)))) (q (q (q (w 0xd201ec10101ba 0x48201ac1cd0392 0x80c01d84f101ae 0xbe43b386ff0ada) (w 0xf4080808b006a 0x1eb4357874511e2 0x2d5c28e851f0066 0x63c08088b90c26)) (q (w 0xc444b806f0fe6 0x2174001801b08b6 0x9c2a680070016 0x73417787308067) (w 0x7c06b8024806b 0x1ae43db84f111e2 0x184c3a7895f03d6 0x18bc27e84ba803f))) (q (q (w 0x24a000c00101c6 0x3b409585070146 0x33406b80210902 0x42b6803b0242) (w 0x2fa417b82b5003e 0x2cec324808b006a 0x237446d82b30a3a 0x22e430985b516ae)) (q (w 0x1fcc0c781010946 0x116c018889700de 0x2c42e80030036 0xe64013854d000e) (w 0x601983a7074a 0xfa429a8ce5066d 0x7e25181350bca 0x1474322875d0c4d)))))) (q (q (q (q (q (w 0x1bfc3a980370566 0x184c0e682ef003e 0xe9c1d281010946 0x12f409481f8803f) (w 0x10a4673827f05fe 0x13f43ae852d0466 0x147c32286270c52 0x1d14478801f0a3a)) (q (w 0x43d686af0d9e 0x27401983a5074e 0x40401588af0a6e 0x2174251806f0fe6) (w 0x184c5ab88971172 0x6c22d854d0062 0x9c00180070016 0x2324000c00709ba))) (q (q (w 0x400488a88007 0x426e80028003 0x400480168003 0xe05a86268003) (w 0xa404880b30241 0x12400080db01ca 0x1e00080e101a6 0x1840318043008d)) (q (w 0x2b14007400981be 0xa40228121023e 0x2bc18880590017 0x47404f8043009a) (w 0x231c00086070052 0x42c004400f9182 0x43038099017a 0x21429384b88013)))) (q (q (q (w 0x146c48f879b0ed6 0x1c6c38e86110bb6 0x30dc15485150e2e 0x1ec263876d0032) (w 0x22bc2cb8561050e 0x1fcc0038001015a 0x1f5200bc8a50012 0x2c3d180cf002a)) (q (w 0x20c11582370466 0x158446384c70eda 0x1c00080ad115e 0x10467387a48017) (w 0x7fc5548a710a4e 0x21b428d85510a2a 0x247c4d186e30ed6 0x1c6438e871f0eee))) (q (q (w 0x1c2b087150e2e 0x2c3f9401b8b2e 0xe8c1cc88a50012 0x3c4638017073a) (w 0x71c00d886f06c2 0xa400b8399122a 0x1ec263876d0032 0x229446380090fe6)) (q (w 0x2b44578007050e 0x2324269800f0002 0x2e06380708013 0x2a007c0d901d9) (w 0x181c04c80bd0216 0x10c009400b8002 0x9cc14287d50186 0x167a009c0070002))))) (q (q (q (q (w 0x23943b58a2511a6 0xaa438b871d123e 0xdb41b280130792 0x6428a898d06c2) (w 0x2c3f9861310e2 0x22bc03d800909f2 0x4e4528001015a 0x5e3ea81810095)) (q (w 0xc4448a8007050a 0xa446080130732 0x4056811d0c0e 0x23943b580108037) (w 0x4630986d10dae 0x7e1b68af717e5 0xbc02a86b11551 0x1c0008019034a))) (q (q (w 0x7e403280168043 0x290c00886cb0042 0x21c4263876d0032 0x6c003800b0fe6) (w 0x474188839d0746 0x13e448a81c70c0e 0x2b403d8009114a 0xa446080130732)) (q (w 0x6c27c801f0002 0x403d8019114a 0x2e26980090c26 0x7c28d851500f9) (w 0x21c445284f914aa 0xe8c1ce84d30c26 0xa1c2cb856112ea 0x1db400c80070016)))) (q (q (q (w 0x22bc004807b098e 0x3a004c001015a 0x72005c0010052 0x2322007c04d019e) (w 0x23c05740098012 0x22008c06b0002 0x4e44b800989aa 0x4600080bf0021)) (q (w 0x1541b080d90059 0x2dc026807700f2 0x196444684f90022 0x2fc044889b0c1e) (w 0x21f444a80130c02 0x64014854d00ba 0xe4004c0090002 0x6e0368008802f))) (q (q (w 0x29200ec1850149 0xc0c183809d0156 0x7e0c280010bd2 0x3e0008029001d) (w 0x2cc3ea82a71559 0x2bc00580ed100a 0x1c00080290732 0x8653480668017)) (q (w 0xd842ba89fb072d 0x5400785430faa 0x5602683ff019e 0x740b8821f05f5) (w 0x61400380ad001e 0x840008029062e 0x6140008029062e 0x54003400f803e))))))) (q (q (q (w 0x3c047801c802b 0x126400580151952 0x4309801b1182 0x2406584e5002e) (w 0x24409040099192 0xa40088119022a 0x4004800b817e 0x281403480028013)) (q (w 0x25d41d1839d0046 0x139414380190c26 0x32c45788b910e2 0x2400080ad0026) (w 0x400588c9000e 0x217404088968007 0x26001800105da 0x1b2001c00310b9))) (q (q (w 0xc0068009000a 0x3bc10740058002 0x15c08c81e300a2 0x1c045807507ae) (w 0x3401480b9014e 0x14460855f031e 0x232400180090002 0x10016)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h47 h58 h59 h64 h78 h79 h100 h108 h114 h116 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3997,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1015 u28 28),Z1765,(R u121 Z3029 121)⟩,⟨⟨(R u100 Z187 100),Z4117,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1196,(R u100 Z2042 100),Z3331⟩,⟨Z522,Z1373,(R u78 Z2359 78),Z3575⟩,⟨(R u79 (R u78 Z805 78) 79),(R u78 Z1536 78),(R u114 Z2791 114),Z3792⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4025,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R u108 (R u100 Z1859 100) 108),(R Z3155 u127 127)⟩,⟨⟨(R u79 Z334 79),Z4136,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1221,Z2064,Z3394⟩,⟨Z562,Z1425,(R u47 (R Z2406 u15 15) 47),Z3620⟩,⟨(R u85 (R u65 Z873 65) 85),Z1560,Z2824,Z3833⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4056,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u37 Z1906 37),(R Z3209 u122 122)⟩,⟨⟨Z406,(R Z4162 u60 60),Z406,Z406⟩,(R u121 Z1265 121),(R u108 Z2145 108),Z3470⟩,⟨(R u78 Z651 78),Z1444,(R (R u114 Z2592 114) u122 122),Z3670⟩,⟨(R u114 Z928 114),Z1614,(R Z2881 u64 64),Z3883⟩⟩,⟨⟨⟨Z152,(R Z4078 u127 127),Z152,Z152⟩,(R u85 Z1157 85),(R u47 (R u37 Z1960 37) 47),(R Z3311 u127 127)⟩,⟨Z473,Z1328,(R u108 (R u100 Z2269 100) 108),Z3522⟩,⟨(R u79 Z761 79),Z1500,Z2654,Z3756⟩,⟨Z972,Z1658,(R u57 Z2927 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1036,(R Z1788 u36 36),(R u108 Z3084 108)⟩,⟨⟨(R u78 Z287 78),Z4122,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1201,Z2046,Z3337⟩,⟨(R Z538 u15 15),Z1381,(R u78 Z2371 78),Z3591⟩,⟨(R u79 Z810 79),(R u78 Z1540 78),Z2795,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z346 79),(R Z4140 u127 127),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1225,(R u57 Z2080 57),Z3410⟩,⟨Z576,Z1430,(R u47 Z2439 47),Z3637⟩,⟨Z897,(R Z1574 u15 15),Z2842,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4062 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1128,(R u37 Z1911 37),(R u47 Z3231 47)⟩,⟨⟨(R u65 Z437 65),(R (R Z4166 u60 60) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1277 121),(R u47 Z2188 47),Z3489⟩,⟨(R u78 Z705 78),(R u21 Z1449 21),Z2604,Z3710⟩,⟨Z941,(R (R Z1631 u28 28) u64 64),Z2887,Z3895⟩⟩,⟨⟨⟨Z173,Z4085,Z173,Z173⟩,(R u85 Z1167 85),(R u101 Z1987 101),(R Z3315 u127 127)⟩,⟨Z488,(R Z1339 u122 122),(R u47 (R u37 Z2287 37) 47),Z3538⟩,⟨(R u79 Z771 79),Z1511,(R u37 (R u21 Z2716 21) 37),Z3761⟩,⟨Z982,(R u37 (R u1 Z1678 1) 37),(R u121 Z2936 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1040 u116 116),(R u100 Z1800 100),Z3105⟩,⟨⟨(R u78 Z293 78),Z4127,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1213,(R u100 Z2050 100),Z3342⟩,⟨Z546,Z1390,Z2376,Z3610⟩,⟨(R u78 Z817 78),Z1544,Z2799,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),(R u101 Z1892 101),Z3188⟩,⟨⟨Z378,Z4152,Z378,Z378⟩,Z1230,(R u121 Z2106 121),Z3433⟩,⟨(R (R Z590 u28 28) u44 44),Z1434,(R Z2485 u111 111),Z3645⟩,⟨Z920,Z1584,(R Z2856 u127 127),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4069,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u101 Z1936 101),Z3303⟩,⟨(R u65 Z447 65),Z1293,(R u108 (R u100 Z2251 100) 108),Z3509⟩,⟨(R u78 Z715 78),(R u85 Z1475 85),(R Z2619 u59 59),Z3716⟩,⟨Z946,Z1645,(R Z2907 u116 116),Z3908⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4097 u60 60),(R u100 Z177 100),(R u100 Z177 100)⟩,Z1180,(R u101 Z2000 101),Z3321⟩,⟨(R u78 Z502 78),Z1353,Z2329,Z3563⟩,⟨(R (R u79 Z775 79) u111 111),(R Z1521 u14 14),(R u101 (R u85 Z2742 85) 101),Z3769⟩,⟨Z989,(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4018,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1050 21),(R u108 (R u100 Z1846 100) 108),(R u57 Z3118 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4131,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1217,(R u100 Z2054 100),Z3378⟩,⟨(R u79 Z555 79),Z1421,(R u47 Z2388 47),Z3616⟩,⟨(R u21 (R u1 Z847 1) 21),Z1553,Z2812,Z3828⟩⟩,⟨⟨⟨Z87,(R Z4049 u127 127),Z87,Z87⟩,(R u85 Z1103 85),(R u101 Z1898 101),Z3204⟩,⟨⟨Z402,(R Z4156 u60 60),Z402,Z402⟩,(R u57 Z1242 57),(R (R Z2138 u44 44) u58 58),Z3439⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1438,(R u114 Z2586 114),Z3663⟩,⟨(R u114 Z924 114),(R u79 Z1596 79),Z2866,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4074,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1143 21),(R u101 Z1940 101),Z3307⟩,⟨Z459,(R Z1313 u58 58),(R u108 (R u100 Z2260 100) 108),Z3515⟩,⟨(R u78 Z720 78),(R u85 Z1488 85),(R Z2642 u116 116),Z3722⟩,⟨Z968,Z1654,(R u57 Z2923 57),Z3921⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4101 u127 127),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1190,Z2025,Z3325⟩,⟨Z515,(R (R Z1366 u28 28) u59 59),Z2341,Z3569⟩,⟨Z795,(R u78 Z1529 78),Z2768,Z3786⟩,⟨(R Z1010 u28 28),(R u114 (R u100 Z1750 100) 114),(R u121 Z2944 121),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1017,Z1782,(R u121 Z3039 121)⟩,⟨⟨Z247,Z4119,Z247,Z247⟩,Z1197,(R u100 Z2043 100),Z3333⟩,⟨Z528,Z1374,(R u78 Z2362 78),Z3577⟩,⟨(R u79 (R u78 Z806 78) 79),Z1537,(R u114 Z2792 114),Z3793⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4028,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u108 (R u100 Z1862 100) 108),Z3158⟩,⟨⟨(R u79 Z335 79),Z4137,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1222,(R u57 Z2067 57),Z3395⟩,⟨Z565,Z1427,(R u47 (R Z2408 u15 15) 47),Z3632⟩,⟨(R u85 (R u65 Z875 65) 85),Z1562,Z2829,Z3835⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u37 Z1907 37),(R Z3210 u122 122)⟩,⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1268 121),(R u108 Z2154 108),Z3472⟩,⟨(R u79 Z656 79),Z1445,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3689⟩,⟨(R u114 Z929 114),Z1620,(R Z2883 u64 64),Z3884⟩⟩,⟨⟨⟨Z155,Z4082,Z155,Z155⟩,(R u85 Z1158 85),(R u47 (R u37 Z1969 37) 47),(R Z3312 u127 127)⟩,⟨Z474,(R Z1336 u122 122),(R u108 Z2272 108),Z3524⟩,⟨(R u79 Z762 79),Z1501,(R (R (R Z2668 u36 36) u50 50) u60 60),Z3758⟩,⟨Z979,(R u37 (R u1 Z1666 1) 37),(R u57 Z2928 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4010,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1037 u116 116),(R u100 Z1796 100),(R u108 Z3088 108)⟩,⟨⟨(R u78 Z288 78),(R Z4123 u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,Z1202,Z2047,Z3339⟩,⟨Z541,Z1385,Z2372,Z3598⟩,⟨(R u79 Z811 79),Z1541,(R u114 Z2796 114),Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,(R u101 Z1889 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4148,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1226,(R u121 Z2096 121),Z3427⟩,⟨(R Z587 u44 44),Z1431,(R (R Z2461 u44 44) u64 64),Z3639⟩,⟨Z900,(R Z1577 u15 15),Z2851,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R u37 Z1913 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4167 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),(R (R Z2194 u44 44) u59 59),Z3491⟩,⟨(R u78 Z706 78),(R u21 Z1452 21),(R Z2615 u59 59),Z3712⟩,⟨Z943,(R (R Z1632 u28 28) u64 64),Z2894,Z3899⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4086,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1168 85),(R u101 Z1988 101),Z3317⟩,⟨(R u78 Z491 78),(R Z1340 u122 122),(R u47 (R u37 Z2291 37) 47),Z3540⟩,⟨(R (R u79 Z772 79) u111 111),Z1513,(R u37 (R u21 Z2719 21) 37),Z3762⟩,⟨Z983,(R u101 (R u65 Z1692 65) 101),(R u121 Z2937 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4015 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1041 u116 116),(R u100 Z1801 100),(R u57 Z3106 57)⟩,⟨⟨(R Z296 u69 69),Z4128,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1214,Z2051,Z3351⟩,⟨Z548,Z1391,(R u47 Z2383 47),Z3613⟩,⟨(R u78 Z818 78),(R u78 Z1545 78),Z2803,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),(R u101 Z1894 101),Z3194⟩,⟨⟨Z379,(R Z4153 u127 127),Z379,Z379⟩,Z1231,(R u121 Z2109 121),Z3434⟩,⟨(R (R Z591 u28 28) u44 44),Z1435,Z2488,Z3649⟩,⟨Z921,(R u79 Z1585 79),(R Z2858 u127 127),Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4070,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),(R u101 Z1937 101),Z3304⟩,⟨(R u65 Z449 65),(R (R Z1310 u28 28) u58 58),(R u108 (R u100 Z2254 100) 108),Z3510⟩,⟨(R u78 Z716 78),(R u85 Z1481 85),Z2636,Z3718⟩,⟨Z954,Z1647,(R Z2908 u116 116),Z3909⟩⟩,⟨⟨⟨Z179,(R Z4098 u60 60),Z179,Z179⟩,Z1182,(R Z2009 u111 111),Z3322⟩,⟨(R u78 Z504 78),(R (R Z1363 u28 28) u59 59),Z2330,Z3564⟩,⟨(R (R u79 Z776 79) u111 111),(R Z1524 u14 14),(R u101 (R u85 Z2746 85) 101),Z3773⟩,⟨Z992,Z1712,(R u121 Z2941 121),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4019,Z35,Z35⟩,(R u21 Z1052 21),(R u108 (R u100 Z1849 100) 108),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z331 79),(R Z4132 u127 127),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1218,(R u100 Z2055 100),Z3384⟩,⟨(R u79 Z556 79),Z1422,(R u47 Z2390 47),Z3617⟩,⟨(R u21 (R u1 Z849 1) 21),Z1554,Z2813,Z3829⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,(R u85 Z1104 85),(R u101 Z1901 101),(R Z3205 u122 122)⟩,⟨⟨Z403,(R Z4157 u60 60),Z403,Z403⟩,(R u57 Z1245 57),(R (R Z2140 u44 44) u58 58),Z3443⟩,⟨(R u79 (R u78 Z645 78) 79),Z1439,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3665⟩,⟨(R u114 Z925 114),(R Z1601 u127 127),Z2869,Z3880⟩⟩,⟨⟨⟨Z141,Z4075,Z141,Z141⟩,(R u21 Z1144 21),(R u101 Z1941 101),Z3308⟩,⟨Z462,(R (R Z1314 u28 28) u58 58),(R u108 (R u100 Z2263 100) 108),Z3517⟩,⟨(R u78 Z721 78),(R u85 Z1490 85),(R Z2643 u116 116),Z3724⟩,⟨Z969,Z1655,(R u57 Z2924 57),Z3922⟩⟩,⟨⟨⟨Z184,(R Z4102 u127 127),Z184,Z184⟩,Z1191,Z2026,Z3326⟩,⟨Z516,(R Z1367 u59 59),Z2343,Z3570⟩,⟨Z796,Z1530,(R Z2776 u50 50),Z3787⟩,⟨(R Z1011 u28 28),(R u100 Z1751 100),(R (R u121 Z2945 121) u122 122),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3999,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1020,Z1785,(R u121 Z3040 121)⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4120,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1199,(R u100 Z2044 100),Z3334⟩,⟨Z532,Z1375,(R u78 Z2365 78),Z3578⟩,⟨(R u79 (R u78 Z807 78) 79),(R u78 Z1538 78),Z2793,Z3794⟩⟩,⟨⟨⟨Z61,(R Z4031 u60 60),Z61,Z61⟩,(R u85 Z1066 85),(R (R u100 Z1867 100) u116 116),Z3178⟩,⟨⟨(R u79 Z343 79),(R Z4138 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1223,(R u57 Z2070 57),Z3399⟩,⟨Z567,Z1428,Z2435,Z3633⟩,⟨Z883,Z1566,Z2838,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4060,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R u37 Z1908 37),(R u47 Z3225 47)⟩,⟨⟨Z429,(R Z4164 u127 127),Z429,Z429⟩,(R u121 Z1271 121),(R Z2168 u122 122),Z3475⟩,⟨(R u78 Z698 78),Z1446,Z2594,Z3707⟩,⟨Z930,(R (R Z1628 u28 28) u64 64),(R Z2884 u64 64),Z3885⟩⟩,⟨⟨⟨Z158,Z4083,Z158,Z158⟩,(R u85 Z1159 85),(R u47 (R u37 Z1972 37) 47),(R Z3313 u127 127)⟩,⟨Z475,(R Z1337 u122 122),Z2276,Z3525⟩,⟨(R u79 Z764 79),Z1504,(R (R (R Z2671 u36 36) u50 50) u60 60),Z3759⟩,⟨Z980,(R u37 (R u1 Z1672 1) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4011 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1038 u116 116),(R u100 Z1797 100),(R u108 Z3097 108)⟩,⟨⟨(R u78 Z290 78),Z4124,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1205,(R u100 Z2048 100),Z3340⟩,⟨(R u79 Z543 79),Z1388,(R u78 Z2374 78),Z3602⟩,⟨(R u79 Z812 79),(R u78 Z1542 78),(R u114 Z2797 114),Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1077 21),(R u101 Z1890 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z371,Z4150,Z371,Z371⟩,Z1227,(R u121 Z2100 121),Z3428⟩,⟨(R (R Z588 u28 28) u44 44),Z1432,(R u108 Z2473 108),Z3642⟩,⟨(R Z906 u50 50),Z1580,(R Z2853 u127 127),Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4064 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),(R u101 Z1933 101),Z3301⟩,⟨(R u65 Z441 65),Z1282,(R u108 Z2205 108),Z3495⟩,⟨(R u78 Z708 78),(R u21 Z1456 21),(R Z2616 u59 59),Z3713⟩,⟨Z944,Z1637,Z2900,Z3903⟩⟩,⟨⟨⟨Z175,Z4090,Z175,Z175⟩,(R u85 Z1170 85),(R u101 Z1996 101),Z3318⟩,⟨(R u78 Z497 78),Z1341,(R u101 Z2320 101),Z3545⟩,⟨(R (R u79 Z773 79) u111 111),Z1515,(R u37 (R u21 Z2720 21) 37),Z3763⟩,⟨Z985,(R u101 (R u65 Z1698 65) 101),(R u121 Z2938 121),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4016 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1044 21),Z1811,(R u57 Z3111 57)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4129,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1215,Z2052,Z3352⟩,⟨(R u79 Z550 79),Z1392,(R u47 Z2385 47),Z3614⟩,⟨(R u78 Z819 78),(R u78 Z1546 78),Z2806,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4047 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u101 Z1895 101),Z3198⟩,⟨⟨Z400,Z4154,Z400,Z400⟩,Z1235,Z2112,Z3436⟩,⟨Z612,Z1436,(R Z2511 u50 50),Z3651⟩,⟨(R u114 Z922 114),(R u79 Z1587 79),Z2859,Z3877⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4072,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1141 21),(R u101 Z1938 101),Z3305⟩,⟨(R u65 Z450 65),(R (R Z1311 u28 28) u58 58),(R u108 (R u100 Z2257 100) 108),Z3512⟩,⟨(R u78 Z718 78),(R u85 Z1482 85),Z2639,Z3719⟩,⟨Z956,Z1650,(R Z2910 u116 116),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4099,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1187,Z2011,Z3323⟩,⟨Z509,(R (R Z1364 u28 28) u59 59),Z2335,Z3566⟩,⟨Z777,(R Z1525 u14 14),Z2753,Z3774⟩,⟨Z993,Z1730,(R u121 Z2942 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4023,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u108 (R u100 Z1853 100) 108),(R u121 Z3138 121)⟩,⟨⟨Z332,Z4134,Z332,Z332⟩,Z1219,(R u100 Z2056 100),Z3386⟩,⟨(R u79 Z557 79),Z1423,(R u47 Z2394 47),Z3618⟩,⟨(R u85 (R u65 Z862 65) 85),Z1557,Z2815,Z3830⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4054,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),(R u101 (R Z1904 u69 69) 101),(R Z3206 u122 122)⟩,⟨⟨Z404,(R Z4160 u127 127),Z404,Z404⟩,(R u57 Z1248 57),(R (R Z2141 u44 44) u58 58),Z3446⟩,⟨(R u79 (R u78 Z647 78) 79),Z1440,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3666⟩,⟨Z926,Z1606,Z2872,Z3881⟩⟩,⟨⟨⟨Z146,(R Z4076 u60 60),Z146,Z146⟩,Z1154,Z1957,Z3309⟩,⟨Z463,Z1316,(R u108 (R u100 Z2266 100) 108),Z3519⟩,⟨(R u78 Z722 78),(R u85 Z1493 85),(R Z2644 u116 116),Z3746⟩,⟨Z970,Z1656,(R u57 Z2925 57),Z3924⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4114,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1193,Z2031,Z3327⟩,⟨Z520,Z1369,Z2346,Z3572⟩,⟨Z797,(R u78 Z1532 78),(R Z2778 u50 50),Z3789⟩,⟨(R Z1013 u28 28),(R u114 (R u100 Z1752 100) 114),(R u121 Z3027 121),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1026,(R Z1787 u36 36),(R u121 Z3041 121)⟩,⟨⟨(R u78 Z284 78),(R Z4121 u60 60),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1200,Z2045,Z3335⟩,⟨(R Z534 u15 15),Z1377,(R u78 Z2370 78),Z3579⟩,⟨(R u79 Z809 79),Z1539,Z2794,Z3795⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4033 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),(R u37 Z1875 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z344 79),Z4139,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1224,(R u57 Z2074 57),Z3401⟩,⟨Z570,Z1429,(R u47 Z2437 47),Z3635⟩,⟨Z894,Z1571,Z2839,Z3861⟩⟩,⟨⟨⟨Z113,Z4061,Z113,Z113⟩,(R u85 Z1112 85),(R u37 Z1910 37),(R u47 Z3227 47)⟩,⟨⟨(R u65 Z434 65),(R Z4165 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),Z2170,Z3488⟩,⟨(R u78 Z702 78),Z1447,Z2598,Z3708⟩,⟨Z936,(R (R Z1629 u28 28) u64 64),(R Z2885 u64 64),Z3886⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4084,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1166 85),(R u47 (R u37 Z1973 37) 47),(R Z3314 u127 127)⟩,⟨Z479,(R Z1338 u122 122),(R u47 (R u37 Z2278 37) 47),Z3536⟩,⟨(R u79 Z767 79),Z1507,(R u37 (R u21 Z2710 21) 37),Z3760⟩,⟨Z981,(R u37 (R u1 Z1677 1) 37),(R u121 Z2935 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4012 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1039 u116 116),(R u100 Z1799 100),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u78 Z291 78),Z4126,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1206,(R u100 Z2049 100),Z3341⟩,⟨(R u79 Z544 79),Z1389,(R u78 Z2375 78),Z3603⟩,⟨(R u79 Z813 79),(R u78 Z1543 78),(R u114 Z2798 114),Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1078 21),(R u101 Z1891 101),Z3186⟩,⟨⟨Z372,(R Z4151 u60 60),Z372,Z372⟩,Z1228,(R u121 Z2102 121),Z3432⟩,⟨(R (R Z589 u28 28) u44 44),Z1433,(R u108 Z2474 108),Z3644⟩,⟨(R Z908 u50 50),(R u79 Z1582 79),(R Z2854 u127 127),Z3874⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4068,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1131 21),(R u101 Z1934 101),Z3302⟩,⟨(R u65 Z443 65),Z1288,(R Z2222 u111 111),Z3508⟩,⟨(R u78 Z710 78),Z1470,(R Z2618 u59 59),Z3715⟩,⟨Z945,Z1643,(R Z2906 u116 116),Z3905⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4096,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1171 85),(R u101 Z1997 101),Z3319⟩,⟨Z499,Z1352,(R Z2325 u111 111),Z3546⟩,⟨(R (R u79 Z774 79) u111 111),Z1518,(R u101 (R u85 Z2736 85) 101),Z3764⟩,⟨Z988,(R u101 (R u65 Z1703 65) 101),(R u121 Z2939 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4017,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1046 21),(R u100 Z1845 100),(R u57 Z3112 57)⟩,⟨⟨(R (R Z324 u5 5) u15 15),(R Z4130 u60 60),(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,Z1216,Z2053,Z3357⟩,⟨(R u79 Z551 79),Z1393,(R u47 Z2387 47),Z3615⟩,⟨(R u21 (R u1 Z836 1) 21),Z1548,Z2811,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R u101 Z1896 101),Z3199⟩,⟨⟨Z401,Z4155,Z401,Z401⟩,(R u57 Z1239 57),Z2117,Z3437⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1437,(R u121 (R u114 Z2516 114) 121),Z3661⟩,⟨Z923,(R u79 Z1591 79),Z2863,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4073,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1142 21),(R u101 Z1939 101),Z3306⟩,⟨Z455,(R (R Z1312 u28 28) u58 58),(R u108 (R u100 Z2258 100) 108),Z3514⟩,⟨(R u78 Z719 78),(R u85 Z1487 85),(R Z2641 u116 116),Z3721⟩,⟨Z967,Z1653,(R Z2911 u116 116),(R Z3917 u127 127)⟩⟩,⟨⟨⟨Z181,Z4100,Z181,Z181⟩,Z1189,Z2019,Z3324⟩,⟨Z512,(R (R Z1365 u28 28) u59 59),Z2340,Z3568⟩,⟨Z794,Z1527,Z2767,Z3784⟩,⟨Z1005,(R (R Z1735 u36 36) u50 50),(R u121 Z2943 121),(R Z3939 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4024,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u108 (R u100 Z1855 100) 108),(R u121 Z3150 121)⟩,⟨⟨Z333,Z4135,Z333,Z333⟩,Z1220,Z2057,Z3390⟩,⟨Z558,Z1424,(R u47 Z2399 47),Z3619⟩,⟨(R u85 (R u65 Z868 65) 85),Z1558,Z2823,Z3832⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4055,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),Z1905,(R Z3207 u122 122)⟩,⟨⟨Z405,(R Z4161 u127 127),Z405,Z405⟩,(R u57 Z1251 57),(R (R Z2143 u44 44) u58 58),Z3447⟩,⟨(R u79 (R u78 Z648 78) 79),Z1441,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3668⟩,⟨(R u114 Z927 114),Z1609,(R Z2880 u64 64),Z3882⟩⟩,⟨⟨⟨Z149,Z4077,Z149,Z149⟩,(R u85 Z1156 85),Z1958,Z3310⟩,⟨Z469,Z1325,(R u108 (R u100 Z2267 100) 108),Z3521⟩,⟨(R u78 Z723 78),Z1496,(R Z2645 u116 116),Z3752⟩,⟨Z971,Z1657,(R u57 Z2926 57),Z3925⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4115,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1195,(R Z2034 u36 36),Z3328⟩,⟨Z521,Z1372,(R Z2353 u14 14),Z3574⟩,⟨(R (R Z801 u14 14) u15 15),Z1533,(R u114 Z2790 114),Z3791⟩,⟨(R Z1014 u28 28),(R u114 (R u100 Z1754 100) 114),(R u121 Z3028 121),Z3996⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
