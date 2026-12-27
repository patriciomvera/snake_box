import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2613220 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156577386536) (lf 57349) (lf 57349)) (lf 1333088032240467976) (lf 14698586323) (lf 3080313)) (node (lf 9887797121271134789636) (lf 3959857203) (lf 16846135515) (lf 141304359002337)) (node (lf 99516071190661) (lf 16845889723) (lf 140202833862875) (lf 3178813)) (node (lf 8117288054694580748428) (lf 181425459019852) (lf 136904835915945) (lf 3342703))) (node (node (node (lf 13221568645) (lf 126458065109076) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 972894631594852500) (lf 8255135803)) (node (lf 114909770817679) (lf 1387137825643986964) (lf 68725987057749) (lf 3449251)) (node (lf 5838659603) (lf 139100906021021) (lf 123710025179345) (lf 3490121)) (node (lf 1318945) (lf 14832738501) (lf 7449927727) (lf 3187075))) (node (node (lf 9597689991) (lf 15906218125) (lf 122609976631447) (lf 1711436585126035516)) (node (lf 10403111059) (lf 12416508055) (lf 121510733455517) (lf 3326235)) (node (lf 88520954929301) (lf 5704884293) (lf 9445746397715736690848) (lf 3408215)) (node (lf 1351717) (lf 14966989007) (lf 202317387923504) (lf 3506559))) (node (node (lf 1677795333) (lf 12819226767) (lf 136903762026649) (lf 141304358985967)) (node (lf 46732801155093) (lf 136901614280873) (lf 69825498701915) (lf 3506473)) (node (lf 6107144219) (lf 12027736550504854511622) (lf 1612349146651181126) (lf 3514795)) (node (lf 56627600613383) (lf 6510223377) (lf 1859763) (lf 126454038577176)))) (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 14698569875) (lf 141303956054201)) (node (lf 112710479126669) (lf 12550840499) (lf 14967070875) (lf 141304291885280)) (node (lf 117110136348821) (lf 1548349) (lf 140202699612375) (lf 3326269)) (node (lf 8117414157133615890572) (lf 14631420108) (lf 8389501005) (lf 3482023))) (node (node (node (lf 11074183301) (lf 123159664394326) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 47834326425623) (lf 16980598971)) (node (lf 7674638247921714299016) (lf 101716973625493) (lf 68725987057693) (lf 3244301)) (node (lf 10268893319) (lf 139100905906333) (lf 141302345490593) (lf 3244363)) (node (lf 6509830169) (lf 15906480269) (lf 69826438291503) (lf 3342715))) (node (node (lf 10134610055) (lf 7449485359) (lf 9076798002144061571222) (lf 139105067180221)) (node (lf 1220629) (lf 1107989974287270054) (lf 123709890928797) (lf 3178789)) (node (lf 101715094446217) (lf 13758931077) (lf 1892579) (lf 3539287)) (node (lf 1315079681447600132) (lf 16040714439) (lf 811091) (lf 92368640737296))) (node (node (lf 2751602697) (lf 1450033) (lf 1117012018962530456) (lf 141304358887615)) (node (lf 46732801122309) (lf 1531963) (lf 6510338135) (lf 3244331)) (node (lf 102265051635858) (lf 127008023044231) (lf 131407277777095) (lf 3309923)) (node (lf 127005338443943) (lf 123709085556881) (lf 16712130791) (lf 98966515908636)))) (node (node (node (node (lf 1409359877) (lf 1736788) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123400) (lf 1531274456545771588) (lf 1121531562716496056)) (node (lf 9961593105863934074886) (lf 12550824083) (lf 1810525) (lf 3187075)) (node (lf 7822230218758660702340) (lf 33538661785629) (lf 1843297) (lf 3350935)) (node (lf 4228128791) (lf 7315529805) (lf 16980484301) (lf 3252619))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 1540278906820018198) (lf 1144052860663316666)) (node (lf 1204243) (lf 828761849185206420) (lf 68725718491165) (lf 3178773)) (node (lf 14429642887) (lf 1564735) (lf 123709890896033) (lf 3359055)) (node (lf 53328528744465) (lf 6376005711) (lf 131407143362735) (lf 3441021))) (node (node (lf 13355901063) (lf 7449600047) (lf 123709622509781) (lf 1153060609606779068)) (node (lf 29139004465171) (lf 1107989973884518550) (lf 139103053717709) (lf 3211559)) (node (lf 6789122479188201341064) (lf 5839118407) (lf 15906414757) (lf 3277149)) (node (lf 11342749829) (lf 1712209) (lf 2056439) (lf 138548129792016))) (node (node (lf 92919001325703) (lf 3288703017) (lf 6376104027) (lf 140203773386943)) (node (lf 99516071190675) (lf 8254906427) (lf 69825364451415) (lf 3309875)) (node (lf 1286173) (lf 4765294601) (lf 131407143297191) (lf 3424615)) (node (lf 11745419399) (lf 123159329734800) (lf 17114783959) (lf 123155772080156)))) (node (node (node (node (lf 4630683653) (lf 2031736) (lf 4630683653) (lf 4630683653)) (lf 483375) (lf 121510599237843) (lf 8389615707)) (node (lf 113261375783055) (lf 29140480991253) (lf 68725718605909) (lf 3293443)) (node (lf 47830433718291) (lf 11658617006051033448476) (lf 1585320401457250336) (lf 3375433)) (node (lf 4228079639) (lf 14027432133) (lf 138554371571884) (lf 3449251))) (node (node (node (lf 4764852231) (lf 138555109113976) (lf 4764852231) (lf 4764852231)) (lf 11611185293) (lf 119311441748119) (lf 1711436586065690716)) (node (lf 10134659219) (lf 12416606375) (lf 123709890978005) (lf 3473689)) (node (lf 1261025489527685140) (lf 17114325179) (lf 9445746397716005191888) (lf 3473749)) (node (lf 123705863938193) (lf 7449862223) (lf 202317522370640) (lf 3383707))) (node (node (lf 22541666164743) (lf 16040468655) (lf 123709622509721) (lf 1720444884832075870)) (node (lf 29139004497941) (lf 12416524441) (lf 9298167940976811344076) (lf 3375401)) (node (lf 7969822190145161576584) (lf 5839052807) (lf 129757540286628) (lf 3408225)) (node (lf 810742502202318980) (lf 6510223437) (lf 2056419) (lf 1245208))) (node (node (lf 756683911430455428) (lf 97318457409680) (lf 8255135771) (lf 9445881521099197104318)) (node (lf 117110136283283) (lf 12685107355) (lf 6376054863) (lf 3506485)) (node (lf 103914386186381) (lf 1477224662940811272) (lf 9076870068535266164902) (lf 3211631)) (node (lf 1035923583082487942) (lf 5704933395) (lf 2023639) (lf 98967321215016))))) (node (node (node (node (node (lf 155655) (lf 138549740404776) (lf 155655) (lf 155655)) (lf 1333091880732508168) (lf 14295916691) (lf 3080313)) (node (lf 86321394720901) (lf 3557187603) (lf 14832853147) (lf 141304358969569)) (node (lf 117108257235077) (lf 12550824091) (lf 123710025162959) (lf 3244349)) (node (lf 8117414157133615939732) (lf 1695949) (lf 16712016041) (lf 3375473))) (node (node (node (lf 10000375941) (lf 136353669906516) (lf 10000375941) (lf 10000375941)) (lf 12483674284) (lf 990909030104334484) (lf 13946306041455445753914)) (node (lf 97317584773257) (lf 1387141674136010772) (lf 53332555767837) (lf 3514795)) (node (lf 5838659591) (lf 103915996946589) (lf 141302345490649) (lf 3539273)) (node (lf 2214830105) (lf 15906480325) (lf 8523735119) (lf 3219847))) (node (node (lf 10134560903) (lf 3288719399) (lf 118211661586583) (lf 141304224768237)) (node (lf 14161207443) (lf 12013854871) (lf 139103053766813) (lf 3522847)) (node (lf 101715631349911) (lf 5704818693) (lf 9445746396616225063072) (lf 3424599)) (node (lf 29140078370853) (lf 16040730831) (lf 1007715) (lf 3539327))) (node (node (lf 2751537157) (lf 16040583343) (lf 136904298930329) (lf 141304358985951)) (node (lf 29139004465157) (lf 136901614280857) (lf 6510338139) (lf 3522857)) (node (lf 6107389979) (lf 127008023109831) (lf 1612349146651181094) (lf 3539297)) (node (lf 1324083581899038726) (lf 663569) (lf 1728691) (lf 136349643374616)))) (node (node (node (node (lf 1204359) (lf 117659824472116) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 981902380739747986) (lf 1153058410315186392)) (node (lf 112710479093893) (lf 12148170899) (lf 14698569883) (lf 141304291852512)) (node (lf 117110136283269) (lf 33539064504349) (lf 140202699579599) (lf 3244351)) (node (lf 2214813719) (lf 1679437) (lf 8389500973) (lf 3539313))) (node (node (node (lf 13221666949) (lf 126458199326806) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 52232641372183) (lf 17114816731)) (node (lf 7674638256168252850316) (lf 103915996881045) (lf 68725718556749) (lf 3244303)) (node (lf 118207768879239) (lf 851282596235411612) (lf 123709890961617) (lf 3260747)) (node (lf 6509830161) (lf 8707854109071898083468) (lf 13503584176538181550126) (lf 3375485))) (node (node (lf 11208351879) (lf 4228243495) (lf 9076770979996205891734) (lf 139104127525053)) (node (lf 15944596496403) (lf 1107989974287270038) (lf 139103322218701) (lf 3227941)) (node (lf 119309428007061) (lf 14295801989) (lf 15906709701) (lf 3391835)) (node (lf 11611218085) (lf 13893165199) (lf 811059) (lf 1179664))) (node (node (lf 2751668233) (lf 26941189333009) (lf 1117015867454570648) (lf 141304358756543)) (node (lf 83417800140907063963435012) (lf 4228358203) (lf 69825498701903) (lf 3260715)) (node (lf 119857237680274) (lf 117661570228358) (lf 131407277777063) (lf 3342691)) (node (lf 11342766215) (lf 123159329751244) (lf 16712130775) (lf 1277980)))) (node (node (node (node (lf 2483101701) (lf 1753174) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034107016) (lf 1531274456545771540) (lf 1153058409375531192)) (node (lf 96216999387271) (lf 1482805) (lf 53332555817045) (lf 3195139)) (node (lf 7822230220957683957892) (lf 68723570810925) (lf 53332690051105) (lf 3547567)) (node (lf 6375612439) (lf 6241755205) (lf 16980484269) (lf 3375481))) (node (node (node (lf 1543577607) (lf 139653010145376) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 1540282755446259734) (lf 2072701)) (node (lf 1543675923) (lf 846776247694688404) (lf 105180088500219139439820828) (lf 3375385)) (node (lf 963853893275631750) (lf 8523341883) (lf 141302345441489) (lf 3375445)) (node (lf 10625756950164750401552) (lf 6375989319) (lf 140203773255855) (lf 3506557))) (node (node (lf 13356032135) (lf 11879702695) (lf 136903762043093) (lf 1139548160517701820)) (node (lf 46731190509587) (lf 12416622761) (lf 121510330736797) (lf 3227943)) (node (lf 7969714099905612644488) (lf 6912860231) (lf 129757943185604) (lf 3342685)) (node (lf 12148121765) (lf 6510223439) (lf 2023651) (lf 85772107743256))) (node (node (lf 84122371432581) (lf 3288670225) (lf 8255152219) (lf 9445881521099734106334)) (node (lf 117108257235091) (lf 8254873627) (lf 6376087639) (lf 3375413)) (node (lf 51129237069845) (lf 5436399625) (lf 9076870068535266394310) (lf 3457383)) (node (lf 15503581351) (lf 1728595) (lf 2089207) (lf 126454307012636)))) (node (node (node (node (lf 4630814725) (lf 2064508) (lf 4630814725) (lf 4630814725)) (lf 163831125229612) (lf 117112149942421) (lf 8389615675)) (node (lf 113261375774854) (lf 33538661720085) (lf 51133398294557) (lf 3326211)) (node (lf 1677910023) (lf 11658900734477227884572) (lf 1585320401323032608) (lf 3408201)) (node (lf 6375858199) (lf 14832771277) (lf 1957999) (lf 3473785))) (node (node (node (lf 2617434119) (lf 139654620758136) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 122610110881991) (lf 1711436586065690684)) (node (lf 10403094675) (lf 12416606359) (lf 139103322218715) (lf 3490073)) (node (lf 1261021641035644936) (lf 17114325167) (lf 8302034753247350751392) (lf 3490133)) (node (lf 123705863905425) (lf 7449731087) (lf 202317522370608) (lf 3408255))) (node (node (lf 1677795335) (lf 12819226791) (lf 136903762043033) (lf 1720444884832075838)) (node (lf 46731190542357) (lf 16711622825) (lf 8265136760400524181660) (lf 3408169)) (node (lf 7969822190145161560200) (lf 6912794631) (lf 129757942939812) (lf 3440993)) (node (lf 1368103) (lf 663629) (lf 2056403) (lf 116558433779736))) (node (node (lf 756688309476966532) (lf 97318457376912) (lf 104576584825608357357961242) (lf 9445881518900173848766)) (node (lf 86321931657349) (lf 16845873339) (lf 8523604055) (lf 3522869)) (node (lf 103914654638229) (lf 180324605132808) (lf 9076870067985174806694) (lf 3244399)) (node (lf 1384489) (lf 6107619411) (lf 2039929) (lf 1376296))))) (node (node (node (node (node (lf 141838207991812) (lf 139649252048936) (lf 141838207991812) (lf 141838207991812)) (lf 1333091880732491784) (lf 14698602707) (lf 3080313)) (node (lf 95117487743109) (lf 1378133375302656018) (lf 14967070931) (lf 141304224751841)) (node (lf 117110136316053) (lf 16845856923) (lf 140202833862871) (lf 3277117)) (node (lf 8117414157133615939724) (lf 1794253) (lf 136355080093864) (lf 3441009))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 990910679573102740) (lf 17114833147)) (node (lf 6493974569610265067656) (lf 103916265447589) (lf 68725987057741) (lf 3547567)) (node (lf 10268893331) (lf 139100905971885) (lf 123710025179297) (lf 3162443)) (node (lf 6509830173) (lf 13758931085) (lf 8523735087) (lf 3277179))) (node (node (lf 11208302727) (lf 4228259887) (lf 9076798002144061571270) (lf 141304224768189)) (node (lf 14161240211) (lf 12819161239) (lf 123709890928845) (lf 3244321)) (node (lf 88520954912905) (lf 1459212463857246212) (lf 1859683) (lf 3473751)) (node (lf 29139809902597) (lf 14027448463) (lf 1007699) (lf 83572547584016))) (node (node (lf 22541666230281) (lf 16040452239) (lf 1117015867454570708) (lf 141304358953199)) (node (lf 46731190509573) (lf 136901614182553) (lf 53332690001999) (lf 3162411)) (node (lf 10404369013426366930962) (lf 118211393151111) (lf 1612345298024710182) (lf 3162467)) (node (lf 1324114368627269638) (lf 6510223377) (lf 1126035161941164210) (lf 138548666662936)))) (node (node (node (node (lf 9798992004) (lf 136351522422836) (lf 9798992004) (lf 9798992004)) (lf 8560081976655523119240) (lf 1744981) (lf 1153058410315186360)) (node (lf 112711552966797) (lf 1532083) (lf 16846119067) (lf 141304157634784)) (node (lf 6641530511650192507012) (lf 68723570860085) (lf 1008928926708973774) (lf 3277119)) (node (lf 6375612443) (lf 5436448837) (lf 7315497005) (lf 3359091))) (node (node (node (lf 13221798021) (lf 138552827412566) (lf 13221798021) (lf 13221798021)) (lf 7315234853) (lf 1540282755446358086) (lf 17114816699)) (node (lf 7674638256168252850312) (lf 846777897163571364) (lf 51132995575837) (lf 3522833)) (node (lf 14429659287) (lf 1135011022429913260) (lf 141302345474265) (lf 3293515)) (node (lf 18143888220177) (lf 1695823) (lf 140203773452495) (lf 3391869))) (node (node (lf 13355835527) (lf 3154436111) (lf 9076798002144061472918) (lf 1153060609606910172)) (node (lf 29138736029715) (lf 1107986675349635222) (lf 123709890863261) (lf 3309861)) (node (lf 119309428072601) (lf 116561924366468) (lf 15906709669) (lf 3490139)) (node (lf 99517145063557) (lf 16040845519) (lf 679987) (lf 116557896908816))) (node (node (lf 84122371432583) (lf 3288719401) (lf 1117015867454554264) (lf 140204578824415)) (node (lf 83418980732527781374738436) (lf 8254890043) (lf 6510338127) (lf 3309867)) (node (lf 119859250954395) (lf 126457663250566) (lf 128108608413863) (lf 3359079)) (node (lf 15503532199) (lf 114912791199888) (lf 2040055) (lf 116558702215196)))) (node (node (node (node (lf 4630585349) (lf 1835104) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 1531270608053633044) (lf 2056315)) (node (lf 113809185431687) (lf 33538661834789) (lf 68725987057755) (lf 3227907)) (node (lf 1237015) (lf 68723570810909) (lf 1585320401457348688) (lf 3178821)) (node (lf 4228128783) (lf 7315497029) (lf 15906480301) (lf 3408249))) (node (node (node (lf 2617319431) (lf 138553901154406) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 122610110882003) (lf 68727731888189)) (node (lf 3422740499) (lf 846777897163456660) (lf 105181121531399715726917660) (lf 3408153)) (node (lf 1253401) (lf 8523341871) (lf 123709622460577) (lf 3391829)) (node (lf 88521223381137) (lf 7449731143) (lf 131407076245678) (lf 3539325))) (node (node (lf 7305658333200028598407) (lf 12819243183) (lf 119311441764505) (lf 1153060608667254972)) (node (lf 46732801122323) (lf 12416622745) (lf 139103053717661) (lf 3309863)) (node (lf 7969822190145161576596) (lf 5302181895) (lf 129757943185572) (lf 3318163)) (node (lf 11611185285) (lf 663631) (lf 2023635) (lf 92369177608216))) (node (node (lf 92919001325701) (lf 97318390276241) (lf 6241869851) (lf 9445881521099734106302)) (node (lf 99516339626131) (lf 94905178124558541550665754) (lf 8523604059) (lf 3391797)) (node (lf 88521223397525) (lf 5436383241) (lf 9076870068535266394278) (lf 3309933)) (node (lf 127005338427527) (lf 5839167571) (lf 16577781975) (lf 138548935098396)))) (node (node (node (node (lf 9463472261) (lf 2080894) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 990910679573217476) (lf 8523833435)) (node (lf 82209907429028706310520840) (lf 1387141674136125476) (lf 68725718605853) (lf 3350935)) (node (lf 5838675991) (lf 103916399665309) (lf 123710025212121) (lf 3424585)) (node (lf 10551816850932691550222) (lf 15906513101) (lf 8523735143) (lf 3506553))) (node (node (node (lf 4764917767) (lf 139654889193596) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 119311441649815) (lf 1711436586065559612)) (node (lf 12013707411) (lf 12819308711) (lf 123709890977949) (lf 3522841)) (node (lf 1261025489527685128) (lf 139650796044462) (lf 9445746397716005191840) (lf 3539285)) (node (lf 123156108116120) (lf 100949364644900102929432590) (lf 1657385143260282928) (lf 3441023))) (node (node (lf 2751537159) (lf 11745419407) (lf 136904298930389) (lf 1720444884831944766)) (node (lf 29138736029701) (lf 16711622809) (lf 1826911) (lf 3424553)) (node (lf 1946378259) (lf 56630687948871) (lf 1892455) (lf 3473761)) (node (lf 25841275035655) (lf 6510223437) (lf 2056371) (lf 117657945423896))) (node (node (lf 756688309946753158) (lf 97318323159184) (lf 14967087323) (lf 9408965512754617893054)) (node (lf 99516339658901) (lf 12819325107) (lf 8523604047) (lf 3391803)) (node (lf 121506840682645) (lf 180325276237832) (lf 16712016103) (lf 3285391)) (node (lf 26940786663433) (lf 5839151123) (lf 3080313) (lf 116559507521576))))) (node (node (node (node (node (lf 1106053) (lf 1474612) (lf 1106053) (lf 1106053)) (lf 128104447402121) (lf 14430134419) (lf 3080313)) (node (lf 95118293082253) (lf 1482931) (lf 16846151899) (lf 141304291885304)) (node (lf 99516339626117) (lf 9224227824150620029082) (lf 140202833862863) (lf 3309885)) (node (lf 8117414155484147122316) (lf 1794255) (lf 1941613) (lf 3457393))) (node (node (node (lf 13221601413) (lf 139652204838996) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 1761367) (lf 16980599003)) (node (lf 7674566190327676371080) (lf 103916265447573) (lf 53332555702301) (lf 3383707)) (node (lf 118207768879251) (lf 139100905971869) (lf 141302345490641) (lf 3195211)) (node (lf 2214797329) (lf 15906611405) (lf 69826438291535) (lf 3309947))) (node (node (lf 13355786375) (lf 3288719375) (lf 8191327264458147414166) (lf 139105067180253)) (node (lf 7748434236364146507923) (lf 855785096216887446) (lf 139103322218709) (lf 3326241)) (node (lf 101715631349909) (lf 14295867589) (lf 23757373539) (lf 3490135)) (node (lf 1315075283132653572) (lf 14966972615) (lf 1007667) (lf 85771570872336))) (node (node (lf 1677860873) (lf 8781505959783715618958) (lf 1008925627905638552) (lf 141304358887647)) (node (lf 46732801187861) (lf 1116994424494424216) (lf 69825498701911) (lf 3195179)) (node (lf 102814874558611) (lf 127007486173319) (lf 1612349146650951718) (lf 3228003)) (node (lf 11745435815) (lf 123709085573265) (lf 17114800375) (lf 92369446043676)))) (node (node (node (node (lf 1089541) (lf 138550545711156) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 51132995510293) (lf 1153058410315055288)) (node (lf 918828892453707908) (lf 1466515) (lf 9224371956933029675162) (lf 3162371)) (node (lf 7822122132367603810436) (lf 68723570860061) (lf 1144037465621479630) (lf 3326271)) (node (lf 2214780943) (lf 6241787981) (lf 1639378441399271468) (lf 3391859))) (node (node (node (lf 7231862348606289805445) (lf 139652339056726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315365933) (lf 1540282755446358038) (lf 16846119099)) (node (lf 7674638256168252833928) (lf 846777897163571348) (lf 68725718556701) (lf 3490067)) (node (lf 14429642899) (lf 1135011022429847708) (lf 123709890961569) (lf 3342667)) (node (lf 53328528777241) (lf 5436465223) (lf 140203773452463) (lf 3416479))) (node (node (lf 11208417415) (lf 7449468967) (lf 9076798001593970114710) (lf 1153060609606910140)) (node (lf 46730922074131) (lf 1107989974287171734) (lf 139103322218653) (lf 3326245)) (node (lf 119309428007049) (lf 1630279) (lf 15637979301) (lf 3178845)) (node (lf 12148088997) (lf 16040714383) (lf 1666398938913718322) (lf 123154966773776))) (node (node (lf 92918464454791) (lf 26941055115281) (lf 1794139) (lf 140204578824383)) (node (lf 86321931657363) (lf 4228341787) (lf 8523620447) (lf 3326251)) (node (lf 119859250946194) (lf 5436399685) (lf 127008828350631) (lf 3408231)) (node (lf 127004935774343) (lf 123159329751184) (lf 17114783975) (lf 117658213859356)))) (node (node (node (node (lf 2483200005) (lf 1884262) (lf 2483200005) (lf 2483200005)) (lf 483373) (lf 1531274456545656852) (lf 8523849851)) (node (lf 113811198713999) (lf 33538661834773) (lf 53332555816989) (lf 3252619)) (node (lf 1677910035) (lf 68723570745373) (lf 1585320401457348640) (lf 3342663)) (node (lf 6375858209) (lf 7315628109) (lf 139104127393965) (lf 3424633))) (node (node (node (lf 4764803079) (lf 139653412798566) (lf 4764803079) (lf 4764803079)) (lf 12684992677) (lf 119311441748167) (lf 68726792364093)) (node (lf 82814444134824463330082835) (lf 12819308723) (lf 105181121517887267174711324) (lf 3424537)) (node (lf 10330320810210796666888) (lf 1432213954964701230) (lf 141302345441441) (lf 3424597)) (node (lf 123705863938201) (lf 5302181903) (lf 139654017433774) (lf 3359103))) (node (node (lf 1122313) (lf 11879702671) (lf 136904298930391) (lf 2089087)) (node (lf 15944596496389) (lf 16711622837) (lf 139103053652125) (lf 3326247)) (node (lf 7969822186296669536392) (lf 6912925767) (lf 127558517031076) (lf 3375457)) (node (lf 12148056197) (lf 6510223439) (lf 2023603) (lf 98966247473176))) (node (node (lf 92919001391241) (lf 97318457409704) (lf 6376087635) (lf 9445881521099733975230)) (node (lf 117108525670547) (lf 12819341499) (lf 69825364418639) (lf 3424565)) (node (lf 103914654638235) (lf 180325276237892) (lf 9076843046387410583718) (lf 3342701)) (node (lf 15503515783) (lf 6107603027) (lf 2023655) (lf 139648446742556)))) (node (node (node (node (lf 10000343173) (lf 117661971955796) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 990910679573217428) (lf 8523833403)) (node (lf 88520417992841) (lf 1387141674136125460) (lf 53332555767885) (lf 3416479)) (node (lf 47830433718279) (lf 139100906021045) (lf 141302345490653) (lf 3457353)) (node (lf 10551960982613844508686) (lf 14027432077) (lf 7449927759) (lf 3539321))) (node (node (lf 4765048839) (lf 15906349229) (lf 122609976631495) (lf 14020088513050138345532)) (node (lf 14161191059) (lf 12819308695) (lf 139103053766869) (lf 3244315)) (node (lf 1261025489527668744) (lf 1613893) (lf 9445746397716005126304) (lf 3359063)) (node (lf 123156108116112) (lf 14027448519) (lf 202317522141232) (lf 3473791))) (node (node (lf 22541666164741) (lf 16040452263) (lf 123709622493337) (lf 1720444884026638398)) (node (lf 46730922074117) (lf 101716973658265) (lf 53332690034775) (lf 3457321)) (node (lf 3959660571) (lf 56630687883271) (lf 61029808136231) (lf 3490145)) (node (lf 56628003282983) (lf 794705) (lf 1859795) (lf 123155503644696))) (node (node (lf 756688309946753156) (lf 1466419) (lf 14832853203) (lf 141304359002361)) (node (lf 117108525703317) (lf 12819325083) (lf 123710025195735) (lf 3440955)) (node (lf 6936696433977169445004) (lf 180325276221448) (lf 15638257833) (lf 3309935)) (node (lf 1333091880732508196) (lf 14430150867) (lf 3080313) (lf 117659019165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb3a41fc3570859 0x1432163c2c70bae 0x178c24282d10882 0x1adc3cc875a859f) (w 0x121614382ca8883 0x1ade08381cd0569 0x10ba420c6170cb9 0x8e40bf484387ea)) (q (w 0x17142084845846e 0x171432e48478c72 0x1a9c39f84329093 0x212e274813d0d66) (w 0x1112426c4e90865 0x1cfa427c5f10a16 0x1ebc3d648518f72 0x61a42ac75910a7))) (q (q (w 0x120c3c3a50742 0x15d242bc05900be 0x196a42cc5d70bc2 0x73c159485b8b3a) (w 0x17542ed867290bb 0x5d405d816890bf 0x62417c816e8177 0x214435941758302)) (q (w 0x218e2e6842e90c3 0x107c01580f70019 0x176c20f4865883a 0x189432648678c9a) (w 0x21ae1fa841290d3 0x32436c5f10891 0xdb2437c0f10202 0x21c622384490bea)))) (q (q (q (w 0x1132439c7b90f6d 0x2132223c4470baa 0xb943fd444d823a 0x21a2426c81905cb) (w 0x1a1440a48758cfe 0x1fea43cc81b10ef 0x1ee43c942df85be 0x107a43dc6010f6e)) (q (w 0x1ee4399487d820a 0x19fc40d487f8e7e 0x1c9a441c81d1103 0x189432848858f46) (w 0x22263dc8756910f 0x223628c888b8f6e 0x1e36353878d0b9d 0x1a0431283250ca1))) (q (q (w 0x224633f860a911f 0x1d12449c7990ded 0x1cd244ac7730f12 0x22663ac88978f5e) (w 0x226e3fd85831031 0x1f6444ec2d90ff5 0x2226444873e913f 0x1d843af48a1885a)) (q (w 0x229642687d89147 0x1962453c7990e6d 0x22ae21688a98b8a 0x193a456c2df0fb1) (w 0x1a0444348af8c4a 0x22ce3dc87829163 0x1e7245ac2df100d 0x1d7c45bc6010d46))))) (q (q (q (q (w 0x1bb43aa872c8ebf 0x183a45cc21b0702 0xa2c15748bb8bd6 0x3e400648bd81f2) (w 0xedc1dd88aa917f 0x86c34e86ee876f 0x1bd43d787948777 0x23061ff841e8ddf)) (q (w 0x1942461c5f30595 0x135420f48c5864e 0x13042698388918f 0x232e11882229193) (w 0x1be2466c7af0de9 0x1054150873b0ec2 0x234644c851a919f 0xaba2bcc5f70af1))) (q (q (w 0xce411148d3864e 0x235e468841691ab 0x183246cc7610e75 0x205246dc5e70cfe) (w 0x1e643cb48dd836e 0x238644b879491bf 0x238e1fa8601082a 0x19723b6c7b90ed9)) (q (w 0x178c16648e58c3a 0x189c24748e78baa 0x23ae2f982cc91d3 0x1052261c4c30711) (w 0x1bb410d48ed8b9a 0x23be2f3860e8ddb 0x23123dbc8b30f6d 0xe841c448b3899e)))) (q (q (q (w 0x23842fe48f188fa 0x23d62fc82cc91e7 0x1ec2469c28711a5 0x232443248939126) (w 0x23263cc87b090cb 0x224e15188930c79 0x179245fc10b117d 0x23c420f48f78902)) (q (w 0xb5c3eb48f18842 0xd1c20e48f985ba 0xe8c2cc48fb8712 0x18be31785e491fb) (w 0xa7a47fc2d70c21 0x13a421649018b9a 0xe0444287789207 0xdac1ff8864910b))) (q (q (w 0x1e643a1490580a6 0x242621687bd120f 0x1d6c485c7990e39 0x243e28c837d121b) (w 0x19ca488c2bd0cf5 0x1a43e249138c4a 0x245e3c88694922b 0xd1248cc0050dd2)) (q (w 0x1c94348891b8e2a 0x8ec2cc491d8702 0x88a48fc5530aae 0x1e6436e4921864a) (w 0xc7c49046dd8f0a 0x1448b87289243 0xc0431849178702 0x248e14785e50596)))))) (q (q (q (q (q (w 0x249634f87ad0c79 0x249e28d88550c79 0xac2494c34b123d 0x139c216492b850e) (w 0x1cd43d7871a925b 0x24c611a8554925f 0x1792499c5910aa9 0x88a148c2910c52)) (q (w 0x130a49ac3210652 0x97404d44c389ae 0x1a6e34e869a926f 0x23f234ec28b018d) (w 0x15541098557046a 0x32109c2e1039e 0xa342f2493981ea 0x1d1e3b087469277))) (q (q (w 0x18e249ec28d0445 0x7042ab493f8c2e 0x250e2e484149283 0x104a4a2c6270bc9) (w 0x2526251894781ce 0x155a4a5c4670c15 0x16441c4494d867e 0x25461ef8518929f)) (q (w 0x24424a9c8550a35 0x10ee305860d0876 0x18e2450c8a10a2d 0x104c39b86a10f62) (w 0x255e1ef851a92ab 0x6a422688890a2d 0xdac1e3891092b3 0x10ee21d80530c1a)))) (q (q (q (w 0x10ea488c4530c15 0x10ee2b8856d0bd2 0x11324adc62d0445 0xdf438c86a70e7e) (w 0x1fec4aec3df00d6 0x474425495f869e 0x212a4b0c1a91097 0x257c409484b80d6)) (q (w 0x258e3b0872092bf 0x1af24afc1ed12bd 0x259609f86bd8d4a 0x17a44af89111021) (w 0x14624afc7d90ada 0x17a4306496787ca 0x25ae06d87e892d3 0x105c453c8a70f61))) (q (q (w 0x155c2c3833f0c72 0x1714209496d8aaa 0x1a8c3d8873b0c7a 0x1bde37b86f90d42) (w 0x1cee34b86950009 0x104a4b7c1c112d9 0x1ec42e686a10e6e 0x1cde37b863d053e)) (q (w 0x1ec620b892f06f1 0x24b221dc43b1039 0x25c61fa841310fe 0x25ce15085cd0825) (w 0x8024bac6f50e6a 0x1b6c035897783b6 0x38425089750d3e 0x15b44b7895f0fb2))))) (q (q (q (q (w 0x1f6407084a10ade 0x1b6e21d861712be 0x1fea4afc1b10a35 0x183236dc1ed0db6) (w 0xb5c403496f85ae 0x17a430686db12f3 0x101431746db8ada 0x25ee1ca86388c5f)) (q (w 0x25f60f9893d0595 0x341a683851245 0x248e2a98555005a 0x1b8a4bfc2870559) (w 0x24341bc46e38d4a 0x7a411149818a36 0x2616035837a9307 0x184421e84371245))) (q (q (w 0x261e1ef837c9247 0x6a428d498980d6 0x1a9635286fa9317 0x86a37dc3df0f61) (w 0x18cc34447b19232 0x1b6e36d85110cae 0xd3248cc1d312fd 0x155c010898d8746)) (q (w 0x84e0e782130aaa 0x248e02982d71245 0x146a4c7c2d71255 0x6c44c04991921a) (w 0x1fec3e5806b07be 0x88c12e82530152 0xe942f289230c5a 0x1ec203828b0732)))) (q (q (q (w 0x73c0e9800d069a 0x154c2aa833f005a 0x257a491c053069e 0x94c05487cb07be) (w 0x88c1d4839d04ba 0x20124afc62d0b32 0x1c6c3ac895f1312 0x185431c87ad0d3e)) (q (w 0x1ec203828b0bca 0xd3c0e981d7001a 0x257e2c3863300a6 0xe8c1a6802b131d) (w 0x248c109895f0aae 0x7044ba42138c66 0x1c6c19f869f0aae 0x201c07089870df6))) (q (q (w 0xa7a37dc4a100d6 0x1c6e2e386f78dee 0x84c0f686fb0ff5 0x15b42f4834f0db6) (w 0x128420687d90ade 0x1b6e374821a8427 0xe02374c1a1027d 0xc7411146fb8e52)) (q (w 0x257e3f589238646 0x10444bac5c50c79 0x260634f87350f5a 0x1d743c3c7890f0d) (w 0x26464c889869327 0x101c148499587be 0x7440e5800d0446 0x1bd43d786b48523))))))) (q (q (q (q (q (q (w 0x266611b81d8932f 0x261c39186e30401 0xb2a391c7fb00d6 0xd3c391499b867a) (w 0x1c8e3ec81c103b6 0xa424cec237055d 0x7a42b780530bd2 0x38415041e98e46)) (q (w 0xab432285e48523 0xf7c4a683788e47 0x25363c4871e86f3 0x4fc1bc899f8d72) (w 0x25ae070896a86f3 0x25fa4d0c92f0829 0xfac05749a385ae 0x24cc1a68021004e))) (q (q (w 0x6c413487cb0aae 0x3841bc82030342 0x1a8c370840d0a22 0x1fec03589870e42) (w 0x10dc39141b1869e 0xb5c143860d0c22 0x76c2f481b1100e 0x1f641b1856f0ada)) (q (w 0x1f220d8c1ed03d2 0x146a0f4c06b00ce 0x12121bcc13f0882 0x164c2aa46a385ae) (w 0x26960d787ea8e47 0x1ad24d3c5c70cb9 0x127c20849a9912e 0x1a4434780049357)))) (q (q (q (w 0x84c0d8881a8d1f 0xabc01489388363 0xa1c16b89231346 0x1a463c486de8427) (w 0x128c28b46df8d72 0x26b608a84329273 0x22824acc4e912b1 0x4e24d7c3f50942)) (q (w 0x25624d8c4131352 0x6c440984a1069e 0x84a4acc81b0fb2 0x215c4b0421383e6) (w 0xe0439486970d2a 0x171c14186590b46 0x105419f89410522 0x1fac109880701c2))) (q (q (w 0x14c251849f0926 0x1bcc273856f0ada 0x1ef439f86a70e66 0xfd449687430d42) (w 0x1a560f687fb069e 0x84c40380e112e1 0x1a5428b81af0fd6 0x24b439f86a70eae)) (q (w 0x204c44183f509ce 0x6c43198053069e 0x19d2109c9590fb2 0xfd449646958c4a) (w 0x6c4109894a8d2f 0x15b428885e9081a 0x84e030813e8363 0x6a4350c3df121d))))) (q (q (q (q (w 0x1fec40e806b09ce 0xaf434a87d9069e 0x17a42b8856d0c1a 0x114c40946a783da) (w 0x6c435388110e53 0x1a9e2b685e90c16 0x24ea3a1c1b11021 0x1a8242bc2230c86)) (q (w 0xd3c3fd81a900d6 0x1a860f687d909de 0x220a496c4e9105d 0x1a8635386330d42) (w 0x32353c1ed0ff5 0x1794201894b83ae 0x25c61a5855692b3 0x8dc11182fb12b1))) (q (q (w 0xb5c143898f055e 0x14c2f488bf03e6 0xbec19749598ade 0x256440849b3847e) (w 0x37409f41b18362 0x219643287ea92b3 0x2aa4dac05306d5 0x171c31e49b7810e)) (q (w 0x1bd43d689b9853e 0x114c482469f8d3e 0x222428c46f5936a 0x267c09e47ad8866) (w 0x26d60d487d8920b 0x26d43fd834f1095 0x212e0f687d91026 0x179435a86151249)))) (q (q (q (w 0x3642548315027e 0x219403589a50572 0x114c1ff86f50c22 0x17a43fd884b06c6) (w 0x1f642b7856d00a6 0x1a8440d81ed0e86 0x21961a584249097 0x17924dac3df0f59)) (q (w 0x1fe24ddc403051e 0xd3c425880b12ba 0x7b41b181b10fb2 0x3244b2876292bb) (w 0x1ac26e88f10a2e 0xb6c16087f910e2 0x14c1b5845307fe 0x1bd43f481af0952))) (q (q (w 0x114c308884b101e 0x6c435087d906d6 0x14c2b6874312ba 0xb7430841b18bd2) (w 0x17a437ac4610d43 0xfaa3a1c1b10ada 0x6d405280ad0112 0x212e16e81b08fd3)) (q (w 0x12142f281250815 0x8dc11182f705f6 0xa1c0f9898f055e 0xdac1c3880710de) (w 0x17a4425861108b6 0x6c42b7856d00a6 0x116c30847438e86 0x6c416e856d0bd2)))))) (q (q (q (q (q (w 0x1d1434b88829097 0x1a5e1bb871f0f12 0xd3c34b833f123d 0x1a5e416856d0ade) (w 0x1a5a38fc073014d 0x14c1b5838307be 0x102c42b46979096 0xb400485550e46)) (q (w 0x102c2f24857869a 0x88c0ec828d0012 0x154c2ab86430b26 0xa4c34b864390ae) (w 0xdac1c3838303e6 0x7b42b7884b00a6 0x1a5e2b685e90e86 0xe1c34b86431049))) (q (q (w 0x14c425836b0706 0x1d0c0f681f30526 0x18342f4856d0ade 0x6c416e856d0bd2) (w 0x15bc23086108adf 0x6c42b685e905ba 0x190e3dc86d88adf 0xfd425188d11291)) (q (w 0xc5407386f68d2f 0x1d0e1ff84488def 0xc0e18283030bc9 0xc162c583130c75) (w 0x1452412c45b0d41 0x15c0a8484b9112 0x10cc4c380c9022a 0x1cd439f871d10d6)))) (q (q (q (w 0x1d6c3d787b90f32 0xf7c28a87590eae 0x26bc0d084e905ba 0x12840d8834f09d2) (w 0x1c7a2b7c8130ade 0xbe4196471f8106 0x215e18a87ea8e6b 0x15b42f486f51021)) (q (w 0x17a4412856f0362 0xcba0d8c1b10ada 0x75c158456f846e 0x19643db85ba904b) (w 0x154a3dbc5a504da 0xcfc212486f8b2a 0x23461df853a90e3 0x207434181b11029))) (q (q (w 0x1a0c40a443b8876 0x25761ff842091e3 0x18f237bc4af0ded 0x12bc4358965914e) (w 0x1842435c31501ce 0x1ac10149af88a6 0xd5c27d8432937b 0x27062e48560937f)) (q (w 0x115c45d49c38862 0x27161f1837c9177 0x185c25789650825 0x271e2ce865892cb) (w 0x22e24e4c4af0825 0x183a0afc15f02c2 0x87c19e416188ba 0x15242bb49cb843a))))) (q (q (q (q (w 0x4ca4e6c5e90afa 0x88a4e7c009000e 0x24bc1bf49d18b5e 0x274e17b832e925f) (w 0x11124eac5030889 0x112a4ebc40509fe 0x27662fc812f080e 0x104a321c6430e7d)) (q (w 0x183239fc84310fe 0x2254218487f8afa 0x17a443f49db8ace 0xdf44cf813690ff) (w 0x14402982cc826f 0x27761e485b6933f 0x15d24efc5c90ac9 0x1e643c249e18a92))) (q (q (w 0x2796022815893c7 0x14f23b9c7890ee5 0x10823c4c4ff097a 0xd3c2bd49e78a9e) (w 0x56400f815493d3 0x17a42be861093d7 0xabc17b856e93db 0x278c38e456f8562)) (q (w 0xf8c1bf85c10e3b 0x23243cb49e380d2 0x185c3cbc5fd0c7a 0x27be42887929193) (w 0x27c61ab85fd0866 0x27ce2fe89ef085d 0x21ec42049f587ea 0x27e6228874293ef)))) (q (q (q (w 0x23862fe88e10825 0x232a4fdc5870ab1 0x11c2bb48cb84aa 0xdf445b872093fb) (w 0x22de47989c88e43 0x1082479c9ef0bf9 0x842ab49ff820a 0x280e19f837e9403)) (q (w 0xac2502c3e306fd 0xffc4ff4a078bc2 0x1a6e34d800493ff 0x1562504c505088d) (w 0x1a41bf4a0b846a 0x283e0fb82cc941b 0xcf2508c3570acd 0xcec46a433d85ee))) (q (q (w 0x284e110832e91ab 0x19d450ac25f0591 0x285e2f986250676 0xa1c242825b0599) (w 0x286e2fb84849433 0x10b250ec7930bf9 0x286419e4a1f91e6 0x2674158433d890a)) (q (w 0x2886282886c933b 0x288e0ed8331058d 0x1f2a512c59d0b75 0x6ec3e54a2784e6) (w 0x28ae1ab88169453 0x194a516c8d50909 0xaba517c5870c2a 0x28b219ec287067a)))))))) (q (q (q (q (q (q (q (w 0xd5c4ed4a2d8be6 0x285c49049db8b3a 0xfd44b24a17850e 0x13c1644a3181b6) (w 0x1dc63cc87709467 0x107a3ccc3e30f89 0x39c4e44a35898e 0x1cfe1fa873e946f)) (q (w 0x1932361c7130d85 0x174433d4a398a96 0x13ec42046798cf2 0x12e02589368cf7) (w 0x2442351c5ed0d45 0x17b44b749118bd6 0x25be2f589ae926f 0x27fa4d7c6491365))) (q (q (w 0x6d438f49b388aa 0x26fe08e89be8e3f 0x25f2167c5d5059d 0x13dc1db497d8bee) (w 0x278e13989e2876f 0x1234cc6990009 0x1abc05b40058d26 0x1a4e372821a816f)) (q (w 0x86a357c6e70435 0x1bc4142421b8dd6 0x1b9637e82f4850b 0xe0217ac6ff05e9) (w 0x1c9c1c046e78e4a 0x1bc639583808dd7 0xe0237ec72d0701 0x1cc41de43818e5e)))) (q (q (q (w 0x1bfe3a5847a877b 0x151a23dc74d08f5 0x1dac2a347258ece 0x1cae3b485468e4f) (w 0x173a2a3c7650a8d 0x1e9431145cf8f1e 0x1cbe3d486228e5b 0xef2311c7a70c45)) (q (w 0x1ebc37243bd8f72 0x1bfe3d786fe8dcb 0x1aea2e7c7af0b9d 0x1d8405b46bb8ec2) (w 0x11ee3b0847a816f 0x1a4a356c7130d59 0x1e8437346938f42 0x151e3d085468dcf))) (q (q (w 0x1aba002c7a30009 0x1e8c37546af8f46 0x1b2e3c886ca8dd7 0x1c92369c7910da5) (w 0x1df410d47138f22 0x1bc63be86f08437 0x1bf234cc7550d31 0x1c4438746fd8eaa)) (q (w 0x1b3e38886ce8e1f 0x1b5a360c7110d81 0x1c4438446d78e22 0x1b1e38886c68e13) (w 0x32388c97d058d 0x1902392c129024a 0x108424885df13f6 0xa043d84731884a))))) (q (q (q (q (w 0xa7c0e2874b8506 0x17dc2bb474d8546 0x19423b0c1ed0eab 0x95413c4765847e) (w 0x17fc377829e84f3 0x1d9e46a88c28ddf 0x323b4c33f0841 0x1cea3b5c0f30206)) (q (w 0x10cc1fe877d86b2 0x13cc37e478f885e 0x100c006479189f2 0x1e8e19f84228f43) (w 0x18542bd859b0cb5 0xa415647a58bb2 0xfe41fb8916855b 0x1ea61ef837e8f4f))) (q (q (w 0x1ebe09f89a9082d 0xa7a3dcc4a301b6 0x23b6466889711da 0x1ec238dc71b0e6d) (w 0x19da39bc1df03c2 0xf741c047b18c4a 0x176c225497d87ae 0x27fe27185169353)) (q (w 0x28ee2cd84dd0ce5 0x163a51ec6bd0f15 0x1e6a3bac6fd0eea 0x181e30386918d22) (w 0x1ec251fc4930821 0x124c4ff4a418be2 0x33c08b81389487 0x291e1d2808e948b)))) (q (q (q (w 0x1a62524c3a70ca1 0x28f42de4a4b8196 0x28be5178658949b 0x146a527c5870b71) (w 0xccc32e4a5187ba 0x16408d813c94a7 0x295e035813c94ab 0x107a18cc7010631)) (q (w 0x17c433e4a598192 0x914124865a94b7 0x914124865e94bb 0x298614382b294bf) (w 0x1902531c0db0fd5 0xf42b24a658452 0x17c06f813e94cf 0x299e01d8a6694d3))) (q (q (w 0x4f4535c6bd0f3d 0x24841594a6d8c06 0x33c06584b694df 0x1bec378873b0ea2) (w 0xacc2ee86508197 0x29ce535860494e3 0xdf253ac3ff0845 0xb40064a7780d6)) (q (w 0x29ee00b820094f3 0x812532c22b14c9 0x1e7236fc13f0dbe 0xcc432e4a7d92c6) (w 0x2a0630f865a94ff 0x2a0e30187730f35 0xe461c68391108d 0x2a1633e82c5089d)))))) (q (q (q (q (q (w 0xdfa543c6190c79 0x1042486c519121a 0x25341bf4a8987ee 0x166c32c4a8b8d72) (w 0x2a3e1a78446951b 0x1cea548c0830155 0x295652a8a4514d2 0x107a51fc3f7147d)) (q (w 0x22ba549c3ff08a6 0xd3c2274a958cfe 0x110428c4a97822a 0x113c2ef85769533) (w 0xab615682ae9537 0x244c54ec2630b69 0x292454a4a419482 0x2a7e24086309493))) (q (q (w 0x1962550c4070019 0x1962445c5171116 0x2240c44aa38c2e 0x2a9e1e185b6954b) (w 0x145a554c34f0889 0x740554aab8ebe 0x13b428c4aad815a 0x2ac60f382c8955f)) (q (w 0x1802559c5090889 0x17143cb4ab58f2a 0x15cc21d8574956f 0xdb255cc5e70cae) (w 0xf7c28a4abb8792 0x2afe451879c957b 0x183a560c115058d 0x1a0c4774ac38d0a)))) (q (q (q (w 0x2b161fa88e091df 0x2b0a563c5f30d29 0x1092564c4630bda 0x17dc5074acb898e) (w 0x27f602289fc941f 0x243a566c46311dd 0x1140ab4acf86ae 0x22242174ad1859a)) (q (w 0x4b42244ad38a2e 0x2b5e2548aaa95ab 0xf7c2fe8abf0a31 0x2b6e039815a95b3) (w 0x112a56ec851107d 0xdb256fc12d11ce 0x2b8e2248ae1878e 0x2b962f584070896))) (q (q (w 0x2b9e2cf83530ac1 0x24e2574c59d0cbd 0x10c0ad475f8ebe 0x254c320493982aa) (w 0x277e4ef883e92a7 0x193a575c5510845 0x6c42ba4aed8a9a 0x1cc0a841b18ae6)) (q (w 0x15242a94aef81f6 0xcfc2c38af18afa 0x28561318a1495e7 0x112a57ac10b1049) (w 0x7dc4e64af787fe 0x17b451986a295f3 0x15240d84a33850e 0x1a6a57dc5e90afa))))) (q (q (q (q (w 0x1e3c57ec119023e 0xef257fc6fb0702 0x21442d18351076e 0x22542b043b790e6) (w 0x2c0636586fa912b 0x19e433b8a1512b5 0x41c4124b0391aa 0x2c1e22888c0960b)) (q (w 0x270a584c0671409 0xdf24e1c8510eda 0x131c32a4b0b8e32 0x271603389c4961b) (w 0x2462587c57d126d 0x4c457b49198646 0x185c43d865a9623 0x11c423b84129627))) (q (q (w 0x2c562a485e488ef 0x2c5e20e802b083d 0x1ee258cc54906d9 0x6bc28d47b9835e) (w 0x2c7606c81389637 0x259a58fc59b15f5 0x117c43e49678356 0x23ce479843090fb)) (q (w 0x2342590c1cf0569 0x22c0ba48d18a06 0x29f653e837a8117 0x1582591c23b03b1) (w 0x740a94b259506 0x1502593c0fb0312 0xf1c2254b2987ce 0x114c22443c78892)))) (q (q (q (w 0xb8c1574b2b8bd6 0x2cbe314816c965b 0x28d2598c5e90c15 0xe842104b3388ba) (w 0x15f45984b35883e 0x2cde26284249663 0x2ce622280510891 0x2ce21b2c365088d)) (q (w 0x2cee2f583ff08a6 0x2cf62ea854b0c15 0x2cce59988671596 0x2cfe3398a9d0ced) (w 0x3fc4634b418bce 0x2d1604481749687 0x2d1e2e885db1671 0x107a5a4c59d1625))) (q (q (w 0x4ac1b24b4b8806 0x9042cc43658a06 0x2d3e2a48556969b 0x17f25a8c4ff11d1) (w 0x18ac2474a7d94fa 0xf0c33c4b538a02 0x176c3264b558782 0xe641ce841d16af)) (q (w 0x2d6e11f859896b3 0x2c525aec4051671 0x16043084b5f8bd2 0x2d8e446865e96c3) (w 0x145a5b2c0ff1525 0xdb42224b6789d2 0x41422a88c096d3 0x2db619882d096d7))))))) (q (q (q (q (q (q (w 0x2b5a5b7c4050891 0xa3c1664ad7834a 0x155c591855296e3 0x21444814b738bbe) (w 0x2b460948ad09207 0x183a5bac5f905a1 0x131c20e4b7788c2 0x131c340886896f3)) (q (w 0x2df60f682cc96f7 0x55a5bfc1050561 0x2b7a5c0c0210056 0x2e0e2fc8045008e) (w 0x1d0a37ac5ed0de9 0x17b435047438bf2 0x2a0e54185648d43 0x24aa5c2c23903b1))) (q (q (w 0x2a825c3c2d3039e 0x17d4223844906d2 0x3bc07d800c9543 0x133404481809713) (w 0x2e3612c85b69717 0x15ca5c7c5f70591 0x17dc49d4b918bde 0x2e4e22e860a9277)) (q (w 0x3843f588c5100d 0xb40ec48c581b6 0x2e5e19387ea972b 0x15842b2824f03c5) (w 0x2e6e2a487609733 0xf6c31c839306ed 0x185c4454b9d8b12 0x3a434d488b8942)))) (q (q (q (w 0x3e434e4b9f81aa 0x10145a84ba18806 0x23545634b518976 0x8fc17b8222958f) (w 0x2c725d1c6510c9a 0x1d2c14f4b1d8346 0x17c42028ab28e97 0xfd408e89f29567)) (q (w 0x4b422c844693e7 0x2e9e2ca8558974b 0x16d25cdc57f1735 0xcb25d4c265079e) (w 0x2b625d5c21d0442 0x29cc09c4bad89d2 0x1ac1ab896094e7 0x2ec619f855a975f))) (q (q (w 0x28b25d9c3570ac9 0x14145d24bb5933a 0x1804535813e976f 0x27860f989e094d7) (w 0x1832454c8a9085d 0x74c3914bb98b06 0x2ef62c186109777 0x271a5dfc45711dd)) (q (w 0x1a0c3064bc189ba 0x139c32c4bc38bce 0x6b409f4bc58c2e 0x2f1e1b78514835b) (w 0x2f262ba83c906d5 0x6a45b34bcb8ec2 0x17b416d861096cf 0x294624f8a50979b))))) (q (q (q (q (w 0x2ee62f682db1771 0x150a564c2dd1591 0x17dc4f043c18782 0x2f3e16d860c93c3) (w 0x28d25e8c0c90841 0xdfa5e9c3ff08a2 0x13244604bd580ae 0x2f5e264841e9183)) (q (w 0x28ca5a6c3a91699 0xffc5954a3385ae 0x6c62f481b09657 0x2c425acc39b16b1) (w 0x6e45c54b118bf2 0x2b7e2fc8ade9717 0x2922572c00b15c9 0x17c45204a498c4a))) (q (q (w 0x1e962e887a49483 0xeda542c5f91509 0x17cc58143b789ee 0x1f4003807e9607) (w 0x9ec10e827c80fb 0xfc41c183ee80ff 0x9f633f8a4884f7 0xeda1c8c4ab0721)) (q (w 0xe940c243b787aa 0x127c1c043ef8742 0x35c52543f18926 0x29c42ed8aea81af) (w 0x1354524c6510caa 0x2452525c109064e 0x24bc208491580d6 0x78402c820094e3)))) (q (q (q (w 0x2f66340891295d7 0x1faa5e7c5ed179d 0xe8c32a4bdb899e 0xff408c843097bb) (w 0x21844214bdf86ae 0x4043924be18272 0x18f445389c897c7 0x1582453c5c70b9a)) (q (w 0xfcc3d14be586ae 0x1e4c428842d06ee 0x17923d1c79d12c6 0x159a5f3c6250be6) (w 0xd642ce84310076 0xe0437e869b0e56 0x1db442885c9076e 0x2fae2e488e097d3))) (q (q (w 0x2fb603881eb041d 0x2afe2fe8abf0a35 0x2fbe00580070225 0x113a5f8c3570861) (w 0x10425f9c5f1080a 0x214c44b84ab12f6 0x1a3c35880ea97eb 0x2fde11381c881d7)) (q (w 0x2b6256dc10115b5 0x13bc4964bf9834a 0x199433085e4925b 0x17bc4e8857a8ccb) (w 0xf061e0853c93a3 0x128428a88891085 0x105c1a187a69113 0x2fee31b85890826)))))) (q (q (q (q (q (w 0x113a5fec4cf0ca5 0x14fa5ffc5f10a0a 0x93c2df4c01899a 0x11445bc4c038486) (w 0x16fc1158774980b 0x22344e34c078b72 0x2176143885c911b 0x30260278053088d)) (q (w 0x302e0218047088d 0x303630e84f10cb1 0x303e08e84fb1151 0x304608e84f3085d) (w 0x304e1f483e70711 0x145a60ac5930c99 0x2f3260bc519071e 0x1bc43a84bcd8b06))) (q (q (w 0x306e23e850e9833 0x67a2b2c35b0ac9 0x216416640918122 0x7b42bf8574983b) (w 0x2e7c1c04c1f8a92 0x1b6c36981e29843 0x308e22b8ac283c7 0x20da612c3df0b7d)) (q (w 0x2aaa613c5e70bd2 0x4bc2244aab834a 0x2f72614c4070bf2 0x17844fd4bdd8742) (w 0x1fb606c87ec93f7 0x171c37b4c2b81c2 0xb5450c486b90d6 0x4ac6058152985b)))) (q (q (q (w 0x1d0e09687429817 0x1c9a617c1d50ab5 0x30c61ab8359173e 0x30ce10e82210655) (w 0x25fa61ac11b0e75 0xda42bb497f85a6 0x3aa0f7c5f503de 0x137c37d40eb8166)) (q (w 0x79c49e4c3789ca 0x26e249ec2c70ece 0x214c46684af01ce 0x40416a88249373) (w 0x15b42ca8c2e9873 0x30ee1a482cd0ece 0x245a61ec8d50cf9 0x17dc5be4c3f8682))) (q (q (w 0x3106085842296fb 0x310e27d811d085d 0x1e54352889712e5 0x17dc60f49738f3e) (w 0x311e023836a988b 0xb32624c7130df5 0x1a441014c4b825a 0x2e40ad46918c06)) (q (w 0x185c42d4c4d82b2 0x313e0d3813c90b7 0x1a4303c6070409 0x314e070813a98a3) (w 0x4ea62ac4ef0a29 0x2a3c2b34c578d7a 0x31662c588b8951f 0xdda62dc10302b5))))) (q (q (q (q (w 0xd3c2bc4c5d86ae 0x31860e08bb098bf 0x26b2501c06b1405 0x17dc2bd82d1069e) (w 0x318e015834c935b 0x2e562aa8b950aa5 0x173a632c3fd0b9d 0x4a41b54c678e26)) (q (w 0x13e02789e498d3 0xdaa4f2c12d02b1 0xffc6024c6b88ae 0x131c1ff8b16980b) (w 0x31be473844898db 0x21444398849107d 0x1c5e34d871698e3 0x9da4efc35713bd))) (q (q (w 0x1ac1024c7383f6 0x2b061988ac098eb 0x277e428876d13bd 0xdb23c0c3bb0f01) (w 0x168445c4c7780a6 0x31ee30b863a98f3 0x31f65cc86990da9 0x2f9263fc33110b5)) (q (w 0x2232640c83f0b92 0x1452446c4ef0352 0x812641c3df09ce 0x24244e34c858382) (w 0x17243b88be49213 0x16744e389090f7a 0x321e27d890986ae 0x762644c04d06d9)))) (q (q (q (w 0x125428a4c8b8052 0x323e0668916991b 0x324627585a70cb1 0xf641bf83930a35) (w 0x3256035813a9927 0xdfa52aca550df5 0x32661c78c9780d6 0x326e30e861f1171)) (q (w 0x128464ec4ef1579 0x327e302879d1146 0x2542642c06b1909 0x18143ce88a30352) (w 0x32862d286da92a3 0x271a651c05106d5 0x8ac2dc4ca58c2e 0xe5c2dc4ca78b7e))) (q (q (w 0xa043724ca9871e 0x32b60648b869957 0x162431c838f0b71 0x1e6c3c3879510a6) (w 0x32c62e18562995f 0x32d62ce8cb3938e 0x2aaa65bc10302ad 0x8bc2e04aab8946)) (q (w 0x32ee25088c89973 0x10ba65ec0e90e75 0xfc1014cbf89d2 0x10b401e80ea9983) (w 0x1e4c42883f513ea 0x47453940eb8c06 0x331634087b09987 0x2bf434d835f0861))))))))) (q (q (q (q (q (q (q (q (w 0xe442c485c0998f 0x2a262388a888723 0x332637887510969 0x1a6c21880591981) (w 0x90c0f24cc195fa 0xe22665c201040a 0x80225ec4bd099a 0x1642188ccd807e)) (q (w 0x85c1424059823e 0x8540f242858392 0x332c5fb81c90406 0x1af408e8c94999f) (w 0x162668c6030f3e 0x1b3c660869b17ee 0x188e311878c80b3 0x1e744b18c990701))) (q (q (w 0x214406f80cf00b2 0x180c3cf86e30f26 0x11c420783f50526 0x4744f984310766) (w 0x180c3c9885119a2 0x1b346674c9987ea 0x330600286990da2 0x1b8c02c83410701)) (q (w 0x225c20882930f3e 0x1e4c4288c110f2a 0x37c64c83f50c06 0x10c41d98cd1019e) (w 0x180c3c98851023a 0x80a02cc9f307ea 0x4ea5fbc20117ee 0xfd420a843106e2)))) (q (q (q (w 0x1e7c35e811d1933 0x16602c87fa99a7 0xb342fb85f3106d 0xc6c10d870499ab) (w 0x2a8c1da88b88e0b 0x29dc1d8838099af 0x214464c842b15fa 0x104c20a839308ee)) (q (w 0x225c3cf86bd07ea 0x1e744b187930f2a 0x201a215c9f30c06 0x10ae215805901c2) (w 0xee436885611995 0x81412188b90d5e 0x64c09d43b98402 0x10ac06f805f14d2))) (q (q (w 0x180c3cf86bd13e6 0x27dc1288cd680bf 0x2144669442b9546 0x17c3fc80e10f26) (w 0x1643018795112e 0xb544478a2c80b3 0x28b2357c81b103a 0x1b4c66747f985aa)) (q (w 0x27ce37386fb0d92 0x29a60ff855f03c9 0x234a36bc6d7199d 0x32663f580fd05aa) (w 0x151c39386c90dad 0x1e3423989f28daf 0x1b5e66080b50dae 0x2ed24f9c2d511d5))))) (q (q (q (q (w 0x1fac07e82d5050e 0x245a5dac807103a 0x1e4a669c34306a2 0x2b761fa860315ba) (w 0x335e138858f0b71 0xfd41a183510dad 0x180c3cf86e30f26 0x2b741b8803d0726)) (q (w 0x180c3c98851085a 0x104c20a89f507ea 0xfd43018795112e 0x2b7664c881a8daf) (w 0x32661ae81df1171 0x201a176c2ed0f19 0x288c5744cd995ba 0x2b743ec4cb5996a))) (q (q (w 0x336e0fb857695bb 0x39424d84ad122d 0xed466b85be895b 0x29ee0088a7a99af) (w 0x25da66ec2d50fc9 0x3ac4f98011002e 0x124435784af050e 0x1e7c37189f5022a)) (q (w 0x205440e87d90c06 0x1abe14389f2802f 0xb5419e85f71455 0x214421681150cae) (w 0x225c1b8841092ef 0x1e4c428842d0f2a 0x25dc3ec49f387ea 0xa4c36b80c913ea)))) (q (q (q (w 0x180c3c983f500b2 0x28ae13586da92ef 0x201a66fc3571995 0x8a4151497792ee) (w 0x187c5294ce18386 0x338452f86da94a7 0xed430e838099c7 0x812672c65f0cba)) (q (w 0xcd436d81c306e2 0x338e5298ce319ca 0x338a673c22b0409 0x21cc3cf86a50dc6) (w 0x225c20984150726 0xf434d873b0f2a 0x180c3c98851085a 0x484671c9f507ea))) (q (q (w 0x271c6654ce993ea 0x8a412186db0da6 0x81410085c70502 0x71400a82a10546) (w 0x1a94371841519d2 0xf43ca88970f3e 0x27d41fa8851085a 0x33a6301879310e6)) (q (w 0x1b6c19a85a50cbd 0xcd44d34ceb8386 0x1c0c18d86db053a 0x8541388a688e07) (w 0x303465484b494d3 0x294c675870314d2 0x1e1c3cf86a50dc6 0x2144216803d0f36)))))) (q (q (q (q (q (w 0x21cc31989f507ea 0x29a607386030f26 0x33ac38182710409 0x1b8c53489f314a6) (w 0x21cc319879f0d4a 0x1cec07386030f26 0x143688b9f0ea6 0x2144216803d01aa)) (q (w 0x27d41fa86030f26 0x1c0e4bb8ce901d2 0x337a4f9c0191981 0xc342154a6986e2) (w 0xa0c14f881b0932 0x1a940e281c319c6 0xe4c428842d0f3e 0x225c1fa8413082a))) (q (q (w 0x180c3c988730f2a 0x1264189842a9953 0xa8415182811036 0x21cc3cf86a51952) (w 0xe4c3c98851085a 0x225c1fa8413082a 0xc6a215c6030f2a 0x157c64c8aa30936)) (q (w 0x1a4c36987011996 0xa041218ce10db6 0xa841518201040a 0x1a9437181c5002a) (w 0x10b401e88730f3e 0xe4c4fa879310a2 0x225c1fa8413082a 0x1bfa654c6030f2a)))) (q (q (q (w 0x6641da86fb0932 0x185c4fb8aa317ea 0x3a406a873b1036 0x10b43ca842b007a) (w 0x21cc4fa83f510a2 0x1c0c4bb86030f26 0xed656e88068333 0x1b6c64c86d31995)) (q (w 0x64428c442b8402 0x19721d7cce5075e 0xc6a381c61f05d6 0x1c0c25083f10e12) (w 0x338c141829f06a2 0x1e7c35281c50386 0x104c4a48851085a 0x21cc3ca889707ea))) (q (q (w 0x338a381c5fd0f26 0x1c0c15082831952 0x1c0e2fe879f0d4a 0xebe24f83af07e1) (w 0x14540c8838d19c9 0x2e7c1d784110a2e 0x228c3ca88970e06 0x10b401e88730f3a)) (q (w 0xfd42fe879310a2 0x6660cc897713ea 0x9b4101824f0b79 0x143688a68875f) (w 0xa041d786da8e07 0x11cc24c878d0b1e 0xd5c669836f0e56 0x1cec34c83710eee))))) (q (q (q (q (w 0xfd40e281c30d36 0x1b8c38147098726 0xf43ca8897082a 0xfd43c98851085a) (w 0x1c0e301879f13ea 0x1c0424d84990635 0x338412186930856 0x1c0c00a8201040a)) (q (w 0x1c2415082a30502 0x1e1c3cf86a50dc6 0x104c20a83930f36 0x10b401e8795112e) (w 0xfd4301879310a2 0xd44373470193ea 0x1c0e1c984b50e9e 0x1c261a883571891))) (q (q (w 0xe4c38186350f1a 0x1c2437e86228e07 0x484380462386a2 0xb42380c6d713ea) (w 0x9b436d49778be6 0xe5c2c74add84e2 0x12ac24c86fa97eb 0x32a646a89769933)) (q (w 0x2052137c26f1455 0x6cc0484a2b97b6 0xd5c1b889f297b7 0x5e00b880693e7) (w 0xc3e30d830f0c7d 0xb541438a17055d 0xdfc0348bda9983 0x12d410c82f1071e)))) (q (q (q (w 0x1d4c239872f05e6 0x92c126819e85e3 0x91c122819e849b 0x1b0c371824d03fe) (w 0xbcc19b809085e7 0x11d40b240918d86 0x332c03481b30122 0xbc43c682810532)) (q (w 0xd441ab8c311932 0x214421686c30dc6 0x1aac3858b9f07ea 0x1b4439d86c50d7e) (w 0x103c07380e9000a 0x9140d9819e8123 0x2720cfc26f048e 0x27612681b3031e))) (q (q (w 0x1e744b180910f3d 0x2144216803d0166 0x27d41fa85fd0f26 0x67c04e82028123) (w 0x1e3423c86210db6 0x334c0e182990102 0xdbc618834114d2 0x1aa407383f506e2)) (q (w 0x14368873b0d8a 0x1044059803d01d2 0x1ab436186e30122 0x10b43ca88970f3e) (w 0xfd42fe879310a2 0x1c040cc805913ea 0x27cc25684108103 0x2cc07583f506a2))))))) (q (q (q (q (q (q (w 0x1e5444b879f0dc6 0x1e4c428842d007a 0x2464fa83f50bfa 0x24400c80170821) (w 0x225c380819900b2 0x2041fa85fd0f2a 0x2063258558802f 0x1042048c3950c81)) (q (w 0xbb414f409d978e 0x1c2466982830c46 0x2e7c20a80eb87ea 0xfd4249849f07e2) (w 0x1e7c352809d06a2 0x1e5444b879d1146 0x21444fa842d007a 0x63e1fa86030f26))) (q (q (w 0x225c0c784a10139 0x10b43ce88a30f2a 0xfd4301879310a2 0xed204ec0170332) (w 0x128c250809d00b2 0x2cc4f94017802e 0x2144208842d007a 0x1e543c986e3112e)) (q (w 0xfd430189f50f3e 0x5e00b809d0dae 0x2764038a6f1035 0x334a075c35901d5) (w 0x2e7a0c7c34106b2 0x63c1c084310246 0x66606a83f50682 0x33320cfc4f909e6)))) (q (q (q (w 0x91e0918431006e 0x13e42798381173e 0x945c2424d87ea 0x10c2137c559004b) (w 0x1a6c07582ed8246 0xa8c14f81c50506 0x3ae1c0885107ea 0x1cac0ff82950f19)) (q (w 0x9b42dd85a1049e 0xc441dd872d0eea 0xe0466486f10616 0xfd427c879101d6) (w 0x104c20a84770726 0x28ac60a40eb87ea 0xa562f987b111aa 0x1a0440a42f18c4a))) (q (q (w 0x20721dac81d05e7 0x39c40d83b505e2 0x5c27484dd01d6 0x1e7c35286e30f26) (w 0x1e6c3c38795112e 0x1741be40eb8c06 0x70c18882a285e3 0x5c27d80ea88eb)) (q (w 0x11e627c838081d7 0x1a6a256c2830d36 0x10c427c83810242 0x28dc256829f0e06) (w 0x11dc20984ab0942 0x1e4c4288897082a 0x180c3cf86a50f2a 0x9b410144ad87ea))))) (q (q (q (q (w 0x77645c805d03ba 0xec4218803306f9 0x774310c3b3096b 0x188e12381c30502) (w 0xc3438184b503b9 0x91c0e18623053e 0x28dc3ce8963095a 0x11dc20984ab0942)) (q (w 0x1e4c4288897082a 0x1e7c37186a50f2a 0xee20eec3f50c06 0xa0418982430856) (w 0xa8c10082050b96 0x40e280150542 0x105423b84ab03ba 0x1e7c35286e30826))) (q (q (w 0x1e5444b87930eda 0x9320eec3f50c06 0x171c207863f072a 0x93214bc299052e) (w 0xa5c208824d8956 0x214c3cf86e30532 0x1e5444b879310a2 0xa5e0ee83f50c06)) (q (w 0x67e3c98851033d 0x5c07581dd0c06 0xee65cf84788533 0x9ac12281b30339) (w 0x1e3430d88b902ca 0xd7c01c82030e26 0x48c2188037007e 0xe0436386c110a2)))) (q (q (q (w 0x1e7c36186e31932 0x12841fa86030f26 0xee427c84ab08e2 0x11c4255824d0386) (w 0x35414b82990822 0x1b8c00b805903ba 0x28dc3c988510f3e 0x180c3ca889701d6)) (q (w 0xdc4667403987ea 0x2d4075c43117e2 0x1c9447541658d36 0x201c3ec881d05aa) (w 0x8040ed84fb033b 0x594007801b002a 0x1bf41c086cd0daa 0x1e7c371885104fe))) (q (q (w 0x104c20a839308ee 0xfd43018795112e 0x1b34142416589f2 0xecc1d882f08367) (w 0x412381b30dfa 0x11dc1c981650006 0x225c4b18413082a 0x1e7c3ca879d0dc6)) (q (w 0xe42883f50c06 0xa0b2c1290019 0x287401c801700b2 0x57409080b68007) (w 0x5761ac82ec816f 0x1745fb803b0861 0x188437e86cd06b2 0xa1c403403b8002)))))) (q (q (q (q (q (w 0x8040ed819d0367 0x1a6c007801b002a 0xe0466484fb016e 0x11dc20983930076) (w 0x258c3ca8897082a 0x1e4c42880030f3a 0xe4301879f0dc6 0x13e41fa8059002e)) (q (w 0xe00b84e9002e 0x20944ce87251459 0x1f9441e8cdd050e 0xec48b40b7901e) (w 0x3aa0cec4f309f2 0xec05986cd0daa 0x13cc00c819d0f22 0x1f64660881c8077))) (q (q (w 0x32405b83b5100e 0xe400b805909f6 0xe00b84e90006 0x2ce2f785af17b1) (w 0xa05bc59303b1 0x1c92075c1fb0c66 0xb545da819d960a 0x7763ec87eb050e)) (q (w 0x16e42d5826d0b81 0x1cec0e48246849b 0xe445328add0d96 0x1b8c0fd803907ea) (w 0x1e5442988970f3e 0x1e6c3c3879310a2 0xec1ca830f0c06 0x1b8c0fd80170072)))) (q (q (q (w 0x1e4c42888530f3e 0x394069879d12c6 0x1e5444b84af0822 0x201a01dc3f50c06) (w 0x17c01d84fb03ba 0xc0fd80170072 0x22dc0ee400383f6 0x201c001805f07ea)) (q (w 0x3ac40d81fb0072 0xe0fd801709f6 0x5e127824b1625 0x3201cc6930631) (w 0x235433b403b81e2 0x2c0a069c5f300bf 0x3961438681111e 0x16600180590fa9))) (q (q (w 0x201c3ec80e111c1 0x7261ef8abe81d7 0xc2415889fb0c81 0x32b43fd41dd856a) (w 0x2b141fa80eb0006 0xb7c0e781dc848f 0x7740cf880683bb 0xfd444b8411067e)) (q (w 0x3242fe879510a6 0x91c00187fb1036 0x2e5c590419f958a 0xc3fd80c901b6) (w 0xb4c1fa80eb0fb2 0x3ac00187fb158a 0x2172075c19f07ea 0x32400187fb142e))))) (q (q (q (q (w 0x201c073829483bb 0x2b1431284dd03ba 0x13a40cf83b5103a 0xc3fd80eb05b2) (w 0x67e5338b9881d7 0x77616a82d300b1 0x1f5a123c57f169d 0x93e4b587d301ce)) (q (w 0x133c135c935110d 0x1ec419d82858d02 0x73c4bf42958d02 0xa660d18a72852f) (w 0x205216fc1cf048d 0x67451642ed89d2 0xc02c87e71232 0x2ac202cc1dd050e))) (q (q (w 0xa1c191895f11aa 0x246446a419d8be6 0x3d400681eb0592 0xa1c0ce86b710ba) (w 0x12bc02c81dd0be6 0x7ac006405981d6 0x12bc02c87ea85e3 0x39440d405981d6)) (q (w 0x1374176805903ba 0x9aa02cc0eb0922 0x16440340e58d02 0x19dc19d80e480b3) (w 0x3962f986810c4a 0x19dc0eec33b1745 0xc3e08e8b1c84d7 0x1faa14cc11d0531)))) (q (q (q (w 0xd644794319836e 0xd7e1fa8b9f0246 0xd5c1b8cb9b102d 0xd0c39d4391869e) (w 0xe4421881210246 0x17f43c9885111c6 0xc3fd83f506be 0x11c425586fb0702)) (q (w 0x16627c805901d6 0x16440d80e50fd5 0xbb4075849109ba 0x3965a9838880b3) (w 0x189434085f304d5 0x12bc24884dd1036 0x207417680eb00b2 0x3ae46a893c80b3))) (q (q (w 0x6d428c83e50f95 0x4743ec42ed8342 0xec6490865086bf 0xee607a81070019) (w 0x186437f442b8fa6 0x11e6021820888ef 0x12b62838501129d 0x287a25ac3091161)) (q (w 0xc1fa87fb0722 0xa3c5be405980b2 0x188e25187f68c43 0x2df231fc5a10b7d) (w 0x13ec02c464b850e 0x206c46987ea80b3 0x1aa618382228d27 0x30fa355c00f0d35)))))))) (q (q (q (q (q (q (q (w 0x37c34d46ad8686 0x169432d46b7819e 0x2e6c4ee8c1e8d7f 0x16942dd46c18bee) (w 0xfd41c8842c8d87 0x1642fe879310a2 0x1b160d587ca80b3 0xe00180590ff5)) (q (w 0x15da02cc38f06ed 0x15d2363c5811792 0x16fa365c57713ba 0x98c4ee46d59326) (w 0x1d1c3e0865c8daf 0x45416488430662 0x206c19e81e70c2e 0xabc32b88d31246))) (q (q (w 0x32b44034701850e 0x5c40ce881c8e07 0x1c261c98cc8833b 0x1c2e05c89cf021d) (w 0xb2412a84790265 0x17b4143892303ce 0x109c14b80f50556 0x11e600188188557)) (q (w 0xabc0ce84fb0e01 0xaaa0cec5ed050e 0xbc416642ab81fa 0x67407a81070556) (w 0x67614384790bda 0x10345c38be30e15 0x170c5d942ab884e 0x23643b687b30c7a)))) (q (q (q (w 0x206c25789c90e66 0xa5c1fa83091242 0x286432587eb102e 0x11e42f682cd03b6) (w 0x1c0c0ce82ab050e 0xaae33f8886833b 0x160442c86d70ec1 0x17b416685e1058e)) (q (w 0x225c3ac8b6685e3 0x1c0625086d78826 0x1c8a0cec19d100d 0xb4c40647038396) (w 0x676001819d05b6 0x2b4a385c3e90711 0xd4458547138352 0x164c111472b876e))) (q (q (w 0x1cbe34086948e5b 0x1d4e2ab88fd0aa9 0x320a3c8c4631585 0x315c3a447d79132) (w 0x20f62f48b60901f 0x155c2aa802b1319 0x221e2c48c5890bb 0x293a389c4e90e25)) (q (w 0xc8c15948998b36 0x2386545813c91a7 0x182e2f386830c15 0x2e8a471c34d123d) (w 0x17bc5ec48eb84c6 0x7b417848f38b5a 0x24f62d6836a91fb 0x24c60e589310419))))) (q (q (q (q (w 0x1524363c1ed0d8d 0x2e6c4bfc0510bda 0x23b600d88ec931b 0x2df4163866910b1) (w 0x267c00649c983da 0x27262c089c893e7 0x321a4fac59b1889 0x20f440e88170c2e)) (q (w 0x7ec42684630d06 0x20f623c88150006 0x294c19a85a31171 0x1f04182867b0cb2) (w 0x1d1c255849910a6 0x13ec421873f0e82 0x22e233dc61701c2 0x207239fc4ab0932))) (q (q (w 0x11e434187d90cf6 0x205408a883d033a 0x1f0463f82c68cf7 0x2fc44ed874703b6) (w 0x2e740308be8909b 0x25343d9856106f6 0x1ccc39c88d90eda 0x46408f86ad082a)) (q (w 0xd5c42684f709e2 0x23f440b859d1212 0x67407083f505b6 0x1f64341881d0c2e) (w 0x20f433d881508f2 0x13dc43c883889ef 0xf7c44444f78006 0x1b5a33dc11509d2)))) (q (q (q (w 0x144434446d781c2 0x19ec40d473989ee 0xf7c425883e8cf7 0x205c41cc4e90f67) (w 0x206c25083f51392 0x7ec00188a50cf6 0x1b5c23c873909ee 0x6741fa881b0942)) (q (w 0x2bcc2dc419d89ee 0x20fc2e1889489ef 0x139c33dc90906ae 0xfd438046d78b3a) (w 0x17b4363470181c2 0x1ce609282cc8d8f 0x67623c819d1771 0x20f60cf86d3186d))) (q (q (w 0xb1a425c9a10f51 0x213662286c104c6 0x21cc65a488983da 0x1c2420948958eda) (w 0x27d432f4709882a 0x11e443b819c91b3 0x25fc16d88fc9343 0x109c36b881706e2)) (q (w 0x67423c867f07ea 0x67431988831342 0x167433d419d88f2 0x6760ce8bb88cf7) (w 0x146247ec9350ca1 0x32d24bfc5b91326 0x1db4439842f022a 0x1a4502499390a2)))))) (q (q (q (q (q (w 0xfd43eb84129343 0x1b5a4edc4a30faf 0x15f440b49fb87ea 0x27ee40a860d13f6) (w 0x1f6416e8ac90bda 0xe1c23e8b40940b 0xf343d84a1f89b6 0x2354516c6250cea)) (q (w 0x1944261859314cb 0x1fac2f38625115e 0x16bc5634a6981ce 0x159c0fe85bc9517) (w 0x25343b98787130e 0x19341ef87450b0e 0x166c26e84c3107e 0x189433a87b1145a))) (q (q (w 0x205c46a85bd86ae 0xb7456688151516 0x1fac5348329126a 0x6743fd83f501ce) (w 0xbf42f247738bce 0x88c23e847f0cee 0x9f432885930712 0xbf62f38625115e)) (q (w 0x11f616e857d11b5 0x214421684dd00bd 0x164c24884130e66 0x18941fa88af0ca2) (w 0x24d419d85bc80bf 0x2524481873288ff 0x2b3440a847f0fd6 0x205c1ab805f05ba)))) (q (q (q (w 0x20742f3877308fa 0xfd450287d90ff6 0x1774576405f833a 0x27ea15ac2b5165a) (w 0x287a23ec2e30f22 0x9f432882b501fa 0x285c2be862505c6 0x18343c8847d103a)) (q (w 0x201c2f682e3081a 0x1f6202fc05f0fb2 0x97c4e642b585ba 0x276a23ec5b706d6) (w 0x18a44cd447f81ce 0x30340c745bd8bba 0x25343e089870f52 0x30320c7c7450e8e))) (q (q (w 0x29c43ab819910e6 0x5745cf83f11906 0x1cac1fa80d5031e 0x740ec418f87be) (w 0x62432985570482 0x1f5c4258491067e 0x16c449a85bd031e 0x54402b89fd08fa)) (q (w 0x166c2a4857d07ea 0x1f2a0c7c42715f6 0xf0c3ab871f12ce 0x210c23e8851079e) (w 0x109c08a87250252 0x277457c419995f6 0x3bc0ec800d043a 0x15242be885d01f6))))) (q (q (q (q (w 0xad40cc818e88fb 0x2bec23f87eb08fa 0x21dc273867b102e 0x1f6440383f51106) (w 0x67402f86331102 0x1e1c612418f881a 0xbb43e5875d04e6 0x11fc3f5818f036a)) (q (w 0x19ec40b8afb0b36 0x1fec3ec83f5100e 0x220c43b84e7033a 0xea0c7c63300be) (w 0x1c944ee833d15f2 0xb8c1438c39142a 0x18cc43b888115f6 0x66636b88168077))) (q (q (w 0x1f641fa818f0076 0x18cc02f888310ee 0x6a45f0403b8bda 0x203c421405f823a) (w 0x8143698adc831f 0x203c5f8447d9996 0x47427d818e88ff 0x6842a045bd80d6)) (q (w 0x17e274805e8daf 0x17a38fc25f058d 0x11d43a6474781c2 0x1d1e3a3803a8e9b) (w 0x104c39e86bd1929 0x16f43fd47738922 0x16f601d80e1033a 0x3843fd806b031d)))) (q (q (q (w 0x23aa3c8c19d0076 0x13743d88bd90ee6 0x3843fd83f50f22 0x205443b819d0076) (w 0x16f440e86250e8e 0x6622dec03b023a 0x16f440383f5161e 0x177416b82ae8333)) (q (w 0x2e5c06488151166 0x201c01d80db0fd6 0x205a0ccc1990b7a 0xfd4035847f161e) (w 0x6743fd803b0332 0xec08e85bd100e 0x22bc2c988d48333 0x28b42de8807172e))) (q (q (w 0x231406d87eb0986 0x66440e803b0c4a 0x16b449082fc8e8f 0xec3a3805e85fb) (w 0x2f6405982fc8e8f 0x63c40b84dd0a92 0x1fac06d806b08fe 0xfd43a388151166)) (q (w 0x201c0ce87fb0076 0x66440e86250b7a 0x32a059c03b023a 0xb5c349418f87ae) (w 0x17c31980c901b6 0x21dc2de88070076 0x3201dc5ed0166 0x7dc006405f83a2))))))) (q (q (q (q (q (q (w 0x6661eb85148167 0x2de2a980b70aad 0x27820cec5af0ae9 0x265c15142d784b2) (w 0x88c4c1819c85fb 0xec23c419d8bde 0xf5e2fb8c1c8077 0x11e65ca82310aa9)) (q (w 0x11fe2f682dd0c1d 0x1a52120c24102fd 0x95c13b45bd8b6a 0x1cb2349c0af014e) (w 0x135c32646958c52 0x6e4056472d8b22 0x194434a86548e8f 0x28b42de4695926a))) (q (q (w 0x1dce17b832a8b7b 0x24d411185970ca9 0x1ec61a680b68f23 0x5423e0c2370ab1) (w 0x1744c347d7836a 0x210e0ea8722901f 0x2782425c13511f1 0x167c63c48778b5e)) (q (w 0x1226244816e915f 0x316062848b0815 0x122e146893b060e 0x2fca462c027148d) (w 0x17ac61148db8a12 0x1d0e22a874291d7 0x31b247cc2871871 0xb4c325490388a2)))) (q (q (q (w 0x265e16c8bec8c97 0x30f24cdc3fb1821 0x17d454d49db8be6 0x28162fc8c6e93f7) (w 0x229a4e4c2db1391 0xf5439548a7895e 0xbb617688dc8e57 0x175420e854b0c25)) (q (w 0x1744263864d08ba 0x26e20b0c68502c2 0x47438949b9862a 0x287e2f78c3a8e27) (w 0x245e1ed8063122d 0x28b62e885dd05a1 0xdea117c22f0b75 0x16aa48bc377122e))) (q (q (w 0x1dc42b347818f02 0x29a60e282a0948f 0x54a54dc61d1171 0x16b455c4ab180e6) (w 0x2242561c5490afa 0x178416548918bce 0xb6407545d38ba6 0x2b16146819c81d7)) (q (w 0x23545c78ad38bc2 0x98c3604aed83da 0x2bee2e386be95e7 0x792585c6851725) (w 0x1b5428c4035806a 0x1b56248895683cb 0x17a44088b931029 0x4e2587c63310f2))))) (q (q (q (q (w 0x13a408e85190882 0x2c3c1ef84418352 0x2c3e3ec803b0afa 0x25c4590c0290849) (w 0x2c3c40c4b2d8696 0x2d3e0358a6a961f 0x1d96312876510d1 0x2d8623e82810541)) (q (w 0x1afa5bec1f30445 0x7146654b858662 0x1a943718b609733 0x1fec6688b0e96c3) (w 0x16441a38558973b 0x2e765ce87d8973f 0xbc25d9c581179d 0xbc60f682db1392))) (q (q (w 0x160436380510ec1 0x95612a82228d8f 0x2f2a3b0c6bd12b1 0x2b625e3c1ed0bee) (w 0x7444b84bc989ce 0x6a46614bcb8a92 0x31125edcb0f102a 0x1d945454af395e6)) (q (w 0xa162638681050a 0x13ec2cd8c5f0865 0x1fac142881d181e 0x2144439811d061e) (w 0x18043cf87930d7a 0x2c3c01d8811100e 0xc3e5ed8b9d03da 0x2c3e18583110dd9)))) (q (q (q (w 0xc3e5ce857f061d 0xb42256c4ad16f5 0xa7a5cec8d5051a 0xc3c3ec4bdb8502) (w 0x15ec2f08b8e861f 0x21241a7859b0662 0x21cc21784331152 0x10b25c7c5f710a2)) (q (w 0x197c424859b13d2 0x1a1422e8b309093 0x23f626a88fc93d3 0x177430a8a8d1359) (w 0x21444398a7f0bb2 0x166c45549ad8c2a 0x21cc5cd8c45069e 0x22ae300879310a2))) (q (q (w 0xb1a53fc3470711 0x13ec4554a8d80a2 0x2b744de48ab9032 0x294c5c7878f03b6) (w 0x37427d87fb023a 0x21cc428879f0dc6 0xb9c18786010f26 0x280a455c8ab1032)) (q (w 0xfec37d842307b6 0x280e217878f07e6 0x325c34783931235 0x26241ef8c8306b2) (w 0x1ea423588709237 0x454511487180d6 0x22ae45588069447 0x2f3a5f0c1f31359)))))) (q (q (q (q (q (w 0x2634178c58105e2 0x20524c6c8ab084e 0x22a25f1c8ab13d2 0x21cc42884e7163e) (w 0x1c6448d48a9823a 0x37401d87fb0eae 0x22ac18788a9019a 0xec4088be3131a)) (q (w 0xa1440e48a9900e 0x36445488150fd6 0xa1601d8811061e 0x13543b28a8b11f9) (w 0x3643f548ab8c4a 0x214408e8cbe91fb 0x231c1f986010f26 0x324288842708d6))) (q (q (w 0x2064187828511fa 0x305c01b818e918f 0x266c5b3813d0a32 0x4740d484e9089a) (w 0x1e7435e88511146 0x208c300879f0f26 0x37401d8633118e 0x20120c7c285061e)) (q (w 0x1af409e806b1736 0x14643d68763069e 0x6a408e8427125a 0x63c4f4883307be) (w 0x22ac3f842859152 0x1eb654c813c889b 0x6a4274806b07be 0x22ac3f387f1823a)))) (q (q (q (w 0x3645d9844d01b2 0xc3c142867f13d2 0xec408418f831e 0x13441c4418f831e) (w 0x63e0c78806850b 0xcaa142c4bf0509 0x84053430f85f2 0x293c326432b804e)) (q (w 0x1ac4076444d8b36 0x163465040ed8d1e 0x2b741ed85c10b7e 0x48c3c7458d8df6) (w 0x63c3ec41238e76 0x1ac619f8b78831f 0xf4453f83cd0a75 0x15c023837f0af6))) (q (q (w 0x17dc09481f702a6 0x22a622f8425067e 0x1882455c02702e9 0x2132310c2d9024a) (w 0x152426c1ed05b2 0xd9c53f48c7879e 0xcc458a86270f4a 0x1e960fb85f705a2)) (q (w 0x1f2c04982d70149 0x278c462822313fa 0x161c2c9854b0ff6 0x17742f0828d0ca6) (w 0xcfc26385f70f4a 0x1d345c282d085af 0xa7c3fd827f0b8e 0xc42fb82d70612))))) (q (q (q (q (w 0x15ea16bcb7903ee 0x1d323d2c367118e 0x194c184829f15f6 0xcc43d283890b22) (w 0x239c1688149113a 0x176c2f185df0802 0x1fac064881d05ae 0x1e7c352884d01fe)) (q (w 0x21cc00681f70062 0x3cc08186010f26 0xb5e2fb84c708be 0x1fec47386b11341) (w 0xb5c0dd81470f96 0x7dc426879d12c6 0x3cc0818601001a 0x40c392881908be))) (q (q (w 0x28a445442d7831e 0x17dc568889d1342 0x26843e546b188be 0x2e040a9889d0376) (w 0x131c358800d0042 0x100420185df0bc6 0x117c565833f146a 0x2064300879d12c6)) (q (w 0x1e9627d881c8d63 0x1e4c426c6011031 0x4543d2842f10a2 0xb5c51a83f30d62) (w 0x201c40a818f08be 0x9e64e5827885af 0x63c16b857d0de9 0x1ac627d89ac85af)))) (q (q (q (w 0x22a625f84010839 0x17920b5c16b060d 0xbf409f43078802 0x2316482837c85fb) (w 0x231e2ac8c8b0845 0xc3a47ec59b1901 0x10045a9887d1686 0xc3e22f84c71162)) (q (w 0x2d5442f887d0ee5 0xf0429c81b70786 0x15ea482c50708be 0x7d62d881f506ce) (w 0x108c06486ef100d 0x1374217886307e6 0x1d9431280d3023a 0x24b605c810c9237))) (q (q (w 0x11fa0cec57f0339 0x176c5bc498d88c2 0x28a62e88b0a93d3 0x2a2e22e84c71665) (w 0x22a63138a391151 0x2c34328854b13d1 0x2d5c5bc49e9898e 0x28e62638a7f129e)) (q (w 0x131c32889e91451 0x32409d4a2988ba 0x23ce28388f29533 0x146a56ec5cd17e1) (w 0x1fda57dc3d9094e 0x6943f54b0d834a 0xd601a81fe962b 0x201a0ffc5f314c9)))))))))) (q (q (q (q (w 0xf7c2dc4a65972e 0x1e1c563859b163f 0x161c3b286050f36 0x694532486990d2) (w 0x21a6434881c94cb 0x21a4599c4d51629 0x17144c94869975a 0xb9c40b8993938e)) (q (w 0x21cc2fd8293031e 0x15ea5a1c6050f26 0x17dc0f989ad089a 0xd3c1ab88170a92) (w 0x1a5407f83df0f46 0x139c0d287eb09aa 0x2d0c3cd87870f26 0x21a43028bc909ce))) (q (q (w 0x11364348bc914ca 0x19ee48485c50cf5 0x271c1118be1102d 0x19442c986150c52) (w 0x1e4c43984e70caa 0x139c56c8b330c0a 0x1c32226c869089a 0x113440a421b8436)) (q (w 0x1e3c0908122889b 0x48e60c84b68243 0xf761ee84a70a29 0xd12253c18f102d) (w 0xf7c4c3837700c6 0x16ac10a8774896f 0x1de425b8357049a 0x301c37386eb0e2a)))) (q (q (q (w 0x1e1c3ce896307be 0x1dea34ac6050f36 0x1ea412680630f1e 0x108c34a833f072e) (w 0x21441f983fb0852 0x1e6c3c389630f26 0x12443d1835706a2 0x1e7445183df0a2a)) (q (w 0x15242c244298c0a 0x161c0e085590ab6 0x28342e08205067e 0x1c52102c27300d2) (w 0xff4031805d0d1e 0xd442168987096e 0x21441ee84970d2a 0xf7c28a89630f26))) (q (q (w 0xf76302879d1146 0x1a3c2a380b50b9d 0x2d8225bc3450e2a 0x2ed425b80190036) (w 0x1ea41c9812308e6 0xd444b187950f3e 0x145424887a306b2 0x20fc3ce88a307be)) (w 0x3fc214842f022a 0xec32b83dd0fd6 0x18143c988510c66 0x6b3)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,216055242866692),(11,572025880273346599),(18,98967322140813),(26,732949363068038787095003955209),(28,2250764014361342476316),(29,16979255381),(37,13825794191),(39,7969822193993922060423),(44,1477231810236170308),(47,92919806705798),(62,92369178460297),(63,11879645328),(64,9335070436322008604836),(69,544759511306622050728527675525),(72,14020088496555383365692),(78,6567824606745649446964),(89,127004801384580),(91,76473118397796776538341508),(93,102265387180181),(98,117661972979867),(101,2515249074903823188992562502352900),(105,1153061709118423212),(107,1823973793681547270),(114,77077323026173159754268826),(117,1148512474322116758),(118,25388475337673277540712452),(144,1788117074863382532),(145,37480131907821365579317276),(155,24181099080591836279111688),(174,188022327492615),(175,2878034374362090676251),(176,1139547610023633080),(178,84122774159492),(181,619035913110468662295442718866),(186,66498963579883003948712076),(195,7564052382712138514580),(199,1139537711398584407),(204,1585320401457348687),(206,9408879933363091505321),(207,108209708004949294739423255),(214,10330307299411780313096),(216,9187550532977523703905),(217,1466420),(228,66526963793952),(238,9445881522749269835967),(241,2140029502325107515398),(242,4058720597062371901472),(244,92368640614409),(247,8560329705974398263431),(250,9076838540037728886919),(255,1153061709319626924),(258,911223011752837758626069553169),(265,1261025489527668741),(269,175375997321260),(279,1657385140105904173),(288,71635791567149200395419796),(291,127006747730084),(294,911234490275600572310266429481),(295,810733705034899477),(298,105015844151468),(309,77380661434362020241326300),(311,8707881124070914588813),(316,139650795970704),(317,15034097808),(318,1148557009912176828),(322,139103053717710),(328,11363577184513824161817),(330,9408979023552627589277),(331,12617949353),(332,544983385614000148),(341,1148557009912299708),(342,846777897163571333),(346,16711622680),(355,104465954029718),(359,8265145763751085457574),(363,76776124638478873618284631),(367,127006747828393),(370,136901614051368),(374,1585355590057795678),(376,136904701190294),(377,141304359002208),(378,126941712344346214680379418),(382,18135842811238431282331656),(385,1108009767241474203),(386,1711436586065240109),(387,9224480046622621474994),(391,77078356066364233897836697),(396,123705863905308),(405,7674732831760427630725),(414,9372053976120003051668),(428,42374274342682619934147332058422517768),(431,10201260055),(434,8302007728900203028615),(440,13288939622),(444,29319845686869884097691656),(448,224306412503116),(456,11342110791),(471,111232096363470263503101960),(472,9445872513898734067886),(474,141304223744096),(475,227057674674255),(476,99516339626118),(477,224854020571180),(478,124825649582289029129879566),(480,9445746396616225054880),(483,9076770979996205965462),(491,8781695141205238923414),(494,2555890655763438382804560198836253),(503,7564052382712339865754),(504,1837521980522930254),(532,289945169890452247577882268767041901715497),(533,6678405983748827086872),(541,1121523314164293758),(544,436896997979660308),(547,999917878962077846),(550,77380587516760990008942679),(570,11363433064927097757716),(571,126035128804232467466305562),(572,8707908162161353302184),(573,129661795582611912733114394),(574,89464274048504916468629510),(575,140754200232089),(578,1107989974287294614),(580,122608030015634),(581,619039843447665090482360778939),(595,1139509671972618327),(598,1148557008301711573),(602,1148557008301686845),(606,123709890871453),(609,139103053660317),(635,13577925161558420881477),(690,1612345298024448007),(695,76169374120719644240347284),(700,1071984270166769830),(710,119697233517493174460170281),(734,77380661434359820144066734),(743,1878068121400131634),(745,124807321944214),(771,544961945942654984),(773,1148554809748234456),(784,127004935659667),(785,9371648620262064889941),(791,9076816018191838306482),(799,1657381293090275375),(801,2810153),(805,127005741097110),(818,9482775003198496850098),(828,1153061708313116862),(829,69825901346903),(840,544961945942671368),(841,62870489056614781230874760),(843,29319661241973535297241117),(844,222652312633348),(845,224851335888900),(846,7748447747163028619411),(847,15385147558008749203476),(848,136904768684185),(849,136901949825174),(850,3547445),(851,15503515688),(852,75564874335436931207626906),(853,224859053506566),(854,3320796782121629925382),(855,1148517421923115158),(856,15238141135395293749335),(859,1842018978516606982),(861,3514649),(862,3547417),(863,1720444884831682607),(864,139653480300713),(865,1657394489108856879),(866,9664471073),(867,9187519004480455909527),(869,76775866388575340004229286),(871,3350821),(873,3252519),(874,193528878342176),(875,9445746397715736690721),(877,217707194990636),(878,3023145),(879,14508622630536774728974344),(881,3547433),(882,126035017979635242799349786),(883,213861052039244),(884,1261096408027660296),(885,216060075294796),(886,222105241501740),(887,544968543817842708),(888,220458121805900),(890,136904768659609),(891,562996686222671901),(893,217709342736460),(894,222657145061452),(895,126035018123768025208995866),(896,4612122915425703338009),(897,1139538264241578153),(898,4575067281746162974748),(900,6896326303388851185985661870243860),(901,1013429776953229457),(903,3350847),(904,1040435979876663446),(905,436899747228958745),(907,179771359150084),(909,4612100396326377136148),(910,3023177),(911,1076464776895651990),(912,66525822763016),(913,1139538264241578148),(914,10268893316),(915,27381252195),(916,136903762026582),(917,69824827482120),(918,1153060609606656157),(919,9408979023553500029118),(920,940899719710343969995888762940),(922,1135011022027194523),(923,31131979875570177766735876),(924,9076626844464211763347),(925,218254266122244),(927,37782363340203724858834988),(929,122060220833945),(931,68009751991577410062631048),(933,762589200042650530362150666244),(934,762589200042650528713487319046),(937,1135034664614199460),(938,1044962122311188646),(943,4464548966684317450269),(944,15975119076206586167301),(946,1153061709319733421),(947,1148519071996018838),(948,972894631594459205),(949,117108257235078),(950,3383655),(952,3449191),(953,860291444757594268),(954,4575283472122610548780),(958,1787976885586771972),(960,38085258954455229361668140),(963,3481969),(964,77379554476576516559077533),(966,1860053722890649650),(968,77380587498742194661343389),(971,563017031751532604),(972,83572548050968),(976,117112149426308),(977,933473288400235091706553958470),(978,17046429783),(979,3136320334185749331972),(980,180326417072136),(982,29319919473846178935914504),(983,27808430103891370167140360),(984,626467785914823264191076696196),(985,3800466180031243804754),(987,4686022493256701829161),(988,3579051193653321211912),(992,1062973770028261549),(1003,55616380669045303128760456),(1012,554659403773521579766935830664),(1014,7822122094977765023765),(1016,53332152754201),(1020,1148517422325768342),(1031,1477234008789426183),(1042,828761849185075333),(1052,463924094107836498),(1054,59485042142229729090832450110678695959),(1055,1540287703718486098),(1056,1720444885033271358),(1057,1139538264241578117),(1058,6383316631413488566420),(1059,114860497212369227316109380),(1060,63477573991950504935607605853692813374),(1061,136901614051380),(1062,3080440),(1063,9408812373322977894598),(1064,3383639),(1065,3416445),(1066,3121505),(1067,85770296074293),(1068,1071984270166614182),(1069,1720444885033345086),(1070,1044959372592316565),(1071,1153061708313116883),(1072,2810137),(1073,1540282755446104086),(1074,990910679572709509),(1075,77380587570808037050065044),(1077,562997787881807901),(1078,9408839395470833500310),(1079,1044959372122816685),(1080,446491676011945105976657592241063333273625),(1081,3383679),(1082,1148557009912430812),(1083,140203303690415),(1084,141303955292256),(1085,3137657),(1086,8302025742199402438809),(1087,140754200355000),(1088,141304358969468),(1089,141303955308668),(1090,201766424133708),(1091,4612176960270029504558),(1092,1144041311294529686),(1093,38388006954232195318456352),(1094,4686022490508124356633),(1095,9408979012007419617453),(1096,1148557009912398040),(1097,37783433282875301464145940),(1098,15237839349687421558878),(1099,3416405),(1100,202326180470864),(1101,15637348392),(1102,12416393256),(1103,12415467544),(1104,29319919527919614859722784),(1105,3514721),(1106,101712878960664),(1107,4612068857384486019092),(1108,77380587557297238369304789),(1109,544759511011474145549174849669),(1110,101716972601368),(1111,4095641104608263618604),(1112,1148557008301686972),(1113,9445872513899069612189),(1114,101715093651496),(1115,4612231000717047078932),(1116,3320765255823988736044),(1117,1153058408905760952),(1118,959370087072440467),(1119,117110136283270),(1120,8302007728900605714580),(1121,1148522370933604502),(1122,2951794321361308139528),(1123,4787208281858330549579496553808040),(1124,572025880273715260),(1125,105015844151461),(1126,3416373),(1127,25692699239112873404039188),(1128,68010194893611054185111712),(1129,6678523090535292575892),(1130,17114325164),(1131,29319845709414273399390228),(1132,14094352896745276162110),(1133,1148538315932745878),(1134,88521223381088),(1135,3449209),(1136,2951785314162053398536),(1137,9298203972522206658692),(1138,1720444882952871998),(1139,116010826121366),(1140,9335052421375286984858),(1141,1139547610023649464),(1142,126033652911562739270451205),(1143,1148554809278398648),(1144,141304358969440),(1145,1148557008704381135),(1146,968375086901149846),(1147,9076816019291618558130),(1148,12147957893),(1149,8117549295912521187534),(1150,13209409119247152169047),(1151,1121531562716496053),(1152,1387154318989631508),(1153,1139534415213011077),(1154,5192928275965058052566550930882713),(1155,3449175),(1157,3449161),(1158,3579091732649654616072),(1159,3579091732649788833800),(1160,1153058409375523029),(1161,9445881522749001547998),(1162,83572547723273),(1163,812115869480158154349009321990),(1164,101167217877149),(1165,3813775920466737958221111459043179961713655833),(1166,3320792278522472734724),(1167,1135034664614461636),(1168,139100905971886),(1169,103915996954781),(1170,1878069772278267964),(1171,37783433305410893599178784),(1172,9298203972522273767557),(1173,101167217803412),(1174,6641530511650326749316),(1175,187472101801992),(1176,8560307158836116242568),(1177,1139538264241840292),(1178,139100905914525),(1179,140754200363189),(1180,7969822190145161560199),(1181,1126026915603955899),(1182,9408915964910768808070),(1183,1711437685778645084),(1184,127558517030949),(1185,1531278304836354068),(1186,9335160511064878760114),(1187,12544200348022960726045),(1188,12544222866021097578525),(1189,99516876472454),(1190,3481929),(1191,139104127500494),(1192,66526963810329),(1193,37782916796576829731733536),(1194,37783433354950489835978772),(1195,193520556802080),(1196,10330415389651463372805),(1197,140204578291884),(1198,972895731307806868),(1199,103915996954652),(1200,436896997308571656),(1201,3514697),(1202,38388006841633956014825492),(1203,193520556818449),(1204,1153058409375654072),(1205,810733700538114069),(1206,574472488588319747308102787092),(1207,1121523864994226360),(1208,1044959372659425413),(1209,13909259409475521249300),(1210,1711436584052219964),(1211,1148522370530853014),(1212,16711622708),(1213,14020088513049064480837),(1214,224306882363473),(1215,4058770138308480204832),(1216,15385147558010427047996),(1217,1040433780048076967),(1218,1477219165248233497),(1219,180326417088520),(1220,1477234008789426201),(1221,1585320401323032601),(1222,140754200207513),(1223,136901345706132),(1224,3579082725450534092808),(1225,124835685016414933723365463),(1226,436899746087698440),(1227,1044928033289609351),(1228,851279296895164548),(1229,188022595969049),(1230,828761849185280148),(1231,1107994922089595015),(1232,180324470693905),(1233,136901815607460),(1234,85768416796697),(1235,1720444882952634419),(1236,9261373529272213880982),(1237,12544222866021097775172),(1239,138004615635100),(1240,27808430166941764950343700),(1241,968391031027835033),(1242,3579091736498079531030),(1243,62870636653085369849487502),(1244,1878069769794920477),(1245,1126035161941188755),(1246,1333091880732508185),(1247,1540300898461999129),(1248,1612349146651058246),(1249,15237506057473788264470),(1250,180324604780561),(1251,1720444884832018526),(1252,9482775008696390197398),(1253,17047216301),(1254,136904701427878),(1255,117657945956485),(1256,77077544414117043620905126),(1257,1135012122142802076),(1258,74357239914028594649227462),(1259,9076811514592278274246),(1260,118761685827731),(1261,1148555359906676908),(1262,139654017376430),(1263,1860043277261791270),(1264,130857454854319),(1265,59378191638545),(1266,7969961814928219381896),(1267,8597155632980245651604),(1268,77380587557299986947023036),(1269,7969822190145161576581),(1270,136904701575352),(1271,3088727),(1272,544992186069606422),(1273,9076694401757962453124),(1274,15503532143),(1275,572025880273731646),(1276,9076811516241478590614),(1277,70126220933327874010955926),(1278,9076843046387410083975),(1279,1585320401323122720),(1280,1044959369370869893),(1281,3813873915972227232256100678081092513458995204),(1282,8191327264456402321558),(1283,1022418282630906004),(1284,9408852906269715513494),(1285,1017921279804940452),(1287,1040432680938946695),(1288,1612349146651090982),(1289,1135011021691650204),(1290,1108016912322150575),(1291,9445881522745175900341),(1292,1107986675551035542),(1293,1040435979876737174),(1294,3375225),(1295,631419243065688072747171889285),(1296,9408852906269715611798),(1297,101159297933335),(1298,1657394489109307440),(1299,9664077865),(1300,9445872513349314060476),(1301,139103052759068),(1302,138001461330070),(1303,945862662689535294306750668894),(1304,38388006850642804537008153),(1305,136901949825159),(1306,9335065929974743187604),(1307,12544348966810663952413),(1308,77380587521267341637361870),(1309,9445881521099733065823),(1310,3023129),(1311,1531277205727518788),(1312,77380661434351023514378446),(1313,1585320401255964704),(1314,1261054627055607827),(1315,1896075923175292966),(1316,77380587498746592842129556),(1317,1153060607123431581),(1318,1265571975679049776),(1319,202326045212752),(1320,1585320400853245984),(1321,210015244501051),(1322,693273625967052098185692708889),(1323,1261030437799796758),(1324,990910679573217301),(1325,9408965508355497582782),(1326,1720444884831576111),(1327,1720444882952527919),(1328,103366241058964),(1329,85767611424789),(1331,1612345298024325127),(1332,11363433067675876753413),(1333,544953148775759880),(1334,544953148775776264),(1335,9334867750697800335508),(1336,3394583760616229994504),(1337,544953148775776276),(1338,990910129817288852),(1339,1477224662940590105),(1340,108312969494662),(1341,1333088032240345093),(1342,66525151657992),(1343,119861063303365),(1344,1720444884026376251),(1345,544992186337902630),(1346,631424986680919950936589779111),(1347,1711436584052285500),(1348,1531276106215891012),(1349,9445872513349314060436),(1350,896320791800758407),(1351,886432171481282684980134993958),(1352,62870636594536924620898437),(1353,1121517267924459668),(1354,1148557009912430780),(1355,9076798001593969074199),(1356,1261089810957910024),(1357,38387933023129165116063788),(1358,131407076245695),(1359,1144052860663341242),(1360,8523395679932774531204),(1361,1720444885033402462),(1362,66498484090639526938181777),(1363,139654017458350),(1364,9076798002144061571143),(1365,544988887534706717),(1366,7674638256168252850309),(1367,1585320400517718048),(1368,65287897906426778783719557),(1369,1148538315999994054),(1370,3407993),(1371,563016480049487932),(1372,9408961004756541432034),(1373,131407076188294),(1374,193520556818524),(1375,544988887400448032),(1376,101166210342935),(1377,140204444541135),(1378,77077581330138581869887657),(1379,1153061709319880876),(1380,139104932864153),(1381,9335065929974743072916),(1382,1148554809278136473),(1383,31133418946813199999303688),(1384,74356907728499735010640007),(1385,9408884439711028183209),(1386,9076798002144061571225),(1387,563016480385122333),(1388,66526963810336),(1389,65288783476248604302254213),(1390,1540287703248429078),(1391,7969961822626411495577),(1392,126458804101254),(1393,609136020532996765652402487430),(1394,9187514495383337353363),(1395,196819494387791),(1396,1720444883556876350),(1397,10920936384940078211079),(1398,9408884439711363727529),(1399,55616491367525793297211525),(1400,136905037242564),(1401,139653480439977),(1402,959367887847833733),(1403,9076770979996407218326),(1404,136904701427847),(1405,1585320400316006429),(1406,1842020078028251140),(1407,846779399948766841137961050116),(1408,161084493905996),(1409,9445881505702410076332),(1410,828761849185149061),(1411,1013430876867567764),(1412,180324470562833),(1413,9335174032859749687509),(1414,1144000075715584033),(1415,1819487788119474205),(1416,972895731307823239),(1417,572025880273862718),(1418,10469777441),(1419,990910679573217413),(1420,124808395808902),(1421,12986944727638283100185),(1422,1261037034668236822),(1423,202317522370657),(1424,8117540287062857785477),(1425,1067452079008948356),(1426,544996034964373574),(1427,544758906216522944908151144581),(1428,77379554490087314904318097),(1429,1121518367436087446),(1430,8560307184677793996933),(1431,1139548709065031835),(1432,140754200355032),(1434,972894631594926228),(1435,8302007727800557535380),(1436,9076798002144061571207),(1437,1121518367436087431),(1438,9445854492353130815685),(1439,77380661420849021262217422),(1440,77380661420850670529659086),(1442,544759511306622050728527675537),(1443,1130525566757953671),(1444,572025880273805374),(1445,990910679572709523),(1446,16913375373),(1447,544958097047887892),(1448,1139534415481462938),(1449,9408852908469007302810),(1452,9445872495206566863053),(1453,138554371571901),(1454,9076798003793396162695),(1455,1126036811544150194),(1457,38387453493361538668937248),(1458,9187469458837173674137),(1460,609136020754362200886062203014),(1461,990910129817165977),(1462,1107983376009314367),(1463,9076798003793396162710),(1464,1107986674544197779),(1465,8560239617486827618436),(1466,968378385436033174),(1467,9445854497300731592857),(1469,1148557009039925461),(1470,127006076666023),(1471,7859141737249454194841),(1473,7969961814927749488775),(1475,12148088980),(1476,86321931657350),(1477,8301958157414907936913),(1478,139654017433777),(1479,1022608294704956338390071697430),(1480,9408911461862038323398),(1481,9445854497302006997205),(1482,8707908162161353261224),(1483,139100905971740),(1484,732949363068061302342146899973),(1485,15503769769),(1486,9408947465916085747862),(1487,1139534964834541732),(1488,959366236768223379),(1489,9445872513898734149806),(1490,1013431976379072665),(1491,1017926228882333860),(1492,16040902799),(1493,138551150149807),(1494,66526963752992),(1495,463924093771915289),(1496,129757942677573),(1499,1148541614467629209),(1500,17181909161),(1501,1139538264241643693),(1502,1121531561642492073),(1503,1148554809278390456),(1504,1720497661725851751),(1505,1148554809748234424),(1506,14093884498193632993367),(1507,8560329705974331154566),(1509,1044962121438535813),(1510,16711876777),(1511,140754200363177),(1512,972894631594852373),(1513,1139534415213011092),(1514,180329101525060),(1515,8302007727800892760212),(1516,9408979023553500029150),(1517,1387141674538803220),(1518,1153060606586691772),(1519,1540287703248216083),(1522,1612349146651181143),(1523,1148557008368713906),(1525,544989986912116756),(1527,954862087519248519),(1528,1540287703248683030),(1530,1639378441399410732),(1531,89471283784231328468238340),(1532,66526963810333),(1533,841837009667694601015170072582),(1534,9335178530961348853917),(1535,9408852905719624155286),(1536,77379554490082916723589277),(1537,202315508604967),(1538,1139534415213011140),(1540,999917878961823879),(1541,67103352950413652806238343),(1542,1720444884026613847),(1543,14094852773213029195801),(1545,123709689569425),(1547,1585320401457225760),(1549,1144037465621504206),(1552,27203967239144242988359686),(1554,202317522280496),(1555,136905774579814),(1556,122060287959187),(1557,954848886466486293),(1558,1107985025880760470),(1559,1062977068563013765),(1561,103915929854108),(1562,1787942797505085444),(1563,1783478785128718412),(1568,8117526774614708363397),(1569,1540300897388216345),(1570,15973802153),(1571,117661570228361),(1572,459421593857802316),(1573,9076766459352000544921),(1574,7969822190145161552008),(1575,1261021641035620360),(1576,544961945942654993),(1577,10330559516384411435016),(1578,1585336894333091920),(1581,65289853400915678338285701),(1582,1477237308465479748),(1584,129757941899301),(1585,116561924366485),(1586,15385134050510213890067),(1587,15386372553602887204914),(1588,963883583310864535),(1589,9187491977934352736390),(1592,15237582618667923464254),(1593,97318457409577),(1594,1333091880732491801),(1595,126457663250599),(1597,1711437685778645052),(1598,886396201584064465941450244100),(1602,1333156202632519705),(1604,126457663250575),(1606,12987070831177568575568),(1607,222852783928994738480156295172),(1608,14093884496543895789647),(1609,12987985061900783452168),(1611,1477224662806372377),(1612,1783494178157273166),(1613,4686026980362446815276),(1614,193522570109020),(1615,572025880273756245),(1617,117661570228375),(1618,1720444885033345118),(1619,202317522141229),(1620,1148515773058433174),(1621,126035017979635242799374362),(1623,1697925787183595597),(1624,1612356293946564646),(1625,115465624213971494951960614),(1626,115465624470698665555320926),(1627,65289853400911829846261893),(1628,1657368647431487533),(1629,4686036011202611159100),(1630,14647097629632178044934),(1634,9408979023552627589310),(1635,1012738319093439253095324467204),(1637,89471357796387604540751878),(1642,6789203551128319410278),(1643,911233885738777675266622283817),(1644,84120961450012),(1645,9076843046387410583687),(1651,10920963408737201324040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613220,get4 s2613220 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613220 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2742239c1210ef5 0xca4190893503e6 0x11cc12685870ca6 0x205c2a4835900c6) (w 0x1e8c41f834f06a2 0xf743f580ff0852 0x145432b86250922 0xec31983df0d16)) (q (w 0x2144288844d0bf6 0x1e1c3ce88a30f26 0x13a43fd86050f36 0xd5c08484a68643) (w 0x269426a898910e2 0x109c19087fb0fb2 0x258c5d685110bf6 0x1562190c6050f3a))) (q (q (w 0x125c4be43598bbe 0x1e8a1eec5190a2e 0x12443f580ff0722 0x228c5fc83df0a2a) (w 0x13a419086050f3a 0xe4643989928643 0x2eb2190c3210fb1 0xc8619084298352)) (q (w 0x2612239c18f0fc1 0x1f04463449786ae 0x12de27d867a894f 0x20c4190844d076a) (w 0x1aac05b444d8642 0x159c2a281e10702 0xcfc1c683b717ca 0xd5c24b8bdf14ee)))) (q (q (q (w 0x1e744b1876d10a2 0x1e4c439859d181a 0xc3c1c440b78c0a 0x22c43b28591120a) (w 0x19ea187c4c716f6 0xc3c1c6c81d0f4a 0x207425a891a8a2f 0x1f6424b80b7067e)) (q (w 0x1e7442889630a2e 0x205c26386050f26 0x1fec22685fb0b0a 0x12d625b8816816f) (w 0x2de19080b7076a 0x189444784ad01a5 0x26fc40e44ad898e 0x214428b87d9095a))) (q (q (w 0x113440b86050f26 0xaa421144ad816e 0x1f6424b833f0aae 0xb1c16882d50baa) (w 0x15140ed865b0662 0x2f942b381150b86 0x1db443989c312c6 0x18143c9879d050e)) (q (w 0x1fec40b859d06ae 0xc8405b84ad076a 0x113426385fb0b0a 0x113616a8b7e816f) (w 0x1f62256c1bb0a75 0x364539430f861e 0xd5c5ef8c7c8a2f 0x1a3e19088148a8f))))) (q (q (q (q (w 0xed4347830f1039 0x13ec1c846958642 0x7ec44f85fd0f26 0xe2205bc0b70d2a) (w 0x7fc06983918a02 0x18945bd87650b22 0x207419083b5098e 0x1e4c42889bf0d1e)) (q (w 0x2de40b80b70c06 0x34e08e81a30279 0x35e06b82130d31 0xc3a0ffc1a3169d) (w 0x63c16b813505e6 0x194a109c0b70642 0x7d4490809d0aa2 0xd1c1a5800d0712))) (q (q (w 0x176c2f184030802 0x41443e8acb0baa 0x131c2a4863308be 0x1af4069409d8526) (w 0x1fec03586050f3e 0x1f642638a49172e 0x1a3c10980b7013a 0xb5e1a5855883eb)) (q (w 0x11f2179c0d3172d 0x13ec5298a030002 0x704035872b023a 0x21cc4b182f30566) (w 0x1e7435e86e310a2 0xa1c302879f0f26 0x7d41da87fb00d6 0x131c2ae83210fb2)))) (q (q (q (w 0x2dc3478213013a 0xbce08e813a83eb 0x1f643f5806b01a5 0x1fec302879f0d7a) (w 0xc860ff87ea861f 0x2740fa8109061d 0x27605b868f0426 0x1a3a0fac1d705ad)) (q (w 0x96410642138426 0x260c11189fd10b2 0xc3e2fb85e485af 0xa2c14482d70019) (w 0x2e1c10942d78bae 0x192418743b5813a 0x1c0c0e782d70aaa 0x106c14b85490afe))) (q (q (w 0x15fc16f8bcb076a 0x27605b809d0426 0x2de428876d0a8d 0x15c4109c3c90b69) (w 0x176c516844f04be 0xb5e2f986770cf2 0xe6c295848309b1 0xb7e057818902fe)) (q (w 0xc3e2c089c9179d 0x2164163866912d1 0x136622d86a0876b 0xb1a2a3c1a914e5) (w 0x153454a455198ee 0x160649b8a171346 0x11122dac6811745 0x197a347c3ff08a2)))))) (q (q (q (q (q (w 0xb1c502833109ba 0x65c0cd81388d2b 0x21ec55146ab81c2 0x1cae48084128e1b) (w 0x1bec64c849d01d9 0x1a0452040ed8e76 0xbe40bb8168893b 0x1de632881778182)) (q (w 0xdb23bdcb0f0e95 0x5dc0b484470016 0x15d20bbc65105f2 0xec409478f8582) (w 0x17d43bc8b6e8f4b 0x6e43d28b5102ee 0x189c1c2838707da 0x5de25d853d0a72))) (q (q (w 0x20443bcc09d1025 0x123c17c80ba8f4b 0x12ec3138401146a 0x14f431386511022) (w 0xdf205dc1770976 0x1af44b1813d152e 0x1a6a0bbc79f0f3a 0xbe61c081170236)) (q (w 0xb42247c1a70f95 0x8e45ca405380a6 0x2df42bd42398aaa 0x7a453547c18a92) (w 0x1f143cc820490b3 0xcd435f47998faa 0x21a60328c4e8f8b 0xe22438c5f117b1)))) (q (q (q (w 0x140c594488f877e 0x2ee27f80ba9163 0xfaa480c5d11351 0x72c56243eb8786) (w 0xd8c5c849058aaa 0x4409c49098b5a 0x2b6440a491b827a 0x25f628489ca92d3)) (q (w 0x260e2f885051989 0x195432986250d15 0x155c010820c930b 0x178c59a499383a2) (w 0x26a60848b069347 0x101c147812f018d 0x175c2f18444818f 0x26fe0018812935b))) (q (q (w 0xf8c10249c98f4a 0xeec3bb858e840b 0x27f6273867a8b1f 0xf5a501c57d0aad) (w 0x8740f9871104c6 0x186c30c88868e23 0x26d61ab89b4941b 0x10ca520c8af0b71)) (q (w 0x28ee42889c31476 0x32099c0b90265 0x7b4107899700ea 0x26c216cc62105b2) (w 0xe22310c4af07ea 0x26d24d8c50b0a12 0xe4c02c4a4989d2 0x21c6282887094cb))))) (q (q (q (q (w 0x4b43a18ae10895 0x2a5e22a83ff0bf2 0x32f2562c5910ab1 0xfe42094acb81aa) (w 0x2aa2583c0d515c3 0x65c55f4aa989ba 0xefc1b64b0f8a2a 0x2cce231847e9653)) (q (w 0x167442d8ac11385 0x2adc20949c390e6 0xd042c488469583 0x2cd63468674908f) (w 0x18d62e386350ddd 0x27e25a1c4c90849 0x182c4ee4b518a0a 0x17a42be89cd0aea))) (q (q (w 0xe941cc80ae96ab 0x2adc45b4b57869a 0x13244d448b7895e 0x2d8624c863c9353) (w 0x211a5b3c0e114e5 0x21ec57448478956 0x33c06f869890f7 0x15cc12f85b696f3)) (q (w 0x114c2104b7d8aee 0x2dfe0358c528843 0x23ba5c0c4ef12a1 0x28543e04b8588ba) (w 0xfd425088389723 0x282e1188a0a972f 0x2e8e37785c70f2d 0x2d0a5d6c59d17c9)))) (q (q (q (w 0x13fc59c4b4388be 0x2ed62e284309767 0xd8c2f2848d0711 0x2d6c5304bc98a92) (w 0x29862a481d703ea 0x26be15289af0ab1 0x2f3e5d084030605 0x18ea183c62b060d)) (q (w 0xc5e1dd8887062e 0x219a31dc105055d 0x219e20f8425167a 0x2de030805b016d) (w 0x146a59ec5d513cd 0x1eb25ecc3d9094a 0xb459047ad80d6 0x25841a78af89643))) (q (q (w 0x2bc1e280a492c3 0xb40148420878b 0xf34222442187fe 0x111a5f0c5f50ae6) (w 0x262a5f1c3c9079a 0x17f41ef879d1146 0x2f9603581769317 0xd8c4ea4be989ba)) (q (w 0x15243aa49d58bea 0x2e4060817e97db 0x36418a82a297e7 0x120e241816e980f) (w 0x1cd40c44c0d8312 0x3b454347358302 0x3fc5eb40ed8df6 0x304627f8b6e950f))))))) (q (q (q (q (q (q (w 0x243a501c5491405 0x107a60ac1af00d6 0x3fc5a144c18982 0xb7423081549687) (w 0x8a411382a29833 0xa405e800c844f 0x107c01087a0983b 0x13245a1893902b6)) (q (w 0xd1c59b47a1836e 0xe14266808a966f 0x307e132809a8117 0x10f438889dd07ad) (w 0x436003810c87af 0x23861f181a711c1 0x270e2b381db1385 0xc5c44384b30c71))) (q (q (w 0x1bc43a883350666 0x13f427a86170702 0x1d461b48b108de3 0x146a611c2710b81) (w 0x66c5514c318356 0x121c2f2419b9626 0x2f605c80bd0892 0x2ace5598b5d06d9)) (q (w 0x307a5aec5f9078d 0x16c39d4c1f879e 0x2afa61dc0611873 0x17e456a4c3d834a) (w 0xd6c1a986ac95ab 0xefc42f884e987f 0xb0c2274c4f8786 0xd3c2b042c38bc6)))) (q (q (q (w 0x315e1f985c9088a 0x26aa24ec5050939 0xdc1b049ab8682 0x6621b0c37706fe) (w 0x15fc0f744eb89d6 0x4bc16641ef8a92 0x243a62cc5f9051e 0x112c224834f09ba)) (q (w 0x2cac05c800c98bf 0x2c0864b3b9676 0x30e661c86fa821b 0x29d259fc62b167d) (w 0x9ec1d54a758696 0x9ae312826a98db 0x114c58b8b3b1525 0x6e429d4c6f87fe))) (q (q (w 0x2abe1e98aae98f3 0x16da63ecc3b0df5 0x3ec0454c7f84c6 0x24aa640c1b70012) (w 0xb543fc80f103a6 0x15242bf87028ff3 0x9c1d2834c8e07 0xbdc11982549907)) (q (w 0xfec1fe891684ab 0x9be13783aa922f 0x1e62643c1e90275 0x1e744b1879b0f0e) (w 0x1f8c301879f0dc6 0x67a3f1c45f08ba 0x2144219842d0b92 0x45c61a419f8eda))))) (q (q (q (q (w 0x102620488f6986b 0xaf446a8c7f0ae9 0xa1c2fb848b055e 0xabc160869c91ef) (w 0x98c1684c8b850e 0x17dc0f989e1192b 0xf2417b88f69933 0x15242fb875505a2)) (q (w 0x100c2ed821f050e 0x23de06180bf080e 0xa1c17b82bd055d 0xc7c15287529943) (w 0x87c2a4848b1436 0x30c20384030bb6 0x328447b85748187 0x15242fb80bf0186))) (q (q (w 0x17944ad86ca8187 0x17dc2a482870186 0x1d4a245c21f0442 0x322c05c8a1b0552) (w 0x18a417d83010916 0x87c06185e50606 0x30e14385490bee 0x8fc15980f910b9)) (q (w 0x7cc11181d30aaa 0x122e06182870a92 0xb442f2866f18fd 0xf2414380b9017e) (w 0x152424585750eaa 0x8fc15940b98bee 0xdaa3a9c1d30aaa 0x1d4c1118c99025e)))) (q (q (q (w 0x1d542ba83c90172 0x17dc00580c30916 0x209205cc2870a92 0x15da061c1d710ba) (w 0x17dc06189f30166 0x2ce05c82870a92 0x1fbc41489150f71 0x30e3ff87dd103e)) (q (w 0x1441b38c990b6d 0x17dc0fb87550aea 0x2e40068549050e 0x217464c8a6e86cf) (w 0x15241b381d7139e 0x2ce05982d5050e 0xacc2cc831f0445 0x155442e83490ea6))) (q (q (w 0x7dc00681d70aae 0x15242fb857513c2 0x1aa21b3c0b9050e 0x16bc46a80c51242) (w 0x2eec0598be70c4a 0x2ce1b382870a92 0x247c2aa81d70699 0x179420583850b32)) (q (w 0xa1c2a485f712b6 0x1d4a245c0b30172 0xa1c2a481d310ba 0x7dc4ee87548d53) (w 0x2e400683670a92 0x1662245c6a90916 0x75c2ab85550692 0x1aa405985490916)))))) (q (q (q (q (q (w 0x326465187548167 0x152405981f30b62 0x32059c367050e 0xd9e00681d712e2) (w 0x2e42a4857503ee 0x155a245c5f70166 0x17940e987530836 0xb444ee866f11aa)) (q (w 0x7dc3aa80511932 0x2e4143854906ce 0x2ce24585f70166 0xd9e2a480b906cd) (w 0x336a20dc06b14f9 0x1662245c5f706d2 0xd241598555063e 0x1524006802b14f2))) (q (q (w 0x1d4c4a585568ea7 0x15dc0f986a90446 0xd9c05c82870bee 0x1d4e2a480b30916) (w 0x10142f286490b31 0x21741a482b30712 0x340eb85570aaa 0x2e414385f70d52)) (q (w 0xd8c2a4848b06ce 0x18c2059c0b30ea6 0xc042ca859111aa 0xaa406340b9870a) (w 0x1926202894486cf 0x75c1c483491589 0x1d4e20d87d88d53 0x30ec32e8a890df5)))) (q (q (q (w 0xf543a987d5100a 0x1e5444b837b06ee 0x1e744b1879310e6 0xcfc40c87538c0a) (w 0x2243e547558162 0x1ee653b83d10756 0x1f223a3c3e90e8d 0x7a41be83e30f72)) (q (w 0x258c3c387470f32 0x1e7c3ce879b0dc6 0x135c4c288190c0a 0x88c34e826102da) (w 0x74c15282a91196 0x185418087550ab2 0xe2c2c8807b0662 0xb545ba85e517ce))) (q (q (w 0x316409784070712 0x17dc32486a9001a 0x15fc2be82870a92 0xda4059856d069e) (w 0x2454390426186c6 0x7a4390474787c6 0x20641f187470faa 0xbe083802e8e8f)) (q (w 0x15f43a3c7470f95 0x1d56059834f0afe 0x18c446a81d311a5 0x1a745ba85e502ce) (w 0x17dc097840701ea 0x20720b3c2870a92 0x206440d88151976 0xe1446a816f1716))))) (q (q (q (q (w 0x27c05182668d3b 0xc741d3869d02ea 0x156418483231246 0xd24083802f0566) (w 0x2240b3800d03ae 0x15f414385490eaa 0xda4059856d0ad2 0x4e43ec402f870a)) (q (w 0x1e6204fc0c90342 0x1e1c04f8693190e 0x1e6c35e86e312c6 0x2064302879f0f3a) (w 0xe7415980c9003e 0x15644d78b4d0b2a 0x342f281d70692 0xb4408a812f0886))) (q (q (w 0xa1c2a485f70592 0x2cc2b6857f0afa 0x27e130802f06d2 0x28e3cc848f10b1) (w 0x1b8c064801f0d26 0x1e1c3ce89630f3e 0xaca0b3c6050f36 0x14e40de816713a6)) (q (w 0x101c21b800d087e 0x206446a85e50d0e 0x16541d3839d0172 0x15242fb854d169a) (w 0x2cc2bf857d050e 0x27c130802f06d2 0x75c1a48558805f 0x1f6420d87fa8173)))) (q (q (q (w 0x74c2ac833f1032 0x1794180863111aa 0xbc05c800d080e 0x15f414385490bee) (w 0xda4059834f0afe 0xbe04f8261070a 0xac04fcb5b0ab1 0x27cc0eb8825055a)) (q (w 0xa1c2a485f718b2 0xdda05cc0b30ada 0x59e302879d12c6 0xcbc0c081b90e8d) (w 0xafc224846d1396 0x6e41ef88008603 0x10de0f4806b06ee 0xf7c21b85390fbd))) (q (q (w 0x258c1bb837b07a2 0x60440c86050f3a 0x10fe0f4813c886f 0x1e1c0548799091e) (w 0xf4435e86e312c6 0x59c3cf879d0f36 0x8cc04d88190c0a 0x10f421b832f043a)) (q (w 0x1a1c18082d1022a 0x18ac2468481090e 0x8401585e50566 0x18bc202833f1906) (w 0x17dc0eb83890ab2 0x15fc2be82870a92 0xda4059856d069e 0x98401780b906c6)))))))) (q (q (q (q (q (q (q (w 0x2f241b3855882cf 0x59c006834d080e 0xda414385490bee 0x2e6130802f0172) (w 0x225c3a98059082d 0x18143ce89630f2a 0xdd4374853e80b3 0x12bc31c416787a2)) (q (w 0xcbe40187e70603 0x1af402c816714ed 0x18143ce89630f3e 0x1f94180842a80b3) (w 0x214c19780590603 0x18ac30286870f2a 0x206423683310c2a 0x2dd42f2840912fa))) (q (q (w 0x101c1c480f5017a 0x32414380b1025e 0x59c05787ce80b3 0x262420d81a107a2) (w 0x8141808b4f14ee 0x214c4b18787065e 0x1e6c34386bd0dc6 0x121c3cf87950f3a)) (q (w 0x181430a862b0902 0x7c20288190bca 0x1640068389020e 0x2d6c11a82b30192) (w 0x161c2a68b4d0b32 0x15242fb802f0172 0xd3c2bf857d050e 0xd8c1b480b30ada)))) (q (q (q (w 0x3164006402f84c2 0x2c647c82d500b3 0xda4058802f1021 0x27ca017c0b30ada) (w 0xa1c47c82d50e72 0xa94193809e8163 0x2e62be8818813f 0x204401780b3137e)) (q (w 0x2f605c80b2805f 0x332a047c08f0d25 0x1c541a280010036 0x266c37586e70da2) (w 0x258c53b83db07aa 0x1e4c3ce86e310a2 0x1ac2fe841b0f3e 0x1f6440c87fb1026))) (q (q (w 0xd3c2bf857d0aba 0x17dc059856d0162 0xe22058c02f081a 0x29d40fa8481074e) (w 0x108c269816c84c3 0x2f2424682a5868e 0x340978ba1179e 0xffc45f85e504c2)) (q (w 0xbc058836906c6 0xbe14385490bee 0x2c624683ff0549 0xca42c984d51309) (w 0x142c3e0863102da 0x11440588389079a 0x2f3c4ec844f091a 0x2cc2be812f1742))))) (q (q (q (q (w 0xa1c1ff85e5005e 0x2d6a058c5f70a92 0x7d41598647074e 0x31fa130ca7503ae) (w 0x15ec5ba83cd0cda 0x17dc09881f7089e 0x9860858260854b 0x98400680f90161)) (q (w 0x17dc1ff85e5054a 0x2c601782870a92 0x9860e983250565 0x88c3e081f31929) (w 0xa9601782870bee 0x74c159832302d9 0x2e845e7848d054a 0x17dc4dd80f9050e))) (q (q (w 0x1af421f416d8a92 0xc043cf884c8603 0x88a197c7d9091e 0x26741a2c2fb1722) (w 0x3e40178287117a 0xd9e2a485f71376 0x21cc4098c0f1039 0x1f64426879310a2)) (q (w 0x15ec2cd89d1079b 0x5b4092802f0582 0xbec059857d0162 0xd9c2a485f71376) (w 0x6f429880e48813 0x2941a38aa70786 0x8cc11e89af0152 0x100c204821d0646)))) (q (q (q (w 0x2403d80c11376 0xd9c160857b183e 0x2c01785490bee 0x5b408a8125065e) (w 0x396059857d0afe 0x1314264852b011d 0x279c211846b0a5e 0x394159854f03a6)) (q (w 0x2c42be8287065e 0x49403d81150806 0x2cc005857f02da 0x2742047c0f90012) (w 0x34c4af40e58c5a 0xa1c10e81d30566 0x1fec03580b11026 0x3920b6c0b30afe))) (q (q (w 0x18b40b687c10ad6 0xbc05985490bee 0x70417d82b281cb 0x76c2b582010f82) (w 0xbc05982870bee 0x180c358879282db 0xd2c54f8c40837b 0x7dc0b6800d043e)) (q (w 0x1b8c072881d037a 0x180c035879f0d7a 0x15fc40987fb0fb2 0x179404780b10166) (w 0x3962fb8549050e 0x5b631883870b6d 0x108a072c2d501c9 0x16c453f838909a2)))))) (q (q (q (q (q (w 0x18a413087c10446 0x179401780e50c4e 0x20642fb8549050e 0xaba072c0b30afa) (w 0x1794072899d068a 0xbc14385490bee 0x6f6268865281cb 0x21444098c0f0fb1)) (q (w 0x2e4302879310e6 0x16bc50a82d5103a 0x17dc3e082230b36 0x2c401780b3050e) (w 0x1fac25e8b44855f 0x6a424781a3102a 0x4740358a6d0342 0x15fc40987fb0fb2))) (q (q (w 0x100404780b10166 0x15f440c838301ca 0x74c5d340e58166 0x25dc09480e485f7) (w 0x7dc2bd85b711aa 0xe0c01782870bee 0xd1c17d82af0442 0x23e4072432f8a92)) (q (w 0x396047832f001a 0x235416482a702d5 0x17dc11085b70c5a 0x29ca110c1f7050e) (w 0x2a440c87d9091e 0xaa42ac839d0752 0x4540218049142a 0x27441528223171a)))) (q (q (q (w 0x340fb857b0442 0x32408581050212 0x15f414385f701ca 0xe0c047802f0166) (w 0x15241a382fb070a 0x15ec2cd83cc8093 0x15f4058802f0a92 0x2c62fb81f70166)) (q (w 0x2c42d683070711 0x12401781f70af6 0x2c62fb8549050e 0xb54072c129141d) (w 0xaba058c2870162 0x29841598593063e 0x3408581d703ea 0xa1c2a480490162))) (q (q (w 0x8fc2ac4049811e 0x2c60988a0e811f 0xc0c2468bff0c61 0x276406385e508da) (w 0x39400641f5880e 0x39614388f905aa 0x88618e83230549 0x7d43fc82d50679)) (q (w 0xa1c2a485f7025e 0x12401780b30afa 0x26743b3833c83eb 0x3c407242a9850e) (w 0x27c01080a4855f 0x22c2bd825904ca 0x2054160895f0106 0x6a441282b30fd6))))) (q (q (q (q (w 0x32406d87cb0342 0x1af409d8869027a 0x17f403581d70f3e 0x4b409887d9001a) (w 0x15242fb8115025e 0x15fc3fd802f050e 0x12440880031026 0xba423e409f8166)) (q (w 0x74c00682a50062 0x9962ae81c103ae 0x1fac25780db1581 0x12440883090442) (w 0x7d413282b28443 0x20440018813050e 0x1e7c371806b0092 0x17f43ca88970442))) (q (q (w 0x27c059857f0ff6 0xfa460041f59036 0x6a41c487eb102a 0x16b433486710346) (w 0xcc4589881d11b6 0x17dc2bd82d10b36 0x1faa110c1a1050e 0x8840fb83b90346)) (q (w 0x1f2c0fa80c9169e 0x1b8c4b18787040a 0x17f43cf879d0f36 0x1fec017857d0a92) (w 0xc409881b0afe 0x27c05980491022 0x1fe4157833c83eb 0x1f64072c2d501ca)))) (q (q (q (w 0x20642fb809f03ea 0x2f20fac0b30afa 0x17dc072409f813e 0x2f7417d40e5813e) (w 0x140c1528389064a 0x113c23686290a46 0x192420389d90bca 0x2f404f80e51392)) (q (w 0x2cc2be802f0092 0x17dc2a4828703ea 0x15ec63f82d08443 0x1924354800d03ee) (w 0xbc05e809f1392 0x17dc2a4828703ea 0x1c2440842658442 0xabe40e865b0c3a))) (q (q (w 0xbee327852d0ca5 0x258c3cf86e30145 0x18143cd87870f3a 0x28c01180a88147) (w 0xabc0b8810f003e 0x164c15982770192 0x248419882fb0a9a 0x16c41e783c305a2)) (q (w 0x18cc143859b0ad6 0x176c28883ad0442 0x225c2fb844f07e6 0x18143c988730f2a) (w 0x27241328503088e 0x1240fa809f01ca 0x2cc2bf802f0afa 0x289c1014023817a))))))) (q (q (q (q (q (q (w 0xee40b540a3922a 0x164c15982bd054a 0x3417d81d7055a 0x15ec0f981f71242) (w 0x113c22385db0046 0x27c4e486490a06 0xa1c0fa802f017a 0x99411085f70a92)) (q (w 0x75c1dc82b28047 0x24841d8800d09b6 0x2f8c2bd81f303ee 0x8c345846d1202) (w 0x272432482650706 0x12405e809f01ca 0x7d4059857d005e 0x8842fb8549050e))) (q (q (w 0x15ec33882d08047 0x142c354800d03ee 0x2f404f89c90c92 0x152414381f5005e) (w 0x5ae01182210bee 0x2354354810f04c1 0x260c47986811166 0x18940b5844708da)) (q (w 0x272432482210046 0x7d405e809f01ca 0x2cc2be802f0092 0x8e2a485f7050e) (w 0x193c1d089990101 0x1894338866904d6 0x26640de402f8b22 0x15ec1b4840b173e)))) (q (q (q (w 0xb4446a8703005e 0x8c2a485f717ce 0x1262c8862503ee 0x20617d81bd08c9) (w 0x156423283a10b69 0x15f40408999173e 0x2354381802f0aea 0x8c2a485f70676)) (q (w 0x119204fc5910c4a 0x2e7c2be85690e5e 0x2ce2c885490aaa 0x2f6312827d0101) (w 0x2f44cc82370339 0x17dc1b4809f0166 0x16440fb80230a92 0x204333844e813f))) (q (q (w 0x262040c6250c9e 0x8cc5cf855916ae 0x53c02a80811332 0xbc16382e7029a) (w 0x27342bd89d10b5e 0x178c146809f1736 0x8c2a485f70092 0xbe1c4859103ee)) (q (w 0x27342348b7b08d5 0xbc02881290262 0xbe1c481f70b22 0x123c30283010f3d) (w 0xeac1f487e30172 0x29fc2628559004a 0x4a4098846908d6 0x2e6c1c48023022a))))) (q (q (q (q (w 0x15242fb8577139a 0x26402a404983ee 0x13141d583e900fa 0x19c417382c680fb) (w 0x1f423583ff089e 0x17dc2bd85af139a 0x15242ac802503ee 0x206a03ecb9b0046)) (q (w 0x1a94403829d10ae 0x9fc40c86050f3e 0x179433782d08103 0x106426980810133) (w 0x7dc2fb857b0712 0x1fac2748ad68103 0x206440d8813102a 0x5bc0508185013f))) (q (q (w 0xeac13d806d00aa 0x1f422a845f0102 0x266401281d9043e 0x8c53f85590382) (w 0x15244e68b9b0712 0x34017804903ee 0x1bdc07388a680ab 0x7dc4e6881880fb)) (q (w 0xb9c4738bfe8103 0x204a050c46908da 0xb1c4738671089e 0x204a059c5f703ee) (w 0x156205cc003176e 0x22416f8b571332 0x1fac13482730f96 0x206c40a89b9184a)))) (q (q (q (w 0x1e1c05c88070ff6 0x52c30287950f36 0xc059814d029e 0x17dc050857b0b36) (w 0x7dc5cd89cd0a92 0x2044088023001a 0xbc1c4804900aa 0x4a41734049801a)) (q (w 0x235414682d10592 0x16bc02485950446 0x17dc5cd89cd0af6 0xe240fb80230a92) (w 0x29fc2a94049801a 0x88a040c59500ab 0x21dc0e580a1973a 0x2ce2fb857f048e))) (q (q (w 0x2340c285350755 0x5bc2ca810d094e 0x239c14688d50846 0x2cc173899f058e) (w 0x17dc2348a7f098a 0xda402880230a92 0x1fba046c1f70712 0x207c405882d0dee)) (q (w 0x245408e88e08173 0x2f63fe87db0f9a 0x93c1fa88cf100d 0x1bdc3f340bd817a) (w 0x2e2072c7fd1006 0x5d419f81c1017a 0x155411c8479014a 0x1654292851d0aa6)))))) (q (q (q (q (q (w 0xa3415b82230cee 0x21dc04c827f0bba 0x2ae4205811110fe 0x11743418bb90afa) (w 0x8c2a485f7011a 0xda4017838903ee 0x1240268051008e 0x2c8c578408d801a)) (q (w 0xbc453f80b99406 0x8c046846b08ce 0x34024805106d2 0x117c230809e811b) (w 0x134c3f48c6c813f 0x7641188595013e 0xbc1c48023004a 0x124026804706d2))) (q (q (w 0x23422f8a7f001a 0x23545168b34813f 0x15642ab85950ad2 0x29fc230845f013e) (w 0xe240fb85490bee 0x340248051005e 0xed44cf402f811a 0x7dc2fb82dd0afa)) (q (w 0xc408409f80a2 0x4a640c810f9026 0x23404f8369005e 0x265a017c00d0092) (w 0x3ae2bf80eb0396 0x124028808d005e 0xc405402f801a 0x4a2024c809101a)))) (q (q (q (w 0x152402a8369013e 0x28400683890b2a 0x1440fb85f710ee 0x231c0894055801a) (w 0x29c04483a9074a 0x14a4293851f02a6 0x88c133807f0a1a 0x19f433a85e3051a)) (q (w 0x17dc46a8a2d05a2 0xbc1c480230a92 0x3ac026804706d2 0x15a400681f700a2) (w 0x1a04286407f80aa 0x28b433a867d06d2 0x17dc006805103ee 0x2062046c0550ad2))) (q (q (w 0x44c1f783090dde 0x32413783470092 0x149c28f816f02a6 0x9fc046868d0a52) (w 0x28b4168867d0cea 0xbc01185490bee 0x27c075804706d2 0x1542b481f700a2)) (q (w 0xe2403f8595043e 0xd1c0944049801a 0x156006809f06d2 0x2941cd81470849) (w 0x9cc628408d8152 0x206404687fb0f96 0x156450581c1004a 0x15242fb89f30252))))) (q (q (q (q (w 0x13402383690046 0x34028809f01d6 0x2a40df408d8b2a 0x107407f84c50736) (w 0x5f413d826e813f 0x27c08981b5036e 0x282c0ac8157004a 0x2342f182b70ab2)) (q (w 0x1fc2ca804900aa 0xe24011854901d6 0x1340288047005e 0x27b40944049801a) (w 0xb9a03fc36900ab 0x1fe011807f0172 0x5bc0c380bd0185 0x7044cc80a9067e))) (q (q (w 0x155423c893b04fe 0x2ae430586610cca 0x15241738b310afa 0xe6401181110816) (w 0x1fc02a83a50746 0x11c1b4802f0712 0x156024800d009a 0x268c20e84d30219)) (q (w 0x1654578407f8bc6 0xb444f988d505ce 0x17dc02a8a7f00fe 0xbc1c481f70046) (w 0xbe024800d00a2 0x2412024ca7f0165 0x17dc05980990746 0x102c622857f0a92)))) (q (q (q (w 0xda4028802f0092 0xbe006838903ee 0x1261d483a515e1 0x1561fb849908ed) (w 0xb44163828705cd 0x236262838880ff 0xa3446540998972 0x28606c81ac813f)) (q (w 0x2a8a059c5f116a1 0x2f2a05cc84104a2 0x1a1454540bd8afe 0x3ae3428a288187) (w 0x313a088c4051765 0x135c3c841138a16 0x52e25f88a8828f 0x22a0a6c67f0b01))) (q (q (w 0xd8c5f0408b8012 0x1f618a807c82d7 0x22aa0bec54916a9 0x36c31041878056) (w 0x2de03580b6833b 0x26a0d6c1fb0409 0x6f605780a704ae 0x74457687251111)) (q (w 0x173a0dfc2d90396 0x12cc49f41f59892 0xe0430b8887062e 0x284a102c6e70e9e) (w 0x2c03d4221843a 0x1a0429e42398012 0x141459c424f8a0a 0x3dc5a542578be2))))))))) (q (q (q (q (q (q (q (q (w 0x22c4385854281ef 0x27441042618f12 0x163c2dc42658076 0xf9c281853a84cf) (w 0xe0c5a38b6884f7 0x2dd213ec5db0ba2 0x9442b342a58262 0xb8c307424b8496)) (q (w 0xab6089854084a3 0x2cca157c3a715e1 0x2dfa15bc51110f2 0x4741fa8bf110c2) (w 0xb7e1b58b7c85b3 0x145a171c3850815 0x1b400642fb835e 0xc1e61b83dc8603))) (q (q (w 0xc5e09581270019 0x31c44ef8a230865 0xc7e1ab84e710a2 0xa1c08080f113e5) (w 0x128c1ef8c3c8203 0xfdc1fc86ac864b 0x23d2197c4170826 0x101c5104345850e)) (q (w 0x6621b3c459024e 0xf94618419989da 0xe7619f841a8737 0xe962d081df0ac5) (w 0x23121d5c11d17e1 0x24921d8c11d07c6 0x2e6a1dac7590b8a 0x2282187c30f087a)))) (q (q (q (w 0x1d5a1e6c4df07f6 0x9b439f43dd816e 0xd8c2818ba487cf 0x10262548b1a87df) (w 0x256c49d441987be 0x1894346442b8446 0x4f408d86b6886f 0xe0437d8c3b027e)) (q (w 0xf4c28c443f948a 0x2944557843e87a7 0x3ec558443f9486 0x90c124856688cb) (w 0x10ce08e84328493 0x119e2fe89ef17e1 0x1e4c42883f30755 0x128455e43ab8c02))) (q (q (w 0x10fe0d4843e88d3 0x13d40cb84fd14a9 0x11ae2c58c22832f 0x914115c22b0b1d) (w 0x19c0d38a6c848b 0x11de2648c7888db 0x322223cc387167d 0xe4c4bd44818796)) (q (w 0x14042838388890f 0x17bc3158676891b 0x6a427487ac894f 0x175416a82a88967) (w 0x2f9c63f8b748973 0xffc006828f025e 0x31142a487a503de 0xb4225fc811017a))))) (q (q (q (q (w 0x7bc006828f025e 0x13ec40941ef8bee 0x196432d833103de 0x166c3c988730c2e) (w 0x12fc40d8811017a 0x12fe3008c450792 0x1444988ad31951 0x13162bf8549008e)) (q (w 0x18ac0e58a7f048d 0x3420189bb0856 0x15242fb8877098a 0x2f462283c90afe) (w 0xbc425f8818848f 0x91c40e840d00a2 0x1b0413181ef178e 0x15fc2a480bd048e))) (q (q (w 0x8c40340bd988a 0x98e143844c848f 0x104a143c50908f1 0x186c3cb444d8942) (w 0x14245b744bf861a 0xa0c63244c58be2 0x4c4097800c89a3 0x201c4b587ec89b7)) (q (w 0x13b6070897289cf 0x145e0228043058d 0x20aa28fcc0d02fd 0x8fc120426584ca) (w 0x323a11fc8450aaa 0x13dc3d4424181ba 0x15240d8859b07be 0x2a3457c44f78afa)))) (q (q (q (w 0xd2c157452383ee 0x15f42a48b2d1252 0x17a44dd800d055f 0x19a434445278a92) (w 0xb74092887f0596 0x15240d885110bd2 0xbc2295c28f0afa 0x16645ca42f18d8e)) (q (w 0xb2c30486768a5f 0x23542f18439086a 0x17a443b842b12b6 0x6c221ac57d0a92) (w 0x1c2be8549183e 0x15240d883eb0152 0x10aa21cc5110afa 0xc3c1eb453190ee))) (q (q (w 0x7b45e68b9b05e2 0xbc62be854905b6 0x1c8c2c982371529 0x15f42a48891086a) (w 0xc3e1608be2846f 0x29e4147840716bd 0xf5e2be85490916 0x2cc433089610a4d)) (q (w 0x63c17887fb00d6 0x15240d88023026a 0x1b742dc45358afa 0x2bc44a085870402) (w 0x342bb834b03b6 0x18244dd852306d6 0x15242f486690cc2 0x1506561859b0afa)))))) (q (q (q (q (q (w 0x2d7c33b84010a19 0xdac2bb82bd0572 0x150443f85e91586 0xf7c17887fb00d6) (w 0x15f42a481b10a22 0x18ac04083888a1b 0x2584286408192b6 0x2b0c43b85350102)) (q (w 0xbc43fd806b084e 0x13da286c57d0a92 0x1ef43df890b0f0e 0x2f14286881c89ef) (w 0xbc43fd806b09ee 0x15f42a481b10b36 0x8c09a818f1036 0x13dc380881089ef))) (q (q (w 0x201c09a818f1036 0x10e43e544f78046 0xd242c3823513c6 0x155419f8021004e) (w 0x6fc3fd81d51406 0x19a4291852b001a 0x204401d887f0d12 0x15240d885110dea)) (q (w 0x13dc3ec82dd0afa 0x14bc171842a804f 0x1a242958877004e 0x204443f81bf0076) (w 0x13dc3ec82dd0dea 0x8c2be8549084e 0x6a446b40278a22 0x206c2a984a1067e)))) (q (q (q (w 0x16dc21a82370b2a 0x3842a481b10706 0x1f641ef8023100e 0x15f4013881309b2) (w 0x29c42e2896c837f 0x238c250833f03aa 0xf7c408881b123e 0x8dc42187b0846f)) (q (w 0x68454889a4846f 0x1af4371813f0146 0x15dc1e7878b03b6 0x1ec44ee85b70b72) (w 0x14bc13b84350b0e 0x6fc1f58237172a 0x6c42cd85110bd2 0xf7c40880e10a92))) (q (q (w 0x1fec0358023100e 0x204c26c87d905e2 0x26220dfc57d004e 0xd3c13bc5b90e3a) (w 0x16c45ca8b7d0b0e 0x1fec0df821d0b5e 0x8c2f482f107be 0x1f642a481b10b36)) (q (w 0x15f4013881309b2 0xd3c1ef8276837f 0x16c45ca8b7d0b0e 0x166c2a4821d0b5e) (w 0x250423e42778ff6 0x262464b803d067e 0x1af4371890b16fe 0x1ac2dc878b0f0a))))) (q (q (q (q (w 0x88c2c382e907be 0xf63fd8807172a 0x154c2aa866107ad 0x8dc1c185950b6e) (w 0x1fec13b806b007a 0x3840df8bcd1662 0x201c2f4855d1022 0x15240d8859b0046)) (q (w 0x9c40984d90fb2 0x2244293403d8afa 0x5ac13b85b70102 0xf422983ff179a) (w 0x204c24584d90fb2 0x6c401185e9004e 0x1f32013c57d0a92 0x238a01ec7fd13c6))) (q (q (w 0xb7a040c40b0012 0x8ec0ec8383000e 0x17a45788a03123e 0x20520b5c57d0a92) (w 0x289c36f41b188ae 0x1fac39a81a10372 0x201c40880e100fa 0x943ec881b00d6)) (q (w 0x152448f83a70052 0x70411d81d90842 0x15f426c8af11406 0x2cc434487fb0046) (w 0x115c05d40258362 0xe2440a80bb8d0a 0x6fe1b18af10b22 0x10ec2f1844316e9)))) (q (q (q (w 0x195c43b842b11aa 0x15f42a481bf004a 0x965788a030476 0x27b433382c1088d) (w 0x15cc2bb84351662 0x6fe2a4857d0bd2 0x2df40d8830f13d9 0x942bb8573037e)) (q (w 0x17a45788a030476 0x14ba012c57d0a92 0x199432489dd043a 0x27341b184430712) (w 0x2cc44f682bb0582 0x8c2be85490bd2 0xd240d889ed0f1e 0x15f42a485e909b6))) (q (q (w 0x304434441bf804a 0xd241c442378c92 0x18c4342850e84ef 0xe8c2f28b95043e) (w 0x341a68aa1080e 0xae411b8a7f04ee 0x8c2458b3113da 0x2ae42ba81bf004a)) (q (w 0x15f42f4857306c6 0x277211bc1b10a92 0xf5c10e89010cc2 0x15f42a48555172a) (w 0x277215dcb310046 0x182c2978b7d043a 0xaec1d188150d0a 0x8dc0d88b3117c6))))))) (q (q (q (q (q (q (w 0x15242f48025037e 0x9601380230afa 0x20629380810bc9 0x5b457c82b9070e) (w 0x87c4ee817d0b6e 0x17a4342852f043a 0x8c2be89ed0a92 0x63c344417d9662)) (q (w 0xe8c0be41b19052 0x233460387ea82fb 0x201c273813f0d6a 0xe0c29388e2837f) (w 0x27742db816d15f2 0x2e54016821d043e 0x6c4342817d0aaa 0x15f43508b310a92))) (q (q (w 0x5f659888f10046 0xe14205853102d5 0x15f42a4891f055e 0x2bc411d81d90012) (w 0x20a20d8ca030046 0x20211bc18f0d0a 0xe1c297821f0c62 0x7dc15c836b0706)) (q (w 0x5f42ba85731572 0x2cc44f682370362 0x15f42a485e90d42 0x1f43f540818046) (w 0x14dc296803d02ea 0x179405482b910fe 0x15543188587046a 0xb4010821f0816)))) (q (q (q (w 0x318c641852f0012 0xefc1e5833f069a 0x31ac0b58383070e 0x15cc011880708ba) (w 0x17a42be857503ee 0x5f604088150a92 0x3920d8c3c918d5 0x5d403e87c713c6)) (q (w 0x21fc29b852d007a 0x8d413f82b90152 0x102c2aa8b5f0b0e 0x24016802102da) (w 0x14bc4718c63043e 0xe0c1c383c3079e 0x17a42bb8b7d03e6 0xcfc403857d0a92))) (q (q (w 0x1174011816b1906 0x2e541d1852e8043 0x5ac01089dd043a 0x2054011857d0a92) (w 0x8640d808102fa 0x1c4718385005d 0x2ae456181b10016 0xf622e857d0a92)) (q (w 0x1f32054c501094d 0x268407084e70372 0x1b8435d8963027e 0x684403806b0402) (w 0x70429f87d90ff6 0x155419f83a10732 0x19dc4ad85950aa6 0x1f4a072c68308ba))))) (q (q (q (q (w 0x6fa0b5c81110d6 0x7040b5848f03d2 0x29c0c083a30aaa 0x2411c80bf16e6) (w 0x179404d80c50816 0x148428e866d0a4a 0x2a41c4804901ca 0x2be40ed82b9057a)) (q (w 0x2f0c341803d0aee 0x2ae443b881508ba 0x15242f480211586 0x206c01280810afa) (w 0x204c0118807004e 0x118c40a4021804a 0x9c01280810042 0x204401d88288043))) (q (q (w 0x204a01ec4630dea 0x204010803d031e 0x9c011857d004a 0xe7c1f5402185e2) (w 0x961f485428047 0x4543d68aa91189 0x12ca013c06b18be 0x1cc006403d823a)) (q (w 0x30640ad8939024a 0x12607f8461036a 0xc02040c8a3087d 0x29fa054c15308ca) (w 0x114c20e40bf89fe 0x26940ce40c587fe 0x39601d881b0fd6 0x5ae550812b0019)))) (q (q (q (w 0x5ae0b581271541 0x5d20b6c4010981 0x11c4091417d89ae 0x19fc135419d8a32) (w 0x12f453184128363 0x6e401241bf8922 0x7a60dc8260804b 0x204a11bc3e918f1)) (q (w 0x244a11cc81508ae 0xcba130c5ad0a16 0xf041c842af912e 0x201a15cc0250a7a) (w 0xe3c45742bb85c2 0x3da15ec5bb0b82 0x17ac4eb40f78992 0x9626680248583))) (q (q (w 0x23ea11ac235185d 0x140423c42df8132 0x2ab2170c0210bce 0x29fc062425984b2) (w 0x2b9c19742e3850a 0xf2448942f18b92 0xc062f8850b109e 0xef2187c34b12b9)) (q (w 0x3084197434986a6 0x18406e813a86d7 0xe3e45688068707 0xe462d28a5f0b7d) (w 0x26dc05280471651 0x67a1ccc481010e 0x137443d419f86ae 0xe864d48806873f)))))) (q (q (q (q (q (w 0x942084c109100d 0x12541e643a38d06 0xef661d8958874f 0x10921e5c4e507a5) (w 0xd1e07f84d3068e 0x201a07ec0fd100d 0x142455943cd8d46 0xa2c40343cf870e)) (q (w 0xf4e16e8ad08517 0xf5e2d28a5d0b7d 0x11aa116c22d1449 0x81645c820507be) (w 0xfae24383db06fd 0x245c0fa80b50861 0xdcc1ba873b0496 0x1afc1eb858d195e))) (q (q (w 0x21443ca86170b4a 0x1e4c1db88730eda 0x1e6c3c3879d12c6 0x7d6031805d0bfa) (w 0xe41dd872709a1 0xf6c258859d1846 0x1634102873b195e 0x7d44438c7b127e)) (q (w 0xedc3ca88530c2e 0x17f43cd87870f26 0x319a01cc06300ba 0x1bb436d8699016a) (w 0x2e4217837308d6 0xfec278842d0cf6 0x21443ca86170072 0x1e6c3c3879310e6)))) (q (q (q (w 0xe6031805d0bfa 0x201a05ac323100d 0x121440341f58562 0x4160828806840b) (w 0x201a125c2b3100d 0x3d44034107820e 0x3c6078880681eb 0x201a07cc0f9100d)) (q (w 0x42c40342a7854e 0x7360e688068217 0x201a158c2d3100d 0xa2440342b385aa) (w 0xb4e18e88068513 0x201a0e7c1cf100d 0x75c40341d383a6 0xb5614982e683af))) (q (q (w 0xcb20ecc29303b1 0xc9c40342e78526 0xc8e4918806863b 0x201a193c98f100d) (w 0x26cc403432d926e 0xede4ce880686eb 0x201a1ddc56f100d 0xcf440343fb9242)) (q (w 0x102e50b8806867b 0x201a20eca19100d 0x281c4034425904a 0x10c645f8806885f) (w 0x201a21aca33100d 0x21f440344399232 0x119658288068877 0x201a242c2931755))))) (q (q (q (q (w 0x24ac4034487970e 0x12c65b58806894f 0x201a259cadb100d 0xa4c5f744c19496) (w 0x134e616880689a3 0x30ca273c8f9100d 0x1abc40344f18526 0x1436325880689ef)) (q (w 0x1dca14bc297100d 0xa4c239451d8526 0x5360a6880688e7 0x24b20c7c293031d) (w 0x18ec40345218526 0x149614987348a47 0x9ba154c2a9100d 0xee4403426f8526))) (q (q (w 0x436149810c8773 0x201a149caf5100d 0x4044034345868a 0x98e13188068203) (w 0x201a293c8ff100d 0x94440344b98972 0xe8e1d1880684a3 0x4c20a85cd0521)) (q (w 0x84410452b802a 0x23b4151452f9046 0x1e7c352879501d2 0x1b8c2fd81ac8a63) (w 0x1e1c3ce89630f3e 0xa8a29ac5fd0f36 0x19c05045418386 0x5bc24484788143)))) (q (q (q (w 0x153606e8a6888f3 0x7e22a7c0ff02d9 0x564166804f040e 0x19f421b8678809f) (w 0x2a142bc44378bde 0x24242d685d90bbe 0x20aa2b7c3630a16 0x276a297c52f0076)) (q (w 0xb4c12545738b36 0x97405642898512 0x94e19181b904a6 0x15e622883ff11f5) (w 0x8122bec45f0f41 0x40c43242058566 0x18ac28486728207 0xec40d45818be2))) (q (q (w 0xf1c6088a7e8b2b 0x16861ff8451180a 0x17d434781ed0179 0x275427f82de817b) (w 0x29da16fc3ff08a2 0x258c29d85b587a2 0x180c536879d0342 0x2f43fd85b780d6)) (q (w 0x1a3c08a834f0132 0x11444ea82df13f2 0x8440c85f507fe 0x15242bf891e817b) (w 0xddc3e5833f07d2 0x93c09d83d100ce 0x68435e89630a76 0x29cc3cf879d0ff6)))))))) (q (q (q (q (q (q (w 0x8440c86030b6e 0xd3c05e881101c2 0x17d42248115088a 0x30402f8556849f) (w 0x15fc1c4868711d2 0x1f2c19f83e90a92 0x4ec1e8806706ee 0x1af44b1853b0a7a)) (q (w 0x1e7c3ce87fb0342 0x93c30185b714e6 0x204407080211032 0x454222834f017a) (w 0x1c3202fc5f50892 0x19e010881913ea 0x15fc0f781d11265 0x7ec19886a70a92))) (q (q (w 0x13fc1c480671036 0x1374282881d0a06 0x17f43c9887311b2 0x2064282881d09ba) (w 0x168c54d40678042 0x197c32e81c30b4a 0x4fc08d819108fa 0x1ac12380e116fe)) (q (w 0x1ab2060ca530aba 0x46c08b819111ca 0x91c0708b7f027e 0x1af41bd8a7707aa) (w 0x258c3c988730f3e 0x8440c86030f3a 0x21cc060424f80d6 0x1e7c3c986bd0dc6)))) (q (q (q (w 0xe2c03387fb0c06 0x13fc281881d0712 0x2f440884dd0a0a 0x1a1a033c0211032) (w 0x304c137853f0b22 0x6fc20a8389067e 0x68422783f3080a 0x2dfc3e5813f022a)) (q (w 0x1524123853501c2 0x1af432b80670bea 0x180c3ca88970f3e 0x8440c80bd1022) (w 0x93a060c7fb00d6 0x3845bf813f0326 0x1ac060834f048e 0x180c3cf86bd0ff6))) (q (q (w 0x8440c80bd1022 0x2e344c981ee8183 0x15242bf8c4515e6 0x30632b80c103da) (w 0x345078b9b05a9 0x136c22785e3080e 0x326a0dfc5f50042 0x26f432e85a504e2)) (q (w 0x64c0ed83310cbe 0x2dfc5a788e70596 0x2e6c1c987fb05aa 0x178c1f98413082a) (w 0x1af409a85f5089e 0x1e5444b879f0dc6 0x2064301879310e6 0x1fea0f6c0e10042))))) (q (q (q (q (w 0x4545bf81ef86e2 0xeb41b1824703da 0x180c3cf86bd0182 0x19c05e88110aba) (w 0x91a060c0211032 0x180c3cf86bd18a6 0x206405e881100d6 0x15740f781150042)) (q (w 0x17c25e87ea83db 0x1e7c35e8247163a 0x8440c80670c06 0x10f41b18131022a) (w 0x1d9a02fc1ed0886 0x7b61c4827710de 0x2ffc46d81bf0bc6 0x17c060881d00ce))) (q (q (w 0x8412382d50a92 0xa420dfc1fb026a 0x9dc50f827f1282 0x91c16a85490712) (w 0x7be0fd81350042 0x9fc148839d1281 0x26da127c0211032 0x8d460885370a66)) (q (w 0x106c3f5848f067e 0x160440d807d169e 0x17d40f781d50e46 0x3842a480211032) (w 0x7be05e8811048e 0x21c4b185b50379 0x1fac3ce81a1091e 0x206c03e8603169e)))) (q (q (q (w 0x12c0f7887100f6 0x93c16687670ae2 0x20742fa88cd037e 0x38440c805f0182) (w 0x91c16a80bd1022 0x122c0fd81350042 0x8440c8ab50a92 0x101c0f6800c837b)) (q (w 0xd3c5ff88db0bc6 0x30440e848b037a 0x91c16a854900be 0x6f60fd81350042) (w 0x5d40c2802b011d 0x68c042852d0fd6 0x123c33981a102de 0x15ac5a7821f03aa))) (q (q (w 0x239c0588767001a 0x236c2ed85e3080e 0x20642fa8a0917fe 0x17c060881d00ce) (w 0x2f440880e10a92 0x4d4010824705aa 0x282c4db408583f6 0x14cc3f5848f067e)) (q (w 0x1f45a7841b0a6e 0xcec04d881b0ce6 0x281443885dd11aa 0x15b42b48cd500fe) (w 0x2141a7836906c6 0x207403385f50aba 0x152440c805f0182 0xb5405e881101c2)))))) (q (q (q (q (w 0x7ec09a8021048e 0x1fc2b781bc80ff 0x24c203fc0c1103a 0x2b4c00681cb1402) (w 0x31f2042c549051e 0xddc24c83f907aa 0x23e20b841506f6 0xcfc0b38a4f0ab5)) (q (w 0x211c3f584bd011e 0x1c0c0e5881b00fa 0x2141688ca90cd2 0x14340708c450b36) (w 0x15bc4fd8369069e 0x1e7c35e80670bea 0x258c3ca8853112e 0x180c3cd87870f3a))) (q (q (w 0x8440c80bd1022 0x1fc3fd86a70afe 0x17e060881d00be 0x26b4223814303e9) (w 0x2b5409684b880cf 0x2162eb81f480ff 0x1caa047c5050559 0x339a058c8cd112e)) (q (w 0x3bc00640bd8386 0x212c04282508183 0xe943a54085967a 0xa7c0e181c50b96) (w 0x9b431f41438546 0xc54254869e82cf 0x14e0288052837b 0x162431c85c50e25)))) (q (q (w 0x1db44e0842c837f 0x13942cf835d10a2 0x215425281be83ab 0x7720dfc4e9182e) (w 0x5320eec6250cd6 0xffc543414d92f2 0x7be01b869a83db 0x294a11ac1d30495)) (q (w 0x228c20c424f89de 0x29fa137c6010f3a 0x29d426d42778a16 0x6c62f381b0855b) (w 0x16ac5ed0a4d 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,216055242866692),(11,572025880273346599),(16,2040039),(17,131406673617037),(18,9445746394416463192209),(19,4990007617582793082260203461935129),(23,77077544378092645520654468),(26,732949363068038787095003955209),(28,314474553374853472174760861705),(29,16979255381),(30,436896997979791385),(36,9187437916593593720977),(37,13825794191),(39,40878487241341520785738518769238745238),(41,1107994922492248199),(42,15385147559110341468186),(44,968375086095581316),(47,127008694263833),(51,4503229787094710572013413173723188),(62,68725181423645),(63,8191327264454321799220),(64,1932198178280087577),(66,5192913427334158264743724051497012),(69,8301958159064376705157),(70,1013431426824708302),(71,77380661308242536896782496),(72,14020088496555383365692),(76,123709890928846),(78,139102516093015),(79,105015374389413),(80,1261037034668236817),(81,1333149062249390118),(84,534838459797035636284502196369),(88,15384998935372755279892),(89,1148541614467752086),(90,103915459944500),(91,15237474529527617232905),(92,1720444885033271343),(93,1139547610023682263),(94,10920963413135516311560),(95,8302039254097997709509),(96,707149264137011332),(97,1139547610023633044),(98,1121517267924459716),(99,118207835963539),(101,2515249074903823188992562502352900),(105,1261055726365909000),(107,122414069556793613960232966),(114,5755821047995695308822),(117,1139547610023633084),(118,539070410068060651704339921388311440048132),(120,84122639949876),(122,86321663205428),(123,1013428677709635731),(124,117107988783156),(126,86321931657268),(128,9076694401756284756020),(129,990910679572750469),(130,117108257234996),(131,86321663090740),(132,117108525670452),(133,117107988668468),(134,702645114753835061),(135,14363033721),(136,9076811514592278274183),(137,9445881502405955821775),(144,1788117074863382532),(145,37480131907821365579317276),(148,16644751572),(153,963853893275656326),(155,24181099080591836279111688),(161,886458159216742127575844945926),(163,9445872489157440684189),(165,9445872504552818409685),(166,140204713123892),(174,188022327492615),(175,2878034374362090676251),(176,1139547610023633080),(178,84122774159492),(179,1657381293090267177),(181,8523395679932774555780),(182,986407079945412756),(186,66498963579883003948712076),(187,7647077554179324191286882767937544),(190,626463553899457148871869874316),(195,66498963746517840032841861),(199,1139537709519003701),(203,693284808899849940178617835545),(204,193520556802127),(205,14093884498194371297303),(206,58488547073515629460983228809684975644),(207,15238334719805694337064),(214,13578280981672371757073),(216,1148557009912316124),(217,1466420),(222,15385147560757058314260),(223,4612122915425166295065),(228,66526963793952),(230,92919806599220),(231,11342749748),(233,11611185204),(234,1860043277463117903),(235,11074052148),(236,774711505958502453),(238,1148557008167469247),(241,2140029502325107515398),(242,4058720597062371901472),(244,77379554481080116186423441),(246,8302007728900605714585),(247,1842011281465352196),(250,828760198978109492),(255,544958096846561300),(258,1107989972206665780),(265,131407076188334),(269,175375997321260),(272,138551150108828),(275,1387137825576951828),(277,4575283464424686755886),(278,13577375652030976466981),(279,1657385140105904173),(282,846774598091571252),(283,68010268698602297154052241),(284,136903761068118),(287,70126036245180515852959892),(288,27203708975707365537128454),(290,4575283464425022373937),(291,1892404),(292,1612345296145489967),(293,846774597487591476),(294,911234490275600572310266429481),(295,210015244525627),(296,9445854497300932665396),(297,557135888794662531743066685492),(298,12819341489),(299,9408852906269715611783),(300,72240992355726661814173829),(304,77380661434359820211380431),(305,117108995465268),(306,1139537163924217958),(307,911161349673091961801796861996),(309,9445881522749001416924),(311,563016480384589849),(315,9408843900169972523205),(316,139650795970704),(317,68010194893611054184792209),(318,9261301474976778084557),(322,139103053717710),(323,9445881518899636953303),(324,842263300809064500),(325,12013690932),(328,11363577184513824161817),(329,959367887646138420),(330,9408979023552627589277),(331,12617850932),(332,544983385614000148),(338,968378385436033159),(339,103916265185332),(340,1107986673470439476),(341,1148557009912299708),(342,990910129816920212),(343,15384998935373962969094),(344,12416524340),(345,12416393268),(346,16711622680),(347,136904298406012),(348,633902377437140877203553362065),(349,136901614182452),(350,911156513711617640744901541932),(352,9187491979034535583942),(353,9076798001593164652711),(355,104465954029718),(359,8265145763751085457574),(361,103916399468596),(362,136904768684084),(363,9445881505704490549398),(364,3800421139084550152217),(368,1153061709051338971),(369,9335174017465445949646),(370,136901614051368),(371,1135011022429847605),(374,1585355590057795678),(376,886467830623443177392323067910),(377,1261055726097432584),(378,126941712344346214680379418),(380,3320765255821773955076),(381,4464548944140570927126),(382,18135842811238431282331656),(384,77380661434343326463181007),(385,1108009767241474203),(386,1711436586065240109),(387,1010278768699956877495216898077),(391,972895731307413637),(395,118207768879236),(396,123705863905308),(398,139100905775156),(399,15237839337041427177559),(400,702628065074946068),(401,103915527053364),(402,66526963736605),(403,136900204724276),(405,7674732831760427630725),(406,140754200363060),(407,12544200348022692020230),(414,9372053976117922660404),(418,968375086095712308),(419,972894631258988697),(420,124825649622829122424791054),(428,129756533653668),(431,10201260055),(432,99143944944950097314693188),(434,8302007728900203028615),(435,1148541614467260563),(437,841827035328706505524522688518),(442,968391031027605556),(444,29319845686869884097691656),(448,224306412503116),(449,1261037034399776773),(454,17046495319),(455,101708315557912),(456,14094969866802267029551),(460,69520577224711166858862737),(461,193520556802065),(463,1004372544013000766),(464,1013428127953821748),(465,77078208586990535132258356),(466,1612345298024521769),(467,4612122917624860950560),(469,950326048741580825),(471,111232096363470263503101960),(472,3210048738393241821192),(474,1589839394113216572),(475,828760199582089268),(476,86321663098932),(477,76169374120717993496444980),(478,119996218012141597053042693),(480,9445746396616225054880),(482,7637744768020833730696),(483,9076770979996205965462),(485,1585320400987480096),(486,136901949571124),(487,9408947489558740271319),(489,75264709041970317540622471),(491,14094969866804146077743),(494,13023865240682471038985),(499,309513120482948914043777548329),(501,14021002745424701399048),(503,1040455223410811033),(504,1837521980522930254),(509,139100905914420),(516,12987070831176628543513),(517,9445881522745175900212),(525,544974042382540825),(526,1107986675148177460),(528,1121514519010779269),(530,828760197904244788),(532,66526963752985),(533,9408879933364702134444),(535,1022418281489924148),(536,117107988676660),(537,1540282755446259737),(538,136901949448244),(539,77078171657476889766510782),(540,101166680875060),(541,8302025742199402209332),(543,1585421006972559385),(544,436896997979660308),(547,999917878962077846),(550,12544348973407935283220),(562,828760198508224564),(563,544992185599803414),(564,1585335794821480533),(565,1657393387718156329),(566,66522131382289),(569,9334737104521325355032),(570,11363433064927097757716),(571,68010268680586249578455185),(572,77380661402825823706374290),(573,129661795582611912733114394),(575,140754200232089),(576,15436669071),(577,121508518387858),(578,138551150108725),(579,11342610484),(580,122608030015634),(581,1044962122311327879),(582,140202833862860),(583,9663946777),(587,12101528030948404568089),(590,9408979014756534509774),(595,101166076821556),(598,68010268698602297355346065),(600,990910129816936500),(601,65288783381669163299807284),(602,15436079191),(603,8523669591),(604,950343644082241588),(606,123709890871453),(607,563016480049291317),(608,1153060607123234868),(609,139103053660317),(610,1148538315999994006),(616,954848892909838389),(617,1107981725869457460),(620,136904768675993),(621,14429642884),(627,10268745780),(629,1585336894333091919),(630,13909259409475521249305),(632,103915594154037),(635,1148509174713466932),(651,104465953792135),(654,860291444220592181),(655,56826376431345253139759244),(656,5756068781163868618805),(657,7859159753297231028276),(658,623988277066311086771828523061),(661,841892317138354110433968857093),(663,9335088446873300566118),(664,1697903792789823493),(666,8120508433),(672,11363464594522804396052),(675,544988882903678996),(678,11363433067675876794373),(679,986407079945412761),(680,8486430124843791220886),(690,1612345298024448007),(697,1148555358832525423),(700,8302025744948517314766),(702,8301994201055535243412),(710,119697233517493174460170281),(711,4575283464424686731308),(714,8322211925),(720,9335160510514854535318),(734,77380661434359820144066734),(745,124807321944214),(771,544961945942654984),(785,9371648620262064889941),(794,4612240027708249514004),(801,2810153),(828,1153061708313116862),(839,9076811516241478590662),(840,544961945942671368),(842,945851479941218425294440882286),(843,29319661241973535297241117),(844,222652312633348),(845,224851335888900),(847,15385147558008749203476),(848,136904768684185),(850,3547445),(851,15503515688),(853,10330604569975421575193),(854,3320796782121629925382),(861,3514649),(862,3547417),(865,1657394489108856879),(866,9664471073),(869,76775866388575340004229286),(871,3350821),(873,3252519),(874,193528878342176),(875,9445746397715736690721),(877,217707194990636),(879,14508622630536774728974344),(881,3547433),(882,126035017979635242799349786),(883,213861052039244),(886,222105241501740),(887,544968543817842708),(888,940872817863780189623686889535),(890,136904768659609),(893,217709342736460),(894,222657145061452),(895,126035018123768025208995866),(898,4575067281746162974748),(903,3350847),(904,1044962119492427926),(907,179771359150084),(909,4612100396326377136148),(911,1076464776895651990),(912,66525822763016),(914,10268893316),(916,136903762026582),(918,1153060609606656157),(920,940899719710343969995888762940),(923,31131979875570177766735876),(925,218254266122244),(927,37782363340203724858834988),(929,122060220833945),(933,762589200042650530362150666244),(934,762589200042650528713487319046),(936,1040450275608535175),(943,4464548966684317450269),(944,15975119076206586167301),(946,1153061709319733421),(947,1148519071996018838),(948,972894631594459205),(949,117108257235078),(950,3383655),(952,3449191),(954,4575283472122610548780),(956,139102583955577),(957,8194856066959439054046973088808964),(958,1787976885586771972),(960,38085258954455229361668140),(963,3481969),(966,1860053722890649650),(977,933473288400235091706553958470),(978,139102583201876),(979,3136320334185749331972),(980,180326417072136),(983,27808430103891370167140360),(985,3800466180031243804754),(987,4686022493256701829161),(994,210015244730415),(1003,55616380669045303128760456),(1016,53332152754201),(1031,1477234008789426183),(1052,463924094107836498),(1054,59485042142229729090832450110678695959),(1055,1540287703718486098),(1059,1711554783766814797),(1060,63477573991950504935607605853692813374),(1061,136901614051380),(1064,3383639),(1065,3416445),(1067,85770296074293),(1069,1720444885033345086),(1071,1153061708313116883),(1073,1540282755446104086),(1075,77380587629354832205881492),(1076,1261030437330010129),(1078,9408839395470833500310),(1080,1148557009174143191),(1081,3383679),(1082,1148557009912430812),(1083,140203303690415),(1084,141303955292256),(1088,141304358969468),(1089,141303955308668),(1090,201766424133708),(1091,4612176960270029504558),(1093,38388006954232195318456352),(1094,4686022490508124356633),(1095,119860794851527),(1097,37783433282875301464145940),(1098,15237839349687421558878),(1099,3416405),(1100,202326180470864),(1101,15637348392),(1102,12416393256),(1103,12415467544),(1105,3514721),(1106,101712878960664),(1111,4095641104608263618604),(1112,77379554463065167384281233),(1114,101715093651496),(1115,4612231000715570683924),(1116,3320765255823988736044),(1117,1153058408905760952),(1120,8302007728900605714580),(1121,1148522370933604502),(1124,572025880273715260),(1126,3416373),(1128,68010194893611054185111712),(1130,17114325164),(1131,29319845709414273399390228),(1134,88521223381088),(1135,3449209),(1137,9298203972522206658692),(1141,1139547610023649464),(1143,1148554809278398648),(1150,13209409119247152169047),(1152,1130522268155822230),(1153,1139534415213011077),(1155,3449175),(1157,3449161),(1158,3579091732649654616072),(1159,3579091732649788833800),(1160,1153058409375523029),(1162,83572547723273),(1165,1261025489527685125),(1166,3320792278522472734724),(1171,37783433305410893599178784),(1175,187472101801992),(1178,139100905914525),(1180,7969822190145161560199),(1182,9408915964910768808070),(1185,1531278304836354068),(1187,12544200348022960726045),(1188,12544222866021097578525),(1190,3481929),(1191,139104127500494),(1192,66526963810329),(1193,37782916796576829731733536),(1194,37783433354950489835978772),(1195,193520556802080),(1201,3514697),(1202,38388006841633956014825492),(1203,193520556818449),(1204,123153423253536),(1207,1121523864994226360),(1208,1044959372659425413),(1210,1711436584052219964),(1211,1148522370530853014),(1212,16711622708),(1215,4058770138308480204832),(1216,15385147558010427047996),(1218,9335169523762027266236),(1219,180326417088520),(1220,1477234008789426201),(1221,66526963793945),(1222,140754200207513),(1224,3579082725450534092808),(1226,436899746087698440),(1229,188022595969049),(1234,85768416796697),(1235,1720444882952634419),(1237,1531277205324841037),(1240,140202699579596),(1242,3800466180030907809814),(1243,62870636653085369849487502),(1244,1878069769794920477),(1245,1126035161941188755),(1246,1333091880732508185),(1247,14362288213),(1248,1612349146651058246),(1249,8377521586991541955645140290428998),(1250,180324604780561),(1251,1720444884832018526),(1252,16980295801),(1253,17047216301),(1258,8523409190731657134287),(1260,118761685827731),(1261,1148555359906676908),(1266,7969961814928219381896),(1267,8597155632980245651604),(1268,77380587557299986947023036),(1269,7969822190145161576581),(1272,544992186069606422),(1273,9076694401757962453124),(1275,572025880273731646),(1276,9076811516241478590614),(1278,69825901371479),(1279,1585320401323122720),(1282,8191327264456402321558),(1285,124257968726189),(1286,563017580701925422),(1288,1612349146651090982),(1294,3375225),(1296,9408852906269715611798),(1299,9664077865),(1301,139103052759068),(1303,945862662689535294306750668894),(1304,38388006850642804537008153),(1306,9335065929974743187604),(1307,12544348966810663952413),(1308,77380587521267341637361870),(1309,8377269068686499480202566817071126),(1310,3023129),(1311,1531277205727518788),(1312,911156513711604124449669333036),(1313,1585320401255964704),(1315,1896075923175292966),(1316,463924093771841558),(1318,1265571975679049776),(1320,1585320400853245984),(1321,210015244501051),(1322,693273625967052098185692708889),(1323,1261030437799796758),(1324,990910679573217301),(1325,9408965508355497582782),(1326,1720444884831576111),(1330,180326148710470),(1331,1612345298024325127),(1333,544953148775759880),(1339,1477224662940590105),(1341,1333088032240345093),(1343,119861063303365),(1344,1720444884026376251),(1345,544992186337902630),(1351,886432171481282684980134993958),(1353,1121517267924459668),(1355,1035946126090641542),(1356,1261089810957910024),(1358,131407076245695),(1362,66498484090639526938181777),(1365,544988887534706717),(1366,7674638256168252850309),(1367,193520556695584),(1371,563016480049487932),(1373,131407076188294),(1374,193520556818524),(1375,544988887400448032),(1379,1153061709319880876),(1380,139104932864153),(1381,1787975784867209222),(1382,1148554809278136473),(1383,31133418946813199999303688),(1384,74356907728499735010640007),(1386,999917878962176153),(1388,66526963810336),(1390,1540287703248429078),(1391,7969961822626411495577),(1392,1531274456545263635),(1393,609136020532996765652402487430),(1394,9187514495383337353363),(1395,196819494387791),(1396,1720444883556876350),(1397,10920936384940078211079),(1399,55616491367525793297211525),(1403,9076770979996407218326),(1405,1585320400316006429),(1406,1842020078028251140),(1407,846779399948766841137961050116),(1408,161084493905996),(1409,9445881505702410076332),(1411,1531274456545533971),(1412,180324470562833),(1413,9335174032859749687509),(1414,1144000075715584033),(1415,12987052816778924785727),(1416,972895731307823239),(1418,10469777441),(1419,990910679573217413),(1420,124808395808902),(1422,1261037034668236822),(1423,202317522370657),(1424,990910679572848773),(1426,544996034964373574),(1427,544758906216522944908151144581),(1428,126457864577158),(1429,1121518367436087446),(1431,1139548709065031835),(1435,1013428677710028948),(1437,9187478466036428349572),(1440,77380661420850670529659086),(1441,1013427027301343385),(1443,1130525566757953671),(1444,572025880273805374),(1447,544958097047887892),(1449,9408852908469007302810),(1452,9445872495206566863053),(1454,972895731106570390),(1456,14020088513048997437500),(1457,38387453493361538668937248),(1458,9187469458837173674137),(1459,4464494900945243807766),(1460,609136020754362200886062203014),(1462,1107983376009314367),(1464,1107986674544197779),(1466,968378385436033174),(1467,9445854497300731592857),(1468,1824004580007124998),(1471,10330559516385485201430),(1472,69827109330969),(1473,7969961814927749488775),(1474,1148554809278374072),(1476,86321931657350),(1479,1022608294704956338390071697430),(1481,9445854497302006997205),(1483,563006584780415061),(1484,732949363068061302342146899973),(1489,4612231004563861577748),(1490,1013431976379072665),(1492,16040902799),(1494,1612358492500017239),(1495,463924093771915289),(1496,129757942677573),(1498,1540298698364862486),(1499,1148541614467629209),(1502,1121531561642492073),(1503,1148554809278390456),(1504,1720497661725851751),(1512,972894631594852373),(1513,1139534415213011092),(1514,180329101525060),(1515,8302007727800892760212),(1516,1585335794821341216),(1517,1387141674538803220),(1519,1540287703248216083),(1521,1076479072627450006),(1522,7647077554179324191286883371974681),(1523,1148557008368713906),(1524,7647077552063519021606588073115673),(1525,544989986912116756),(1526,127558852591782),(1528,1540287703248683030),(1529,6936696433976968110220),(1530,1639378441399410732),(1531,89471283784231328468238340),(1532,66526963810333),(1533,841837009667694601015170072582),(1534,9335178530961348853917),(1535,9408852905719624155286),(1537,202315508604967),(1540,999917878961823879),(1541,67103352950413652806238343),(1543,14094852773213029195801),(1544,9076811514592278274198),(1545,123709689569425),(1546,29319919473867070730641433),(1547,1585320401457225760),(1549,1144037465621504206),(1550,98417364869254),(1551,16040190086),(1554,202317522280496),(1555,136905774579814),(1556,122060287959187),(1557,954848886466486293),(1562,218254736023556),(1564,27203708975691971904479236),(1565,218254735982601),(1566,544988887400448029),(1567,3800434649884640452626),(1569,1540300897388216345),(1570,15973802153),(1571,117661570228361),(1573,9076766459352000544921),(1574,7969822190145161552008),(1578,1585336894333091920),(1579,886439425257565840973453123667),(1580,118209849376915),(1581,65289853400915678338285701),(1582,1477237308465479748),(1584,129757941899301),(1588,963883583310864535),(1591,1121518367771648213),(1593,97318457409577),(1594,1333091880732491801),(1595,126457663250599),(1597,1711437685778645052),(1600,1013422626637553797),(1601,14228693133),(1602,1333156202632519705),(1606,12987070831177568575568),(1608,14093884496543895789647),(1609,12987985061900783452168),(1614,193522570109020),(1615,572025880273756245),(1618,1720444885033345118),(1619,202317522141229),(1620,1148515773058433174),(1621,126035017979635242799374362),(1623,1697925787183595597),(1624,1612356293946564646),(1625,115465624213971494951960614),(1626,115465624470698665555320926),(1627,65289853400911829846261893),(1628,1657368647431487533),(1635,1012738319093439253095324467204),(1643,911233885738777675266622283817),(1644,84120961450012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613220 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10520f1c03f03c5 0x14244a742df87e6 0x41c0c4435d8a16 0x2ec420843638106) (w 0xe4e1ea85b886e3 0x12b21cec45915a9 0x4441b6441988b2 0x4462f584570582)) (q (w 0x16741eb8c031961 0x1e1c3c988730eda 0xf641bb42c18f36 0x9f4447436d8682) (w 0x9f62ed84450a72 0x44601083870221 0x113a216ca3d027d 0x10f62fc8407025e))) (q (q (w 0x71c1fb83411601 0x13b420984170036 0x6e3ca889701c2 0x1e7c3ce86bd0101) (w 0xdc07487168103 0x105c3d4836107f2 0xf7c1a089ab06da 0x3a6565832e806f)) (q (w 0x16742e28bc118ad 0xdb61f4841886c3 0x174428189d504f9 0x1c9425c43e98bb6) (w 0x98c082843b1642 0x16f427886508833 0x31143fd443b8c4a 0xa5e14b87fa88fb)))) (q (q (q (w 0x18645b044ad8612 0x50c39b856489db 0x172c1408283038a 0x21b20a1c29f0546) (w 0x2efc28282bf10be 0x2a720e2c68308ae 0x2efc0e282bf17c6 0xb9a0e2c02108ae)) (q (w 0x440f7428385ee 0x25da008c37f06ee 0x24f42bb41ef8886 0x73c3fd42e78aea) (w 0x10d409983cc839f 0xbde1988b628267 0x7d21e6c0b10f29 0x134a21ac0f10516))) (q (q (w 0x12e42274443825a 0x2c0d982b313e6 0x1fea003c12b000e 0x1db44e144b9977a) (w 0x1c603887fa89a7 0x2b92278c4b71061 0x49e22d8021024e 0x1fea286c0ff0af9)) (q (w 0x6f43ac45278b06 0x83e10787fa837b 0x181a296c2eb1501 0x36c45b4035806a) (w 0x12a40d789268a6f 0x15a64bc8b848acb 0x147a2b5c34b0e61 0x87c05a808717e6))))) (q (q (q (q (w 0x14cc60f82588a3f 0x11e431583cf0cfa 0x6040ba832305a6 0x20c083850506c6) (w 0x606159833c8107 0x5f2040c0810bf9 0x246c57f417d870a 0x6a408e84e91336)) (q (w 0xb4e24387fa84b3 0xb82191c5f916d9 0x99429742e18d06 0xb0e2eb82c284cb) (w 0xa1a19ec1b515dd 0x17bc13042878be2 0xd8e2f883ce84c3 0xe8a11bc4cd046d))) (q (q (w 0x28c42ca438588c6 0xf3e0108b408747 0x122080c2b30201 0x17b41e9404985ba) (w 0xae60dc82b887a7 0xb9a21bc021086d 0x240c342e78bde 0x2a60da80a8830f)) (q (w 0x14aa0dfc1a9037d 0x174413e447981be 0x9d613a87fa84fb 0x1fea243c57f0ff5) (w 0x1dc3fd42db85b6 0x1d603a87fa80ef 0x1fea037c06f0ff5 0xac43fd41cd839a)))) (q (q (q (w 0x81e10387fa8563 0x1fea0f3c1e70ff5 0x7443fd41cb8396 0x7ae0f587fa83a3) (w 0x1fea15dc2bb0ff5 0x8243fd420b8416 0x84610887fa8413 0x7e2106c20d0ff5)) (q (w 0x7ec0ec41f983f6 0x13360fd858483b3 0x1ea03cc1fb00f1 0x2f463d407b83f6) (w 0x12544ff40bd8626 0x154c11d81d883f7 0xb94308423b8aae 0x14ae2f5845b05cb))) (q (q (w 0x1c82297c1eb0019 0xacc291456d87c2 0x6a455745238366 0x21443cf86bd04b2) (w 0x18043ce88a30f26 0x4ec00982a084b3 0x72c106456f81ba 0x227403a8058841b)) (q (w 0x17e444e8c4a80b3 0x2de457086988ae3 0xf5e1eb88b88aef 0x322bec021102d) (w 0x1d4038820716e2 0x167c1c94207913a 0x2bc02080aa8727 0x31340b281588083)))))) (q (q (q (q (q (w 0x401c8b988157 0x218c2b781208073 0x1e7c35286bd023a 0xc1405c86db10a2) (w 0x294c3ca88530c2e 0x18043c9887309f6 0x2743ed40af8fb2 0x274132456f8fca)) (q (w 0x167440d8427031e 0x21cc057856f181e 0x1804001879310a2 0xcc42f08848815f) (w 0x2e3c08a82c7059a 0x21cc42885f70d4e 0x63e44e84fb143a 0x1b6c36980390241))) (q (q (w 0x206c30b80b9060a 0x109c27d8a531392 0x1e54429879f0dc6 0x17f43c9887310a2) (w 0x40318b988073 0x63a000c6d30242 0x205c00180af0072 0x32bc3784039896e)) (q (w 0x214c2ce8b49194a 0x17fc3c988730f2a 0xf1c2a840af8c2e 0x2e62fc83ff15ee) (w 0x302090c07702b1 0x4b40ac81551706 0x183a0c7c9eb0183 0x112c63b82c70cd6)))) (q (q (q (w 0x840968ad505ba 0x7e2132c3c70bce 0x149c19d866b1812 0x11fc26c82cd1186) (w 0x179c010812d05ba 0x1366293852a88ff 0x3205cc12d0171 0xf4e2f1840307a6)) (q (w 0xeec11081f90591 0xacc0d9852315a2 0xb92110c1050be6 0x32da172c5270bce) (w 0xd2c1ba43bb80ea 0xdd65718af68697 0x121c2a481d112e1 0x154616d86108a57))) (q (q (w 0x1db443983610f19 0x13740ed8a8e86c3 0x1db44398cb50d2a 0x15fe50e856f8b3a) (w 0x2aa2c0cc1b083d 0x21430940ab98b6 0x2164258251020a 0x279a128c5270d41)) (q (w 0xb54082826307a6 0x27cc588800c87a7 0x42c21083268b07 0xdd61ff83748843) (w 0x10e021804715ed 0x7e202cc6a700b1 0x4bc62c82cb04b6 0x139c1e942cb851e))))) (q (q (q (q (w 0xb3404f821087a7 0x79c111409f858e 0x1d9c46a828d058e 0x1616293860c8423) (w 0x129a2d2c1cf04c5 0xc345ed44a7839e 0x11ac3c085b88b6b 0x1a9c2438bec8b6f)) (q (w 0x16f60a780a68b77 0x82a04fc09f041d 0x180a2e7c2c904aa 0x12ec1c443cd879a) (w 0x40403f44bb8996 0x2dfc2e48a6680ff 0x1db400d8413065e 0x1e4c18886bd112e))) (q (q (w 0x180c1e6879f0f2a 0x98425d826a8203 0x402130c5050be2 0x95c5b4410181b6) (w 0x292188c5f10a0a 0x16fc13480ad0046 0x1faa011c59b1752 0x12442518653126a)) (q (w 0xf361cc844e814b 0x13741f982750fd6 0x145420987cb034a 0x2941ef839b157e) (w 0x87431285f11022 0x228c3ca88970422 0x32440a85fd0f3a 0x84410381510b26)))) (q (q (q (w 0x1a342f8889d025a 0xd3c54141518bf6 0x15c433581db089e 0x17842ef85450ba6) (w 0x81e096889d0be2 0xe6e2c981cb0aa9 0x1c403ac0750019 0x4b41cd821080e3)) (q (w 0x1a341038151113a 0x7220a8c8170bf6 0x8743128811014a 0x4b410885930342) (w 0x20542fd868d113a 0x17ec34689c902a2 0x49407882a882a3 0x7260e681f481e3))) (q (q (w 0x1be0f5806f0411 0x20443ec81a916cd 0x81e1a78a64839b 0x1af4408843f0fb1) (w 0x18143ce88a30f3e 0x5460a8843f902a 0xac40f581310689 0x15c6248826a8997)) (q (w 0x17c44b48abf09ba 0xf141c445d187be 0x51c03b8275010e 0x6940d587eb0f96) (w 0x87414385d10342 0x22740968211043e 0x51e4e4881502a2 0xe6421e806f0019))))))) (q (q (q (q (q (q (w 0x1f2c26e8275067a 0x6940d584690fd6 0x2afc0e588a30342 0x12842fe83df0f3a) (w 0x4b4108881b1022 0x43c40a8147113a 0x5462058296828f 0x5420a3c147087d)) (q (w 0x12844c541518562 0x103c00842878fb2 0x4c3d4401181aa 0xd22009c69b0d5a) (w 0x8a465c433d8b3e 0x124c00983f08693 0x2d1c55d84448027 0x17c433b86790bb6))) (q (q (w 0x21c40968be28733 0x12321e2c459093a 0x189434082950e5a 0x28ac1f98946852b) (w 0x127413583010922 0x14142f884590d02 0x1e5444b81291036 0x51c28885fb0bfa)) (q (w 0xc0644e89e484d7 0xc041f98a370631 0x1e5444b8459073a 0x14141b385fd00e2) (w 0x51c2fd826b0252 0x133c1e1853e84d7 0x1414340849d10e2 0x1b2457386e68603)))) (q (q (q (w 0x17c414a43c3838e 0x1fac2b88100852b 0x1a0424e83ad052a 0x40640b85f10a0a) (w 0x171c2e583050785 0x14c4276829f0546 0x1e4c3b6879f0d4a 0x1e544298897108e)) (q (w 0x86e10d83368787 0x2b9c1c9863717d5 0xdbc4a185628817 0xaf42dc82430492) (w 0x126431b873f115e 0xf0c189840b0036 0x40440d88470b6a 0x4a440b87d901c2))) (q (q (w 0x225c429876d0f0e 0x1e543c9879b0d4a 0x17ec13586050f3e 0x504033401b828e) (w 0x23c1e48be3039e 0x206c340849d10e2 0x542033c50508b2 0x1d40ad408f8d02)) (q (w 0x116407e81b71816 0x2541c44075916a 0x304c02080ad0112 0xb4c26583b8812b) (w 0x161c2178558815b 0x260432080c9067e 0x1fac0e784af116e 0xe3c1b3806700ea))))) (q (q (q (q (w 0x1e5442985050fb2 0x2b43f540678bfa 0x19c047881b0a6e 0x1d6205832e80cf) (w 0x17ec09484ad00cd 0x6e408801b028e 0x125425286371481 0x1bec23c8c3480cf)) (q (w 0x290c5578a5114d6 0x1e7c35281cd0352 0x1e5444b879d1146 0x23e3ec80e10c0a) (w 0x14142f8807f176d 0x126431b82bc80ff 0x214c4ba844c815b 0x822080c4a1112e))) (q (q (w 0x1f920a3c2c504aa 0xdc3ba41518352 0x227402c809e82b7 0x152424586a7025a) (w 0x17bc3ec8059890e 0x178c0f741cd8036 0x15241cd88d50856 0x1a9c2438bed10ee)) (q (w 0x734040881483df 0x1a041304081821e 0x4b444e8a04839b 0x17c3ec424388b2) (w 0x204282824300bf 0x17ec094801b0d4e 0x20628282428037 0xb9c0238051013d)))) (q (q (q (w 0x17bc2a4848717da 0x6c40840518d4e 0xcec38f89da8037 0x84c161409f843a) (w 0x84e16388c314b6 0x156c2ef82310799 0x194c26b834d0476 0x24d410988d50b26)) (q (w 0x27e2f88625013e 0x1ddc118c011053d 0x86c5fa828105d6 0x16e46538167161e) (w 0x195c33e859b07be 0x1e7c35286250c66 0x1e1c3ce88a312c6 0x8ee19886050f36))) (q (q (w 0xfc414082eb0461 0x59c587833d0436 0x1e4c4b483df032a 0x228c4b1879f0d4a) (w 0x18143cd87870f3a 0xcdc38783f08437 0x85c10a8b0f067a 0x25a410d83df032a)) (q (w 0x1e4c32b823b09ba 0x17c4302879d1146 0x164c2b985b8832b 0x2f5210ac6250b0e) (w 0x276c14f8023081e 0x2944c2821d0612 0x1a9431285fb0922 0x1e1c3ce89630f3e)))))) (q (q (q (q (q (w 0x86e1ef86050f36 0xbd40e085c506e1 0x1e7c35288df053a 0x8761408795112e) (w 0x1a941508c61082d 0x8c63ca88970f3e 0x16cc5f1814f0425 0x4b42f8867d0046)) (q (w 0x120459485bc8047 0x2c21e8c29013e 0x21c0bf84830012 0x8c4064802311aa) (w 0x87418486530986 0x86c55f8515031a 0x228c31282e90502 0x4b42fd84cd0f3a))) (q (q (w 0x1e6c3c383df042a 0x181429a87cb036a 0xd6c40740238036 0x39c185874c813f) (w 0x1e7c35280230fd6 0x1e6c3c383df02ce 0x18143ce8963013e 0x128c61e40238036)) (q (w 0x1b6c56581430e0a 0xf7c0b3809f0046 0x1db43cf86a50c66 0x1e1c3ce89630f26) (w 0x6c0ca86050f36 0x8942b98ca68047 0x1e1c312802307be 0xdda011c6050f36)))) (q (q (q (w 0x103c009877719ae 0x50c14e80d50022 0x27c1ef82170502 0x35645782668027) (w 0xa8c2cf801107e1 0x4c06a81c3194e 0x124c2c889850612 0xf7c26181670a2a)) (q (w 0x2aac1c4838b0fd6 0x8c26e850b0a12 0x1e7c35286330bf6 0x228c4b187930eda) (w 0x18143cd87870f3a 0x204c40b808f0036 0x138c1b540138076 0x11a4423809f0332))) (q (q (w 0x4c40b881b0942 0x258c3ca8853112e 0x6c302879d1146 0xf9c0564013902a) (w 0x18d418281430816 0x1e4c3b6879510a6 0x1a942da879b0f0e 0x1c6a011c6030f3e)) (q (w 0x2dfc08d802300ea 0x1e5444b879f0d7a 0x1e6c3c387930eda 0x8dc47140238c06) (w 0x4c1e2881a80eb 0x25dc12f81f881ab 0x1f2a029c0530cfa 0x8fc29a80fb00ea))))) (q (q (q (q (w 0x5bc18c87eb099a 0x1014029833911aa 0x4b42ed85e30bbe 0x17c42fd8bb7073a) (w 0xf1422c83670a0a 0x6c06a807d0026 0x38414a832080eb 0x4c00d881b0fb2)) (q (w 0x384011401380ea 0x1d400d80130fb2 0x32aa009c9bf102e 0x9b44438a0d061a) (w 0x1744c3803f0406 0x1bec3bf80e9049a 0x2c3c271818d0dfa 0x258c3cf86e30332))) (q (q (w 0x225c423879b0f0e 0x228c234879510a6 0xf7c55f86050f3a 0x664271815a8047) (w 0x161c1ef80a50a2a 0x276c19d8225007f 0x30942e0859b086e 0x20541ef86250aba)) (q (w 0x16bc01f85b880eb 0xf7c312855d0b36 0x138c01b888481ab 0x16e428a81990b56) (w 0x10dc19d803f014a 0x157432b821501aa 0x9c440a83df0c4a 0x225c009807504da)))) (q (q (q (w 0x1e7445189630f2a 0x6c302879b0f0e 0x3240be403f884e 0x1d613f828f053e) (w 0xb3a06ac1b51549 0x2f9c0ee80a503e6 0xf7c2a485910a2a 0x22403a84dd0c4a)) (q (w 0x137417684c30f96 0x1d628585090712 0x122410f828d1951 0x3bc5c4818503ee) (w 0xc243e580d50112 0x1fac17684c300ea 0x1a9400989671556 0x18143ce88a30f3e))) (q (q (w 0x14241c484dd025a 0x206c01f88150a16 0x20542508022807f 0x1d2a011c55d0cae) (w 0xd541be40759596 0x22e403a83d500ba 0x4c011803e80eb 0x12fc36d40238036)) (q (w 0x23a01fcb070e76 0x1ab2011c8150046 0x29653b841b07aa 0xe2403e8c810fd5) (w 0x11641f7812d098a 0x73422c816b1036 0x3a601185050026 0x3a4011805f0025)))))))) (q (q (q (q (q (q (q (w 0x3362009c0031026 0x8e0098815064a 0x29445578a4314a9 0x1e74451879f0d7a) (w 0x1f640d4801b0c0a 0x25443ec40238046 0x8e011881481d3 0x7e43f580fd000d)) (q (w 0x110c09684f7034a 0x228c1ef851b0be2 0x6c00985fd0f3a 0x8c14380230942) (w 0x1e744518468800f 0x8c00384dd0bfa 0x1e40a8013048e 0x4c003845900fd))) (q (q (w 0x2ffc35682de8047 0x154052834f06a6 0xc40c58193022e 0x3241dc8a99169e) (w 0x1e5444b879f0d7a 0x1ac302879d12c6 0x1fe05a82348063 0x7c412e8aad00f5)) (q (w 0xa24125822304a6 0x26f410082690382 0x32a416b81db0a66 0x1f2c018807f11aa) (w 0x205c0d9806b0a6a 0x1e7c37185050fb2 0x6c011881b0c0a 0x1ee00980070602)))) (q (q (q (w 0xc2419f84911301 0xafc125855b0106 0x11940eb851f0b32 0x4c43e581070116) (w 0x21a40d9812f09b6 0x1e5426685f10fb2 0x206c302879f0d7a 0xc0400d80230bf6)) (q (w 0x1ec08a8013000e 0xc403f88d480f7 0x6c3ec881700a6 0x1c28285f10026) (w 0x111c2ed85e30046 0x206c03d85051442 0xcaa018c0070602 0xa242ad8223012e))) (q (q (w 0x304c28f85990712 0x1f2c083808b03ae 0x13343ec886909b6 0x17ec302879f0d7a) (w 0x4c1b18031022a 0x1c18080230036 0xc6009824700f6 0x14e3f580db03fd)) (q (w 0x1ee011801b0fb2 0x1fc65440318062 0x4fc06481150366 0x28c48a81db027a) (w 0x6843ec86e30372 0x1ec302879f0d7a 0x4c00380230062 0x16da003c9bf0036))))) (q (q (q (q (w 0x6fc12c4013875e 0x1e00388108037 0xbe2011c12d0409 0x1af452b8aaf17b2) (w 0x228c0d481fb0f3e 0x1ac3b080318f3a 0x1bea03dc1a90f3e 0x45461a844f040e)) (q (w 0xd3c156844e80ff 0xedc581408394ca 0x32404180ca8117 0xffc557807f0272) (w 0x1d0c3ec89570922 0x5dc238805b00c2 0xffc2f8896912ae 0x1e7c35e881507be))) (q (q (w 0x180c3ce88a312c6 0x6a400387430fb2 0x1d0c3ec88150c66 0xac40454083800e) (w 0x4e406480cd0366 0x5dc0308c3b00fe 0x2f6455781fb0df6 0x1af44b188a312ae)) (q (w 0x17f43cf879d0352 0x1f64041868d1036 0xffc2f885fb0e86 0x20e40a83df000e) (w 0x10c0ac81a112d1 0x227c54b8455025a 0x10e2f880070fb2 0x137402181a912d1)))) (q (q (q (w 0x1f62021c8150106 0x11441ff8257152e 0xac40e44083800e 0x10c4045c4db0366) (w 0x20e0418042812f 0x11b43f584770f95 0x1af408a8451163a 0x2cc04186050f3e)) (q (w 0xffc188868f077e 0x17c4021800708a2 0x2cc2288257012e 0x10e00383ff0086) (w 0x4f45ec80cd1871 0x6a42a381fb155e 0x1af41c1879d1146 0x1fa041c6050f3e))) (q (q (w 0x7ec4ab817700c2 0xffc2f881a90106 0x1e744518963000e 0x1f6203fc3df0c0a) (w 0x10a04bc0070e86 0x1fa051c81b03de 0x1e7445181a9155e 0x1fe40a80970c0a)) (q (w 0x1e74451819d157d 0x1fc05140a58c0a 0x2cc29584da80ff 0x1fe003804300fe) (w 0xd14006810b0115 0x1a9c15884cb18b2 0x10e003804300fe 0x25c1ef81a917c9)))))) (q (q (q (q (q (w 0x1c30283ff0be2 0x4ea03fc8150086 0x180c3cf86bd17a2 0x25c20d806b067e) (w 0x454228804307fe 0x17c4347834f0166 0x1faa021c07f000e 0x115456c81a5068e)) (q (w 0x14241c484dd000e 0x137407480430a16 0x19c0a1407f8086 0x19e2da83df08d6) (w 0x10c282807f1029 0x2b64277881c8087 0x188c413407f8086 0x25e021881c8117))) (q (q (w 0x1db465a8059102d 0x1e4c439812d0bf2 0x227c301807f0a26 0x228c64e40a3812e) (w 0x28c04b86030f3a 0x21cc1c840a38fb2 0x2ce3cd87870f26 0x1fe03f81a90145)) (q (w 0xe0420880110829 0xe2c1a980630f4e 0xd3451f837706fe 0x15542a9802d067e) (w 0x138424986fe8023 0x1e9c30f8a8105de 0xd041a1858f0eea 0x2b9c2b181fd06fe)))) (q (q (q (w 0x329c2c380110a8a 0x16740b38c25163e 0x1db43ca8897013e 0x1e744b1879310e6) (w 0xf7c302879b0f0e 0x1fc266807f102e 0x25c64f80970bf6 0xb629687048023)) (q (w 0x1e4c4398a2f163d 0xd2031c79b0f0e 0x22e436982710386 0x127c03185a30b1a) (w 0x145405984910926 0x1e7c37184ef049e 0x1e74451879310e6 0xf7c302879b0f0e))) (q (q (w 0x9fc19189a6806b 0x70c03a86da80c7 0x14c40f98063053a 0xc2449a8493093e) (w 0x93c01a85150166 0x21cc3cf86a509de 0x1e7445189630f26 0x4b41ef855d0c0a)) (q (w 0x23c008807f012e 0xd464f881a806b 0xfcc1e34035812e 0x2c3428d40638826) (w 0x1d63ce88a30116 0xfdc01b830b07ad 0x252427580b10b8a 0x225c25180e708ea))))) (q (q (q (q (w 0x1e1c2ae87eb07be 0x1e744b188a30f36 0x1e7c352879310e6 0x1d421386050f2a) (w 0x1814008803507be 0x2c92008c04300fe 0x32442d383530b86 0x1740f08200806b)) (q (w 0x189439689b0806f 0x2dd202ec1b10cfe 0xd740d840758bc6 0x165c28e408b90ea) (w 0xaac33f89b10876 0x17ac01088750362 0x14840868374811f 0x27e16d8584812f))) (q (q (w 0x28e22d82dd031d 0x28a059c4751171 0x178c13240a3825a 0x116c2f5812d08fe) (w 0x2a4c58b8096816b 0x17ac01083ff08a6 0x2fe28180be812f 0x14e4089827d079d)) (q (w 0x32e34182e10a0a 0x3a629385eb0aa1 0xb2a083c3e9129d 0x4362f580210016) (w 0x32e22b80210195 0x312089c45701d1 0x168205fcc6f017e 0x4be48185f909b6)))) (q (q (q (w 0x482098c9cb0a39 0x128440d41218376 0x4f64088139902a 0x2d8c30f83970489) (w 0x22340d4897f03ca 0x205c2ce84dd07be 0x31bc01088150fb2 0x8aa0a7c6330922)) (q (w 0x25fc0f2861f066a 0x16740d4888d16c6 0x205c319815b89de 0x20541ef8021093e) (w 0x50a0b3c8110fb2 0x1ad435988cd0eda 0xbf409f816b8386 0x53e0a7816682ef))) (q (q (w 0x1dc43c380671135 0x1f0c3de87bf0d4a 0x244426e80c9138e 0x1a2430b8c6f1526) (w 0x205440d8817027a 0x19e32b80210922 0x22e20b3c3130a81 0x2b40a1417d89fa)) (q (w 0x1b64371876d0f16 0x5f413681df137a 0x12ac24c85b502ce 0x2dfc0c9813e82fb) (w 0x5f60be86f90d76 0x23a033c14f00cd 0x176248881d00ba 0x31bc062850904ed))))))) (q (q (q (q (q (q (w 0x53e248881d027a 0x5fe1a9835b0481 0x2064033805d029d 0x13fc281857880bb) (w 0x69c21685be80cf 0x53e035827307c6 0x18dc1c987b70e7d 0x1e1c0b385b50286)) (q (w 0x1ef43df86a50ee2 0x5f430b89c70f86 0x174089881882fb 0x19540838650830b) (w 0x1db423a81430612 0x4fc35a86b3119a 0x30ac0d187d900d6 0x1f6422b80970fd6))) (q (q (w 0x2ec43c8021102e 0x4fa04bc5111036 0x19340708587149a 0x115c637827d1022) (w 0x207401088170b3a 0x5aa083c0bb0196 0x195409f86df0612 0xe24408859101c2)) (q (w 0xf8c083850300ce 0x19405d8021102e 0x7a43e58a27091e 0x144440d8879012e) (w 0x5f2032c7d908ae 0x205c065881d00d6 0x2fc40880e10042 0x61403287d90922)))) (q (q (q (w 0x176248805d1032 0x25e02e84d91031 0x189c32981310171 0x844b7854b05c6) (w 0x4ac1e3808f018a 0xffc58b800d0bd6 0xb7454980f308b6 0x128c25488111036)) (q (w 0x206440a84910fd6 0xb742b7408f80ba 0x16742df8783025a 0xf942be845b103a) (w 0x28c0da87cb144e 0x2d9409e84910116 0x124440a8097011e 0x2042047c05d1032))) (q (q (w 0xadc24884af017e 0x237405140978fd6 0x20640478511012e 0xfdc61f405d80ba) (w 0xbc4209408f87f2 0x1eec3de88970ee2 0xc5c5ae4097994a 0x2ee07980708173)) (q (w 0xda40ab8c1d0411 0xb3456f807104f2 0x4840408c59058e 0x17d4096889d0d4e) (w 0x2fe22c83648103 0x1592062c45903d9 0xcd442d40cb862a 0x13d4399888710e6))))) (q (q (q (q (w 0x4da083c09717f6 0x4861ad811b00b6 0x104a095c92f082d 0x1acc44b876d1382) (w 0x1ebc09f836f0d6a 0x104c0478a768263 0x1ad435c8897129a 0xa42047c06b0256)) (q (w 0xd242e686cd038e 0x2c43c384130aee 0x1d7402d86a5112e 0xde41a187630eb2) (w 0x6a41ef88d712ae 0x17440c84531022 0x4ae07088108163 0x1f6440c84530162))) (q (q (w 0x2c640c84270472 0xde209bc131011d 0x1ac40880e10352 0x114c3ec816b87be) (w 0x17421380b10472 0x3a440c40b19032 0x6a401340e98162 0x5ac1ff83df0bd6)) (q (w 0x206402e80e90fb2 0x19c59d40278162 0x205451a8903098e 0x234033416b87fe) (w 0x1a940a1408d8a06 0x224c3b787b50386 0x5f630b869f0c7a 0x32442b8817103a)))) (q (q (q (w 0x2cac26484db061e 0x2054088808d18de 0x2c402e816b1036 0x3a440c8021004e) (w 0xf4436b813082d7 0x68445887ca8263 0x4c4047813f0142 0x38425d8a2b0a06)) (q (w 0x18cc035881100ca 0x1742be859d0d0a 0x5ac40a881d1032 0x196058802701d2) (w 0x23e0358137027d 0x41c35e811b16fd 0x185c20989550e7a 0x2dfa050c30d01c2))) (q (q (w 0x11241b081150d66 0x2842e683f30b92 0x123c11b8389075a 0x5f430b81110bd6) (w 0x384047807d0fd6 0x784523407d8b3a 0x329404b87bd06b6 0x2044070807d09ba)) (q (w 0x207401088170b3a 0x17440a80651036 0x206407480270162 0x2052032c7d902d6) (w 0x7141cc4027804e 0x9c01085050d06 0x9e40c80b100ca 0x3152032c1010eb1)))))) (q (q (q (q (q (w 0xb74096856f0eae 0x8422d881d102e 0x28a03ec81507be 0x18f418a88570632) (w 0x15bc40d87ab0c2e 0x116c09682dd1592 0x25e40e8021102e 0x1f2050c08d0e85)) (q (w 0x17440c8027012e 0x9e40c8027016a 0x1761ab859d09a5 0x32943de89071885) (w 0x15d203ec3f509f6 0x25e2a486a7090e 0x23344288add053d 0x28e09d86b50d66))) (q (q (w 0xf7c28a83b50f65 0x1a41f08ace8163 0x2d6460983ec80d3 0x1c2074c5430782) (w 0xd3c2dd4101824a 0x150c2808c12820f 0x29640a141258a7a 0xf44609846b0802)) (q (w 0xc0c4dd81688263 0x17cc200862b16a6 0x26dc020809a826f 0x14942428233010e) (w 0xbc2bd40418312 0x3dc054408783ee 0x6dc1c381870e4a 0x26e07f8b4308be)))) (q (q (q (w 0x2a618a84a9124d 0x205407bc9fd102d 0x9c40988190042 0x170c1ee4169903a) (w 0x3dc40e416b932a 0x11020c3c815030b 0x9c409847301b2 0x13a460a809e8313)) (q (w 0xd5c33f85e70fb2 0x206440983df0312 0x6c20c4c169004e 0x28ec26e87570daa) (w 0x189433f85e7136a 0x1f4c08e818d86ae 0x9c40980210fe6 0x6243e981a91032))) (q (q (w 0x2634408418982d2 0xec0b4867f0312 0x205440c80271026 0xb943b683a48313) (w 0x186c2728757110e 0x1184058851b0b86 0x12a40548953074e 0x1a5c40d8811062a)) (q (w 0x32a0c7c35707be 0xf7c0d7840902d6 0x204a065c4a906ae 0x6f44ab416b804e) (w 0x1f8441a80d90952 0x32c40d41958042 0x1e1c60185628197 0x139444388af0eda))))) (q (q (q (q (w 0x162c2c487570eba 0x146c05885c30c36 0x12a405483a712a6 0xd5c06587e5062a) (w 0x1f62054c3df032a 0x5ac40c80a9035e 0x63c2be40a98312 0x2a40c4816b02d2)) (q (w 0x20543f58b151032 0x1dd413686c28153 0x2bf439d83068163 0x32e57d811f0232) (w 0x28e41e081a102ed 0x27a4035814b0612 0x11745c9881705b6 0x21e440884c702c2))) (q (q (w 0x144401085951036 0x117425c41198bda 0x47e40c82db0bda 0x5a640e86830b09) (w 0xb6c08f88110746 0x5ac08c83150bda 0x28a0bbc81901b2 0x5dc40b806b023a)) (q (w 0x5ac08c83150042 0x28e054881901b2 0x1bd208cc2e51039 0x50a0bbc8191136) (w 0x22543d586f3060a 0x5f424881030e4a 0x185c4e387bd0ee2 0x5cc19986e482fb)))) (q (q (q (w 0x1cec182863d0db6 0x214c0ef81e10b96 0x28445d680d101c6 0x1ef43b8817d0f76) (w 0x185c0bb84fb138e 0x204c477881d0b3a 0x118c15a857d004e 0x1f64564881b062a)) (q (w 0x2b3440e41739032 0xfd4073896502ef 0x206c18a81731022 0x204c15a87d91592) (w 0x2a440c80270146 0x2a623182508147 0x39e0dd80770155 0x1faa0b9c1670285))) (q (q (w 0x840c340a38146 0x6a40c6417d9026 0x45416d8210830f 0x2ddc3ec4187830e) (w 0x13543b28187114a 0x179c44088151036 0x204c051857d02fa 0x165440880271032)) (q (w 0x23f20bec0271026 0x1c6456388510eda 0x219a0c3c35714ee 0x61c3ec80ff08c2) (w 0x13540d8876509ba 0x206c0c283df1106 0x8440a80f7102e 0x9c40c88130146))))))))) (q (q (q (q (q (q (q (q (w 0x204c2ca881102fa 0x5400240f7804e 0x20fc3688c5d07fa 0x1d6c428819f1216) (w 0x243c28c80330eae 0x1652483df06ae 0x3ac0a5817b01d1 0x2c2c22e8685099e)) (q (w 0x3dc40d80c30bda 0x165440888190146 0x5aa00ac0271026 0x6a4002403389d2) (w 0x20640b5857d0066 0x1fc40b54005902a 0x1f62002c815000a 0xce002881908c2))) (q (q (w 0x15f44fe81190fb1 0x1440a88131032 0x1a2019c033004e 0x143ec40698356) (w 0x12403487ca800b 0x28c2be800509d2 0xcc01388151026 0xce08f80059032)) (q (w 0xec2024c4b70af9 0x1a0c15c87cb091e 0x1ac1ab8049103a 0x204c2be84c908ba) (w 0xcc00280a3004e 0xad428640339032 0x1440c80330fb2 0x2e5c2be40058146)))) (q (q (q (w 0x9c40a88131022 0xce00280151032 0x5a2002c0051021 0x15f42f682db00fa) (w 0x54019800502d6 0x2a43ec40159032 0x5600a88190066 0x20640b582d90af9)) (q (w 0x5da002c015000a 0x204c15a87d90092 0xcc40c8027000a 0x56114822e800b) (w 0x9e40e8b810009 0xce1ad805b06f9 0x2ba013c0271029 0x9c3ec40498d56))) (q (q (w 0x180c5f48ad8804f 0xecc091406987be 0x324c07080d908e2 0x228c5a78ad912ae) (w 0x1e744b1898900d6 0x163203ec0050c06 0x168c30e854d186a 0x197c32e89a714a6)) (q (w 0x1de2051c1910326 0x1400380a98086 0x4fc03080ca815f 0x1e7c35e80d905f6) (w 0x142fe879d1146 0x2940838a648197 0xf7c4ab83cb0196 0x17f43ce88a312c6))))) (q (q (q (q (w 0x20d44168151000a 0x10c003840d015e 0x204a057c005004e 0x3de00280e98086) (w 0x1405780270036 0x54405480048037 0x6c013800700fa 0x6c301807b000a)) (q (w 0x2994052401b800a 0x1e4c1ab81d50196 0x228c4ab83df12c6 0x204c00285fd0f3a) (w 0x9c0218007081a 0x9e0d480050036 0xe0437d83bd0d35 0x2f640418aaf022e))) (q (q (w 0x1af40028957092a 0xf7c01988a30f3e 0x142fe879d12c6 0x205400d80270352) (w 0xd441ea8a768037 0x6e00d87d8804f 0xce5e98bd70fe9 0x17c40b407b8192)) (q (w 0x22642a9405f8036 0x17dc2a48487012e 0x17e02f881280fb 0x1dea041c0b11171) (w 0x45c08d806101ae 0x1af406c8b1d027e 0x1843a540a58d4a 0x1a9435e813f00b6)))) (q (q (q (w 0x294016807b00b7 0x1e7c2ce879310e6 0xffc22880050bfa 0x89c11682a280c3) (w 0x1324033847680f7 0x3645e987f50fa2 0xf441f1807b0192 0x1e7c3528ca7002a)) (q (w 0x142fe879b0f0e 0x4fa054c4510b3a 0x18742b0837302fe 0xb043e283db0b86) (w 0x21cc3b6879f0d7a 0x167400285fd0f26 0xb4070805a815f 0x1e7c03080a51022))) (q (q (w 0x16742fe879310e6 0x1ea02dc0af000a 0x16c00a80a90256 0x1e6c3c3879f0d4a) (w 0x204c2ce80050bfa 0x158a02dc05f0036 0x172c140856103c6 0xc6a016c02d053e)) (q (w 0x187437786fd0e0e 0x1f141ea83db0b8e 0x1a9401682190582 0x16743c988730eda) (w 0xb600285fd0f3e 0xce22883ff0065 0x1a94016801500f5 0x17f43cd87870f3e)))))) (q (q (q (q (q (w 0x204200ac59d000a 0x5406480e10066 0x6c02d81a31026 0x2d2200ac81d00be) (w 0x1af465280050092 0x17f43c988730f3e 0x1144460402d800a 0x38406c88270fee)) (q (w 0xb440e40498192 0x17c00d80150a22 0xd6c0f08566802b 0x2044019881280b7) (w 0x2d3c06480e101b2 0x3240194061800a 0x204c5bf813b1022 0x1af403081a30146))) (q (q (w 0x1e4c439879f0d4a 0x142fe879b0f0e 0x5400d881d00d6 0x27e426480668067) (w 0x22e413680ac80c3 0x211c2058055065e 0x46c2fc8061104e 0xc543fb81930316)) (q (w 0x16d409d8143022a 0x20bc0248167169e 0x540358033005a 0x1a9435e801b0a22) (w 0x1e5442988970f3e 0x1e6c3c387930eda 0x3dc02f80050bfa 0x1401c881c802b)))) (q (q (q (w 0x1df41bd401b802a 0xfac016c91d0df6 0x12019c0050006 0x162400940498072) (w 0xcc016861b07b6 0x1e54429879f0dc6 0x1ac001879b0f0e 0x17f43ce8963004e)) (q (w 0x4e428899b000a 0x13e42e480b70065 0x4742198467176a 0x258c428879510a6) (w 0x17f43c983570f3a 0x27440d4027800a 0x6c0028007005b 0xcfc03e4033802a))) (q (q (w 0x258c3e583e31612 0x17f43cd87870f3a 0x83202ac817000a 0xbc200842b04ea) (w 0x21dc2d68c470016 0x121c04b85bb05ce 0x1a9c2f785490a56 0x542138055102e)) (q (w 0xbe002801b000e 0x17f43cf86bd05e5 0x4a02ac06b000a 0x1e4c02a80cd01ba) (w 0x195c01780050bfa 0x4e01980150036 0x266c08e8383004d 0x21445ef879f0d7a))))) (q (q (q (q (w 0x5400285fd0f26 0x4e3ec80130066 0x185c52e80170d21 0x14300879310e6) (w 0x5e074881c802b 0xf64252809106ed 0x9e1998a808037 0xbe140830b053d)) (q (w 0xce2d481df1965 0x323202ac007104d 0x1164040405f89be 0x31a438840618026) (w 0x11f42dd86cb0b62 0x19e44e85f70d4e 0x195c2a484870026 0x2274028407b9056))) (q (q (w 0x20ac03d882f00a3 0x205440b80610026 0x1524243806680c3 0x2ec0ac405180a2) (w 0x142033c01302aa 0x14600985f700b2 0x15c03b856d0f95 0x1f2a02cc013000a)) (q (w 0x27c44b381150fae 0x205c00980ff09d2 0x20f203bc00500a2 0x18f441f8bf10b86) (w 0x215c254801b156e 0x227c02c80770fd6 0x205c1ab8013026a 0x21443ca885300a2)))) (q (q (q (w 0x228c4b187930eda 0x6e00285ff0f3a 0x4c055810100cd 0xdec201876880b3) (w 0x4c02b8071028a 0xcfc1f18c5c80cf 0xb3410485e11416 0xeec0e580f30a5e)) (q (w 0x4d444f821102ae 0x7442b540718be6 0x19c03887250282 0x1f2c02c88dd10ae) (w 0x6c40a845f01ce 0x1e543ce885312c6 0x207444f83570bfe 0x1440098135102e))) (q (q (w 0x1404e881b000a 0x6e40980491026 0x6e00d810f0009 0x12600d807f0009) (w 0x4b444e857f0009 0x6c21380610026 0x4c40a84590092 0x109c00b80490036)) (q (w 0x160200dc01b000a 0x2ca024c7510ed6 0x2c543f580c9182e 0x93c237854f083e) (w 0x6c009850f1836 0x205c019803509ba 0x1db43cf86a50086 0x1e74451879310e6))))))) (q (q (q (q (q (q (w 0xf1c002801b0bfe 0x13742fc812d07fe 0xf1c02480130e86 0x17e402183ff0e86) (w 0xce0028013025a 0xcc008c0111021 0x109c00b8815000a 0x11540084033800a)) (q (w 0x205400280330026 0xce06280128023 0x116413d80d50711 0x6a01ac013036e) (w 0x14600280498a6a 0x17e460880a109a1 0x179202cc459025a 0xa3c20385031632))) (q (q (w 0x1862fc89d91852 0x19e00680c7165e 0x178c0b782ff05a1 0x11425e844b0306) (w 0x304400580bf008e 0x144446e81530bf2 0x18a038c12d08b2 0x116459384bd0922)) (q (w 0x142ff8795112e 0x17e4008851111ba 0x6a031c013025a 0x4b422c815300f2) (w 0x5401f40778026 0xfbc14d8817006e 0x2c9c25e80630922 0x237444b8459001e)))) (q (q (q (w 0x4c09680110a22 0x15c3cf86e3017a 0x20742ff879510a6 0xc24002801b0086) (w 0xd428184bc801f 0x3c00680771852 0x54c608830900e2 0x4b4019881108b2)) (q (w 0x4c28888dd0bf2 0xa92007c81b0022 0x112c11e85e30506 0x11c022807102ea) (w 0x54c2fc8c110016 0x144446e812d08b2 0x18f424880130022 0x214c40d8617001e))) (q (q (w 0x10c40e85ff0f2a 0x740ba4015800a 0x5e402040098012 0x31c609803504f6) (w 0x54004800d00ee 0x185c007863d0922 0x17fc3ca88531036 0x30440028043103a)) (q (w 0x17e4096845902a6 0x44009851111ba 0x1c401a8078801f 0x3c26780090036) (w 0x4b42fc8c1102a6 0x4428888dd08b2 0xea41ac40158026 0x5d41c4844b1906))))) (q (q (q (q (w 0xcc00580bf008e 0x6c00a832903b2 0x54c00784cf0012 0x116409685f91822) (w 0x4c008851111ba 0x9432280608017 0x2764468838900f2 0x2400a800b001a)) (q (w 0x6c0a9800f099e 0x237409685f91822 0x4c00884590a22 0x112c19880748013) (w 0x1374026804b13ee 0x304c1b68089014e 0x10c40e80510f96 0x12f40608149000a))) (q (q (w 0x17e460880bf0712 0x116428888dd025a 0x3ec077800d0022 0x2ff2005c0130012) (w 0x1340498901126a 0x1f2c6098089014e 0x2c40d85910a6a 0x30405f81490712)) (q (w 0x2407780fb001a 0x6c2fc812d1822 0x144446e800508b2 0x1f2a004c0130022) (w 0x6c036800b8a6a 0x4422c8153000a 0x2042007c013025a 0x17fc3ca89b90142)))) (q (q (q (w 0x304400487eb000a 0x4422c812d0bf2 0x1cc00540158026 0x19c002801b0026) (w 0x17e46088153001e 0x206c0098459025a 0x3e0048011002a 0x4c0dd80490f95)) (q (w 0x3e0028011001e 0x2400980590021 0xfdc23d401d801e 0x168c041815f0936) (w 0x197432c838b066a 0x137428186150712 0x21cc3ce8c2900c2 0x30443cd87870f26))) (q (q (w 0x4422c812d0bf2 0x1e7c3528475005e 0x1dac408801b0bfe 0x3c0648013003a) (w 0x207400487eb002a 0x1332004c0050086 0x16442ac855b0a92 0x6c00285fb0712)) (q (w 0x177c2668556804b 0xa401283ef078e 0x17ec004800d0056 0x4b42fc8c110036) (w 0x5440d801108b2 0x4c007801d000a 0x3e608808c8013 0x4c09a873b01d9)))))) (q (q (q (q (q (w 0xd4400086fa8023 0x124425287a306ae 0x244094001957a 0x560b68a7e8013) (w 0x200ec4c90135 0x21443cf86e309d2 0x1e74451805f0f26 0x14004801b0bfe)) (q (w 0x1401680088003 0x20541ef8001004b 0x63f5801301fe 0x2d0c00a801d0015) (w 0x117c002801b01fe 0x63f580130002 0x13a4002881517f2 0x22005c8150012))) (q (q (w 0x123200ac0050072 0x4c4064853b166e 0x1e7c352801b02e6 0x1e6c3c387930eda) (w 0x7600981bb08be 0x141c4dd80870019 0x304c29d86630cce 0x7440b8549026e)) (q (w 0x117c0b881250206 0x17cc0008025062a 0x5440e87cb0376 0x258c3cf86e3035a) (w 0x1e6c3c385fb0f3a 0x4c00d80050bfe 0x57400840138016 0xeb407180d10b12)))) (q (q (q (w 0x2645d18641156e 0x1e4c42880130922 0x214c0008025062a 0x2400285ff0f2a) (w 0xe441340018016 0x240018001000e 0x4b40c04001800a 0xd2c05c8284800b)) (q (w 0x206c22a83ff0962 0x1de440d40098002 0x42d2400b8012 0x423083d28023) (w 0x20544fe88828027 0x118406180850afa 0x2400588131032 0x2600081051036))) (q (q (w 0xac42658431094d 0x10343d2800b8002 0x243ec40159036 0x17e44d280688037) (w 0xffc2fd868b0982 0x206c00085110086 0x205200ac0150036 0x204c40d8015025e)) (q (w 0x160a00ac81b013a 0x25e4210801d821a 0x42c18740258366 0x5600a88188053) (w 0x5422985eb0049 0x10c2012c0010016 0xa5c25385cf03d6 0xaec0e785ed0366))))) (q (q (q (q (w 0x54015c0010a4e 0x58415380ea805b 0x173a017c0010186 0x129c09983fb04b6) (w 0x73c2f681b3052e 0xce00085270576 0x8401687f109e1 0xbc01288130036)) (q (w 0xca016c81b002a 0x206c00d8009175e 0x2600a80251026 0xbc004814d1065) (w 0x400a881b005a 0xf7c01e809e8013 0x20dc61388310cfe 0xbc00d802d0012))) (q (q (w 0x5401088131036 0x3e40fa4009804a 0x401440158516 0x5600080148037) (w 0x3e228800f13f1 0x12008c0110fb1 0x1f6400085f9020a 0x3a002c8130086)) (q (w 0x114400d85f909b6 0x1e4c18f8816801f 0x6e00082b30c02 0x17cc3b380f102c9) (w 0xacc0e9801b103a 0x6cc123826309ce 0x1440a87d90002 0x1244464881c800b)))) (q (q (q (w 0xc2428684190442 0x18cc29182b308be 0x91c00287d90002 0x1600080110012) (w 0x29ec00c855f0835 0x21cc371819b0062 0x1af452b8b4f0f26 0x145a008c6010f3e)) (q (w 0xac4105820f04aa 0x204a00cc00103d6 0x954164400b8016 0x1fdc3e385f300de) (w 0x1fcc1ab805d138a 0x40f582b10366 0x424064800b0532 0x1e744b18793094e))) (q (q (w 0x3400482470c02 0x6cc1588293002a 0x2e00081cf052e 0xe8440a81a90021) (w 0x91c0048813102e 0x1400b80010016 0x204c00788148023 0x2400887eb04de)) (q (w 0x142148009800a 0xcfc1d58422801f 0x205c40a84970992 0x1e744b182470212) (w 0x1faa008c0010bfe 0x1ac007801101a6 0x242ff879f0d7a 0x1640c80050016)))))))) (q (q (q (q (q (q (w 0x17b400e40098056 0x204c00089790366 0x25e40d982930012 0x143948001000a) (w 0x1400987d88017 0x26004800b0fe2 0x14005838d0af9 0x2c2b488148017)) (q (w 0x1600080050012 0x6d449c84b30019 0x2c54362800101fa 0x4425845b024e) (w 0x255c06d80648013 0x2e25089a50fd6 0x3e248808b0271 0x6ca008c0010495))) (q (q (w 0x418e40138002 0x6e0008326802b 0xfea00ec0010659 0x420e40218002) (w 0xa60008424804b 0x1192015c0010871 0x4273402d8002 0xc60008bf6805f)) (q (w 0xaa2019c00119b1 0x412340358002 0xe60008344806f 0x3d201ec00105a9) (w 0x4159403f8002 0x10e00089788083 0x3f2023c0010709 0x41dc40498002)))) (q (q (q (w 0x13600081ce8097 0x110a028c0010561 0x421a40578002 0x176000829680b3) (w 0x3c202fc001094d 0x426540618002 0x6000802280c7 0x1b3c34d81e10061)) (q (w 0x331a011c0df019e 0x37c1fa80230c86 0x9b43764023819e 0x154411403184e2) (w 0x5e00b881880ab 0x65a032c4af011d 0x185c42d8ca5195e 0x21cc3cf86bd0b3a))) (q (q (w 0x16400640678f26 0x166028804d005e 0x4c016803f0019 0x51a006c05100be) (w 0x9416484db003e 0x17e4028801303ce 0x206c29b8818803f 0x44c0058814807f)) (q (w 0x7c010881b007e 0x343ec88110fd6 0x134002806300b2 0x174184805100be) (w 0x7e00288108017 0x4a2003c0071031 0x2052010c00b000a 0x207408e868301ca))))) (q (q (q (q (w 0x343ec87eb0746 0x7400c881300b2 0x2c00f80210a4e 0x2e026805d0612) (w 0x4c01484db0069 0x27cc5d2400d8bf2 0x17e4009802f0082 0x64294804e8033)) (q (w 0x4c017872500ae 0x20ea00ec5f9006e 0xe00280550006 0x1240198b150ebd) (w 0x205401a84ef193e 0xbc02087251032 0x862fc87d9003e 0x2064198839f0031))) (q (q (w 0x1040008061102e 0x843ec85f9006e 0x109c09440199026 0x6400b8021800a) (w 0x64c57440198042 0x1ac5a7813b0322 0x440188c848043 0x16c01080c916f2)) (q (w 0x1b8c35e8013002a 0x1674013876d0f3e 0x18043c98873102e 0x206c02980370016) (w 0x19c40b40118016 0x1804008800b006e 0x4600c801f1032 0x1c0014015802e)))) (q (q (q (w 0xe0028011002a 0x1f64000800905ed 0x56a000c0030bda 0x2434445897f072a) (w 0xf7c000806b0352 0x2c002881109de 0x601b88170b3a 0x940228c730129)) (q (w 0x12c0dc84db0072 0x2c009802b005a 0x10c088800d0bda 0x68c03240078006) (w 0x53c3e580070fd6 0xf440d801d0fb2 0x205411c88eb1176 0x167400680c90002))) (q (q (w 0x204c08680051022 0x205c00580030086 0xabc3ac4001806e 0x264428d812106a6) (w 0xf7c03581a90192 0x3c40a87d9001a 0x440e8bbf016a 0xc021800b1026)) (q (w 0xdc40b80051022 0x401b84b48003 0x205409e8838800f 0x1440883f50076) (w 0x2601b88170002 0x31d40b18b790061 0x13cc30c86ff15d6 0x103c00d83810382)))))) (q (w 0x32401183db07aa 0x253409d8a77092e 0x1d043a286bd0dc6 0xd5c0358bf10e92) (w 0x2402387d906be 0x41fa85950bda 0x1c40e80051022 0x2c01b88170006)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h36 h44 h52 h56 h58 h59 h64 h91 h96 h114 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2613220 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4025,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1013 u28 28) u52 52),(R u121 Z2096 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z272 u5 5),(R u57 Z1242 57),(R u101 Z2310 101),Z3293⟩,⟨Z499,(R u85 Z1488 85),Z2411,Z3598⟩,⟨Z719,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2682,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4117,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R Z2167 u122 122),(R u57 Z3124 57)⟩,⟨Z388,(R (R Z1312 u28 28) u58 58),Z2341,Z3333⟩,⟨(R u15 Z525 15),Z1536,Z2466,Z3658⟩,⟨Z777,(R u101 Z1936 101),(R u56 Z2813 56),Z3866⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1112 85),Z2209,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z443 65),(R u91 Z1375 91),Z2362,Z3449⟩,⟨Z592,(R u36 Z1723 36),Z2486,Z3718⟩,⟨Z883,(R u101 Z1986 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3885⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1169 85),Z2265,Z3239⟩,⟨Z475,Z1435,Z2385,Z3514⟩,⟨(R u15 Z622 15),(R Z1791 u33 33),(R (R Z2615 u52 52) u59 59),Z3763⟩,⟨Z946,(R u36 Z2029 36),(R u121 Z2943 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1036,(R u121 Z2109 121),Z3097⟩,⟨Z288,(R u121 Z1268 121),(R u101 Z2317 101),(R (R Z3314 u96 96) u120 120)⟩,⟨Z504,Z1500,Z2420,Z3604⟩,⟨Z723,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u56 Z2767 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4124,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),Z2185,(R u121 Z3138 121)⟩,⟨Z402,Z1328,Z2345,Z3375⟩,⟨(R u91 Z546 91),Z1546,Z2471,Z3665⟩,⟨(R u15 Z784 15),(R u101 Z1941 101),Z2824,Z3872⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1133 21),Z2219,Z3193⟩,⟨Z459,(R u91 Z1389 91),Z2368,Z3488⟩,⟨Z605,(R u114 Z1757 114),(R u121 (R u114 Z2516 114) 121),Z3724⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1996 101),(R u57 Z2926 57),Z3900⟩⟩,⟨⟨(R u36 Z160 36),Z1182,(R Z2273 u100 100),Z3246⟩,⟨Z479,Z1447,(R u15 Z2389 15),Z3521⟩,⟨(R (R Z665 u69 69) u79 79),Z1811,Z2626,Z3773⟩,⟨Z969,Z2052,(R u121 Z3027 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4068 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1040,(R (R Z2138 u44 44) u58 58),(R Z3102 u122 122)⟩,⟨(R Z323 u5 5),(R u121 Z1280 121),Z2329,Z3318⟩,⟨Z509,Z1517,Z2435,Z3613⟩,⟨(R u15 Z730 15),(R u37 Z1908 37),(R u114 Z2796 114),Z3854⟩⟩,⟨⟨⟨Z88,Z4134,Z88,Z88⟩,(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),(R Z3155 u117 117)⟩,⟨Z406,(R Z1338 u122 122),Z2349,Z3412⟩,⟨(R u91 Z558 91),Z1553,Z2476,Z3680⟩,⟨Z795,(R u37 Z1960 37),Z2851,Z3876⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1144 21),Z2250,(R Z3207 u122 122)⟩,⟨Z465,(R u91 Z1393 91),Z2372,Z3500⟩,⟨Z612,(R u36 Z1770 36),(R u114 Z2586 114),Z3746⟩,⟨(R u114 Z925 114),Z2011,(R u121 Z2935 121),Z3916⟩⟩,⟨⟨Z175,(R u56 Z1195 56),(R u37 Z2278 37),Z3257⟩,⟨Z488,(R u21 Z1462 21),Z2394,Z3560⟩,⟨Z671,(R u36 Z1822 36),Z2639,Z3787⟩,⟨(R u91 Z979 91),(R (R Z2063 u100 100) u120 120),(R u121 Z3037 121),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4076 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1050 21),Z2144,(R u57 Z3111 57)⟩,⟨(R (R Z350 u69 69) u79 79),Z1296,Z2335,Z3325⟩,⟨Z516,(R Z1521 u32 32),(R (R Z2460 u44 44) u64 64),Z3652⟩,⟨(R u15 Z736 15),(R u101 Z1932 101),(R (R Z2803 u117 117) u120 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4165,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1108 85),Z2200,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u65 Z434 65),(R u91 Z1369 91),Z2356,Z3436⟩,⟨(R (R Z588 u28 28) u44 44),(R u91 Z1592 91),Z2482,Z3712⟩,⟨Z818,(R u37 Z1972 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3881⟩⟩,⟨⟨Z149,(R u85 Z1159 85),Z2256,(R (R Z3232 u59 59) u64 64)⟩,⟨Z471,(R u91 Z1428 91),Z2376,Z3508⟩,⟨Z616,(R u36 Z1774 36),(R (R u114 Z2592 114) u122 122),Z3759⟩,⟨(R Z930 u81 81),(R u36 Z2022 36),(R u121 Z2939 121),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1232 u96 96) u120 120),(R u37 Z2296 37),Z3261⟩,⟨Z495,(R u85 Z1481 85),(R u15 Z2400 15),Z3569⟩,⟨Z705,(R (R u36 Z1840 36) u44 44),Z2645,Z3820⟩,⟨(R Z985 u81 81),(R u57 Z2074 57),(R u121 (R u91 Z3041 91) 121),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4032,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1014 u28 28) u52 52),(R u121 Z2100 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨Z284,(R u57 Z1245 57),(R u101 Z2311 101),Z3296⟩,⟨Z500,(R u85 Z1490 85),Z2413,Z3601⟩,⟨Z720,(R u101 Z1889 101),(R u114 Z2688 114),Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4121,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2168 u122 122),(R Z3129 u53 53)⟩,⟨Z396,(R (R Z1314 u28 28) u58 58),Z2342,Z3337⟩,⟨(R u15 Z530 15),Z1543,Z2467,Z3660⟩,⟨(R u15 Z778 15),(R u101 Z1937 101),(R u56 Z2814 56),Z3868⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1130 21),Z2211,Z3186⟩,⟨(R u65 Z447 65),(R u91 Z1381 91),Z2365,Z3467⟩,⟨Z597,(R u36 Z1727 36),Z2487,Z3719⟩,⟨Z894,(R u101 Z1987 101),(R u57 Z2923 57),Z3886⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1170 85),Z2268,Z3240⟩,⟨Z476,Z1436,(R u15 Z2386 15),Z3515⟩,⟨(R u15 Z634 15),Z1808,(R (R Z2616 u52 52) u59 59),Z3764⟩,⟨(R (R Z957 u17 17) u27 27),(R u56 (R u36 Z2030 36) 56),(R u121 Z2944 121),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,(R Z2112 u97 97),(R Z3099 u122 122)⟩,⟨Z291,(R u121 Z1271 121),(R u101 Z2320 101),(R (R Z3315 u96 96) u120 120)⟩,⟨Z505,Z1506,Z2425,Z3609⟩,⟨(R u15 Z725 15),Z1905,(R u56 Z2768 56),Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4126,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),Z2188,(R u121 Z3143 121)⟩,⟨Z403,Z1331,Z2346,Z3385⟩,⟨Z547,(R Z1547 u96 96),Z2472,Z3666⟩,⟨(R u15 Z786 15),Z1957,(R Z2832 u53 53),Z3873⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1140 21),Z2220,Z3204⟩,⟨Z460,(R u91 Z1390 91),Z2369,Z3491⟩,⟨Z607,(R u114 Z1758 114),(R u114 Z2579 114),Z3735⟩,⟨(R u114 Z922 114),(R u101 Z1997 101),(R u57 Z2927 57),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨(R u36 Z161 36),Z1188,(R Z2274 u100 100),Z3247⟩,⟨Z480,(R u21 Z1449 21),Z2390,Z3522⟩,⟨(R (R Z666 u69 69) u79 79),(R (R Z1813 u97 97) u100 100),Z2627,Z3774⟩,⟨(R u91 Z970 91),(R (R Z2058 u100 100) u120 120),(R u121 Z3028 121),(R (R Z3946 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4069 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1041,(R (R Z2140 u44 44) u58 58),(R Z3104 u122 122)⟩,⟨Z332,Z1288,Z2330,Z3319⟩,⟨Z510,Z1518,Z2439,Z3620⟩,⟨(R u15 Z731 15),(R u37 Z1910 37),(R u114 Z2797 114),Z3858⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4140,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3158⟩,⟨(R u1 Z408 1),(R Z1339 u122 122),Z2351,Z3432⟩,⟨(R Z560 u79 79),(R u15 Z1569 15),Z2478,Z3707⟩,⟨(R Z803 u32 32),(R u37 Z1969 37),Z2852,Z3878⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1156 85),Z2252,(R Z3209 u122 122)⟩,⟨Z466,(R u91 Z1422 91),Z2373,Z3501⟩,⟨Z613,(R u36 Z1771 36),(R (R u114 Z2588 114) u122 122),Z3749⟩,⟨(R u114 Z927 114),(R u36 Z2016 36),(R u121 Z2936 121),Z3918⟩⟩,⟨⟨Z178,(R u56 Z1201 56),(R u37 Z2284 37),Z3258⟩,⟨Z489,(R u21 Z1467 21),(R u15 Z2395 15),Z3563⟩,⟨Z678,(R u36 Z1825 36),Z2641,Z3789⟩,⟨(R u91 Z980 91),Z2064,(R u121 (R u91 Z3038 91) 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4077 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2152,(R u57 Z3112 57)⟩,⟨(R (R Z352 u69 69) u79 79),Z1305,Z2336,Z3327⟩,⟨(R u15 Z517 15),(R Z1524 u32 32),(R (R Z2461 u44 44) u64 64),Z3653⟩,⟨(R u15 Z743 15),(R u101 Z1933 101),Z2806,Z3862⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4166,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),Z2201,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u65 Z437 65),(R u91 Z1370 91),Z2358,Z3437⟩,⟨(R (R Z589 u28 28) u44 44),(R u91 Z1597 91),Z2483,Z3713⟩,⟨Z821,(R u37 Z1974 37),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3882⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1166 85),Z2259,(R (R Z3233 u59 59) u64 64)⟩,⟨Z472,(R u91 Z1429 91),Z2377,Z3509⟩,⟨Z617,(R u36 Z1775 36),(R (R u114 Z2593 114) u122 122),Z3760⟩,⟨Z936,(R u56 (R u36 Z2023 36) 56),(R u121 Z2940 121),Z3929⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z1233 u96 96) u120 120),Z2299,Z3262⟩,⟨Z496,(R u85 Z1482 85),(R u15 Z2401 15),Z3570⟩,⟨Z709,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2646,Z3821⟩,⟨Z989,(R u57 Z2076 57),Z3052,(R (R Z4019 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4033,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R Z1015 u28 28) u52 52),(R u121 Z2102 121),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨Z285,(R (R Z1256 u17 17) u27 27),(R u101 Z2313 101),Z3302⟩,⟨Z501,(R u85 Z1493 85),Z2414,Z3602⟩,⟨Z721,(R u101 Z1891 101),(R (R Z2698 u100 100) u120 120),Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R Z2169 u122 122),(R u121 Z3132 121)⟩,⟨Z400,Z1325,Z2343,Z3339⟩,⟨(R u91 Z541 91),Z1544,Z2468,Z3661⟩,⟨(R u15 Z781 15),(R u101 Z1938 101),(R u56 Z2815 56),Z3870⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1131 21),Z2217,Z3188⟩,⟨(R u65 Z450 65),(R u91 Z1384 91),Z2366,Z3471⟩,⟨Z602,(R (R Z1737 u33 33) u50 50),Z2488,Z3721⟩,⟨Z897,(R u101 Z1988 101),(R u57 Z2924 57),Z3895⟩⟩,⟨⟨Z158,(R u85 Z1171 85),(R Z2270 u100 100),Z3242⟩,⟨Z477,Z1440,Z2387,Z3517⟩,⟨(R Z643 u5 5),Z1809,(R (R Z2618 u52 52) u59 59),Z3765⟩,⟨(R (R Z962 u17 17) u27 27),(R u56 Z2031 56),(R (R u121 Z2945 121) u122 122),Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4047,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1038,Z2117,(R Z3100 u122 122)⟩,⟨Z293,(R u121 (R u91 Z1274 91) 121),(R u101 Z2322 101),(R (R Z3316 u96 96) u120 120)⟩,⟨Z506,Z1507,(R Z2430 u79 79),Z3610⟩,⟨(R u15 Z728 15),(R u37 Z1906 37),(R u56 Z2769 56),Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4131,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1083 21),(R (R Z2191 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨Z404,(R Z1336 u122 122),Z2347,Z3399⟩,⟨(R u91 Z548 91),(R Z1548 u96 96),Z2473,Z3668⟩,⟨Z788,Z1958,Z2849,Z3874⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1141 21),Z2221,(R Z3205 u122 122)⟩,⟨Z462,(R u91 Z1391 91),Z2370,Z3495⟩,⟨Z610,(R (R Z1760 u97 97) u100 100),(R u114 Z2580 114),Z3739⟩,⟨Z923,(R u101 Z1998 101),(R u57 Z2928 57),Z3907⟩⟩,⟨⟨Z172,(R u56 Z1189 56),(R Z2275 u100 100),Z3251⟩,⟨Z481,(R u21 Z1456 21),(R u15 Z2391 15),Z3524⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z1814 u97 97) u100 100),Z2630,Z3784⟩,⟨(R u91 Z971 91),(R (R Z2060 u100 100) u120 120),(R u121 (R u91 Z3029 91) 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4070 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),(R (R Z2141 u44 44) u58 58),Z3105⟩,⟨Z333,Z1293,Z2332,Z3321⟩,⟨Z512,Z1519,(R (R Z2456 u44 44) u64 64),Z3632⟩,⟨(R u15 Z732 15),(R u37 Z1911 37),(R u114 Z2798 114),Z3859⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4152,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1106 85),Z2197,Z3168⟩,⟨(R u1 Z420 1),(R Z1340 u122 122),Z2353,Z3433⟩,⟨Z565,(R u15 Z1573 15),Z2479,Z3708⟩,⟨Z814,(R u37 Z1970 37),(R (R Z2855 u117 117) u120 120),Z3879⟩⟩,⟨⟨Z139,(R u85 Z1157 85),Z2253,(R Z3210 u122 122)⟩,⟨Z469,(R u91 Z1423 91),Z2374,Z3505⟩,⟨Z614,(R u36 Z1772 36),(R (R u114 Z2589 114) u122 122),Z3756⟩,⟨(R u114 Z928 114),(R u56 (R u36 Z2017 36) 56),(R u121 Z2937 121),Z3922⟩⟩,⟨⟨Z181,Z1220,(R u37 Z2285 37),Z3259⟩,⟨Z491,Z1470,(R u15 Z2398 15),Z3564⟩,⟨Z698,(R u36 Z1831 36),Z2642,Z3816⟩,⟨Z981,(R u57 Z2067 57),(R u121 Z3039 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4078 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),(R Z2164 u122 122),(R u57 Z3117 57)⟩,⟨Z376,(R (R Z1310 u28 28) u58 58),Z2339,Z3328⟩,⟨(R u15 Z519 15),Z1532,Z2462,Z3654⟩,⟨(R u15 Z745 15),(R u101 Z1934 101),(R u56 Z2811 56),Z3863⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4167,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1110 85),Z2205,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u65 Z440 65),(R u91 Z1372 91),Z2359,Z3439⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1603 u79 79) u96 96),Z2484,Z3715⟩,⟨(R (R Z826 u79 79) u96 96),Z1983,(R u56 (R Z2882 u52 52) 56),Z3883⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1167 85),Z2261,(R (R Z3234 u59 59) u64 64)⟩,⟨Z473,(R u91 Z1430 91),Z2382,Z3510⟩,⟨(R u15 Z619 15),Z1782,Z2594,Z3761⟩,⟨Z942,(R u56 Z2025 56),(R u121 Z2941 121),Z3930⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z1234 u96 96) u120 120),(R u101 Z2304 101),Z3263⟩,⟨Z497,(R u85 Z1484 85),(R u15 Z2402 15),Z3591⟩,⟨Z710,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u114 Z2675 114),Z3823⟩,⟨Z995,(R u57 Z2080 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4035 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1025,(R u121 Z2106 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨Z287,(R u121 (R u91 Z1265 91) 121),(R u101 Z2316 101),(R (R Z3312 u96 96) u120 120)⟩,⟨Z502,Z1496,Z2416,Z3603⟩,⟨Z722,(R u101 Z1895 101),Z2753,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4123,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),Z2170,(R u121 Z3137 121)⟩,⟨Z401,Z1326,Z2344,Z3341⟩,⟨Z542,Z1545,Z2469,Z3663⟩,⟨(R u15 Z782 15),(R u101 Z1939 101),Z2823,Z3871⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1132 21),Z2218,Z3192⟩,⟨Z455,(R u91 Z1388 91),Z2367,Z3475⟩,⟨Z603,(R u114 Z1755 114),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3722⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z1995 101),(R u57 Z2925 57),Z3896⟩⟩,⟨⟨(R u36 Z159 36),Z1180,(R Z2271 u100 100),Z3245⟩,⟨Z478,(R Z1446 u96 96),Z2388,Z3519⟩,⟨Z650,Z1810,(R (R Z2619 u52 52) u59 59),Z3769⟩,⟨(R u91 Z967 91),Z2046,(R u121 Z3026 121),Z3943⟩⟩⟩,⟨⟨⟨⟨Z35,Z4048,Z35,Z35⟩,Z1039,Z2135,(R Z3101 u122 122)⟩,⟨(R Z298 u69 69),(R u121 (R u91 Z1277 91) 121),Z2325,Z3317⟩,⟨Z507,Z1510,(R Z2432 u79 79),Z3612⟩,⟨(R u15 Z729 15),(R u37 Z1907 37),(R (R Z2778 u50 50) u53 53),Z3835⟩⟩,⟨⟨⟨Z87,Z4132,Z87,Z87⟩,(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨Z405,(R Z1337 u122 122),Z2348,Z3408⟩,⟨(R u91 Z554 91),(R Z1550 u96 96),Z2474,Z3670⟩,⟨Z790,(R u37 Z1959 37),Z2850,Z3875⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1142 21),Z2222,(R Z3206 u122 122)⟩,⟨Z463,(R u91 Z1392 91),Z2371,Z3496⟩,⟨Z611,Z1765,(R u114 Z2583 114),Z3742⟩,⟨(R u114 Z924 114),(R u101 Z2000 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3909⟩⟩,⟨⟨Z173,Z1194,Z2276,Z3252⟩,⟨Z486,(R u21 Z1461 21),(R u15 Z2392 15),Z3525⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1819 36),Z2636,Z3786⟩,⟨Z972,(R (R Z2062 u100 100) u120 120),(R u121 Z3036 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4072 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1046 21),(R (R Z2143 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨Z336,Z1294,Z2333,Z3322⟩,⟨(R u15 Z513 15),Z1520,(R (R Z2458 u44 44) u64 64),Z3651⟩,⟨(R u15 Z734 15),(R u37 Z1913 37),Z2799,Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4153,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1107 85),Z2198,Z3178⟩,⟨Z429,(R u91 Z1368 91),Z2354,Z3434⟩,⟨(R Z587 u44 44),(R (R Z1575 u27 27) u32 32),Z2480,Z3710⟩,⟨Z816,(R u37 Z1971 37),(R (R Z2856 u117 117) u120 120),Z3880⟩⟩,⟨⟨Z141,(R u85 Z1158 85),Z2255,Z3211⟩,⟨Z470,(R u91 Z1424 91),Z2375,Z3506⟩,⟨Z615,(R u36 Z1773 36),(R (R u114 Z2591 114) u122 122),Z3758⟩,⟨(R u114 Z929 114),(R u56 Z2019 56),(R u121 Z2938 121),Z3923⟩⟩,⟨⟨Z184,(R (R Z1230 u96 96) u120 120),(R u37 Z2287 37),Z3260⟩,⟨Z492,(R u85 Z1475 85),Z2399,Z3566⟩,⟨Z700,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2644,Z3817⟩,⟨(R u91 Z982 91),(R u57 Z2070 57),(R u121 (R u91 Z3040 91) 121),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4114,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R Z2166 u122 122),(R u57 Z3118 57)⟩,⟨Z384,(R (R Z1311 u28 28) u58 58),Z2340,Z3331⟩,⟨Z521,Z1533,Z2464,Z3656⟩,⟨(R u15 Z748 15),(R u101 Z1935 101),(R u56 Z2812 56),Z3864⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1111 85),Z2207,(R Z3183 u58 58)⟩,⟨(R u65 Z441 65),(R u91 Z1373 91),Z2361,Z3445⟩,⟨(R (R Z591 u28 28) u44 44),Z1712,Z2485,Z3716⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1985 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3884⟩⟩,⟨⟨Z155,(R u85 Z1168 85),Z2262,(R (R Z3236 u59 59) u64 64)⟩,⟨Z474,Z1434,Z2383,Z3512⟩,⟨(R u15 Z621 15),Z1785,Z2613,Z3762⟩,⟨Z943,(R u56 (R u36 Z2028 36) 56),(R u121 Z2942 121),Z3931⟩⟩,⟨⟨(R Z193 u100 100),Z1235,(R u101 Z2307 101),Z3291⟩,⟨Z498,(R u85 Z1487 85),Z2409,Z3593⟩,⟨Z718,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u114 Z2677 114),Z3824⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 Z2093 121),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
