import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9663963152) (lf 57349) (lf 57349)) (lf 26391030841352) (lf 44535120437257) (lf 136904835899593)) (node (node (lf 92919001325703) (lf 876574) (lf 92919001325703) (lf 92919001325703)) (lf 16040468655) (lf 16040714439) (lf 62129789829200)) (node (node (lf 47832446984199) (lf 125356540198966) (lf 47832446984199) (lf 47832446984199)) (lf 105015777091751) (lf 1108007568553951382) (lf 68727732019261)) (node (node (lf 319523) (lf 138554572243056) (lf 319523) (lf 319523)) (lf 4228309039) (lf 123710025212113) (lf 3293473))) (node (node (node (lf 873787397950718084) (lf 10200793112) (lf 873787397950718084) (lf 873787397950718084)) (lf 6789194545579406164104) (lf 1044945627757707400) (lf 876643)) (node (node (lf 86321394720901) (lf 14362001443) (lf 86321394720901) (lf 86321394720901)) (lf 7583703081) (lf 101553310987325458780586000) (lf 9445818463007429755056)) (node (node (lf 13745371906056) (lf 1925187) (lf 13745371906056) (lf 13745371906056)) (lf 101716973658265) (lf 16846119067) (lf 1139548160517701820)) (node (lf 88253503491431971867082756) (lf 680003) (lf 59930162274341) (lf 3277117))) (node (node (node (lf 1543577607) (lf 136349643374616) (lf 1543577607) (lf 1543577607)) (lf 1532067) (lf 1925339) (lf 139104396091621)) (node (node (lf 936845489248239752) (lf 98967321215016) (lf 936845489248239752) (lf 936845489248239752)) (lf 3959857203) (lf 132506252353681) (lf 1859763)) (node (node (lf 103364630364300) (lf 123159664394326) (lf 103364630364300) (lf 103364630364300)) (lf 16845873339) (lf 15101305037) (lf 1126035162746568894)) (node (lf 1368103) (lf 125907571875973) (lf 61029808136231) (lf 3244363))) (node (node (node (lf 1122313) (lf 15771861020) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 13758931085) (lf 13503516619794991923246)) (node (node (lf 10182728842672787832836) (lf 13087703092) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 32988905898004) (lf 1720516) (lf 1153058410315186360)) (node (node (lf 253969) (lf 15301697636) (lf 253969) (lf 253969)) (lf 68723570810909) (lf 52232641437727) (lf 3252619)) (node (lf 127004935774343) (lf 127007486189767) (lf 9076843046387410583718) (lf 3244397)))) (node (node (node (node (lf 286727) (lf 100065222246416) (lf 286727) (lf 286727)) (lf 128104447402149) (lf 43985364615176) (lf 136905372803241)) (node (node (lf 92918464454789) (lf 16912449566) (lf 92918464454789) (lf 92918464454789)) (lf 16040583343) (lf 16040714383) (lf 62129655382064)) (node (node (lf 100615582834823) (lf 136351656640566) (lf 100615582834823) (lf 100615582834823)) (lf 7010591510958326464662) (lf 1794139) (lf 68727664771132)) (node (lf 1368227) (lf 34638307647519) (lf 123709958095056) (lf 3309861))) (node (node (node (lf 4630585349) (lf 98966247473176) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123400) (lf 876621) (lf 1925347)) (node (node (lf 112711552966797) (lf 15301640227) (lf 112711552966797) (lf 112711552966797)) (lf 97318524493969) (lf 114912858284177) (lf 811091)) (node (node (lf 12349284502) (lf 16644595832) (lf 12349284502) (lf 12349284502)) (lf 833265998702641304) (lf 68725718605853) (lf 17249034431)) (node (lf 95119098552453) (lf 1728707) (lf 59380406452260) (lf 3350935))) (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (lf 3288703013) (lf 6241787981) (lf 139104396091565)) (node (node (lf 5570207763) (lf 109962437656616) (lf 5570207763) (lf 5570207763)) (lf 12282405043) (lf 1728595) (lf 16712130791)) (node (node (lf 990895282651873420) (lf 15772336214) (lf 990895282651873420) (lf 990895282651873420)) (lf 9224227824150620029082) (lf 123709890863261) (lf 17249018097)) (node (lf 56628540153895) (lf 8412634141899923931268) (lf 60480052314150) (lf 3178833))) (node (node (node (lf 40133315338245) (lf 286750) (lf 40133315338245) (lf 40133315338245)) (lf 3288719399) (lf 8707854109071898083468) (lf 16175194287)) (node (node (lf 47830433718291) (lf 125356405981236) (lf 47830433718291) (lf 47830433718291)) (lf 101167217918116) (lf 52232641470535) (lf 2056315)) (node (node (lf 237593) (lf 138553766936676) (lf 237593) (lf 237593)) (lf 139100906021045) (lf 123710025162959) (lf 3350935)) (node (lf 127005875298439) (lf 127007083520135) (lf 136904835916005) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 123154966773776) (lf 1204357) (lf 1204357)) (lf 101716168335497) (lf 128107132035271) (lf 9150666052579048063144)) (node (node (lf 110512261111941) (lf 12080930868) (lf 110512261111941) (lf 110512261111941)) (lf 3288719401) (lf 62127843434569) (lf 141303419347177)) (node (node (lf 118209782145159) (lf 14362001475) (lf 118209782145159) (lf 118209782145159)) (lf 9076653869361651826838) (lf 8255168603) (lf 139105067180221)) (node (lf 29140078370853) (lf 105015844192430) (lf 140752589652176) (lf 3326247))) (node (node (node (lf 9463472261) (lf 109961363914776) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 62129722662989)) (node (node (lf 113261375774854) (lf 1925155) (lf 113261375774854) (lf 113261375774854)) (lf 132503030833321) (lf 123709085556937) (lf 2056439)) (node (node (lf 102814874558611) (lf 123158724870216) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 12839366271999406604316) (lf 17248805055)) (node (lf 125905424130181) (lf 42336097181701) (lf 128108474179749) (lf 3293509))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 7315628109) (lf 130307497500845)) (node (node (lf 12013756563) (lf 126455112319016) (lf 12013756563) (lf 12013756563)) (lf 12282388627) (lf 1794259) (lf 2023639)) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 16980353181) (lf 141304224751841)) (node (lf 88858040197222780681601030) (lf 56630687899719) (lf 131407277777063) (lf 3342685))) (node (node (node (lf 22541666230281) (lf 12214255646) (lf 22541666230281) (lf 22541666230281)) (lf 3154436111) (lf 7449747535) (lf 131407143362735)) (node (node (lf 47830433718279) (lf 131953475846196) (lf 47830433718279) (lf 47830433718279)) (lf 34638307680295) (lf 51682885648406) (lf 2072827)) (node (node (lf 794653) (lf 136354877866086) (lf 794653) (lf 794653)) (lf 139100905971869) (lf 14967038159) (lf 3326217)) (node (lf 8486322024707295297670) (lf 127008023044231) (lf 132506789404873) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 131951059927056) (lf 1335431) (lf 1335431)) (lf 128104447385737) (lf 128106595131529) (lf 9150666052578913616040)) (node (node (lf 110512261243017) (lf 1335363) (lf 110512261243017) (lf 110512261243017)) (lf 3288703017) (lf 62128917192781) (lf 9445818464107210014896)) (node (node (lf 1253401) (lf 15301640259) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 16846135515) (lf 139104127525053)) (node (lf 55528088969221) (lf 4161241136) (lf 15504023779) (lf 3260715))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (lf 1925293) (lf 1695939) (lf 68726792429645)) (node (node (lf 936828446616682632) (lf 16107462768) (lf 936828446616682632) (lf 936828446616682632)) (lf 1080961229026328744) (lf 123709085556881) (lf 2056419)) (node (node (lf 119859250946194) (lf 15772221512) (lf 119859250946194) (lf 119859250946194)) (lf 4501284810151336230938) (lf 123709890977949) (lf 1153058960071049406)) (node (lf 125906229436549) (lf 13758963909) (lf 1062975421309026468) (lf 3293511))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 15906513101) (lf 1957999)) (node (node (lf 29139004465171) (lf 136350717116456) (lf 29139004465171) (lf 29139004465171)) (lf 33538661720085) (lf 14698569875) (lf 16577650871)) (node (node (lf 253981) (lf 131956428636256) (lf 253981) (lf 253981)) (lf 8389107765) (lf 53332690034775) (lf 3162371)) (node (lf 96218610196615) (lf 56630687883271) (lf 135805189808295) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 14362001438) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4058562945784431820814) (lf 14027448519) (lf 62129856946257)) (node (node (lf 47832446984211) (lf 13087719478) (lf 47832446984211) (lf 47832446984211)) (lf 30239925518358) (lf 122609976631447) (lf 2056379)) (node (node (lf 794641) (lf 16644923512) (lf 794641) (lf 794641)) (lf 1135011022429847708) (lf 6510338141) (lf 3326229)) (node (lf 26940786663433) (lf 1646665) (lf 128108608430249) (lf 3277179))))) (node (node (node (node (node (lf 286725) (lf 10939924496) (lf 286725) (lf 286725)) (lf 26391030824968) (lf 43985364631620) (lf 136904835899561)) (node (node (lf 110511187370119) (lf 1925150) (lf 110511187370119) (lf 110511187370119)) (lf 12819226791) (lf 13893165199) (lf 62129789829168)) (node (node (lf 84022336846697872777953286) (lf 126456051843126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015777091735) (lf 1108003719927611542) (lf 68726792364093)) (node (node (lf 417827) (lf 138555109113976) (lf 417827) (lf 417827)) (lf 4228309023) (lf 141302345490653) (lf 3178789))) (node (node (node (lf 1089541) (lf 10200834072) (lf 1089541) (lf 1089541)) (lf 8560118009301034123428) (lf 1044949476249747592) (lf 1007723)) (node (node (lf 95118293082253) (lf 14362632278) (lf 95118293082253) (lf 95118293082253)) (lf 62125695639569) (lf 101553901350691461298487312) (lf 1007715)) (node (node (lf 101715094462601) (lf 1925315) (lf 101715094462601) (lf 101715094462601)) (lf 136901614280873) (lf 9224371956933029675162) (lf 1153060608667254972)) (node (lf 88255274378863047984037892) (lf 811075) (lf 59380406698052) (lf 3211583))) (node (node (node (lf 2617319431) (lf 138548666662936) (lf 2617319431) (lf 2617319431)) (lf 1925307) (lf 1053962173398220994) (lf 132507057823949)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 8855446076609906966728) (lf 1728691)) (node (node (lf 120956816408716) (lf 125358687682646) (lf 120956816408716) (lf 120956816408716)) (lf 12819325107) (lf 16980386013) (lf 17249050873)) (node (lf 30239724216359) (lf 15369609413) (lf 60480052543558) (lf 3260747))) (node (node (node (lf 22541666164743) (lf 131951865233436) (lf 22541666164743) (lf 22541666164743)) (lf 15906349229) (lf 15906611405) (lf 16175194343)) (node (node (lf 10182836929063844724740) (lf 109963242962996) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 103916265447589) (lf 14765670596) (lf 140754200477880)) (node (node (lf 6509813777) (lf 15772450916) (lf 6509813777) (lf 6509813777)) (lf 68723570745373) (lf 12913153249393756454942) (lf 3260675)) (node (lf 100617059360903) (lf 113812943986823) (lf 9076870068535266164902) (lf 3309933)))) (node (node (node (node (lf 548871) (lf 13087408144) (lf 548871) (lf 548871)) (lf 101716705222823) (lf 114912455614661) (lf 132506789159081)) (node (node (lf 110510650499205) (lf 11274616867) (lf 110510650499205) (lf 110510650499205)) (lf 16040452239) (lf 8781650092566125265038) (lf 132507192107241)) (node (node (lf 118207768879239) (lf 138550679928886) (lf 118207768879239) (lf 118207768879239)) (lf 9076653869361651925158) (lf 6376104027) (lf 68726725247036)) (node (lf 1466531) (lf 11732412989545260630046) (lf 140752589668572) (lf 3211559))) (node (node (node (lf 2483200005) (lf 100065759117336) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034107016) (lf 647235) (lf 2056427)) (node (node (lf 918828891648401540) (lf 15302156388) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030849705) (lf 132506252353743) (lf 811059)) (node (node (lf 101165338640520) (lf 16912449603) (lf 101165338640520) (lf 101165338640520)) (lf 1116994424628740264) (lf 68725987057741) (lf 17249001711)) (node (lf 125905692598437) (lf 1859779) (lf 128108474425509) (lf 3178821))) (node (node (node (lf 4765048839) (lf 92369446043676) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 7315529805) (lf 132507057627309)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 6107619411) (lf 16712130775)) (node (node (lf 120958896808076) (lf 131955757547606) (lf 120958896808076) (lf 120958896808076)) (lf 1548349) (lf 139103322218653) (lf 17249018081)) (node (lf 56627600613383) (lf 1630279) (lf 128108608643271) (lf 3178845))) (node (node (node (lf 22541666164741) (lf 1335326) (lf 22541666164741) (lf 22541666164741)) (lf 4228259887) (lf 1695823) (lf 132507191861423)) (node (node (lf 30238650343447) (lf 126455917625396) (lf 30238650343447) (lf 30238650343447)) (lf 103366241173668) (lf 47834326425623) (lf 8389615707)) (node (node (lf 6509797401) (lf 15435915366) (lf 6509797401) (lf 6509797401)) (lf 139100906021021) (lf 15101321431) (lf 3178761)) (node (lf 6715398561535624495238) (lf 127008023109831) (lf 128108608659657) (lf 3244399)))) (node (node (node (node (lf 1335429) (lf 125353990062096) (lf 1335429) (lf 1335429)) (lf 101716705222821) (lf 114912455614601) (lf 8855486620552901755048)) (node (node (lf 92919001391241) (lf 12214255651) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688745) (lf 62128917192783) (lf 141303419314353)) (node (node (lf 819738705199775878) (lf 14362894422) (lf 819738705199775878) (lf 819738705199775878)) (lf 9076653868811560468630) (lf 4501428942933745877018) (lf 141304224653533)) (node (lf 55528357437477) (lf 4228358193) (lf 1859683) (lf 3162411))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 1695949) (lf 62129722662957)) (node (node (lf 44533509398537) (lf 1335403) (lf 44533509398537) (lf 44533509398537)) (lf 132503030833297) (lf 132505178579145) (lf 2023651)) (node (node (lf 120407060603027) (lf 125357748158536) (lf 120407060603027) (lf 120407060603027)) (lf 4228358203) (lf 12839492372788972978204) (lf 16846282975)) (node (lf 99517413499013) (lf 55530236715013) (lf 1062977070778040516) (lf 3342661))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 3984911095072614285324) (lf 8855504637150434525356)) (node (node (lf 14161240211) (lf 11275165736) (lf 14161240211) (lf 14161240211)) (lf 6863008549520194945170) (lf 1728659) (lf 2023607)) (node (node (lf 6375858207) (lf 126458870415456) (lf 6375858207) (lf 6375858207)) (lf 68723570860061) (lf 139103053652125) (lf 141304224686305)) (node (lf 88859811084653856798556166) (lf 47833655336967) (lf 128108608413863) (lf 3211615))) (node (node (node (lf 40134926016521) (lf 548894) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 6375989319) (lf 16040714415)) (node (node (lf 47832447000599) (lf 136351522422836) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 47834259308566) (lf 16980599003)) (node (node (lf 204817) (lf 138553901154406) (lf 204817) (lf 204817)) (lf 139100905906333) (lf 1008928926708973774) (lf 3178773)) (node (lf 1384489) (lf 7896134315035445444742) (lf 132506789404841) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 136349106503696) (lf 1597575) (lf 1597575)) (lf 101716705222793) (lf 1044949476249747652) (lf 1925227)) (node (node (lf 7379382255801213173892) (lf 1597603) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695672361) (lf 62128917192777) (lf 8892402629997261095088)) (node (node (lf 13745439023113) (lf 15302418532) (lf 13745439023113) (lf 13745439023113)) (lf 101717107875993) (lf 14832853147) (lf 1153060609606910172)) (node (lf 29140078338053) (lf 1597507) (lf 8634112179769926238370) (lf 3309867))) (node (node (node (lf 13221798021) (lf 10201423896) (lf 13221798021) (lf 13221798021)) (lf 1433763) (lf 1794255) (lf 68726792429613)) (node (node (lf 7674638247921714299016) (lf 16644333688) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1080961229026328720) (lf 132506252353737) (lf 2056403)) (node (node (lf 1286173) (lf 131954818023496) (lf 1286173) (lf 1286173)) (lf 12819341499) (lf 16980353243) (lf 1153058960070918334)) (node (lf 6641602578041397330052) (lf 125907840344261) (lf 1062977070777794724) (lf 3342663))) (node (node (node (lf 11208417415) (lf 125354795368476) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 14027432077) (lf 62129856897103)) (node (node (lf 29139004497941) (lf 138549740404776) (lf 29139004497941) (lf 29139004497941)) (lf 32988906012708) (lf 14832787653) (lf 2039929)) (node (node (lf 6509813789) (lf 136354475212896) (lf 6509813789) (lf 6509813789)) (lf 8389107757) (lf 53332690001999) (lf 3187075)) (node (lf 127005338443943) (lf 98530627489893313900199942) (lf 9076870068535266394310) (lf 3342691))) (node (node (node (lf 84122371432583) (lf 15033171998) (lf 84122371432583) (lf 84122371432583)) (lf 11879702695) (lf 14966989007) (lf 62129856946225)) (node (node (lf 30238650327047) (lf 109963377180726) (lf 30238650327047) (lf 30238650327047)) (lf 34088551759894) (lf 122609976533143) (lf 16846119099)) (node (node (lf 10625756948515482959888) (lf 16912449643) (lf 10625756948515482959888) (lf 10625756948515482959888)) (lf 1564735) (lf 6510338129) (lf 3211543)) (node (lf 26940786647049) (lf 44535120453701) (lf 136905372803301) (lf 83572547584016))))) (node (node (node (node (node (lf 548869) (lf 92368640737296) (lf 548869) (lf 548869)) (lf 97318121824421) (lf 40136872591368) (lf 128108474212521)) (node (node (lf 110512261111943) (lf 16107044894) (lf 110512261111943) (lf 110512261111943)) (lf 11745419407) (lf 16040845519) (lf 508967238280806448)) (node (node (lf 100615582834835) (lf 15772074038) (lf 100615582834835) (lf 100615582834835)) (lf 101717107859607) (lf 1108007568553853078) (lf 68727664902236)) (node (lf 811043) (lf 4228243487) (lf 141302345474257) (lf 3195173))) (node (node (node (lf 1409359877) (lf 10939990040) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 1044949476249731208) (lf 1941739)) (node (node (lf 112710479126669) (lf 15033172003) (lf 112710479126669) (lf 112710479126669)) (lf 7583703057) (lf 123709085573321) (lf 1007699)) (node (node (lf 101165338640520) (lf 16107044931) (lf 101165338640520) (lf 101165338640520)) (lf 136901614280857) (lf 1810525) (lf 17249034479)) (node (lf 88255274414894044026257412) (lf 1614019) (lf 59380406698020) (lf 3277119))) (node (node (node (lf 4764803079) (lf 10469228572) (lf 4764803079) (lf 4764803079)) (lf 1053944579064430754) (lf 1679437) (lf 132507057823917)) (node (node (lf 1543675923) (lf 11274838056) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 8855378520966094717072) (lf 1126035161941164210)) (node (node (lf 120958896808090) (lf 126458199326806) (lf 120958896808090) (lf 120958896808090)) (lf 12550824091) (lf 15101304989) (lf 17249050865)) (node (lf 56628003282983) (lf 13758931077) (lf 60480052543526) (lf 3293515))) (node (node (node (lf 40133852209159) (lf 136349911810076) (lf 40133852209159) (lf 40133852209159)) (lf 15906218125) (lf 14832738445) (lf 132507192058063)) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (lf 846777897163571364) (lf 1802436) (lf 136905708339384)) (node (node (lf 794655) (lf 131956697071716) (lf 794655) (lf 794655)) (lf 95509714816837451367415836) (lf 123710025195735) (lf 3293443)) (node (lf 127005875364007) (lf 127008023060679) (lf 9076870067985174806694) (lf 3342701)))) (node (node (node (node (lf 9518817198302440767492) (lf 109960827043856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824393) (lf 128106595147973) (lf 136904835670185)) (node (node (lf 92919001325701) (lf 11275624488) (lf 92919001325701) (lf 92919001325701)) (lf 8781505959783715618958) (lf 1712209) (lf 141303419363565)) (node (node (lf 118209782161559) (lf 13422362691) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651925142) (lf 6241869907) (lf 141304224768189)) (node (lf 1859747) (lf 12819325111) (lf 1153045214564942032) (lf 3227943))) (node (node (node (lf 4630683653) (lf 10201096216) (lf 4630683653) (lf 4630683653)) (lf 483373) (lf 745551) (lf 1941613)) (node (node (lf 96216999387271) (lf 15435874339) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849681) (lf 123709085573265) (lf 679987)) (node (node (lf 101165338640520) (lf 16913031292) (lf 101165338640520) (lf 101165338640520)) (lf 1116994424628641944) (lf 68725987057693) (lf 17248936159)) (node (lf 99517145063557) (lf 1613893) (lf 130307766132933) (lf 3195205))) (node (node (node (lf 9597689991) (lf 98966515908636) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 6241755205) (lf 139104127590605)) (node (node (lf 12013723795) (lf 123156577386536) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 5839151123) (lf 16712130743)) (node (node (lf 2080595991) (lf 136353804124246) (lf 2080595991) (lf 2080595991)) (lf 4094124085) (lf 16980353229) (lf 17248952545)) (node (lf 56628540203047) (lf 47834058006599) (lf 135805726957799) (lf 3244381))) (node (node (node (lf 40133852209157) (lf 11274616862) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 5436465223) (lf 16040911055)) (node (node (lf 47830836387863) (lf 12080472116) (lf 47830836387863) (lf 47830836387863)) (lf 103366442524836) (lf 52232641372183) (lf 8389615675)) (node (node (lf 237585) (lf 15772467302) (lf 237585) (lf 237585)) (lf 103915996946589) (lf 15101321423) (lf 3211529)) (node (lf 8486322024707362447522) (lf 118211393151111) (lf 128108608659625) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 126453501706256) (lf 1597573) (lf 1597573)) (lf 97318121808009) (lf 128106595147913) (lf 9150634525732254580904)) (node (node (lf 110511187435657) (lf 12215148598) (lf 110511187435657) (lf 110511187435657)) (lf 3288719377) (lf 53331750395977) (lf 132506789224625)) (node (node (lf 963853893275631750) (lf 15033172035) (lf 963853893275631750) (lf 963853893275631750)) (lf 101717107974313) (lf 14967087323) (lf 141304224653501)) (node (lf 29139809902597) (lf 516157) (lf 6913040483) (lf 3195179))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (lf 1417379) (lf 1679555) (lf 68727060930637)) (node (node (lf 114910844559501) (lf 1925283) (lf 114910844559501) (lf 114910844559501)) (lf 132503030800529) (lf 114912724066449) (lf 2023635)) (node (node (lf 120409073885339) (lf 126457259802696) (lf 120409073885339) (lf 120409073885339)) (lf 4228341811) (lf 15101305051) (lf 16040845503)) (node (lf 125906229502117) (lf 11953832472922519257092) (lf 1062977070778040484) (lf 3211591))) (node (node (node (lf 10134610055) (lf 109961632350236) (lf 10134610055) (lf 10134610055)) (lf 11879686309) (lf 14027432133) (lf 9298240007368015970476)) (node (node (lf 945853788618670227) (lf 15771959336) (lf 945853788618670227) (lf 945853788618670227)) (lf 1482805) (lf 14698602707) (lf 16577781975)) (node (node (lf 52231030431767) (lf 15033262176) (lf 52231030431767) (lf 52231030431767)) (lf 4094074925) (lf 9298167940976811278492) (lf 141303956250849)) (node (lf 88859811120685952352403462) (lf 56629748359175) (lf 127008828350631) (lf 3244383))) (node (node (node (lf 40134926082057) (lf 1597470) (lf 40134926082057) (lf 40134926082057)) (lf 4228243471) (lf 7449731143) (lf 8855513644349823500462)) (node (node (lf 30238650327059) (lf 138550545711156) (lf 30238650327059) (lf 30238650327059)) (lf 34088551858214) (lf 51682885550102) (lf 16980598971)) (node (node (lf 6509764625) (lf 16107044971) (lf 6509764625) (lf 6509764625)) (lf 851282596235411612) (lf 1843297) (lf 3277077)) (node (lf 26940786663461) (lf 8486430125394151096454) (lf 136904835915977) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 138548129792016) (lf 1335443) (lf 1335443)) (lf 128105521225897) (lf 936859236700815496) (lf 893035)) (node (node (lf 7379454317793297612932) (lf 13422362659) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7583703085) (lf 53331750363153) (lf 9445818464107209818288)) (node (node (lf 1677910025) (lf 15435874371) (lf 1677910025) (lf 1677910025)) (lf 136901614297257) (lf 14967070931) (lf 1153060609606910140)) (node (lf 55528894341157) (lf 565315) (lf 1876069) (lf 3326251))) (node (node (node (lf 882795696314450053) (lf 15771828248) (lf 882795696314450053) (lf 882795696314450053)) (lf 1532079) (lf 1925327) (lf 110016382146554406048989228)) (node (node (lf 936845489248256140) (lf 16912449571) (lf 936845489248256140) (lf 936845489248256140)) (lf 1466419) (lf 123709085524113) (lf 2056371)) (node (node (lf 6241361941) (lf 136352864600136) (lf 6241361941) (lf 6241361941)) (lf 12685107379) (lf 14832853149) (lf 1153058959534047422)) (node (lf 8412490009117514285188) (lf 15369576645) (lf 1892455) (lf 3162443))) (node (node (node (lf 13355901063) (lf 126454307012636) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 14832738501) (lf 62129856897071)) (node (node (lf 29138736029701) (lf 100067638165556) (lf 29138736029701) (lf 29138736029701)) (lf 32988906012692) (lf 14765670596) (lf 141303956185273)) (node (node (lf 253977) (lf 138553498501216) (lf 253977) (lf 253977)) (lf 8389107741) (lf 53332690001951) (lf 3195139)) (node (lf 100616656707719) (lf 98531217785703672605851654) (lf 9076870068535266394278) (lf 3178861))) (node (node (node (lf 92918464454791) (lf 15301640222) (lf 92918464454791) (lf 92918464454791)) (lf 12819243183) (lf 16040730831) (lf 62129856716849)) (node (node (lf 47830836371463) (lf 117659958689846) (lf 47830836371463) (lf 47830836371463)) (lf 105015777091763) (lf 1108007568553951430) (lf 2072701)) (node (node (lf 1335331) (lf 16913358972) (lf 1335331) (lf 1335331)) (lf 4228341815) (lf 6510321745) (lf 3178785)) (node (lf 26391030841380) (lf 40136939708425) (lf 132506789388489) (lf 85771570872336))))) (node (node (node (node (node (lf 155655) (lf 98965710602256) (lf 155655) (lf 155655)) (lf 101716168335525) (lf 43985364631560) (lf 136905372803273)) (node (node (lf 84122371432581) (lf 16643981342) (lf 84122371432581) (lf 84122371432581)) (lf 16040452263) (lf 14966972559) (lf 62129789599792)) (node (node (lf 118207768879251) (lf 131953610063926) (lf 118207768879251) (lf 118207768879251)) (lf 105015642742935) (lf 9076798001593970114710) (lf 68727664902204)) (node (lf 1351843) (lf 34638576148511) (lf 1153045214564942032) (lf 3227941))) (node (node (node (lf 2483101701) (lf 92369177608216) (lf 2483101701) (lf 2483101701)) (lf 8560118005452542083208) (lf 647245) (lf 1958123)) (node (node (lf 112710479093893) (lf 15033720928) (lf 112710479093893) (lf 112710479093893)) (lf 91882494582086001678942224) (lf 132505178595529) (lf 1007667)) (node (node (lf 10268885128) (lf 16107724912) (lf 10268885128) (lf 10268885128)) (lf 136901614182553) (lf 68725987057755) (lf 17249034463)) (node (lf 99517413531813) (lf 1630403) (lf 55531914428452) (lf 3326271))) (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 5436448837) (lf 139104396091597)) (node (node (lf 3422724115) (lf 13087604776) (lf 3422724115) (lf 3422724115)) (lf 3691405331) (lf 8855446076609906966672) (lf 2040055)) (node (node (lf 990895282651873420) (lf 14362173526) (lf 990895282651873420) (lf 990895282651873420)) (lf 16845856923) (lf 139103322218701) (lf 17249050849)) (node (lf 30239321546759) (lf 15369543813) (lf 56631426072614) (lf 3342667))) (node (node (node (lf 40134925950983) (lf 138548935098396) (lf 40134925950983) (lf 40134925950983)) (lf 1433647) (lf 15906480269) (lf 16175194319)) (node (node (lf 30238247673875) (lf 123157382692916) (lf 30238247673875) (lf 30238247673875)) (lf 103366442524850) (lf 1761367) (lf 140754200363192)) (node (node (lf 1946361873) (lf 136354743648356) (lf 1946361873) (lf 1946361873)) (lf 103916399665309) (lf 15101321435) (lf 3326211)) (node (lf 127005338427527) (lf 118210990497927) (lf 132506789404901) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 117657408552976) (lf 1106053) (lf 1106053)) (lf 128104984289447) (lf 110514274869385) (lf 9150666052579048063176)) (node (node (lf 110511187370117) (lf 12080021539) (lf 110511187370117) (lf 110511187370117)) (lf 1450033) (lf 53331750412361) (lf 132507192074449)) (node (node (lf 118209782145171) (lf 13423370312) (lf 118209782145171) (lf 118209782145171)) (lf 9076626847213796245654) (lf 8255152219) (lf 139105067180253)) (node (lf 1351717) (lf 12819292335) (lf 140752589668560) (lf 3309863))) (node (node (node (lf 4630814725) (lf 13087473688) (lf 4630814725) (lf 4630814725)) (lf 385059) (lf 876635) (lf 68727060930661)) (node (node (lf 113809185431687) (lf 15436374118) (lf 113809185431687) (lf 113809185431687)) (lf 97318390276241) (lf 132505178595473) (lf 67076786634802)) (node (node (lf 12349284488) (lf 117661166649416) (lf 12349284488) (lf 12349284488)) (lf 1116994424494424216) (lf 68725718491165) (lf 17248936127)) (node (lf 125906229469349) (lf 55530505183301) (lf 130307766132901) (lf 3227973))) (node (node (node (lf 10134560903) (lf 100066027552796) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 7315497029) (lf 139104127590573)) (node (node (lf 14161207443) (lf 125355600674856) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 1761491) (lf 2023655)) (node (node (lf 4228112407) (lf 138552827412566) (lf 4228112407) (lf 4228112407)) (lf 8389107771) (lf 14832738461) (lf 141304224751857)) (node (lf 56628540137479) (lf 56630151028807) (lf 131407277777095) (lf 3277149))) (node (node (node (lf 40134925950981) (lf 12080021534) (lf 40134925950981) (lf 40134925950981)) (lf 4228243495) (lf 6376005711) (lf 16040911023)) (node (node (lf 30238247673863) (lf 15772057652) (lf 30238247673863) (lf 30238247673863)) (lf 1499191) (lf 51682885648454) (lf 13946297033705294348346)) (node (node (lf 6509797393) (lf 131956831289446) (lf 6509797393) (lf 6509797393)) (lf 139100905971885) (lf 14967070935) (lf 3293449)) (node (lf 8486285992611741450374) (lf 127007486173319) (lf 136905372803303) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 15771762704) (lf 1204359) (lf 1204359)) (lf 128104984289445) (lf 128107132035269) (lf 9150666052579047833768)) (node (node (lf 110512261177481) (lf 1597475) (lf 110512261177481) (lf 110512261177481)) (lf 7583703087) (lf 62127843418185) (lf 9445818464107210014928)) (node (node (lf 963870385950048390) (lf 15033983072) (lf 963870385950048390) (lf 963870385950048390)) (lf 101717107974297) (lf 14832853203) (lf 141304224522429)) (node (lf 55528894308389) (lf 499761) (lf 106993846205060452603936802) (lf 3244331))) (node (node (node (lf 11074117765) (lf 125354526933016) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 1794253) (lf 68727060930605)) (node (node (lf 792713258540826760) (lf 16107044899) (lf 792713258540826760) (lf 792713258540826760)) (lf 797232803100295312) (lf 132506252353741) (lf 2023603)) (node (node (lf 119859250954395) (lf 13422649416) (lf 119859250954395) (lf 119859250954395)) (lf 8254906427) (lf 139103322218715) (lf 1153058960071049438)) (node (lf 125905692565637) (lf 11953940561512599404548) (lf 1044961022799544484) (lf 3227975))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 14832771277) (lf 9298226494919463764140)) (node (node (lf 29138736029715) (lf 131952670539816) (lf 29138736029715) (lf 29138736029715)) (lf 29140480991253) (lf 14430134419) (lf 16577781943)) (node (node (lf 2080612377) (lf 15772418144) (lf 2080612377) (lf 2080612377)) (lf 4094074909) (lf 1826911) (lf 1157563659344281824)) (node (lf 100617059377319) (lf 56630687948871) (lf 131407143297191) (lf 3293535))) (node (node (node (lf 79790579942186610048679940) (lf 13422362654) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449600047) (lf 7449862223) (lf 1974385)) (node (node (lf 47830836371475) (lf 12214362166) (lf 47830836371475) (lf 47830836371475)) (lf 34088551858198) (lf 423386199232135190) (lf 2056411)) (node (node (lf 794649) (lf 16108052592) (lf 794649) (lf 794649)) (lf 1135011022429913260) (lf 53332690051153) (lf 3293461)) (node (lf 22542605918217) (lf 8486466157489704943750) (lf 136904835915945) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 85772107743256) (lf 1597587) (lf 1597587)) (lf 128104984289417) (lf 8560226109437932765320) (lf 909419)) (node (node (lf 1155085) (lf 13423108168) (lf 1155085) (lf 1155085)) (lf 3288670225) (lf 62127843385361) (lf 9445818464106941382832)) (node (node (lf 1677893641) (lf 15436636262) (lf 1677893641) (lf 1677893641)) (lf 136901614297241) (lf 14967070875) (lf 1153060609606779068)) (node (lf 55528894275589) (lf 581699) (lf 59930162520101) (lf 3244337))) (node (node (node (lf 1105927) (lf 131951596797976) (lf 1105927) (lf 1105927)) (lf 1925295) (lf 1794243) (lf 110016824868412175078228012)) (node (node (lf 936845489248256136) (lf 16912769148) (lf 936845489248256136) (lf 936845489248256136)) (lf 3691421747) (lf 132505178546321) (lf 1859795)) (node (node (lf 6241624093) (lf 138551887888456) (lf 6241624093) (lf 6241624093)) (lf 12685107355) (lf 139103053766813) (lf 1153056760510791870)) (node (lf 8412526040113556504708) (lf 13490495621) (lf 56631493189671) (lf 3195211))) (node (node (node (lf 13356032135) (lf 10469859356) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 15906480325) (lf 13503521126143666798638)) (node (node (lf 29139004465157) (lf 12080144436) (lf 29139004465157) (lf 29139004465157)) (lf 29140413874196) (lf 1802450) (lf 140754200477928)) (node (node (lf 6509813785) (lf 126459138850916) (lf 6509813785) (lf 6509813785)) (lf 68723570810925) (lf 52232909938719) (lf 3227907)) (node (lf 127005875314855) (lf 118211393167559) (lf 8781695141208057757862) (lf 3195245))) (node (node (node (lf 110510650499207) (lf 15435874334) (lf 110510650499207) (lf 110510650499207)) (lf 11879702671) (lf 14966972615) (lf 62129722499121)) (node (node (lf 47832447049751) (lf 123157516910646) (lf 47832447049751) (lf 47832447049751)) (lf 101717107957927) (lf 999917328870719638) (lf 68727732019293)) (node (node (lf 303139) (lf 136355548954736) (lf 303139) (lf 303139)) (lf 4228341791) (lf 53332622934096) (lf 3211553)) (node (lf 22542538801160) (lf 44535120453641) (lf 132506789388457) (lf 9663922192))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ba377c6230ddd 0x156c277498587a2 0x1adc188498787ae 0x13e42b943098612) (w 0xc46361851d0626 0x6ce0d9836d05d9 0xbb227cc2c90619 0x9740a0451d835a)) (q (w 0x23c010498984b6 0x1184055498b8106 0x1b442b884fc931b 0x171c35582f8931f) (w 0x264e1e884f49323 0x265635b86c10bb9 0xbac0d781a70ca5 0x1cda4cbc6c308be))) (q (q (w 0x137a4ccc6b50d76 0xcfc09c499b89a2 0xbda4cec1430296 0x1ab4278499f8d4e) (w 0x1c6c35d84de9343 0x269615f82f69347 0x1b4428049a781fe 0x26ae07f84f29353)) (q (w 0x13fe27f86b50a09 0xb72282c3bf09c1 0x268a4d6c35701b6 0x23cc47a89af8e86) (w 0x26ce2ca85c29363 0x1efa4dac6c70dc5 0x1bc438f49b78fee 0x26ee36486e49373)))) (q (q (q (w 0x26f6190832511b1 0x1d1c378836f0e3d 0x27063a186de937f 0x256c4e1c6c90bea) (w 0x27164a9893112ba 0x20c441b86011081 0x272630285b2938f 0x13724e5c3e50a05)) (q (w 0xc9c47949cd8772 0x1c724dec9bd1182 0x258c12249cf8de2 0x27460c381a7035e) (w 0x40a4e9c7471371 0xc9c42541038ef6 0x9c417a477b90ca 0xee4272427184ea))) (q (q (w 0x2756233872084eb 0xb7a4ebc4bb0b21 0x1f643e249d9857e 0x276e11884310f36) (w 0xc3a4eec6cb0dc5 0x1b3437149df83ba 0x278e16682e693c3 0x824f2c60d0dc9)) (q (w 0x69c17649e787ce 0x8c43b4879c93d3 0x27ae26784de8f3b 0xc224f6c6d30619) (w 0x1aac2d349ef83ba 0x27ce1b8871e93e3 0x110a4fac55109bd 0xb9a4fbc53d0a9e))))) (q (q (q (q (w 0xc6c46e49f98592 0xc5c46149fb9182 0x108a4fdc9fb0642 0x9124fec42108aa) (w 0x24a401049ff84aa 0x153c27249299176 0x1bc44f94a018772 0xdc41734a038aa2)) (q (w 0x281e1c68244940b 0x282617586c309c5 0x282e36387430dc1 0x89a4f3c3a713cd) (w 0xc3a506c1870312 0xc3a507c6b50d86 0x1e6c1184a118da6 0x2334193895a8f37))) (q (q (w 0x285628d858a9427 0x110a4f9c54b13e5 0x148a50bc51508ba 0x82099c4d90266) (w 0x8250cc10b020e 0x41c43ac86b10ea 0xc3a50dc8790216 0x62c44a8a1d8db2)) (q (w 0xb245024a1f8312 0xfac1f0892e9443 0x28961ab82dc9447 0x289e29683610e11) (w 0xb724fbc9f709bd 0x14b43844a29857e 0x109401982ea9457 0x13942a6845706f2)))) (q (q (q (w 0x134c22180210772 0x1b12516c6c309a2 0x110c1668a2f8a32 0x137c1df83b90042) (w 0x110a516ca2d09c2 0x28c64fb84d11402 0xee4212845709c9 0x134426984431316)) (q (w 0x145428c87409317 0x138426f83b90886 0x49a4c5c3a71316 0x1840974a33812a) (w 0x28de0b28878946b 0x138251cc5250e11 0x14642aa4a3b878e 0x138426f89f7078a))) (q (q (w 0x28fe2678500947b 0x285e2708a1709bd 0x207c520c1591041 0x133c50b85009487) (w 0x133c51e8a18948b 0x20a418c882a9433 0xc7c19288dc947b 0x1ba43844a3d947a)) (q (w 0x29261c18398948f 0x18b431785b5106d 0x20fc296870b1497 0xd5c3a187491086) (w 0xc8c103881f1052 0x133c41e882713ee 0xb6a103c6c90dca 0xf845184a4d832e)))))) (q (q (q (q (q (w 0x6241f0898a949f 0x16da4c5c5d70ba6 0x65c41b8a51877a 0x15342724a53831e) (w 0x5e43fd4a558772 0x295e1dc8425096a 0x8cc11e8a311459 0xd8416d4a2d83d6)) (q (w 0x20a415f8a5394a6 0x209c1088a5694b3 0x1d0c4214a5794b2 0x294c4214a5794ae) (w 0x1a9c3844a5394aa 0x210c2968a5314b3 0xc74413835714aa 0x1b944148a571056))) (q (q (w 0xc645164a538dbe 0x28b637281890646 0x210a52ac4d309c1 0x289e37486f3144e) (w 0x1d0452bc37b05e9 0xaf441e8a1714b7 0xbfc41584d10d8a 0x110c2688a270d8a)) (q (w 0x207c516882914a6 0xe9c1f086e51462 0x174c02f81c10d92 0x289e41e85d50bae) (w 0x296a516c3010e81 0x28b4529c82b057e 0x2082516c6e50382 0x210a52dc4ef0aba)))) (q (q (q (w 0x28b437489c11456 0xe9c27383f308fe 0x137a515c35700be 0xca2516c4cf0a32) (w 0x28b43628a5d85fe 0x133c103844303e6 0xe9c515883307d6 0x289c41e85d50bae)) (q (w 0x174c36486df0dca 0x1c9c36f4a2b9052 0x140418283288e4f 0x7cc52e86c50e4e) (w 0x10cc1f98207099e 0x175402f83a71456 0x1b2437286df144e 0xd6438442078ba6))) (q (q (w 0x1a240c78a4a8e4f 0x28ae24d82a103fa 0x210a516c1651041 0x137c29285510e4e) (w 0x207c41486bb0dd2 0x26dc3f44727840e 0x11fc3a049b78862 0xbfc36284cf07e6)) (q (w 0x17c1d383290602 0x292e09c814485ff 0x27da52ec18f03f9 0x17c1d383f3099e) (w 0x297e19486e493ef 0xbfa530c3ad0805 0x1b942ea85d703e6 0x289c39385d30d92))))) (q (q (q (q (w 0x209c0ef8a5285ff 0x1c9c4fb847f05fe 0x7044148207103e 0x1b24513883d0bae) (w 0x20fc5158842840f 0x20c40e087430e92 0x1b9419188270dbe 0x17542e986c9040e)) (q (w 0xafc17a4207944e 0x1756378873685ff 0x343cb87f30ebd 0x16dc12f86548e4f) (w 0xdbc1224a278b66 0x294e0cb81fc9457 0x28aa531c62d0d11 0xbc0ff4a2b86d2))) (q (q (w 0x299e295857e94cb 0x1a22534c3c7144d 0x126c2014a6b8c5e 0x29be15f82da94db) (w 0xba2538c6a30b49 0xa843444a738592 0x29de32685b294eb 0x91253cc0a50171)) (q (w 0x169a53dc36b06e6 0x1da43b34a7d832e 0x1da616680d48ecf 0x109253fc2cf0d89) (w 0xb3c1224a818116 0x20a451e84f89507 0x18bc4834a859056 0x96434b4a879202)))) (q (q (q (w 0x1b2436f4a898d3e 0x195a546c5d31517 0x7aa547c6971512 0x912548c27b0416) (w 0xa841004a938df2 0x101a54bc075152b 0x101a54cc0750936 0xf2c54c4a9b80ea)) (q (w 0x2a7e15f82f8953b 0x32550c6370e0d 0x250a3afc7610ebe 0x18bc49d47618c5e) (w 0x1d42024aa39266 0x2a9e2278704954b 0x912554c2c905c9 0x1c9c1184aab83b6))) (q (q (w 0x2ab631687048e4f 0x8c2557c31914e5 0x1a8c2d147978f2e 0x1f063e084309563) (w 0x2ace1b683670489 0x1d0255ac62f0e15 0x1d0c4b44ab78aae 0x1d0c3a489809573)) (q (w 0x2af61508a529577 0xb4a55fc25b05cd 0x2840a540d181a2 0x2b0e18c8aa89583) (w 0xbea562c64f0b69 0x1d640064ac781d6 0x3cc27947598eb6 0x2b2607284f48eb7))))))) (q (q (q (q (q (q (w 0x2ada549c62b1525 0xe0c17d4ab78dd2 0x2b3637887389597 0xbea548c1891521) (w 0x2a5c4974acf86f6 0x2b4e3a18a8c95a3 0x1b9256ac3190dc9 0x2b5e2e986c90646)) (q (w 0xbe24ddc5d31375 0x3cc56cc4f30d5a 0x2b761e385b695b7 0xde256fc6ad09e5) (w 0x2b8e1318ae18682 0xfca572c19703fd 0x28c602f83a71462 0xb72573c0a30179))) (q (q (w 0xd6416e4ae994b2 0xa140584aeb81b6 0x2bbe52c8aea95db 0x27da578c3590a5a) (w 0xbe24fbca3107ca 0x5dc1034a3181ca 0x2bce15f8aea840f 0x2f257ac2bd0619)) (q (w 0xf1c2724af78566 0x28e651c84de95f3 0x1b12572c07515c9 0x21ba57dc4d305a2) (w 0x15744374afd82be 0x2c060ac886e95ff 0x130a581c16b1099 0x2c1605b80bf014a)))) (q (q (q (w 0x2a52583c0870171 0xc7c3724b0980e6 0x2c362e986c91617 0xc9c3724b0f840e) (w 0x2c4e26989f49623 0x1840398b051039 0x7ac46d8285152a 0x24fc37283271522)) (q (w 0x6240e083e507d6 0x1d2455d857500be 0x2b4c36485d3040e 0x25f45274b15961e) (w 0x2fc40e4a4f874e 0x2a54584847900c2 0xa14527893f07e6 0xc9c54881eb11b6))) (q (q (w 0xe9c0c481c10dca 0x174c1038abb00be 0x2b4c58a8b0f0d92 0x293c0b88866949f) (w 0x174c36486df15a6 0x2b4e19386e6949f 0x1c12587c38305fd 0xfac5224b158c5e)) (q (w 0xd143624a45874e 0xd7c3834347868e 0xa1405b4b178c6e 0x2c6e0508b069633) (w 0x4ba58ec33f06ed 0x3fc27a4b1f8132 0x2c8e03080be9643 0x11e45848a950ffe))))) (q (q (q (q (w 0x22141d383f907e6 0x2c944c58876964b 0x7ac11f828310da 0x6240e083271522) (w 0xbbc103805f0d92 0xa140f54b258e92 0x6243728327164a 0x81c2e9805f0d92)) (q (w 0x1a942774b2585de 0x7045878b24964f 0x2a545918808964b 0xfcc47d84791612) (w 0x230c14282831316 0x2a44483890503d6 0x2c944dd831f064e 0xe9c36481890382))) (q (q (w 0x26ee3a4820700be 0x1d02592c16510e1 0xa0c5228a171432 0xc7c19381eb047e) (w 0x1b240c486e5099e 0x175c2e9805f074e 0x81c52786fd0aea 0x26ee4dd85d787d6)) (q (w 0x201a50bc3250dc9 0x11e45848a951646 0x7044c583f311c6 0x23c4477805f074e) (w 0x7ac14282830e92 0xc9419389bd1522 0x1b2436d8189063e 0x175c4dd820700be)))) (q (q (q (w 0x175e12d8378840f 0x174c36482070dc9 0x81e2e986c90dbe 0x20d447f8adb1281) (w 0x26ee18c86e09317 0x139250cc0750401 0x292443d4a45875a 0xa844ae88e706b2)) (q (w 0x2c3447f8a1712b2 0x1d243a185d30d92 0x2926546874b040e 0x2562527c15d10f5) (w 0xf844988749152e 0x81c0e08a49106a 0x21ea54bca8d0e96 0xcc2124b0981da))) (q (q (w 0x27de4fb8858961b 0x2c8e103895701b6 0x20d44ab816913ed 0x81c546874b1492) (w 0xe0c43d49f7952e 0xafc59182dc9493 0x133c2704a9786b2 0x284e50986e49647)) (q (w 0x27dc2e986c90db6 0x262c1038a8d0e96 0x23340ef83cb0382 0x81c546874b13ee) (w 0x27dc56b88cc9317 0x2b5e1038a8d0e96 0x239a594c15910f5 0x1d0c4ae8ad7152e)))))) (q (q (q (q (q (w 0x27dc46681df11fe 0x2a343a5898b07d6 0x284c41a498b840e 0x174c36486db1316) (w 0x27dc546874b040e 0x27de35585a49317 0x116434c4a1385be 0x6408a4a8d8d3e)) (q (w 0x1aa42e14a97803a 0x1782595c4f315af 0x2cb636485e90b32 0x2cbe008800f0229) (w 0x13f2598c66f0489 0x135c2814b338ad2 0x140a59ac6d9021e 0x17443504b37899e))) (q (q (w 0xeb42dc4b398d3a 0x2cf62ca85c49677 0xc3a3d6c7f70f59 0xbb259fc05d00be) (w 0x9740a54b41831e 0x2d1635485c69687 0x1b925a3c5990bb9 0xa0c0f74b498bea)) (q (w 0x2d360e485c89697 0x2d2a5a7c0510259 0x140c187830d167e 0xcc1744b4b821a) (w 0x1ab427b4b51825e 0x2d5635185c296a7 0x151c5abc4b10b21 0x24e4303897696b3)))) (q (q (q (w 0x2d76316871c96b7 0x287a5afc4ab0b1d 0x2d2e5a58a1f821a 0x2d8625585690b1d) (w 0x62413d810903dd 0x4ba5b1c30b061a 0x18bc3834b65811e 0x2da61e585e496cf)) (q (w 0x174c1874b6b8cb2 0x2dbe0868b6d8a06 0x2dc60e080e5061d 0x13925b9c03509c1) (w 0xd42724b758a4a 0x1b242f486e496ef 0xb9c19d85d696f3 0x127c20445d785d2))) (q (q (w 0xc2a5bec07316f7 0x2d142794b7f83ca 0x2e0e01982ec9703 0x24ea5c2c05b169d) (w 0x27fa5c3c94b07a2 0x14c2f049ff84fa 0x179435c87389713 0x1b041724b8b8d9e)) (q (w 0x2e3e1d68408971b 0x17925c8c6c105d1 0x11642c84b938daa 0x1d9e3b3800c972b) (w 0x13fa5cbc6cf0bb9 0x1cc2044b998ad6 0x2e760f4830e9737 0x2fa5cfc3d109e5))))) (q (q (q (q (w 0x3fc4424ba1897a 0xf442e44ba3920e 0x19a433181ee974b 0x2e9e36987390616) (w 0xde2503c38f140d 0x6e41744ba9847a 0x2eb6143830a9757 0x1b4c378838f0e72)) (q (w 0x13e4141830e975f 0x1b5c5bf4bb18592 0x2afe55f82e896ff 0x45a5d9c56b1351) (w 0x2d025dac011001e 0xa7c40c4b418696 0x127c3444bb78542 0x2eee50384f89773))) (q (q (w 0x171a5dec0370295 0x2f061e88bbf8b2a 0x28aa5ddc6d31775 0x108a5e1c2c9175e) (w 0x2da5e2c4bb0be2 0xc2a5e3c05100ae 0xbbc50f4bc980b6 0x2f2e2a184de943f)) (q (w 0x16d25e6c5990bb5 0xfa45e24bcf84b2 0x242c1ae884e97a3 0x1cec3348a9297a7) (w 0xd7442a4bd58e7e 0x3fc4854bd7927e 0x1ac439f4bd99112 0xb3408b473d8e7a)))) (q (q (q (w 0x9740de473f8592 0xe44c64bdb806e 0x2bb602b8aec931b 0x7b25edc18717b5) (w 0x62c16941ed8312 0xfde1d383f685a7 0xfd233ac6270ce9 0xeac2cd43f5874e)) (q (w 0xfce1d383f28b37 0x7aa1e4c3a50791 0x6240f841eb8312 0x7be0c481ee83e3) (w 0x1952329c6250ca5 0x189432b46558c4a 0x6f60c381bc8caf 0x6fa0ddc1870375))) (q (q (w 0x1b2c36f41bf830e 0x3461a280d097bb 0x1b921a2c6cd1375 0x1c4457149bb8d96) (w 0x27fe0c389fe8e23 0x18f231fc61d0c7d 0x6040e8463d8c3a 0x7560c081d483a3)) (q (w 0xeda0e9c18103a5 0xe7c1ed43b7873a 0xf761cf83dc87b7 0x197a0d0c17f0341) (w 0xe741da465f8c3e 0x198630f8660876b 0x68a2cbc6210b2d 0x5fc0d241a382fe)))))))) (q (q (q (q (q (q (q (w 0x2b8e18c89f8834b 0x2b2a5a4c6c91691 0x1ad41884acb81fe 0x265e31289968623) (w 0x2d2a5b7c6d516dd 0x1d940064b4b85de 0x1d763ae800c8ecb 0x8c2006c7630019)) (q (w 0x1e5411847638f26 0x8c63cc82308f27 0x10c23cac7bd0861 0x1f0c21847998f7e) (w 0x1efe3e284308f7b 0x165a218c7c70861 0x1fe437745978fb6 0x1f0e3fa87e68ddf))) (q (q (w 0x1e523b1c7f50ec5 0x1fdc3c247958fea 0x1f163fb87de8f0b 0x1e4a3aec7f70eb9) (w 0x1fdc3cc47938fee 0x1e1e3f987868f33 0x1eba3c6c7f30f19 0x1fcc3db47af8fe6)) (q (w 0x363f6800c8f6f 0x1ef2118c7ed0461 0x1f643b747bd8fda 0x1dde3ec87768edf) (w 0x1ec23c0c7d90f01 0x1f643dc47b18fb2 0x1f1e3ec87d68f73 0x1efa3b2c7d90ec9)))) (q (q (q (w 0x1ea43d347bf8fb2 0x1e463d487908f4f 0x1de23b8c7a90ee1 0x248c01047798f52) (w 0x10e621c80208f53 0x821d4c3a90041 0x225c01043a5874a 0xe6e1cd80208faf)) (q (w 0x821d3c3a70041 0x10d401043ab8756 0x10fe21f8020886b 0x823ecc8c70041) (w 0x243c01047db9236 0x1f9e49680208fbf 0x823f6c9270041 0x23e401047f39226))) (q (q (w 0x1fde48f80208feb 0x823fcc82f0041 0x2384010482f922e 0x202e4058020912f) (w 0x110a010c8530041 0x226c221401f803e 0x5600a844290a7 0x214a00dc01b0885)) (q (w 0x22d43d44443916a 0x166e0c6859a8f53 0x1f5a068c18b01a1 0x22641cd47d782fa) (w 0xeae0c683aa8737 0x1f622cbc1850b2d 0x22ac3ed47d9911a 0x1f7e44f87de8fb7))))) (q (q (q (q (w 0x1fb23f3c8bf0fcd 0x228c3f947ed9172 0x1fd644a87f48fe7 0x1fe23fbc8af0fed) (w 0x229c41747f9904a 0x214e4488896905f 0x82401c8031015 0x1b645a540219092)) (q (w 0x225e0cb8a129017 0x226e00d80150751 0x231e26989990cce 0x1c2c470c62d0b71) (w 0x139427085250d7e 0x243e1c189a691f3 0xb6a489c1970b51 0x226a48bc19713e2))) (q (q (w 0x189432388c70ada 0x137c4d184d309a2 0xefc1d4489b8a86 0x150c26f84e509a6) (w 0xd5c1ac8866918f 0xb0c16087269237 0xb8416e8195123f 0x17f41de84249247)) (q (w 0x7c49449278976 0x24b64bc80150036 0x284e08481050749 0x2d2e08481051251) (w 0xbda4fbc9f705b5 0x17825efc38301fe 0x2f8e0ef8be18dae 0x2f9632184b70d2d)))) (q (q (q (w 0x2f9e2b3856d0035 0x194c5f4c2630e3d 0x2fb622f86bb17d7 0x2fbe4d184df09ca) (w 0xde41734bf18a86 0x2fce35e86f9157e 0x2fd60d782cd05d1 0x2ee25fbca0713d9)) (q (w 0x2fee1528bf98c5e 0x2ff625d860b0845 0x2ffe47183d111d5 0x175439d82890721) (w 0xf4c3af4c018de2 0x300e27884f5099a 0x30162b0855f0f7d 0x1082603c90f120d))) (q (q (w 0x4140848a13074e 0xb240d682e89813 0xd641ae884c9817 0x283c0ee83a8981b) (w 0x2fae5f5871a981f 0x30462b684ab0b0d 0x137c609c4d30749 0xe0c47d4c1589ca)) (q (w 0xe344ff4c1790ee 0x265411482270616 0x77c36986630be6 0x198c2f989949833) (w 0x30761d685a29837 0x307e084810510a5 0x198c610c1df0bb9 0x30961d684e29847)))))) (q (q (q (q (q (w 0x309e5b386a71499 0x52a614cbc7061d 0x1c12615c2ed17b6 0x1022616c5a50d46) (w 0x72c3934c2f8936 0x1bc439d4c31838a 0x30d60e081fc9867 0x1d7a61bc2cb05cd)) (q (w 0x12642184c3981ce 0x72459e4c3b8926 0x19642ab8736987b 0x187430f8682987f) (w 0x6040bf81fc9883 0x1efc3f1863e9887 0x311e16382f6988b 0x15bc49640e781ce))) (q (q (w 0x312e35682f69893 0x1c7a626c18f05d5 0x8c43d04c4f8dea 0x7242e3436586ca) (w 0x31461f1841c8f43 0x263a629c4630e3d 0x15344e64c5587be 0x80c2d0868898af)) (q (w 0x316e05080c098b3 0x30262ec1c705f1 0x22a2045c0a10116 0x317e0bf81850b4a) (w 0xbda077c0ef1871 0x18bc2d14c3981d6 0x188c383897a98c3 0x1bac61d4c638c3a)))) (q (q (q (w 0x118401c83c898cb 0x1c12633c14b09c6 0x1bb43844c698c46 0x1d021a9c35318d7) (w 0x7142e24c6d8da2 0xb241964c6f8cba 0x7fa638c2ed05d6 0xb42d44c73831e)) (q (w 0x31de3ca87c898eb 0x31e636a83e509f9 0xb41da87670f65 0x1d142ea4c7b873a) (w 0xe7c1ce8aa498fb 0x320631085a498ff 0x320e135826905f5 0x31a2135c26b05e9))) (q (q (w 0x5fc0ff4c698c3a 0xd3c6354c858302 0x111c5588704990f 0x1242e34c898c72) (w 0x32362ca85a49917 0x322a647c4770b85 0x198c34f4c8b808e 0x324e2ca85a29923)) (q (w 0x1a6a63ac19918e9 0xf942ed4c95897e 0x32663a28884992f 0x138a64dc5951915) (w 0x18746404c9d899e 0x18ec12587069903 0x2ac655887068497 0x92a64fc03b0749))))) (q (q (q (q (w 0x7fa125c63b14e2 0x6c3ed4ca18056 0x1d5a651c015003e 0x329639d87410cc6) (w 0x802653c1f705f1 0x61c64f4ca98382 0x187431085a2993f 0x32b62a888449957)) (q (w 0x32be270845d0aa9 0x273a658c6670ba9 0x912659c36f0c92 0x154440e4cb5986e) (w 0x1d144dc4cb78ffa 0x32ee00f83a69973 0x32f63df87e30c79 0x1e6a65fc6630bb9))) (q (q (w 0x32ca660c2910532 0x6c3f94cc38e8a 0x33164a4801f002a 0x1d023d2c7a50715) (w 0xe0c5634cc78d72 0xf9c0888502958f 0xee420e4cc98db2 0x15bc027892d0966)) (q (w 0x1b4462a84fd0a06 0x1012665c3e7099e 0x28ac65a4ccd875a 0x333e1d98404996b) (w 0x24b2668c5950b4d 0x11d42e34cd38a9a 0x33560e48595187a 0x24b263cc4cf18f1)))) (q (q (q (w 0xf2266bc4a70966 0x336626f84e108ba 0x1d245ee4cdb8022 0x13f402e811299bb) (w 0x33342704cdf8a02 0x33863a486e2999b 0x1174671c0150791 0x21f2672c4df09c2)) (q (w 0x1d0c4e74ce78706 0x33ae240874099d3 0x33b6313862b0e6d 0x141a677c6bd05d1) (w 0x32ea678c0e50796 0x5021f3c3df07ce 0x1fb265dc2eb17b6 0x33ce4bb801f0036))) (q (q (w 0x141267ac4470b45 0x1bac3824cf7899e 0x1fe03f842299f3 0x17842ed828703d5) (w 0x108c4fe84c699f7 0x166e314859a898f 0x33f621180350835 0x138267fc1c903f9)) (q (w 0x19d2680c4cf081a 0x314c6744d038512 0x3416027841c98a7 0xea25aec34b16b9) (w 0x199c5474d0789ae 0x3426052814a951f 0x342e323854d1345 0x2b8a686c2a114d5))))))) (q (q (q (q (q (q (w 0xb9a687c3191786 0x1d0c6874d119566 0x1b1c3a486de9a1f 0x34561c887409a27) (w 0x345e2678d0109f9 0x168a647c3cf191d 0xbda68cc3af0c72 0x34760758d1b8706)) (q (w 0xf6a68fc45f0791 0x18411243db8096 0xe040e682f49a43 0x34960e782f89a47) (w 0x1e6c3cb876501de 0x11c423685c29a4f 0xe741d185a29a53 0x34b63f4865e9a57))) (q (q (w 0x34440eb838f0615 0x100c4864d2f8592 0xc2a698c39f073a 0x15bc27e4d3383ae) (w 0x198c2f885da9a6b 0x308e2f98c229a6f 0x1c2269cc6590b89 0x262c2ee4d3b8d4a)) (q (w 0x34f636385db1317 0xfd269fc3590e0d 0x350e2e78d418902 0x17423f84fb07e5) (w 0x3516065813889f7 0x1b8a6a3c3bd0379 0x1d2c4da4d498ea2 0x353623f83f69a97)))) (q (q (q (w 0x2b326a7c62f0d05 0x155c2774d518da6 0x35263668d489aa7 0x1c6a6aac54309c9) (w 0x16b45f54d578c82 0x2e7636b8b9c9ab3 0x2d4401a86c309c1 0x35763178ab09ab7)) (q (w 0x2e226afcd430e6d 0x2d3c1874b8980a2 0x35861ac8d5c969f 0x140255ac3591569) (w 0x21c0974d63821a 0x359e3a486e69acb 0xfd26b4c0830751 0x140c2808d6b88fe))) (q (q (w 0x170a6b6c6cb09ae 0x6f21e7c65b079e 0x4ba6b7c03b0b62 0x351a6b8c129009e) (w 0x2afc0de4d47877e 0x2d144c24d7385d2 0x19140da85b49aeb 0x35e636486e09aef)) (q (w 0x35ee2ed82070bb9 0x16ca6bec5990b69 0x2eb26bfc5e90b32 0x351c2724bad8512) (w 0x1d0c5e1871e9b03 0x121433a4d838de2 0x361e02d81ee9b0b 0x35ea6c4c49b0d11))))) (q (q (q (q (w 0x362e36485e90b32 0x300c07480f10ecd 0x31826c6c7c10862 0x1b1c6194d8f8b2a) (w 0x1cec5d68a929b23 0x35ba6c9ca070e7a 0xef426e4d95957e 0x366613d81ee9b2f)) (q (w 0x2cda6cdc4bb0d41 0x60c17a4d9d8222 0x16643624d9f8302 0x368e1ac8c269b43) (w 0x4ba6d2c6071a85 0xb3464f4da7811a 0x21ca6d4c2ed05ce 0x161a6d5c4f301fe))) (q (q (w 0xefc2724dad8976 0x36c60b288729b5f 0x36ae1d0839f1b55 0x34aa6d9c4c10b19) (w 0xe7c4d54d2b8c5e 0xf842ed49ab8742 0x36de367866d1b6b 0x36e636786630e6d)) (q (w 0x16226d8cdb11229 0x29c4ce4dbb891a 0x325e36a8c96814f 0x36f61d0839f09e5) (w 0xe741cf80610809 0x370610285dc9b7f 0x199c6e1c56d0e79 0x7c00a839a9b8b)))) (q (q (q (w 0x21440ac88728737 0x65c6684dc78a8a 0x26ae4d589109b93 0x372e1ce839f0809) (w 0x29f26e6c6d50a05 0x6ea53ec3a3073a 0xef447c4dcf84be 0x374e04c812a9ba3)) (q (w 0x272a6eac66d0bc9 0xef427049cb8daa 0x37665df891c9baf 0x68a6edc5510e41) (w 0x1bc44f94ddd8f0e 0x37861de85ba9bbf 0x27924d6c2bf1359 0x12b42c74de3864e))) (q (q (w 0x140423f85029bcb 0x37a636585009bcf 0x27aa6f5c6071a25 0xafc61c4ded8a9a) (w 0x37be2a889ea9873 0x2a2a6c8c7431b21 0x11742704df18bea 0x32bc26f4df389be)) (q (w 0x37d61ac82da995f 0x263a6fbc2b50181 0x15c46f44df987d6 0x37f60e48b0e9bf7) (w 0x1b7a6ffc6590b85 0x2a2a700c6c90bde 0x15042724e038bd2 0x1d2c36386de9c0b)))))) (q (q (q (q (q (w 0x382626784fc9c0f 0x382e27e805d0a01 0x382a706c45f0ca5 0x168a707c6cb099e) (w 0x135400d47018e02 0x27f428184ff08f6 0x14402d86cb0846 0x38463aa86de93fb)) (q (w 0x6ea709c05b0a05 0x34ac48c4e158ca2 0xe841cf84ee9a57 0x1ad42d686de9c2f) (w 0x100a70cc9a31aaa 0x1cea70dc591091a 0x16ca681c7371a06 0x1c5c1734e1d877a))) (q (q (w 0x387e27084e50d86 0x1092710c4cf18ad 0x1aec7054e23894e 0x12346984e258d62) (w 0x38a66de89109c4f 0x137a6dfcdbf024d 0x147c50a4e2b8a8a 0x285625885888a3f)) (q (w 0x26aa716c5450b19 0x26ae43984df099e 0x352717c3bd09c9 0x35608382cd09ae) (w 0xe6a718c4d309bd 0x19521cdc9210036 0x134c6eb4e3384ca 0x38de2cc85b69c6b)))) (q (q (q (w 0xe6a71cc74717e1 0x184093439b8ada 0x23dc6e389aa9c77 0x159c37b852291ef) (w 0x371e35d871a9357 0x38f622a845909ba 0x1a1a550c35b1541 0x195271fc2a5093e)) (q (w 0x13547054e4184c6 0x39162fb86e49c87 0x277271ec4571c79 0xa843434e47864a) (w 0x272e26b89ca9c93 0x1b2c67d89fd0bc1 0x27f62cc85f507ca 0x1a62725c60719b9))) (q (q (w 0xf842114e4d8cd6 0x23de47b8db09c9f 0x28fa728c3f509f9 0x1372729c6d9021a) (w 0x1afc2d94e558a2a 0x16dc6e785b29caf 0x12ec2124dcf8d7e 0x13cc0a888729cb3)) (q (w 0x2c8c488839f09de 0x77c11349118742 0x2d3e0848b4e9cb7 0x1c8272ec0610259) (w 0xdec1cc4a6394c6 0x3940868e289cbf 0x1dc3b7878e9c53 0x140fc80b303a2))))) (q (q (q (q (w 0x1647b82ef0016 0x1bc432087450e35 0x2ce139865e8017 0x37623b7c7430dc5) (w 0x1b826ecc1c103be 0x2642124e618e9e 0x23141ac89169cc7 0x399e2a184dc9ccb)) (q (w 0x150c734c7471345 0xe742d1862d1cd7 0x77c1874e6d8746 0x39c601a812a9cdf) (w 0xc22739c6cd1615 0x36fc4864e759cbe 0x34ac4888dbf877a 0xc6c73288de9a57))) (q (q (w 0x399647b839d062e 0x1b3473bc6090dc9 0x9cc0028e749cf3 0x170c2e38d310382) (w 0x17cc486891d1b96 0x23dc1d1839f0c16 0xe7c6ec40058232 0xa3c1cc491d91ee)) (q (w 0x2474184822306f6 0xe8c1ce85a7031e 0x29f4462800511ee 0x167328d2b124a) (w 0x237c1648abf1775 0x23dc4908899000a 0x27e446f40059cca 0x141a588f706b2)))) (q (q (q (w 0x36fc48c40059cca 0xe6a002c911000a 0x268c39d845f0ace 0x1b4c2a186f10e8e) (w 0x274c4d18263140e 0x248444c85430e8e 0x14495891111ee 0x1647b8e291b62)) (q (w 0xe6e36686011615 0x32c2462c56b0e6d 0x1e340ea49118ada 0x247612e81ba9233) (w 0x29ca495c31505cd 0x20b2585c315035e 0x89a63fc00518fe 0x2a3a658c5f90122))) (q (q (w 0x2a3e3a684330956 0x341a695c9a105f1 0x1b5427f850107e2 0x152405281429a0f) (w 0xdf406287269a63 0x1c9e17a8d2305f2 0xb926d8ca350401 0xc2a6dfc1af0596)) (q (w 0x1b3c2ed4dd98dae 0x177c36a83f29c53 0x142c21845df8bba 0x1b5c53f4e6588a2) (w 0x178e36785e294ff 0xec0dd4e758cc6 0x16d42d9825b1cf7 0x171c13981d09cfb))))))))) (q (q (q (q (q (q (q (q (w 0x16645f14e7f8b86 0x1c1422684029d03 0x1ffa741c635092e 0x28b2742c17902ca) (w 0x7c3fc4e8782ee 0x3a2641e80150036 0x6a3b4c4d30ed1 0x3542745c4a50962)) (q (w 0x268417b4d51940e 0x912747c0f31d1b 0x1c7c38d82630676 0x25dc00a8cf29d23) (w 0xdc018822099e7 0x247e48f82dc8063 0x135636884d51a69 0x16e269ac35f0e11))) (q (q (w 0x17b47404e938ca2 0x27362a089cc9d03 0x31740d14e958d7e 0x1e5c3b287870202) (w 0x9443854e978f36 0xa2c24486749d33 0xd7c74c82da9d37 0xbe402584f29d33)) (q (w 0x11b41ee4e9d8202 0x3a861508c429d3f 0xf442e34ea3916e 0x5fc0c18df49d4b) (w 0x1d1445b4ea7911e 0x3aae1e584f49d53 0x4240828bab0fad 0x5744344ead8592)))) (q (q (q (w 0x1b343a586e29d5f 0x1d46424eb18632 0x6140c08ea4990b 0x3ace0b288689d4b) (w 0xc647598d4b1149 0x202e5b7880a9d67 0xc2a4efc11113bd 0xba455f8209140e)) (q (w 0x1b4c16488b102fa 0x5644344209862a 0x5f418a8d2f108e 0x2f225b7c6d31162) (w 0x5f455f8bbb140e 0x2f2636982c91162 0x16ac2928a470d89 0xd2c6b781bd09c6))) (q (q (w 0x134c17382e9157e 0x1b4c1648bc90fae 0x1f0c32f45ab96de 0x2cf41da83d70f56) (w 0x22b42d38639177e 0x17f42f888a918be 0x310c44e82a1116e 0x5fc0018181190a)) (q (w 0x2cd2117c22f030a 0x33243eb4a479a02 0x3214267889d148e 0xc5c411822f1142) (w 0x16ae5b7888b0b56 0x222c18b822f1045 0x1eb43b64a478412 0x169c31c8079076a))))) (q (q (q (q (w 0x36c4616829f03fe 0x1394292822f1046 0x5fc00480030302 0xfe4104888b030a) (w 0x291c5d588a9077e 0x16ac1648cf71142 0x1d340b888a48007 0x34445498847174e)) (q (w 0x186430a830b03ca 0x5f455f8bab140e 0x1b4c75982c91162 0xc2d58209001e) (w 0xc5c64288228013 0x222c001889d0012 0x5c442340038412 0x22f418a82c9140a))) (q (q (w 0x32cc65a40098006 0x22c40be8745175e 0xc5c4fc422f8592 0xc2c0f286108b57) (w 0x28ac5dd8a071d5a 0x1b4c11785ab06de 0x22c40be8823062e 0xc45e8eb30592)) (q (w 0x34e445647ad8012 0x17c44fcccb31aa2 0x227415088b70e8a 0x5f40c08c851886) (w 0xc45e81851162 0x263d680091116 0x3a8c001822f1179 0x17c43a989f8845f)))) (q (q (q (w 0x3214150889d116e 0x8bc18b88231886 0x614458817d0302 0x244528003117a) (w 0xc104888a8007 0x2618a8c0a8007 0x5f608481050fad 0x13c2104c62f1859)) (q (w 0x1eb63a0822f8aae 0x2272458c1e5168d 0x39740ff49f9992a 0x2dbc445817f0302) (w 0x19644fc4a05862e 0x6140c085c51d4a 0x1d340b288a493f3 0x27e445686630d32))) (q (q (w 0xa8414f88b71002 0x22842d2862d051e 0x3ab408688a910d2 0x6140bf8317140a) (w 0x2dbc4458c430006 0xef42d388a893f3 0x6140bf8425075a 0xc15088b7097e)) (q (w 0x321444e80611886 0x27e441180711002 0x222c0bf818103fe 0x12f4212400396de) (w 0x6162a189ea80e3 0x21a2400c6c305d1 0x6d456248a981fe 0x60445482f893f3)))))) (q (q (q (q (q (w 0x133c6eb41818306 0x198c3678acc9153 0x367c1c18868940b 0x1c82001c0031126) (w 0x1cf2434c62d0696 0x2d1e32c8a478aae 0x1b8a5b7c6bb0a0d 0x1adc1744ba7864a)) (q (w 0x26dc32f4bc98dca 0x302e24083f2936f 0x2040924c438bba 0xb443eb4c5f8212) (w 0x317c092830f011a 0x3a9a3ebc6d703be 0x310c5f14c858006 0x32ce22c85b2992b))) (q (q (w 0x34f265ac0f31a55 0xc743724cc98cc6 0xc7c6a44d018d9a 0x1c7c2a888469a5f) (w 0x138a69cc34b06ae 0x34e44474d498d76 0x2640934d398006 0x211c35d89f49b3f)) (q (w 0x321445e83571a72 0x60c16d8003111e 0x34e6001888f02fe 0x5f26d8c47b0b21) (w 0xc6c0978129011a 0x3a8e1ab82da9cbb 0x22dc7508e5d1115 0x208c64288bd0ea6)))) (q (q (q (w 0x22de69c81811126 0x1f5c0be80a11d09 0x52c44e8ea5115a 0xd5c4238551163e) (w 0xb6c1a58c85117a 0xc44788b7114a 0x208c18d818302fe 0x3aa20bec1811126)) (q (w 0x34e40be888b1d42 0x22c20becc85117a 0x3abc0be41818dae 0x1f5e2f78cc882fb) (w 0x208e1ab89f5108d 0x272a423cc851179 0x13042c7488b820e 0x227622784089127))) (q (q (w 0x4aa452c52509bd 0x208c16d48ad811a 0xc447817f0306 0x211c0be88a1099e) (w 0x16002882c8007 0x38ca0bec3a30b2d 0x133c6f4417f88ce 0x165e3a28a048307)) (q (w 0x30423b7c6c70edd 0x1b246bd48238e9a 0x211e3678c22905b 0x3682447c4cf1bf5) (w 0x1b646ce48a18d92 0x22de36c89de9163 0x399245ec31b1cf1 0xc945e449cb8c3a))))) (q (q (q (q (w 0x281618d8c5e93bf 0x2fca5e4c53b1335 0x5c6b64bf38de2 0x314e3788c529847) (w 0x226a547c43d151d 0x1874622489b8e9a 0x317e18c8d82988b 0x92a5b6c6d716d9)) (q (w 0x1b4c6c9424b8492 0x32963678ca4990b 0x314a664c4d319b5 0x11246444c538e86) (w 0x117423081469913 0x34e6233865299b7 0x1f046b6c7af0769 0x1e5c319865e9af7))) (q (q (w 0x360e00187eb0c3e 0x17526c9c19f05bd 0x1d346d94d9d8e8e 0x1b3418e86e09b67) (w 0x37ee0e482f89bd3 0xba2719c1c91781 0x1ad435b84e11b2a 0x13ca6cac3250dc6)) (q (w 0x39761e884cd01d2 0xf226f4c6091bd1 0x170a2d8c03b0b62 0x30f44664e6587a2) (w 0x399273cc8ff12a6 0x13246124ea18b2a 0x3a9e27784031d4b 0x328a754c0f30241)))) (q (q (q (w 0x1b4c3624ca392c6 0x15ac4494ead8de2 0x3ace02181d09d5f 0x3ad604081dd044d) (w 0x3ade3cc87d30ac5 0x1aa41d786310b45 0x3e416382f89d73 0x3af613986609d77)) (q (w 0x4a275fc2490349 0xf442014ec1820e 0x3b162ae89929d87 0x18bc763c52d0e15) (w 0x1cac39286c49d93 0x3b2e2ae88828e57 0x2d9a766c105105d 0x16a2767c62f14e2))) (q (q (w 0x5bc4224ed18c5e 0x58c3fe4ed38ffe 0x2cc2769ced302b6 0x1b3c2f28b318c4e) (w 0x36c66d8858a9dab 0x1c8276bc7430ba9 0x9cc3434ed98a96 0x15b42c64edb84d2)) (q (w 0x9346224edd894a 0x24aa622c6810d0e 0x2fd4664492b8592 0x16c02f84fe97eb) (w 0x12e425680149dbf 0x3b8e35f84e29dc3 0x30c2491c0031245 0xc3ac4c318006))))))) (q (q (q (q (q (q (w 0x36001800c8eb3 0x1d9a3aec0030eb9 0xc3af47678006 0x1d9600187648ebf) (w 0x1e723cdc0030f35 0xc3cb479d8006 0x1d8e00187628f2f 0x8c23c9c0030f25)) (q (w 0xc60142318006 0x276e00189da9807 0xd92660c0031981 0xc63d43658006) (w 0x3be00180ee98f7 0x3632693c0031a4d 0xc3934d8d8006 0x247e001891e8e4f))) (q (q (w 0x15ca001c0031d2d 0x180c6804e978a2a 0x1d943c781d29dcb 0x1ef63de87ce9dcf) (w 0x7423e7c7650f35 0x322c774c7650f1e 0x1d7c3f54eeb818a 0x3bbe07e84f09ddb)) (q (w 0xc3a680c5f71a01 0x17b42ee4ef1932a 0x882779c59903be 0x95434d4ef58126) (w 0x1d643b54ef784be 0x3bee3b287889df3 0x24c0964efd8346 0x1e5c3c681d09dff)))) (q (q (q (w 0x3b5e3638ed683a3 0x20ba780c49b0d0d 0x255c00f80150036 0x3c163b384309e07) (w 0x3c1e24783cd0805 0x3c2617c86ab0b89 0x276a785c19705bd 0x1c2c37686eb0c72)) (q (w 0xcc1114f0d8e12 0x98c0a54f0f8452 0x6245554f1184ca 0x3c4e18b8bb09557) (w 0x3c563ca87cb0a61 0xb6c16e802b1df9 0x3c5e0db85ba9dfb 0x40a78cc3cd09dd))) (q (q (w 0x8f41ba41038eba 0x67416d4f1b8466 0x7841f885e09e3b 0x15643e04f1f8daa) (w 0x75c5414f218ab6 0x2eaa541c30917ee 0x281c3a04f23862e 0x39be36b8e6e9e4b)) (q (w 0x3c9e15f80f305ed 0x1d4794c1970405 0x1894315871c9e57 0x3bce36b8ef28e3b) (w 0x18a431285eb1c39 0x3cb602983f29c3b 0x1772610c6d71841 0x85c6e04f2f8bce))))) (q (q (q (q (w 0x176a6e0c6290c4e 0x18a431385dd00be 0x3cce03a8ea89e63 0x3cd615f81c905e9) (w 0x1ea238ec71d12f9 0x80279bc1050212 0x3ca44774f398392 0x2cee0c78b3a9e77)) (q (w 0x394279ec30b1209 0x3cfe3658e0f099e 0x2a7a7a0c63713b5 0x3d160798f438392) (w 0xc327a3c1c914a5 0x1b9a186c30b1b0e 0x14146b94d879b2a 0x3d262b987409b2b))) (q (q (w 0x2b227a5c6cf0e71 0x1b5c2f283130796 0x25f46ed88609593 0x25f46a789769e9b) (w 0x3d460cb88ee9e9f 0x3d4e17c86ad0eb5 0x77c1e58adb1209 0x25242ee85db0382)) (q (w 0x325e3138629192e 0x39ee2da8e7b0b65 0x1aba7aac2050b69 0x3243574f57899a) (w 0x3d6e1e385b89eb3 0x7aa7aec0f909e1 0x17e415c4f5f80b6 0x3d8611f82390be2)))) (q (q (q (w 0xaea7b1c1070255 0x1b1215dc423097a 0x3d96314862b0992 0x1a5a7b3c5450b11) (w 0x189c31284c10e9a 0x8e415b82b91ed3 0x5944414f6b847e 0x23bc1648f649edb)) (q (w 0x18a43138e289ecb 0x7f40cb8f649edf 0xfcc2778e1d12c6 0xf2c21e84e71d96) (w 0x1b3c2ee81c11e62 0x49a7b2c6270c52 0x18403a883d021a 0x25241f289390402))) (q (q (w 0x3cc40e081eb1eca 0x255c7b786cf0bba 0xa3c31486271ed6 0x220a798c23f11aa) (w 0xc5c79d4f6582b2 0xe9c26b82d11016 0x4340938061010e 0xadc46a828f116a)) (q (w 0x8e415c85e712c6 0x202e1f88f31047e 0x5dc4ab856b19d9 0x3cc4349880b107a) (w 0x1b5c11f82390572 0xb2418b82e89017 0x63c0cb88ef1e77 0x2bb458d4f6b83fa)))))) (q (q (q (q (q (w 0x2cd47b287a910c2 0x7a434a82b7087a 0x18a4313880b0bca 0x8fc11c82b90dae) (w 0x286441e46959e62 0x202c2f281c10d2a 0x235414786290c4e 0x1b5c7988f611272)) (q (w 0x202e0ae88828d2b 0x2bb616483171ae5 0x1c761a583590e39 0x1ab4277855719d9) (w 0x2bb4477871d05b6 0x3c5768f51107a 0x235421e83cb07e6 0x33b641e894912c6))) (q (q (w 0x33b42f281c11ed5 0x1b5c34a880b107a 0x235414786290c4e 0x179c4b18f610d26) (w 0x8fc11c82b91e62 0x18ac1c88f4a8d2b 0x1a4c34a82430c4e 0x8fc11c82b91e62)) (q (w 0x33b67b689568d2b 0x8fc4b189d10b69 0x274631486250486 0x308631486271841) (w 0x3cc61cc834b05d9 0x18ac367874106f6 0x814105828f0c4e 0x312c3ad42058d2a)))) (q (q (q (w 0x8145cb4f5181e6 0x2182102c6290c4e 0xd641ab897d1db2 0x18ac1cc834b1ecb) (w 0x3dbe14786251ed7 0x18ac1bd86cf0e81 0x3dbc4774f718c4e 0x8167b88ced040a)) (q (w 0x18ac1ac83571e99 0x23ba7a6c34b0c4a 0x37047b7cf4d05da 0x8141cc834b043a) (w 0x37067b8828f0d2a 0x1adc1728f6511dd 0xe641a58dc1042e 0x18943158205043a))) (q (q (w 0x3dc46768695051e 0x37060ae883c840b 0x3dc60868f659106 0x23bc1cc87310e39) (w 0x39bc18482c906f6 0x1c761028695051e 0x24147b9cbdf1105 0x87427786ad0e3a)) (q (w 0x13ec1e585570d2a 0xfc44a4805f040a 0x18a4313805f172e 0x8142b58cec8e3b) (w 0x3dde0bb89569eeb 0x10f438e8f7507e5 0x22d411c8ed48e3b 0x38a27bac6290486))))) (q (q (q (q (w 0x18a43138f75041e 0x3940954f758d2a 0x155c64b883d1a56 0x82c2ec820d1292) (w 0x241410283e50382 0x3dd438e8f611842 0x1c747b08b970d2a 0x81631486271eea)) (q (w 0xb9a105cbfd0575 0x220a15dc34b0642 0x1b4c48285d98706 0x3b6415a8f4e8d2b) (w 0x255c40b88610b82 0x5dc0b9816905f6 0xaec41e8f5101e6 0x274434a83990696))) (q (q (w 0x25b414786250c56 0x1b444a486b7040a 0x3c3238ec6d3120a 0x144437785630af2) (w 0x13cc27886af07ae 0xbe40e7875f099a 0x8c43cb85951242 0x1bbe30d87930fa6)) (q (w 0x1bbc08082f30e4d 0xb741be819d033e 0x248430d839905b6 0xafc6918bdf051e) (w 0x1bbe7a6820512da 0x16d40c78f4d05b5 0x23bc15f86ef12c6 0x1b4c4a489050e3a)))) (q (q (q (w 0x1bbe31486250da2 0xb6c15e82bf1e79 0xdec2da818f0426 0x18a43128f4d0732) (w 0x276a38ec6ef051e 0x15ac3a04bfd8702 0x255c610c6270c56 0xe641bd8f6d192f)) (q (w 0x3b66377828f1e9a 0x2d9c352814f09e1 0x155c4be888306b2 0x1d343a0874712ee) (w 0x189c315837b0e72 0x3c3614786251ed6 0x3cf61478f4d0731 0x3c3479e837b1e91))) (q (q (w 0x1c744b18ed91292 0x110421e86270c56 0x6b43d4471d8dde 0x10c407b87669db3) (w 0x113423887ad1dde 0x1a0c35286eb005e 0x2d9c646870b0d12 0x25dc4be862f18c2)) (q (w 0x220c2b9874d0e8e 0x18ac39c87410aae 0x186c220843d0c4e 0x2524377828f1242) (w 0x397c102896d0b2a 0xb24185461b851e 0x25f41d68c608f5b 0x12f46ce8977083e)))))))) (q (q (q (q (q (q (q (w 0x255c49c82b5012e 0xf2c1e88557102e 0x3d44747817302ee 0x189c15d8395107a) (w 0x8144b689d10b2a 0xaec15e8f728577 0x186c1a5892b120a 0x23bc4e886ef1292)) (q (w 0x94c2d242bb8e3a 0x59464b4253849e 0x90c11f88830722 0x3b64113461b85de) (w 0x43c18a82c9116e 0x241418a82c9061e 0x1c7447786ef0c36 0x3dc4187461b8576))) (q (q (w 0x176479848b78592 0x86c10a88b7120a 0x1c7447782bb0c36 0x231210ac28f0dde) (w 0x86e313862b0da2 0x20f215dc3590731 0x17663638b1102ee 0x30c230dc74b0dbd)) (q (w 0x3dda377c2c10586 0x8fc11c82b90eaa 0x22de0ca82028e3b 0x2316121823f0721) (w 0x33b2490c3d11ae9 0x85415b82b91ed2 0x1e210ac23f0472 0x4045c049d19df2)))) (q (q (q (w 0x7244904b8187b2 0x325e1ae88609863 0x20f26bac7870f2d 0x87c10e880b025e) (w 0x8e434982b9043f 0x852405c215047e 0x1a5439c421f843e 0x1a56313862b06f6)) (q (w 0x220c76cc0ff1325 0x1cf43698557120a 0x2524313862b0e72 0xbf40944eef8436) (w 0x13bc07284c90d8a 0x155c314862b09ea 0x18ac46286d30e6e 0x252477783d10c4e))) (q (q (w 0x3d94102896d0436 0x87c15c85fd1272 0x202c10a823f0472 0x218210dcf6d12ae) (w 0x275c441854502b2 0x8fc11c82b90c2a 0x3dba10fc6db040a 0x1a5414783990696)) (q (w 0x85410f8217043a 0x86c7b689571016 0x1b8c18f8dc0842b 0x1b1c39c88830722) (w 0x18ac405821512f2 0x856121823f0c4e 0xe4210bc0750405 0x8fc2b58c211ca6))))) (q (q (q (q (w 0x7ba10dc6d10486 0x22c2106c051041a 0x8760f781ed00be 0x7c2405c05f1c25) (w 0x30845d98edf060e 0x854102823f0ad6 0x3a1a462c4cf0da2 0x7c41fa8503021a)) (q (w 0x85421e823f1016 0x255c26786d1040a 0x83c7aa41f1918a 0x7047658920918b) (w 0x3086102896d042a 0x85431486251189 0x1d343698736918b 0x155c46282b903da))) (q (q (w 0x171c4b186a909de 0x189c31582391782 0xf4410a81c1047e 0x30844ab820512da) (w 0x7c649c81f11292 0x249c7b4874d043d 0x7c41028215041a 0x8fc11c82b9056e)) (q (w 0xf2c105421f99da 0x8340e08239177e 0x85410781f1047e 0x23144b1820512da) (w 0x1fc2105c21f03e3 0x87e32f820d8f3a 0xfd2105c20b19d9 0x19744ed48c580be)))) (q (q (q (w 0x7c42ec89569843 0x82c4bc8215041e 0x83e36386e483e3 0x1a4c739871d1079) (w 0x8e415c820b12f2 0x85411f81f103da 0x1b3436f45d9840a 0x85411f81f103da)) (q (w 0x17641058979040a 0x176618f86e283db 0x258c10e8bc11291 0x25b40f685fb16b6) (w 0x8e415c86770382 0x81410a823f03e2 0x17620f6c20b12f2 0x65c64641f18d9a))) (q (q (w 0x33fa105c62f040b 0xf4454d42158542 0x1d943c7421d8936 0xd645b346939cfe) (w 0x26143548e648e3b 0x25e63568984907b 0x2d6e0cc83b30b4d 0xbb4361871709bd)) (q (w 0x18cc31889da99db 0x2dd61d68b7499ff 0xe6202cc05907e9 0x35c6934dc18542) (w 0x63c2dc4d2781ba 0x3b2e293857e9c27 0xbd2777c2c105b5 0x3942784ef9858a)))))) (q (q (q (q (q (w 0xac06287ce9e1b 0x1f763b187dc9e63 0x3cf60c982990405 0x2efa251cc770945) (w 0x323263bc1cb07b2 0x16227a4cb3d03ea 0x71c3af44bd897a 0x18947354f4d8f2e)) (q (w 0x1bac28587049e9f 0x3a407887669eab 0x1bb41a887069ec3 0x3dae18a84f89ed3) (w 0x3dbe1ad829d0731 0x100a7b8c3d30ebd 0xa5c4ed4f75875e 0x1140218f529eef))) (q (q (w 0x63c7674f7981e6 0x3df63c9878a9ef7 0x18d438284490d01 0x11bc23984029eff) (w 0x3df67be81d29f03 0x1cda7c1cf7f13b5 0xd40974f858eae 0x3e2609e8f149f0f)) (q (w 0x3e2e20a840f0b75 0x205c3a684c11671 0x7bc150829f12ee 0x8fc03080510402) (w 0x23540e081ed0c4a 0x3d94095830f1673 0x2d4479b4f8d8da6 0xb247b283171f1a)))) (q (q (q (w 0x25b45e089389f1b 0xc3c73780990382 0x3cda7c7cf650256 0x2c2c4b18f8f1b4e) (w 0xc5c16486d31f1a 0x10542ee4f8d9eca 0xa7c79c896d1daa 0x189c11c8095102e)) (q (w 0x3d943148243116a 0x2cec4b1441580c2 0xf445e081ff080a 0x3cb42f2896d0392) (w 0x10f431384151272 0x18427386290c4a 0xde462681fe882b 0x137c4b685450392))) (q (q (w 0x105435a86b70d9e 0x90c11c80611672 0x23547c689051e9e 0x1c2a20acf65024e) (w 0x18bc2928545192e 0x10344b1897709ca 0x1741f98e1d0be2 0x10f431385e50bba)) (q (w 0x2b2c441443d8c52 0x139c21e896d0392 0xbe41ae8a58887b 0x14942a281c910c2) (w 0x1ad436784df12da 0x10540728f5f087a 0x3d3c4be823f11aa 0x8fe4ab8f8d120a))))) (q (q (q (q (w 0x2c7c0468bf50f51 0x8fc1908d71025e 0xa8472f423f9eca 0x1d34260869c882b) (w 0xa8414f8977102e 0x7b60f686250c4e 0x51409c80d309bd 0x5643a088610b06)) (q (w 0x7b41cc837b0d2a 0x110412186270c56 0x205a069c3591106 0x369c79b8eff02c2) (w 0x34c46a8f650636 0x220c7a7897d06ee 0x23bc12182390da6 0x241415f8f7281a7))) (q (q (w 0x8fc477895701a6 0x252410d8f6481a7 0x34e7b6895701a6 0x2f7a0f6ceab1da9) (w 0x157410dc0ff1342 0x8fe080875e8473 0x382121c37d0f2d 0x2e0221ec7590ee6)) (q (w 0x9dc2e24441839e 0x7d416d458384de 0x15fa312c39905fe 0x64c3cd46278936) (w 0x3c409046298f7e 0x12c100406380c6 0x1a1a315c3dd008a 0x1d9a34ac47708de)))) (q (q (q (w 0x1d1c61947a98202 0x1d9c1ec84f2902f 0x143c35748619ec2 0x22d631d87069107) (w 0x7fc101826903a9 0x23be02581fe91ab 0x25d2482c6ed0e0d 0xdc44e949398d02)) (q (w 0x255e0e48aca9293 0x258e0ff8ebf0401 0xb824b6c2a50d11 0xb824bbc19706ae) (w 0x2b224bec355033a 0xd6c45a4b3983d2 0x210c3a38dde916b 0x2cee4148835103e))) (q (q (w 0x28825c0c2c50f35 0xc5c5084a21862e 0x325e1a78904989b 0x17826d3c2a11881) (w 0x946504ddf83d2 0x9401582029943 0x210c18b890a9c3b 0x213c3a389f29d57)) (q (w 0x313275fc6f111fe 0x18843574eff8592 0x17c473a4f378c46 0x32ae65589609e9f) (w 0x1a027afc78b11a9 0xb827b2c46d08ea 0x1a127b6c19106aa 0x1a16149820104e6))))))) (q (q (q (q (q (q (w 0x179c33185991c51 0x3e3636983129ee7 0x3e3e14d82930f2d 0x16ea31fc4510c7d) (w 0x3bba7c8c6410bfa 0xe143cb4eef86a2 0x53419c4f9386fe 0x1c642dc4339829e)) (q (w 0xff61fe82029f2b 0xcde17a83370d5d 0x30ca7cbc6a70e09 0x241c32786d3140e) (w 0x1bc46ab871b1172 0x1d144ac4f9981a6 0x1144774f9b8e8e 0x11c02081fe91df))) (q (q (w 0x2472477c8ef09e6 0x3e762dc891d806e 0x3e7e0c581890615 0x3d2a7d0c0f909e5) (w 0x198c7974fa38cc6 0x1012797c6cf0b32 0x20ba7d2c3d300ce 0x4243f34fa78212)) (q (w 0x3eae35c85b29f53 0x311a7d6c5e70b65 0x16647d64c4781f2 0x91606982449f5b) (w 0x29ea534c0d314d1 0x34c5594a7b81a6 0x289e0698a269567 0x281a4ffc0d313fd)))) (q (q (q (w 0x34c5154a0781a6 0x2f0e0698bc29457 0x2fda5ddc0d31775 0x34c60c4bf781a6) (w 0x5606980149833 0x7a00dc0d30035 0x34c5f3401f81a6 0x33960698ce497cf)) (q (w 0x3442671c0d319c5 0x34c6874d1181a6 0x317e0698c5e9a1f 0x32121f3c0d307cd) (w 0x34c7484c8581a6 0x35460698d509d23 0x3a2a4fec0d313f9 0x34c7704e8b81a6))) (q (q (w 0x3c960698f249dc3 0x2a0a555c0d31555 0xb1419b40d381a6 0x2a0e12881a4866f) (w 0x40a7d3c1051f4d 0x20e27d7c005018a 0x544294fb19e5e 0x16ae2d588fe9f67)) (q (w 0x1e6a7dac2f303f9 0x2d043854fb78702 0x3c443294b41985a 0x32e47dcc72108ce) (w 0x7c3fa4fbb8296 0x7c3f34fbd802a 0x3ee67dc814a9f7f 0x3eee1b886f11f75))))) (q (q (q (q (w 0x5400f801b0fed 0x2d063178b409f83 0x3eca7e1c2bf1d39 0x1f627e2c01f0036) (w 0x30027e3c015003e 0x39fa7e4c6b70596 0x28401e4fcb9916 0x3f3e1ac870a9f9b)) (q (w 0x38da7e8c6a705b5 0x6c7df4e378bda 0x9241cc4fbf802a 0x1e6a7e9c2db1dfa) (w 0x1c227eac34d06aa 0x19a45154fd79fa2 0x3f6e1e984f29fb3 0x3f760c5818705d1))) (q (q (w 0x194a6fbc4c11bed 0x52c39080a3014a 0x3f8625480be9fbf 0x3f6a7f1c6590e79) (w 0x24c0974fdb8202 0x366e3058d9a9fcb 0x2eea7f3c1af1c6d 0x229c0d381ad1f4e)) (q (w 0x34ce5038d329fd3 0x3fae0c48a97061d 0xe3c5038ab313d1 0x3fb60b087fa93d3) (w 0x26e2626c1dd1899 0x27ba4dcc74714f6 0xac412249ef8212 0x1e0c0d14fef8556)))) (q (q (q (w 0x39fe2ca8e7e9fe3 0xbb435e81af1fbd 0x39fa7efc37105ce 0x120439b4e7f8f16) (w 0x2b3424285729fe7 0x281c0694ff59866 0x7c00d802081a7 0xaa453d4ff7802a)) (q (w 0x12d405280c10296 0x3fee515871e9ff3 0x2602626c2c91899 0xba27fec7470e9a) (w 0x3fa619082c91fd2 0x3c727d4cfa91215 0x3e6c6ab4f1d86aa 0x39ba7ffc6f112b2))) (q (q (w 0xac434c500185a2 0x3f1a34cc5f30cc6 0x6c7de4fc78036 0x400e13781d29f7b) (w 0x69c05586bd13a9 0xbb40a582e71fbe 0x77c6ec49d58a3a 0x401655982ea9fbf)) (q (w 0x21fa803c25105b5 0x19047d550099d02 0x9127d5cd570bfe 0x1124201500b84be) (w 0x310e62185e0a01b 0x1574443500f8bee 0x940168c2ea023 0x405631788f0a027)))))) (q (q (q (q (q (w 0x405e1738a2b0bad 0x24b280cc1ab1589 0x164280dc4ad0972 0x1d4c6ab501d8982) (w 0x19042ff85b4a03f 0x2b165628244a043 0x2b12811c3cb09ed 0x9ec5158dbf171a)) (q (w 0x1b9a562c2270456 0x1d9a5c6c6090eaa 0x261e4c384310882 0x36fe2da845f0ca9) (w 0x2acc17650258b6e 0x314c3298ce8a04f 0x6bc5068ac4a053 0x39163648e44958b))) (q (q (w 0x40ae32e81cd0b89 0x7a7a0c6351e81 0x1a0a816c5390a92 0x3672817c68908e2) (w 0x24b2818c66d0d9e 0x4082819c5670ada 0x1b1c73b50358b32 0x109423c83f69cef)) (q (w 0x2f3c11250378842 0x1d7c3ea4bcf8356 0x2cfc1d347d58ac6 0x2ff61be8bfc967f) (w 0x107272dc5ed1cb5 0x5fc0a550398906 0x40f630186e4a077 0x18f281fcc3b0afd)))) (q (q (q (w 0x1e043cd47dd8fba 0x37766ee8f928f03 0x2e32820c4b70b21 0x4141874b8d864e) (w 0x403e364900ea087 0x41161ec83d71e09 0x912823c1cf0f9d 0x68a824c2af0552)) (q (w 0xe043e74d759aea 0x154c7fc47cf86fa 0x3ede1be8fb68aa7 0x3bca4dcc54b1371) (w 0xe5c3444ff98cda 0x278618e89e0a097 0x413607883d91655 0x1c7a827c3271a95))) (q (q (w 0x63c2db505194f6 0x61c81088b8a0a7 0x24042fd8906a043 0x1ce42428c32a0ab) (w 0xd0c3624c338de2 0x302e6058cfa8687 0x2354101878d1f1d 0x416630086dea0af)) (q (w 0x24b282dc6650bc5 0x404278505d8a2a 0xf040dc85b6a0bf 0x418602d85e08783) (w 0x227c506c0991419 0x419633785dca0c7 0x1f7a81ac1af2069 0x419e00f80150036))))) (q (q (q (q (w 0x1a6282dc3e120b5 0x2aac83246998c92 0x29da832c6cf048a 0x19241224a778776) (w 0x3bc636b8ef0a0d3 0x1a5a6dac6651b69 0x37ac471466b8cd6 0x199c82e873aa0d7)) (q (w 0x19243238d51140e 0x1bc445d89cf0e3e 0x354282ec6d30e8a 0x5e403c506d8d16) (w 0x41c60b48858a0df 0x16d2839c00f0375 0x221a83ace7b04aa 0x19248365077921e))) (q (q (w 0x35f62f38d7ca0db 0x29ea83cc2650281 0x354283dcd510cde 0x19d4566507d8cde) (w 0x1c6c5ca8beaa0ff 0x2e413f82b8972b 0x1d947ea50818182 0x421622c8beaa107)) (q (w 0xdd283fcc3320fd 0x421438d50878676 0x42261ff8e48a10b 0x3e4a0c0c66f0301) (w 0x24661c183851232 0xb6a610c65b1841 0x19b44cc508b8322 0x423e0338200a11b)))) (q (q (q (w 0x27ba791c2c91e45 0x17c482d49ef8636 0x3ad618d8eb4a0b7 0x3aba488c7471221) (w 0x24c6fb4eaf8e9a 0x40860c690209bef 0x3c926dac5f11b69 0x144e84f258da6)) (q (w 0x40e002810293a3 0x41b27f5c18b1fd5 0xb247e446918d22 0x27a618a89e89f93) (w 0x33fa7a0c61d1e81 0xe7c8224cff8c3a 0x308630f8c20873f 0x275280bcfdd202d))) (q (q (w 0x25c2a949d586e2 0xb9c36184de8aa7 0x137a822c3710aa2 0x1d4437185430d6a) (w 0x42463a88df0a0db 0x3c12849c3190edd 0x682782c49700de 0x1bd483450959df6)) (q (w 0x41a653d871f0e46 0x425e193831d1055 0xc4a84cc37b1e69 0x108a358c6b10d7a) (w 0x3c14202509b8106 0x3f646a84f058806 0x330c3a288bb20ba 0x273c61b900a9fb3)))))))))) (q (q (q (q (q (q (q (w 0xc5c5d78bc305ca 0x836106866085cb 0xb925d7c19505bd 0x5dc40f42e58592) (w 0x72454a4c3782e2 0x7c00d8874a017 0x21c093505d802a 0x17a43368d3ca13b)) (q (w 0x1d3c700509f8b32 0x270636389c0a143 0x159c5f3801f1f65 0xa5c3ce4fb38ada) (w 0xfa41d350a3853a 0x165c34c8a06a14b 0x63442346998e8a 0x313c12246998d32))) (q (q (w 0x198c5cb48479456 0xeaa5cbc189031a 0x313e00d801f002a 0x376436082cf20c9) (w 0x33ca853c1df140e 0x57444350a98ace 0x42b60ae886ca157 0x25f4170819f123d)) (q (w 0x42be0b2886c92fb 0x2212858c7510dbd 0x57443e50b382ba 0x42de0ae886ea16b) (w 0x360285cc17711fd 0x1b7c2d9825f0e26 0x35526c0c3bd14a2 0x196434350bb877a)))) (q (q (q (w 0x42f66c582a10936 0x268a82bc8ef20ad 0xc3a5f4c6f117d2 0x2bd285fc18b0312) (w 0x91257ac2dd06f6 0x3c0441850c183ca 0x43163a3887aa187 0x1d9246ac19511a9)) (q (w 0x17ac52850c7832a 0x92434450c98b32 0x97c0df50cb84a2 0x1e920dfc2231e1e) (w 0x14ec66942318462 0x334e13e82448f4b 0x32560ef86d71929 0x3c3e29d854d1fed))) (q (q (w 0x1c7a866c17711cd 0x434637890cf995a 0x574869c17710f5 0x16640d88adca1ab) (w 0xeac1d38be2a1af 0x21ac131907aa1b3 0x1bc43a3871b108a 0x5a483dc54313a6)) (q (w 0x2fa483e50db82ba 0x43762a187471372 0x25f286dd0db21a9 0xe5416e50df872a) (w 0x364c1d989f0a1c3 0x3ae43e049f1833e 0x364e2788c030996 0x21c275cc4550791))))) (q (q (q (q (w 0x436e86d90e382ba 0x4374872c159103d 0x436c412882b1042 0x281c1678312a1cf) (w 0xd2c1cb8a62a1d3 0x43ae16082dc94c7 0x439c876ca2d1069 0xef403850dba1b6)) (q (w 0x133479b8792a1cf 0xccc0e98ee70f16 0x9bc0138f79049e 0x3c9c17c8ea91452) (w 0xbbc47b82bf13b2 0x2764653833381e6 0x3aa485b80f3057e 0x3c9a653d0db0b7a))) (q (q (w 0x2f7c43d4f798706 0x43c66f88930a1df 0x43ce15f8bdf1041 0x436a87ac3551451) (w 0x329c86dc82921e6 0xbe402584f4994f 0x5c440f50f78202 0x41462a89050a1f3)) (q (w 0x268a87dce2f10ed 0x15444fa84e517da 0x27de0cb89f697db 0xe9287ec29f0405) (w 0xf0c221801b003e 0xea427150ff878e 0x54671801f2203 0x2fb2881c4430036)))) (q (q (q (w 0x3b8c5f151058bda 0x102420383ad0796 0x441e1d68ee297c7 0xfc1e98c95080a) (w 0x2f8c24b84310ece 0x3a942024c9589ce 0x372c08d8dbc9d4b 0x3d7e3ae8f5ea213)) (q (w 0xeda885c15f1089 0x111c202510d8f56 0x65c0c88002a21f 0x1d447018bf0a223) (w 0x134422183a6a227 0xfa41df83b909a6 0x108c21284df07c2 0x6241d451158bea))) (q (q (w 0x1afc26985e11712 0x137c2728035081e 0x445636485f5222a 0x32aa889d0a12225) (w 0xf2c1fd8c951d02 0x155c27884f50996 0x2f8c24684911c5a 0x21ec2a883f91b96)) (q (w 0x43721fdd0c5220a 0x21ec36b84e71fd6 0x21141fd832f108a 0x37406d811f02ba) (w 0xfee8718ca701ae 0x218c4ac90dd120d 0x41ec43d4be39172 0x2f8c1fd80ed10e2)))))) (q (q (q (q (q (w 0x21121fdcca701b6 0xafc8884be382ba 0x3a9264ac2ef11ee 0x32547738fc307a6) (w 0x37408f839505b6 0xbe417788f701ae 0xe041be82bf01e6 0x19bc4dc4cab9e4e)) (q (w 0xdec1c18acd10d6 0x372e36787471e4e 0x15446e589551955 0x329c06d85bd17c6) (w 0x38bc5f843fb87f6 0x2154655c7470a86 0x38bc5f64dcb90b2 0x227c86e4ea58aa2))) (q (q (w 0x3fae3a38ea511f6 0x15445f4907d20a1 0x3fac527507b8de2 0x329c06d83fb1b96) (w 0x3a9460b8f269fd7 0x21ea752c2ef0e8e 0x431615f907d9a3a 0xfec6e58feb1d4a)) (q (w 0x3fda1fdcca701b6 0x36e448886470ace 0x216437886cf1cd6 0xafc68e4dcb8e8a) (w 0x41ec86288fe9d4b 0x110c4634feb914e 0x191c2b3801b2206 0x39ac6dc89110016)))) (q (q (q (w 0x15447f586f10d9e 0x1d1465380db1b96 0x221a1fdc17707f6 0x19b487f491182ca) (w 0x3fae68e88869b97 0x431642c88a720f5 0x1d0c88980db02ee 0x44168858858a1bb)) (q (w 0x442e43d8f7911fd 0x444621984370ae5 0x41445558019201d 0x362c6bc866f0652) (w 0x2fa46f885990bd2 0x1d0c2a8871f06d6 0x42845f54aab8de2 0x300488591111556))) (q (q (w 0x44142a8871f06d6 0x444c378874321ba 0x1b2465380db09ce 0x15347e243fb87f6) (w 0x329e1fd90b69557 0x2aaa6bcc3831d1d 0xd405c4aab8a76 0x132c27850dd8072)) (q (w 0x10f6002843ca20b 0x445e3af80fd1805 0x446621e802b05b5 0x63c0cb90c9106d) (w 0x3d762668f5ca237 0x19c27a80471529 0x1334278511d87a6 0x436a88fc43d1f5e))))) (q (q (q (q (w 0x44446004ca7994e 0x18b42468a74a1b7 0x221a890c71b0b22 0x121c2c4512382b2) (w 0xf1c7709103160e 0x134427283c50072 0xe44ce4b0789be 0xa8415288049dc3)) (q (w 0xc6c0829000a24b 0x449e15f8d1aa003 0x399a62ec10118b9 0x7c22183a9074a) (w 0x2f2425b801b002a 0x1d4c2a185911b62 0x44ae5228916a253 0x21ea896c8cd12a2))) (q (q (w 0x269c43d512f81fe 0x44ce15f8a4ca263 0x365635a86b71b29 0xef42fe8e571bad) (w 0x6f41754e578c82 0x44d635a86b70a0a 0x44de17082c318f5 0x44e629d84d109b9)) (q (w 0x44ee87b83891ef9 0xfca490ca471241 0x2e5c2f285f108fe 0x291e00c8189031a) (w 0x323289ec6a909dd 0x8e4443513f831e 0x23cc7ec89092283 0x450e26886c49fb3)))) (q (q (q (w 0x45160c5818d0886 0x6c60083a90685 0x45142b9801f002a 0x21f21a1cff50de2) (w 0x269c43f886d040a 0x240c4c288fa8ae7 0x23ac07f8b9e9803 0x30042b9906b10de)) (q (w 0x27d434e84c90c5a 0xcec1c88f1b04fa 0x1b7c2fd86070c12 0xdec85081f10d8e) (w 0x21b213eced70aae 0x300679a8573921e 0x300478dc23910fd 0x8144614c018c12))) (q (q (w 0x19dc60090551206 0x3b6446e4c018c12 0x3004835886f11d6 0x11ec13e8ce90c5a) (w 0xd0c3338ed70aae 0x2f242cd8ff506f6 0x1b7c85081f10bf6 0x342c363857509ce)) (q (w 0xd0e0b88f0e84fb 0x166c1ba833d0d89 0x14ec268800b17d2 0xcf637885971fea) (w 0xdd632482570d39 0xcf2600c357109d 0x14ec334871f20a2 0xcf63788ff5159a))))))) (w 0x1bac47b06e9 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,548888),(4,100617462030469),(5,139104396026076),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,6789194545579405975685),(44,1035941177416278159),(49,391835709247488007),(56,8560302670631463428232),(63,8560226109437932347527),(69,7674750854955835465861),(83,8117549289861448614021),(89,1648379043718479911),(104,100067639189659),(105,6789226072426266509462),(106,968373436022988947),(115,34088551653395),(119,14647012062339038109700),(129,16321605477540953080250372),(153,9224371956933029240979),(190,224307217989731),(191,138554573168781),(192,1044962122512392367),(193,136904097587350),(194,16980386007),(208,10773132750418941878276),(209,10773348923201055662084),(210,10773348927599370608644),(217,828761848849604741),(221,810742502202318980),(222,1026915284316102788),(223,586853704731351957705168593062),(232,262460819745340580137078677510),(233,10847144907794660253702),(234,10847144912193109417990),(245,819750800968704134),(246,4685796223562689899544287055110166),(247,1035923583082487942),(248,140754199961753),(258,486445391383273513),(259,1121523314164293729),(260,563012082607030308),(261,4612194981816908029993),(262,33551602663459632861003820),(263,16712007864),(266,508963386433019940),(267,328789163828871193),(269,51682885427231),(270,34155954870289455863111705),(271,33854018603818425759678508),(279,122601385639958),(280,32038858770779428822024222),(284,53332152868895),(287,119989097627488584571437060),(289,14610298722576773791788),(290,102266259734690),(293,68726255132717),(297,55531914371117),(309,247725470584791078),(312,30239925592079),(314,14765629641),(318,633901773859769341227519713367),(349,68723637919792),(361,837769598330101906),(370,9445872477062477136025),(383,34088551882790),(388,855785096552431766),(390,609136019573626447386241253544),(392,67708074096648892068585638),(409,30830818381368988665061396),(411,441397847418920998),(412,4501275802401721540631),(414,5192923330552536276816794561708194),(417,1139532215585308769),(418,1153058409375260853),(419,1108009767241474203),(425,68725651234845),(434,307041168527758110209454997532),(442,633901773564607948892409405613),(461,1121522214787014809),(463,262474421489161483201370275844),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(474,1459208065542299652),(475,1459221259950268420),(480,8560320698774204096645),(484,1026932878649892996),(487,508963389319012425),(493,12027664488512367419431),(494,12027736546106405347334),(499,65894390187793823386845316),(505,963883583378350214),(506,1035941177416278150),(507,1035945575865442438),(509,76473081297118850762317849),(510,2693544428271510560804),(522,105010944245801),(536,15053020595190753755202),(538,923326993851793540),(540,932334193106534532),(542,1033125766064871882756),(543,986377388634980484),(544,56630687752199),(545,119860593524899),(593,2271892347914856037619194541916176),(606,1013431976714641553),(611,594281344819589377503037358216),(618,14698602694),(636,9076653869361651949718),(637,122608969900183),(639,122060220711062),(642,14094508165),(654,846777897163497605),(655,140752589643931),(681,76472122161011960923267217),(697,756652569845473320),(705,56631426015279),(715,139104396042430),(717,15436906723),(725,8264988121267895533622),(728,1049450876786745509),(746,1153060609338491102),(747,9298019301845659697308),(748,1153058410314784921),(751,589329584920792348176835461254),(753,1071984270166769830),(781,136905708339425),(786,2287666511357753573417),(787,508960090515800137),(788,17614319690372888063741565640026431525),(789,98531217785703672605704233),(798,13429734148748914294828),(799,13429788191944442880044),(809,1080994217999302828),(810,1135039063399170220),(811,1135037413527748780),(815,1648379043718479918),(816,1648378493358686254),(821,77380144848956864553672879),(826,1080995317645164718),(834,4169450593401734242312),(840,9335137999114995163298),(841,2089330846582459044890558647549956),(842,62128782958640),(844,1139543212379529385),(856,1130507972356915350),(887,2150190453584401461496005454520324),(896,4612240016713468903485),(904,138004615635100),(910,563017031214735413),(915,17614360195764021198591594200123359236),(917,1157556511042060466),(926,140753462083774),(927,963869838073323654),(940,1751936540138848260),(941,391858252256043033),(942,1769950938648330244),(943,1787965337157812228),(944,8412679136658873753686),(945,1751958533056086060),(946,1823994134176776196),(947,1842008532686258180),(948,99516138307731),(951,16980582584),(952,3350793),(955,3318037),(956,3350805),(957,6825997952935096811548),(960,1301598570319036460),(962,3219749),(963,3252517),(966,3252519),(968,3350823),(969,1769972931565568044),(970,14352044320389790793794),(971,1783483730447679532),(972,14499618272979467206722),(973,1819512527466643500),(974,1842030525603495980),(976,463924642386993193),(978,1139547059999326328),(979,3350847),(980,123615875086332472095555588),(982,9076653869361651949734),(983,3252549),(984,3318085),(987,3252551),(988,3318087),(990,12876304794493026664514),(991,14942340130748496445506),(992,14610298737421724516418),(993,3187055),(994,3219821),(995,3318111),(999,262463237929061735117369688068),(1002,1947346557761733513609891366879236),(1003,136905372786914),(1004,756685010740740136),(1005,1026900988382969956),(1006,277331515939669825596911108140),(1007,900800198816596040),(1011,1134987379439861884),(1014,1080944183911415920),(1017,963850593599782998),(1018,819735405523927094),(1019,1035908187637710950),(1020,684627416702812184),(1024,116010826244260),(1025,657604719426961424),(1029,1108003719927357575),(1035,1139545960756265150),(1041,132506252443855),(1046,9187550532977523703905),(1047,1008886589873487968),(1054,495452590168531017),(1059,77380587498728999716487330),(1065,810728206269186100),(1072,1012666085185398941849200246788),(1076,1139548159443050557),(1082,80273342496798),(1089,441403896880578610),(1093,1040449724912705683),(1095,136903627759766),(1097,1153054010859307153),(1099,486444288650321940),(1101,139104395993250),(1102,490936345016475656),(1104,9224493560170953719986),(1106,1720413),(1108,15369691337),(1110,828755250437603461),(1112,118210789040263),(1114,68727664844845),(1115,238717171281231877),(1118,1121528810648707225),(1122,1035941177416278183),(1123,1139534414273069190),(1130,727939572700690847966047551493),(1136,1031448572636463213),(1143,391858250309730311),(1147,1491011),(1148,1031432077814243388),(1154,68726724984891),(1159,47832447229983),(1160,16643981409),(1161,486444289657053225),(1163,454900949786730537),(1164,32040297639329678275895302),(1165,138548934582325),(1166,98967322140813),(1167,2150098844208105591415719610859524),(1168,77380033961255912816058406),(1169,2150098844208105591415721020260358),(1171,1085493419378811016),(1172,1116972980930379896),(1173,103366375415977),(1174,1117012568181407864),(1180,1080924390957080656),(1188,1139534415548293277),(1195,463918594066292767),(1201,88255274414892394825711620),(1206,62129655382033),(1211,454892702174257172),(1212,463922444504735795),(1214,262473816140686350512724017158),(1218,463922444504809545),(1219,144296839352540226358780054595468219531268),(1220,95118830051482),(1221,75264709141079201391853767),(1222,108313439240333),(1223,118211594543302),(1224,463909248217432086),(1225,463922444504735766),(1226,1071984270166614182),(1227,72544293883936524698296489),(1228,140753462083795),(1229,1802459),(1230,990911775326224524),(1231,67624126308374),(1232,51682885394454),(1233,140754468831452),(1234,34088551882774),(1235,391847256133115935),(1236,122060220809366),(1237,1013430877135978650),(1238,30240126771225),(1239,139104932954332),(1240,8707854093673298853940),(1241,60480052568134),(1242,17181909176),(1243,277332120402534598015944507438),(1244,1139534412461129885),(1245,136904768676024),(1246,833250051756556328),(1247,1139534415548293293),(1248,16980582632),(1249,139104932913353),(1250,8264699857353216622664),(1251,8596867351469420511256),(1252,8707894651363880632489),(1253,15053034108739421585474),(1254,123709152665801),(1255,140754468831420),(1256,21761550277852453192908804),(1257,139103322210492),(1258,76473413518673761124294813),(1259,1153054010859290825),(1260,30240126828564),(1261,262470492037476332793191841836),(1262,140754200223928),(1263,1121523862712123545),(1264,140754199961769),(1265,103366442524819),(1266,1121531560635859113),(1267,7933005284632488460420),(1268,7047480494406002557085),(1269,1802455),(1270,855785096552530070),(1271,855784545856987271),(1272,454903698095767557),(1273,9445872513899069612189),(1274,16980263069),(1275,486444289120182313),(1276,9335097462319832539309),(1277,833250047327371304),(1278,75264155698215245596508328),(1279,105015844151461),(1280,13758963869),(1281,140754468380829),(1282,100616656593031),(1283,105015642783906),(1284,990899682778980516),(1285,139104932921528),(1286,8560194574892745908377),(1287,950360688727212182),(1288,828762948696850582),(1289,7268841412844082880644),(1290,1013431976714674377),(1291,1121531562716209305),(1292,328789163828887577),(1293,689133764974657566),(1294,7932928714643804045462),(1295,968375087236669593),(1296,1139511323186667673),(1297,1040445326731427912),(1298,29140413816852),(1299,76171182117838041390874820),(1300,32989040254996),(1301,1139514621721690274),(1302,10201341976),(1303,9076816019291618558130),(1304,83016819294246),(1305,110511187476625),(1306,12349284361),(1307,14362091606),(1308,115457110523964),(1309,15369650309),(1310,1121498015665127448),(1311,135254830145686),(1312,10200784920),(1313,10470227992),(1314,1802309),(1315,74357830308926942122524835),(1316,123151745278007),(1317,8117549280517546025106),(1318,454896551270432809),(1319,15033171993),(1320,1044961022799585444),(1321,454892702644117542),(1322,1605779),(1323,105007051849766),(1324,68725651243059),(1325,5608247095405817937944),(1326,90712930852902),(1327,75264709114030112413909144),(1328,108307264643142),(1329,9335178522157738754109),(1330,310770916827136005),(1331,563003286044147789),(1332,76171182117838041390874757),(1333,563012082606932016),(1334,508960089106333764),(1335,32989040255012),(1336,67627213692964),(1337,101167352160420),(1338,62129655382057),(1339,9335097462319832735945),(1340,7674768858908179153032),(1341,1139514621251829917),(1342,55529833930793),(1343,9224412492627606724791),(1344,8560226109437798129797),(1345,10773389486384832880644),(1346,616568495512473054213994610712),(1347,8855464076159572877366),(1348,9445818464106941382829),(1349,140754200363239),(1350,9445818464106941358256),(1351,9298244508218461790415),(1352,833265998501306502),(1353,138000387637410),(1354,62125158744072),(1355,117658684162199),(1356,4169401049959085973529),(1357,360328107062009881),(1358,7342313101425507639321),(1359,30240126844950),(1360,68727664943149),(1361,8855464086055177527368),(1362,328801260268757017),(1363,563017029805252677),(1364,846777897297813668),(1365,1139532215585505332),(1366,130300517498972),(1367,136901480063140),(1368,563009333827764284),(1369,851279847053607069),(1370,563012082607030325),(1371,1108016362968539231),(1372,1157562008733712484),(1373,141303955292272),(1374,508962286787174438),(1375,101167217918125),(1376,990895282651799685),(1377,1121499673590669476),(1378,76473118411300978417803400),(1379,30239120154649),(1380,4827785482278566801817606686490711),(1381,47832447107103),(1382,1153060609338491070),(1383,105007051751446),(1384,64684910555966184312061977),(1385,1153058409375146137),(1386,1121531562716225717),(1387,60480052420678),(1388,391851654179504150),(1389,391851654179504153),(1390,1044961022799282309),(1391,47833453846550),(1392,1135045107491635356),(1393,136901815623861),(1394,3726571094801937383449),(1395,7674638263315883761806),(1396,563000534983155732),(1397,562979093835128857),(1398,8412539555860442194052),(1399,4612100382582011830297),(1400,563003283292266521),(1401,562980193548083225),(1402,609122116668293273752850309140),(1403,8892267487367984693388),(1404,15369732229),(1405,1126035161940942995),(1406,98962556485657),(1407,810701265616691252),(1408,12080021533),(1409,810733701343641625),(1410,4868332964281059952613237246247048),(1411,8302025735048751358085),(1412,1008859098927800343),(1413,125906363785385),(1414,8560226109437798293637),(1415,30240126844959),(1416,1121531562716111001),(1417,16979828883),(1418,563017031214735452),(1419,563017031214342189),(1420,6494042135699504857224),(1421,7674552683927042113669),(1422,1135011022027194523),(1423,110513268007065),(1424,423386198426705951),(1425,1761476),(1426,12214607926),(1427,67626274054214),(1428,15033171997),(1429,495452589698629654),(1430,1121523316177813670),(1431,117657945956485),(1432,1076487317018214562),(1433,9076811512392852299974),(1434,118210789040275),(1435,135254360244374),(1436,4827785482278566801817604606115927),(1437,5608368697541545656344),(1438,60480052568102),(1439,609126650177158998776142250116),(1440,6789217039384729919580),(1441,990895283725705373),(1442,56630419439654),(1443,140750239948895),(1444,136904701452472),(1445,9150409303414520447096),(1446,495452588557656105),(1447,9076626847213796139143),(1448,828761849185116293),(1449,423386198426673174),(1450,67627347927110),(1451,1153045214430601417),(1452,1153060607928934601),(1453,454917443333464069),(1454,1153060609605869629),(1455,1153054010859307215),(1456,1153054010859249871),(1457,4990042272347147856988088550359193),(1458,110513267875973),(1459,563017031214735420),(1460,9076870067985174544455),(1461,9076838540034976899143),(1462,576949881706115761722038304918),(1463,9261373532570748764310),(1464,9076626847213795205143),(1465,14093983877),(1466,761925),(1467,14765072517),(1468,136904701681848),(1469,508946894630821896),(1470,508946894631018513),(1471,8523251547150365376687),(1472,14905446623357811671084),(1473,846777897163235461),(1474,101166278189191),(1475,8855401035659521876039),(1476,9076843046387410083975),(1477,9445804949457486725286),(1478,1121528813467279513),(1479,108307264643080),(1480,124806919266468),(1481,8781690634858913120422),(1482,77380587633869427754934492),(1483,132506722295971),(1484,123709488152726),(1485,360328106927792145),(1486,8523224525002509566087),(1487,463918595878494230),(1488,8301940153461154889864),(1489,1080963973643952151),(1490,495452589698654246),(1491,1153058410314768537),(1492,1135011021691650204),(1493,1031425481885761669),(1494,9076874545743393079471),(1495,238718270792957957),(1496,9076626847213997645974),(1497,123709488251030),(1498,117659959222405),(1499,131951059410985),(1500,508966136420106257),(1501,6789226077374270161046),(1502,990895283188768901),(1503,56631627399206),(1504,463926292795432998),(1505,77380587359119061139497122),(1506,8892371098750475092104),(1507,792725353370058887),(1508,2072795),(1509,16980386002),(1510,9076870068535266418886),(1511,70126147164342885991891080),(1512,8892371098750474584199),(1513,1135007172124975158),(1514,77380329338910101019656354),(1515,1135017067729715261),(1516,1135007169977704471),(1517,125355601207437),(1518,140754200363223),(1519,47832447205407),(1520,8560329705973257527462),(1521,10469212185),(1522,77380144857964065217847501),(1523,123710025072775),(1524,140754468700333),(1525,77380587633869427754893516),(1526,1153060608935755933),(1527,1153060608935755996),(1528,1153060608935756001),(1529,138001058799772),(1530,900821092691943571),(1531,6789226075725002719382),(1532,4612194980715517313041),(1533,563012082606874641),(1534,262470492037476332793527459884),(1535,8486403092793753395252),(1536,819740898182479925),(1537,119989355976491107170304004),(1538,122407650373614628820762655),(1539,8855256872091256266783),(1540,574464933503090080909326614660),(1541,40878608940755437874414784485063458950),(1542,98966516506685),(1543,522466313918402277334697787524),(1544,1153054010859290831),(1545,950367834143244420),(1546,120957151789188),(1547,109963377180735),(1548,8892371076209278525576),(1549,1085494515803168934),(1550,108309143920738),(1551,6752319063033396625460),(1552,279808000370424893023302664236),(1553,9187514494832574906515),(1554,14765670469),(1555,4612194980714644938793),(1556,4989928379747692025207719558480007),(1557,68916889132204192324452509),(1558,563009333827960868),(1559,508960089106317320),(1560,3800452665382795665449),(1561,1153060609338237118),(1562,91812442480676),(1563,10470228065),(1564,279253417023758361),(1565,123314603042287727034376258),(1566,495452590638030889),(1567,1153058960070008927),(1568,7584178224),(1569,609136625549358436973267959942),(1570,2515298598550835422096582739853378),(1571,47832917008403),(1572,9150589481488167305336),(1573,45633893752854),(1574,6752323575429251383431),(1575,124809201172684),(1576,7674777890300112208007),(1577,139104932700348),(1578,118211594543305),(1579,139102315454665),(1580,34155881006742070077235208),(1581,7674638254518985359493),(1582,391843407506776071),(1583,9335174018562809831586),(1584,563012082607079492),(1585,16912310332),(1586,1010196855527141268650463993922),(1587,8412706204991721275549),(1588,8389484636),(1589,68725651243067),(1590,1126030763626258622),(1591,508963389318750249),(1592,9150431836806961201304),(1593,90712461066248),(1594,486444287844851717),(1595,463926292795170823),(1596,127008492937417),(1597,2804229396311583113222),(1598,1139545961830138078),(1599,4899495977),(1600,7181475876),(1601,30239858483222),(1602,77379443638467942919012514),(1603,8389361723),(1604,68726255394893),(1605,56631425687559),(1606,59380540940324),(1607,463924644064911433),(1608,9445818460808339390640),(1609,59380540940356),(1610,17614035657403322253988199937570127876),(1611,8389492795),(1612,141304223629342),(1613,56631627014151),(1614,14765711556),(1615,108312969494662),(1616,22542538678277),(1617,1026940575633997924),(1618,76171551124778208997392574),(1619,1139537711398584407),(1620,91812442480648),(1621,139104328884425),(1622,139103052218396),(1623,1135030266031128732),(1624,69822882502617717389164677),(1625,8560320698774741164228),(1626,423386197419933721),(1627,995374690807808016),(1628,139104395952316),(1629,68915708509054978114166938),(1630,2271899778577775274351287710793772),(1631,9076883579334148505766),(1632,1819512527466668073),(1633,139104395632813),(1634,981902380337037398),(1635,1108016365452378302),(1636,15302459539),(1637,9150670546281123864696),(1638,115453620437000),(1639,454903699236519941),(1640,56631627382820),(1641,860289795288826018),(1642,463926292258414633),(1643,9150670547930928717944),(1644,125358420066436),(1645,923346238124040346),(1646,136905372795095),(1647,74357129229057802105979026),(1648,136905708413112),(1649,8412697195593711812805),(1650,1026940575902449864),(1651,125351036969015),(1652,139104932954300),(1653,9224480044422792798398),(1654,9482765965759652192420),(1655,138001058799780),(1656,9076798001593969074199),(1657,1080983771162443888),(1658,486444291670548557),(1659,14430052485),(1660,68726725247067),(1661,609136625549358428175966994566),(1662,1044949476249747589),(1663,279807395833728110513388732462),(1664,136904701305001),(1665,77380476935390587122335950),(1666,7674750867053080666247),(1667,8523395679379461947524),(1668,990904630581108881),(1669,140754468872397),(1670,563012082606932009),(1671,1139547607204798626),(1672,6789217068525882196125),(1673,16712081640),(1674,75566940595977358107132078),(1675,1108013616337707209),(1676,563005485335814217),(1677,30239925461014),(1678,30239925461017),(1679,1067478469435760772),(1680,8560081976655523119113),(1681,56628540227631),(1682,463901001544548359),(1683,144296838723706290810587421937615168020501),(1684,56631426162767),(1685,423386197419933718),(1686,1765472634030112814),(1687,1139547610023387289),(1688,1013422626637562001),(1689,609122116668419436122584981666),(1690,563017029805056045),(1691,9076883578784056942790),(1692,1080994217999040653),(1693,68725651431484),(1694,1121527164670107874),(1695,68727664902197),(1696,1076486768202145926),(1697,1076488417469587590),(1698,119859250946199),(1699,905331838540906661),(1700,16846127300),(1701,16711950520),(1702,1035950524204638342),(1703,563012083211083824),(1704,9445872507299181199522),(1705,122601385640006),(1706,16980385988),(1707,9445872513900143747292),(1708,5192923331761425261500518847054021),(1709,828761847507263621),(1710,563012082606833724),(1711,633900867054688160109261545606),(1712,563012082606833717),(1713,9076798001593969991833),(1714,101165338599557),(1715,136905372795064),(1716,63778253305456582278062212),(1717,1035950523265114246),(1718,1787970838340345860),(1719,1049447026616762533),(1720,12349284487),(1721,8412544059460740776068),(1722,262473513614020486333089488900),(1723,8892375604550803300525),(1724,423386197419876377),(1725,262470492037476336092465086468),(1726,1085497268072390820),(1727,1121526065091354820),(1728,626472924587516475052981297320),(1729,119687751809980541771923502),(1730,1080995317645303982),(1731,9445854463213723517081),(1732,508966138030923824),(1733,1121527164602982497),(1734,17614177713508382658974751463701684228),(1735,563012082741321796),(1736,139104932839614),(1737,18777495625972224684323762183325532164),(1738,9113718503640827076776),(1739,125908847050953),(1740,1035925232349929606),(1741,77380144848953015792959657),(1742,1139545961628704990),(1743,110512261243030),(1744,9224480049372071608498),(1745,563012082606710825),(1746,9187564047624830509190),(1747,7584178217),(1748,887312493034512518),(1749,5839020087),(1750,9445818456959444811977),(1751,14765596805),(1752,140752589652175),(1753,1085491220154384529),(1754,9076883578784056991945),(1755,1044962122311262409),(1756,1153058959735447774),(1757,123709958094929),(1758,5839020054),(1759,623994323909329235073576566948),(1760,62126568210473),(1761,1153052361591742654),(1762,1153054010859184318),(1763,1153060608667254995),(1764,463926291520200745),(1765,1076487319904272581),(1766,1040449725517054102),(1767,70126147096801536703266948),(1768,1031434826593312828),(1769,905324691513876630),(1770,9076838540037729075366),(1771,15369650377),(1772,8523251547150365376678),(1773,1139548160517439645),(1774,262473513798478917671705632772),(1775,74357498236005667501957255),(1776,1062977070777835684),(1777,1121531560635736217),(1778,1153045214564835473),(1779,1108003719927685270),(1780,1153058409979240617),(1781,16712081609),(1782,16980304077),(1783,16980304029),(1784,140754200355017),(1785,1720525),(1786,68723033915428),(1787,8892344046363163631756),(1788,127008023134415),(1789,463901001544704022),(1790,463901001746030623),(1791,131398552535110),(1792,140754200436967),(1793,140754200355045),(1794,15101173956),(1795,16712007905),(1796,135254830145734),(1797,1108007568553951367),(1798,1080994217999245484),(1799,136904097587335),(1800,1121531563320606945),(1801,1062975421309026341),(1802,71637304344289428509073540),(1803,6308945987),(1804,77380587629359780612243667),(1805,9445746396606627364932),(1806,26391030702085),(1807,1157564205609975989),(1808,139102650998985),(1809,8892375592454497796232),(1810,138003609215111),(1811,14027391043),(1812,1071984270166999238),(1813,15101214877),(1814,1153045214564843677),(1815,15369732297),(1816,1802387),(1817,3800484190580187258921),(1818,15369576595),(1819,1040457421158686884),(1820,139104328909025),(1821,10268885001),(1822,140754468610253),(1823,62129789542417),(1824,1135039063399170237),(1825,1108007568822427783),(1826,136904701313193),(1827,1153058408234393753),(1828,62129789599785),(1829,136905372655817),(1830,77380144848956864486310063),(1831,8560329696078257004680),(1832,609136020754357694537387278470),(1833,122060220588185),(1834,122610245058756),(1835,139104396026057),(1836,8892375602350102446216),(1837,69823915520293541906776200),(1838,463918595274121235),(1839,12818284592),(1840,9335174032860353724600),(1841,8560226109437798326425),(1842,495452590436966473),(1843,139103322128580),(1844,139104060448988),(1845,16980476129),(1846,139103321235523),(1847,8523224525002509721750),(1848,887310291930628229),(1849,136904768413849),(1850,1085495069048881318),(1851,136905372401833),(1852,69521499588933697965695072),(1853,71335183677961894102401192),(1854,71335183677961894706446504),(1855,118478530806414892184436742),(1856,1040457421293019305),(1857,4612235519709502054470),(1858,1179745),(1859,1245281),(1860,981897982155882520),(1861,1013429776953188487),(1862,423386197889835030),(1863,423386197889835033),(1864,77380587633858430155210914),(1865,8449626711987856973988),(1866,124809670926537),(1867,1008928926910300366),(1868,563000534513369133),(1869,131957436235919),(1870,391858251249369095),(1871,12027736547755672788998),(1872,495452590638293065),(1873,29140413874205),(1874,30240126787609),(1875,8116990778631300653126),(1876,391843405828882440),(1877,9297992278594801811480),(1878,1139534964633034930),(1879,132506252402833),(1880,136904298651829),(1881,10846928735012546469897),(1882,8560113501852780404871),(1883,262472306053458110236139733022),(1884,1026935627428962436),(1885,47832447107091),(1886,1648378493358686247),(1887,9334872255941459755036),(1888,118209849270419),(1889,463918595744276548),(1890,3800466176181677580310),(1891,563009333559263261),(1892,4612194980717128024093),(1893,563003286044237904),(1894,67706598095883976588689504),(1895,563012082606768164),(1896,563012082606833700),(1897,10470162529),(1898,69823804902881143901438114),(1899,139104932970718),(1901,62127776063527),(1902,1153045214430617801),(1903,122060220457095),(1904,8117549285463402102917),(1905,15235514564),(1906,136904567087273),(1907,252559716987521837668862312452),(1908,163424407381515613988601249796),(1909,17115798285296357108853676720672382980),(1910,1652857348336697348),(1911,68723436593188),(1912,71939646596753318401589398),(1913,1071983720276615337),(1914,55617081717386495296479377),(1915,8892402627796626940069),(1916,34088820334630),(1917,1319590975911280644),(1918,2028404386586195586886435954900998),(1919,824258248752439446),(1920,508967237542551600),(1921,1008926177124515936),(1922,153825243944818340661019213899207897399302),(1923,436896997912944708),(1924,495452587550883862),(1925,454892702778335252),(1926,83019436843090),(1927,1139532215585308700),(1928,130306893258909),(1929,9076622342514455814294),(1930,262472305979671133941301526556),(1931,8707908163811694452869),(1932,423386199232208969),(1933,1035883995898503223),(1934,55528894382125),(1935,8560329705974398263431),(1936,119687567288493311217205314),(1937,1031424932129742981),(1938,9224444015624163000482),(1939,391847256133115929),(1940,454892702644117512),(1941,3726571094802407170073),(1942,963883583378350217),(1943,132506655170726),(1944,2150098843603384418180325745795078),(1945,3210062261837581459476),(1946,463904850171043881),(1947,7181320242),(1948,463901001410486280),(1949,100617461989529),(1950,55528357437448),(1951,9187514498681872695496),(1952,309519165997544756919495245870),(1953,463901001746030614),(1954,3800421122591875735577),(1955,3800484172986658979881),(1956,4058770141607484596265),(1957,1153058959534121150),(1958,17613609726801645310645872814238875652),(1959,1085494517279801510),(1960,391851654649405465),(1961,3210048751038498021398),(1962,68726725271643),(1963,549493036447842323),(1964,549493033964576787),(1965,1062975421308764293),(1966,51682885427219),(1967,2068969203979667413389927084244996),(1968,15089828501747556081668),(1969,968375085223272584),(1970,62129655373895),(1971,123709957996701),(1972,68726724976693),(1973,9076653868811761819798),(1974,29140078370836),(1975,68727060545581),(1976,119989097659022580941733892),(1977,132506655170758),(1978,454907547997511750),(1979,2292174755704676234238832587186220),(1980,391843407708020761),(1981,743162665576996924),(1982,262474118076930293647676858374),(1983,563017031214809165),(1984,52232104517700),(1985,170161456479589615759885613378070143942700),(1986,623997346814250650898217566430),(1987,108314244620421),(1988,262472305979671133941301526549),(1989,8707894637619850805385),(1990,855784546461073558),(1991,14610330271413866733609),(1992,9335137994714801275044),(1993,1783483730783207455),(1994,76473007717346079250292900),(1995,68726725247027),(1996,77380587539283939437707318),(1997,141304223629408),(1998,71335072983970160288530573),(1999,1107989974287311011),(2000,391858252256043027),(2001,1153058959735447742),(2002,391853304319385607),(2003,8264965587876461969504),(2004,76167972019532010070442038),(2005,77380587593330983257538729),(2006,1085497268072390852),(2007,16321605477540953281576964),(2008,8892362059112338210840),(2009,1013432525396541492),(2010,2324537477657939705879),(2011,1819512527802261548),(2012,76473782543651419735949469),(2013,1139536064815734941),(2014,981897982156128310),(2015,1135026966690889852),(2016,1035947774888738918),(2017,391858251249393671),(2018,981897982156111924),(2019,981897982156013608),(2020,1153060607727411379),(2021,88859848212345678522023959),(2022,7231862353554427674757),(2023,68726725247029),(2024,67623992074276),(2025,2028404387190916764624879892971526),(2026,1819512527668027438),(2027,563000534983155748),(2028,76473708761119342641995828),(2029,391858252457369607),(2030,12349513891),(2031,8523251547150365376681),(2032,7637857366807611031688),(2033,140752388079727),(2034,101166412406929),(2035,1040457421158785193),(2036,8264965603270832889952),(2037,1116958681976946713),(2038,83572547641368),(2039,1085469776657326242),(2040,14315123785353289572356),(2041,9445859000900963131591),(2042,77380587615846232481251518),(2043,981897982155915292),(2044,1040457421896999081),(2045,77380587633858429484122274),(2046,141302344679536),(2047,9335083948771768139872),(2048,1040432130579177619),(2049,10847144917140509089798),(2050,6678523091085048430749),(2051,490925348289396781),(2052,8449500599101850173470),(2053,508963386433019912),(2054,418877101442646084),(2055,616563963369094323334083297414),(2056,1116958684795887703),(2057,508960089105932293),(2058,8855247872040303894580),(2059,7047484998006234005660),(2060,9335097462319832473769),(2061,9150598490336890331256),(2062,1153054010859290769),(2063,9335178533710396661980),(2064,1139536611148849264),(2065,896268008732377110),(2066,76171182117838041390612644),(2067,6789217066326187851933),(2068,9335174029560946065580),(2069,508963389318815791),(2070,1013431426018943123),(2071,62129655373872),(2072,1139537714419056847),(2073,1117016417612955768),(2074,9335137995816191828137),(2075,70126184003803232857030790),(2076,7674777890300112265352),(2077,9298240007367076315293),(2078,1121531562514907305),(2079,1010193228122421062065371955266),(2080,1153054010859290829),(2081,74355727132375418844422291),(2082,139100570427549),(2083,17614360195764928077432756408097587204),(2084,837766848812695697),(2085,62129655382077),(2086,495452589698260999),(2087,136904298537113),(2088,9445872513895646904477),(2089,1044961022799544357),(2091,18777495628445988958152673955387047944),(2092,1153058410315161801),(2093,1085494517682479270),(2094,119860593524766),(2095,423386199232012295),(2096,74357498236005667501695111),(2097,8560118005452340666440),(2098,70126220951326327857029282),(2099,981897982156275784),(2100,77380587593326032367927453),(2102,139104932864184),(2103,79792683087188193097859076),(2104,123155772080153),(2105,810742502202318983),(2106,71335183677961894102442152),(2107,1116958684124471349),(2108,1067456477390938266),(2109,9445872503450890420381),(2110,1008859096780521497),(2111,77380587615855029379383470),(2112,72543223797123918272233608),(2113,262463237855265752722788368388),(2114,77380587633869427754893521),(2115,860291444757594268),(2116,4169459596754308898825),(2117,270245118056177705),(2118,1153048513099751631),(2119,328789163828887559),(2120,1139547610426384585),(2121,139104932520117),(2122,163423802844818829279664062468),(2123,1121498023382663192),(2124,860244157368016937),(2125,8560226109437932413063),(2126,84122707042437),(2127,136904701681871),(2128,139104932995303),(2129,1842034377115516977),(2130,8523301094991194112132),(2131,70126220762173494240026786),(2132,8855450587906115731568),(2133,16643981337),(2134,11274616857),(2135,11275083816),(2136,1139547611433074913),(2137,16107044889),(2138,15301640217),(2139,12080021529),(2140,123157516566553),(2141,139103590686921),(2142,75264155698159163523276841),(2143,1107986675685154966),(2144,8523233532201361793186),(2145,60451899299897103981346840),(2146,77380587548292235720917020),(2147,122406174444912256321994758),(2148,127008962584740),(2149,62127776047141),(2150,123157382332441),(2151,9445872513896585347100),(2152,1153060605444472860),(2153,15032631321),(2154,1835033),(2155,1044962122512277637),(2156,574474000446768720772995268740),(2157,633901773749012334286785167542),(2158,936857034120347781),(2159,262473816140699861311606128646),(2160,34638173454356),(2161,12214255641),(2162,85772107767832),(2163,8560320698224447987848),(2164,74355837812836562566922390),(2165,32989308690452),(2166,15033630744),(2167,1008859098928046130),(2168,9445854489055131861064),(2169,684594975807545368),(2170,30240126902292),(2171,423386197420032007),(2172,85772108308504),(2173,125908845920286),(2174,22542404427784),(2175,125908712800453),(2176,8117450187029408170116),(2177,8412706209390170570952),(2178,51683154124822),(2179,15235514437),(2180,391853304252145685),(2181,8264961052936457592857),(2182,1747451636101980164),(2183,364833905914200072),(2184,123160269340877),(2185,139104932913377),(2186,1121523315573915849),(2187,982952804159415149939734495236),(2188,148568824826156048180530266118),(2189,69822882358438749249249304),(2190,4169387546856986583047),(2191,1906761920631698171574775615373316),(2192,77380587633861180879937577),(2193,16643981341),(2194,92368641335345),(2195,30240126787606),(2196,16980517089),(2197,990847447385677865),(2198,68917036850263168278560821),(2199,1008859098928046103),(2200,8264573738419023700021),(2201,454896551404675113),(2202,74659581981827854436237480),(2203,188188649182051792399852929030),(2204,16980336836),(2205,1182078346348020445500741730946190732085747743),(2206,54432134520902),(2207,90716957892709),(2208,1116958684795822135),(2209,1126035161941237938),(2210,1126035160598937763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b6607f80f31041 0x415611982370721 0x4402835d0872051 0x110c00f80150036) (w 0x1b8a880c64d21fe 0x181c36f5147864e 0x8145ae8a4ca293 0x1bcc87f4b5d857e)) (q (w 0x2e7a379cd571f56 0x72417c8d578d5a 0x264c85088389f57 0x15748a4883101fe) (w 0x452e3638ba71042 0x2e9c8a590931055 0xc946c350938d8e 0x452e11c88769b0f))) (q (q (w 0x22ba8a6c5fb1a25 0x424a8a7c18d0fae 0x117c272515182ee 0x7245678d90a2a7) (w 0x45568888bea959f 0xcf28abc20512a5 0x456645386d3140e 0x2fa48ac8a6f11fd)) (q (w 0x456e473819709ce 0x1b4c6a883750ba9 0x243c43d43758cce 0x457e2b38db8a2bb) (w 0xeb42d186ab21dd 0x354447f916189c6 0x18b44538cc30cd2 0x3fc74651639346)))) (q (q (q (w 0x45962ab837b10f6 0x458c35a8999159a 0x28ac3348d5111fe 0x36e28b1c8a71986) (w 0x38cc4a9859722ca 0x255c43d51678de2 0x1a5c2f8895322d3 0x3c0c8b38931094e)) (q (w 0x23fc8b1853b0e32 0x229c51586691aa2 0x17528b1ccc31a16 0x24c489a8acd22ca) (w 0x199c6a888ff22ce 0x23344a888a71986 0x342c65c853b1e06 0x32e64a888cd22c6))) (q (q (w 0x2f0244dc8bb1135 0x2dc61e884f516e2 0x23fa661c4cb1309 0x239c8ac9135a2ba) (w 0x26628b1cbe909ce 0x18b48b08e8d0aae 0x229c42386691346 0x23fc07f838317d2)) (q (w 0x25448b18fe910f6 0x458659488588cd3 0x19a633491638aa2 0x239c15f907d1069) (w 0x41f65f4915911fe 0x139c83e8a0320e1 0x1534781507d906a 0x393412251598a76))))) (q (q (q (q (w 0x1ae437a90191fde 0x440a37ac5ff0c82 0x191e5e489a30c8e 0x2caa379c6f50de5) (w 0x72456d46f5968e 0x266e2a1899a968f 0x2b6e0e483d115b5 0x1792726c1591109)) (q (w 0x19c40f38fef87de 0x440e32c8b2a8ce3 0x3f8a8b2c16910c5 0x3cc7a88b2b06f6) (w 0x45ae2528586a2cf 0x266c679cdb119e5 0xd2c8ad516d8a86 0x229c62f86f10e3e))) (q (q (w 0x239a6f4cde9119a 0x45be6c3915ba2ba 0x211c33791111dad 0x3eac4a98f2911ce) (w 0x45bc41a807501e6 0x2fa44a888a709ce 0x211e4ac88cd0542 0x317c41a8f2b11cd)) (q (w 0xa8442388ff03e2 0x25644a888a7119a 0x317e82a906a908f 0x1b1c6198ba703e2) (w 0x44462a890709e57 0x399a8b7cc331e05 0x243c43f51718d76 0x45d63488e6aa2e7)))) (q (q (q (w 0x191e2a18db10c8d 0x2f2a8bbc4c91309 0x399a70cc5431c32 0x150c87f91011b8e) (w 0x399e22183a89b8f 0x16445f5841722e1 0x40c220bc54316b2 0x8bc39d50318ada)) (q (w 0x3fc6ab8bde845f 0x459c2ab84f49aaf 0x32e4473510181e6 0x459e85788cc9973) (w 0x1fa40e28c8f0cbd 0x1d745e08ea1130a 0x1ab4063802d18f6 0x273c1a58a4d05c2))) (q (q (w 0x29f4646844f0c5a 0x16540cb8c771b92 0x21f2063c67722ce 0x31c4a88a7d82ca) (w 0x1c7c2a8885c818f 0x2344526834b06ae 0xd2c1ab90cea2e3 0x21f4378886d149a)) (q (w 0x273a867c2bf17be 0x13443168fc106ea 0xaf43558ead0b4a 0x22bc8b88903032e) (w 0x342c378859b11a2 0x15446a88c009f83 0xd2c4e7871f0c92 0x23bc3b246498de2)))))) (q (q (q (q (q (w 0xb04161802d1982 0x293448b82e10d5a 0x459c8b8c1971902 0xdec70b86490732) (w 0x165c3318a470aae 0x139c7e086cf1b72 0x165e06390cf0de2 0x41ec324c17110b5)) (q (w 0x2544455895f1202 0x31e06390cf0b2e 0x280c2cbc1711089 0x3f0611c8a4790de) (w 0x291a83dc23910f9 0x31e0638cb902ca 0x32e642e816b1071 0x35a2867c07321f9))) (q (q (w 0x36bc26f812709a6 0x45e60b28596a1fb 0x45ee063800b0aa2 0x31c33b91631ffd) (w 0xab412240c7a2f6 0x207c0b787fa855b 0x25948b888f09fff 0x2112492c2a1124a)) (q (w 0x59444251719406 0x5940b890d0a2f7 0x72475d843ca1a3 0x328415f8c5d1e8a) (w 0x10f27a2c1c91452 0xeac7ca517d9eba 0x6c00a90ff003e 0xae21d5c54d0a76)))) (q (q (q (w 0x13247864f9584ae 0x43dc86382da9e1b 0x431e7db8f5d057e 0x3c228bfc0c722f5) (w 0xafc8454f098392 0x1b4c43850c7a18e 0x18b43418659159a 0x32b415091819346)) (q (w 0xdec6208005218e 0x431e43782a10732 0x155c2bd8fe31c91 0x5c40b28177218e) (w 0xd2c150839906f6 0x21b40b8816522e2 0x8c2863d17f02ca 0x431c868517184ee))) (q (q (w 0x23fa868cb29218f 0x3d2c6a889531e8a 0xe64341837b0cb2 0x434442c8a0311ce) (w 0x229c4d18be90c5a 0x256415086f10696 0x458c86388cd018e 0x458c38f40c7a18e)) (q (w 0x31e86380c70de2 0x431e2ba8f458e8a 0x209a868c5511f75 0x3dc88b517f82ee) (w 0x1ef429940f79806 0x137c78690fc8f7b 0x4fc09e82e09807 0x293489b89169e1b))))) (q (q (q (q (w 0xb0452650fd832e 0x1bc1d98c2ea22f 0x3ee62a88fb8a26f 0x1ea670b8f5d0f51) (w 0x1d9c3d489a121ed 0x26ca3d4cf5d1c2e 0x245a8c1c65b07ae 0x249449d819707fa)) (q (w 0x4344601834b11e2 0x1bc443188b91f72 0x1abc2cf81fc87fb 0x1e443d4833503aa) (w 0x19843f487f10f26 0x13c4024913707a2 0xcd6319827709de 0x167e4248c0310a9))) (q (q (w 0x43f43d4c86f1f76 0x392453a8399066a 0x1241fe82a114c6 0x132c28784ef09e2) (w 0x46400286fd0f7a 0x15fc29281650de2 0xcd66d389748093 0x244c43190d111e1)) (q (w 0x11442268a750a1f 0x12619a857f0092 0x43f41a58fb90b3d 0x2af40cb82030086) (w 0x167e37887a90542 0x45ec24d8165195a 0x42bc0b890c70092 0x112c223850e8f53)))) (q (q (q (w 0x42bc02487a90932 0x24ea024d0c702e2 0x22e41fe8ea71806 0x13bc266876687fb) (w 0x167c23a911d226e 0x14cc3e883fd1c92 0x1bf40b2857f0a4a 0x10b42138119000a)) (q (w 0x218c26489f487fb 0xff4236849309de 0x42bc0b890c70092 0x33fc7ea91168093) (w 0xff653a8abd1db6 0xff442290d110dd 0x46400287bf110a 0xcd42ae85590ab6))) (q (q (w 0x31c02481710e8a 0x29d21fed0af0aea 0x15741fe88850c62 0x31c85780490e8a) (w 0x3a1c024857b0aea 0x17ac212404994fa 0x16ec2cc861687fb 0xeb4316818f0b72)) (q (w 0x1cc5cd86890406 0x16e2287c3f90546 0x3f2c27a459f8d7e 0x1ea64c283d10d52) (w 0x31a492c55d10ed 0x1d625cdc5751932 0x101c01484cd00ce 0xf3478387cb09de))))))) (q (q (q (q (q (q (w 0x2e6a299c7bd0a66 0x3ed41c547bd82ca 0x1e9c31f822d04a2 0x19843f487f10f8a) (w 0x132c13b84f1130a 0x298c2998399085a 0x15fc53a852508a2 0x59437e849b1e02)) (q (w 0xa840bb800502e2 0x10b40b290fa885b 0x42bc3de8da70de2 0x59465680490b3a) (w 0x185c73d442d82e2 0x1acc367837306e2 0x18b41bd87411bb6 0x29d453183990cb2))) (q (q (w 0x21b444282a11c92 0x155c1fc88450aa2 0x10b42bd87450de2 0x1b6c024816502e2) (w 0x43ea216c575018e 0x10b442285338aa2 0x1260b881650092 0x10b609f813d1451)) (q (w 0x28a231fc02b0879 0x44644be47a7a232 0x41a438f82670696 0x22040b888450aa2) (w 0x1bc4002886b10fa 0x43dc11c8f5d0232 0x1d147e08745057e 0x21c4369833c8f7b)))) (q (q (q (w 0x154483447c590d6 0x21c43e28845071e 0x5940b8874510d6 0x1ef42ba84e705aa) (w 0x5943a28a468f7b 0x21ac60147bd8f7a 0x21142a887c590ee 0x22123e5c16502e2)) (q (w 0xc6c4384a478472 0x300e0118d929737 0x10f264cc3cd1b25 0x1bc45314cada026) (w 0x33fe2bf85251452 0x21bc19089d51089 0x3a9c1e98cad19fe 0x15fc2928f5d0232))) (q (q (w 0x5940b888850936 0x1221e9c0490f7a 0x3946014b9b9736 0x2814800812510ea) (w 0x21c443e887f0126 0x4640028e851102 0x3a9c1e883cd1736 0x126c2bf85250092)) (q (w 0x1ef40b283d3110a 0x1d1434f43d38f96 0x32dc2578667056a 0x1bf400585511e1e) (w 0xf4c02481790bfe 0x32b467f47bd82e2 0xafc87b88850936 0x1ef40b28f5d0232))))) (q (q (q (q (w 0xc844ea47cb82e2 0x218c478855113ab 0xc842f68ac49737 0x1ff4426885d0126) (w 0x2b144ea886e958b 0x15fc2928ea707a2 0x5e43e58b9b0936 0x1240b887bd02ca)) (q (w 0x402443847cb87a6 0x149475383cb07a2 0x594442849b0afe 0xf4c02487cb0f7a) (w 0x26430284248f7b 0x215424687cb877a 0x275629285510afe 0x12d489c84a91fed))) (q (q (w 0x21543fe83bd0f96 0x5c44ea87c4958b 0x1241e987bd02ca 0x62477a880287a7) (w 0x740098019030e 0x1f160b288768f7b 0x25aa11fc0f9047d 0x24e24eac61f1d42)) (q (w 0x34b249cc61d0c3e 0x2f045cdc79904e6 0xeda4eac9d51d42 0x300e20384030052) (w 0x13b41e88ebd05f1 0x1ebc3f48c451806 0x15642ad8f210f32 0xdf43c944ed8936)))) (q (q (q (w 0x300c3d78f20988b 0xf447ba89d4995b 0x19dc3a28db910fe 0x7041124cb78de2) (w 0xfe42de8bc10c1e 0x311c080843c99ff 0x19bc3a0837b05ee 0x63c67f887f0d9e)) (q (w 0x28a416d82a90056 0x15447dc8a6314f6 0x5c474288450126 0x21f44358cb7110a) (w 0x46400280490db6 0x15742ac855b0aae 0xafc37883d30af6 0xc84822884499ff))) (q (q (w 0x33fc6c9c86f02e2 0x33fe02483d30aba 0x10f476dc4cd1f41 0x52a77ac3d10882) (w 0x4194229836b013e 0x16d480c83ad0c5a 0x21fc2cc85ed1c6e 0xb6c015818f1dea)) (q (w 0x22142768a631452 0x5c442285510016 0x12437e888110d6 0x15ec2ae8119000a) (w 0x167437883d30af2 0x1d7204fc2bf19fe 0xa403b876d1db6 0xf442208403080e)))))) (q (q (q (q (q (w 0x27c6c94453800a 0x27e1e9855d0092 0x2c12276c6b90bc9 0x3c9415486730516) (w 0x3ee4049837314f6 0x21ac65b8e85108a 0x142ba887110fa 0x5c437883f90232)) (q (w 0x15742ac855b0aae 0x6c47e646738af6 0x41443a876d878e 0xc6c5028093024a) (w 0x5c442288711d0a 0xf4c2ae80490ce6 0x12a4727409f813e 0x298e35f8a768ce7))) (q (q (w 0x2c4c83480ad10e9 0x12fc04580bf0aa2 0x3a144228099056a 0x1d140b8887710d6) (w 0xf4c024855d013e 0x1547f0801a8117 0x29ec1d284d10552 0x139409389f51b5e)) (q (w 0x154458985531f72 0x21ac74288450132 0x2b6378817110ee 0x22c05685331589) (w 0x1574024817102f2 0x1d9a024c09f07a6 0x1392045c0dd01ae 0x27e2a889f5132e)))) (q (q (q (w 0x1e9a056c2391041 0xef420f42a9857e 0x34cc51543d38c0a 0x1b4c164831506de) (w 0x1aa427485c286df 0x14ce18a904489d3 0x2822024c0491d0d 0x32342d1818f075a)) (q (w 0x154e2ca87210c5a 0x16a22d1c60514a1 0x20e22d4c0270052 0x429421047a7994e) (w 0x435c04c8e35077a 0x116422a85b29413 0x61c50444c38986 0x265c3624a09a192))) (q (q (w 0x1b3c83283690596 0x298c62b49978de2 0x108423c83f70036 0xef404c87cb2272) (w 0x29de00a83a894c7 0xdd41d5825b210d 0x2c4e78551067a 0x408432086d30e8a)) (q (w 0x6bc653400b8cee 0x20da19ed0c91412 0x209c41588391c66 0x44a47a243759062) (w 0x212c0ac886c8757 0x2b161e88aa49413 0xba470f8abf1a8d 0x264a582c2c9062e))))) (q (q (q (q (w 0x315e1cc814f02a6 0x3084265855f1309 0x18b453a8683092e 0xd2c1a683550e42) (w 0x245443d82a118ae 0x1244a989590de2 0xd5c62b887a996f 0xa8465b855110b2)) (q (w 0x239c024895312b2 0xeac02488cd1262 0x21ec0ae8834996f 0x2e7c0728eff19ff) (w 0x7041648ead0992 0x25447198bbf11fe 0x34ce4a983d10b36 0x21626a3cacb10f5))) (q (q (w 0x21ec5108d9382b2 0x20d48b488ff1443 0x1c4c2dd4ead8092 0x80c1d6818f09ca) (w 0x34cc7568075158a 0x256449882a1196e 0x1244a980c7119a 0x32de36d83ab0c2e)) (q (w 0x34ce65b83ab17e1 0x3ab60ae81691089 0x19346d8899b1f8d 0x45b276dc5431cd6) (w 0x4482787ce6b0c9a 0x150c7878f458de2 0xeac65b8d331db6 0x3b6e0ae88769a67)))) (q (q (q (w 0x34ca787c5431e89 0x3c3a65bccb70e8e 0x34ce468896f0e8e 0xeac0248e391199) (w 0x3a2c3a385909e8b 0x365c71a91390752 0x22346d78f45077a 0x32dc02488cd0a86)) (q (w 0x3dd685688269e8b 0x65c89688691919 0x1d7c6c1486992a2 0x3aec0fe8c93004e) (w 0x3ce48158337075a 0x39e427284c90392 0x239c58284df11fe 0x31dc2ca891510d2))) (q (q (w 0x25641508cb72306 0x1244a886f11e8a 0x43f219bc0c70756 0x37241ab8c8d089e) (w 0x5b44e84869832e 0x3ce475d81fd004e 0x239c58288ff0392 0xcdc2a8885910d2)) (q (w 0xfe44a88c770542 0x31c41a83ab12b2 0xcde0248cb71e8a 0x38ba434c6ab0b05) (w 0x12465b833722c6 0x2c160248a4e866f 0xeac5f88337866e 0x106a6c1c3370e8e)))))))) (q (q (q (q (q (q (q (w 0x448273cc42500a6 0x150c6cb86bb0a86 0x3d141de913919e6 0x1aec38d864d0756) (w 0xcdc2a18cb71b2e 0xcde19b87471b06 0x34ca38dc0510625 0x12419b89530756)) (q (w 0xeae0ae887e866f 0x19a2625cc4b173d 0x114a334c7450092 0x1248ae4cb78cfa) (w 0x239c501916099e7 0x364a699c04919e6 0x2f247fa838f20a2 0x139c37886d310f6))) (q (q (w 0x34cc02488ff114e 0x34ce7dc88589793 0x169c0c78ced05d1 0x239c1908e1f075a) (w 0x20d44a8859519e6 0x155c4c94ced8092 0xc243a080e51b07 0x9640df4e1f8da6)) (q (w 0x21642a88a7b0e42 0x281c1c7887b02b2 0x2f0432c81c11c3e 0x1b6c30789311d42) (w 0x1bc44a888a7066e 0xc6c58f41bf8092 0x23fc18d8fe9037e 0x20d43348bc919da)))) (q (q (q (w 0x34920dfc3370092 0x3edc3cb8765047e 0x44a471c466986fa 0x42520dfc1bf163f) (w 0x324c1cc8249005e 0x274c316834b191a 0x41f25e4c5431cd6 0x12408c87452222)) (q (w 0x129c259801499db 0x225454b8f8c9c3f 0x33b27a2c18b0312 0x333a676c1bf2252) (w 0x3743b24ccf80da 0x3c7416e8fb701ae 0x3e8622082bf072a 0x2cf44d983d91dd1))) (q (q (w 0x3ed606e90de9dd3 0x3eee16180d721c1 0xf647dd8fb51dd1 0xf662ca85831366) (w 0x154e2a883710aa5 0x160e1e88e5d0d25 0x36ac0df88811f41 0x154c8b246938706)) (q (w 0x1444357455391e2 0x3d741638f371d6e 0xed43d58759099a 0x324c1e88445005e) (w 0x18b48808beb191a 0x16540248e6b0e8e 0x460c2208dab0a86 0xe0c34986f10aa6))))) (q (q (q (q (w 0x144667681bf160a 0xf6432c8d5121c5 0xf640ae888087b3 0xcdc0f9874717d2) (w 0x14447a281bf0a86 0x6fc08c8b0506f6 0xdbc43843d989ce 0x5742a189d310de)) (q (w 0x139c08c837b1e8a 0x2c14736851107b2 0x2f21b7c1bf066e 0x21c43ff8d511d36) (w 0xa3c0ae817310d6 0x42141a58d390732 0x39ac3a389d317d2 0x3c9c1ecc5430de2))) (q (q (w 0xdbc0df8ced160a 0x11047368bc88a23 0xdbc28883d901ce 0x6fc19b81f3160a) (w 0x5a442d40e799da 0x6fc07390b486df 0x139c005913481cf 0x1bcc80f400b85aa)) (q (w 0x6fe33b90210a86 0x2922005c7450016 0x181453143d98092 0x55488187408a23) (w 0x3e4c3c687a90aae 0xdec1e88c57053a 0x1a2424b8c0482ab 0x376c3c6862d0f52)))) (q (q (q (w 0xd547ea88591f26 0x5541a5839306ae 0x23fc369887b070a 0x255400281f307b2) (w 0x44c20aac6f10092 0x1db441743938092 0x20440498125020a 0x56442c831b02c2)) (q (w 0x376a1ecc9ef10f6 0x21ec0ac885906e6 0x23fc1ec8a070c9e 0x144449881550726) (w 0x229c41a89590de2 0x39c024800b09ce 0x43fc6aa400b866e 0x1d1c6d881559336))) (q (q (w 0x2c07383938a86 0xf663518e648017 0x45820dfc753037d 0x20d44738321208a) (w 0xe4c02483370016 0x1afc2d1400b81ce 0xe5451445119b2e 0x11dc3ea45539e4e)) (q (w 0x2cac68e80dd0996 0x11046d5875b1326 0xf4407982bf0aa6 0x15b485445539cba) (w 0x39ac3a38f990c9a 0x1aac77e46938a86 0x4604732904d053a 0x21ac6a88a070cb2)))))) (q (q (q (q (q (w 0x2fa41a590e310e6 0x16742a1874713a6 0x154c349815d1cba 0x7cc58281bf0092) (w 0x44e476e8dc6837f 0x1d1c0ae8877077a 0x2c58281bf0a86 0x10120dfc0e7066e)) (q (w 0x1f4c3ae83b100da 0x187c23b85631d6e 0x2cac27a83830996 0x1104625875b11ee) (w 0x39741e882ef01e6 0x21142998ebe8763 0xec40ae886f02d2 0x252442a45338092))) (q (q (w 0x6bc85b455391c6 0x14cc0b485530a22 0x39c0df8b050a86 0x254a005c00b066e) (w 0x39e0058049163e 0x39c024839312a5 0xd5c69940e78016 0x65c15f82db0696)) (q (w 0xd920dfc04912a2 0x70c1cc825302b2 0x2b2c1c186ab058a 0x17c1f9425397be) (w 0x21ea19bc5db0bba 0xa844aa86fd04a6 0x1d1437881bf1f36 0x1244668951018e)))) (q (q (q (w 0xe643198918837f 0x21647dc834b13ee 0x80c021895502b2 0x254455e82a1032e) (w 0x239a129c6f110f6 0x6fc47f82531442 0x39c3a285bd106a 0x12446680c71f36)) (q (w 0x2ca20dfc049149e 0x1248ad42538092 0x54c64c84f486cb 0x3ee41a58399029e) (w 0x1244a88955122a 0x138c268899c8a67 0xa3c1108031193e 0x2346d789310a66))) (q (q (w 0x21ec502882f0046 0x77c80086991f36 0xd9447f90c50636 0x1bc412988590aa2) (w 0x39c6538049037e 0x1bc404f87208063 0x280c1b885510e8a 0x6fc018825310b2)) (q (w 0x2e5489480318092 0xc42a186f10e8e 0x27e0b4884e8063 0x77c18a86d70f59) (w 0xd9638a8e7c837f 0x176c56081e9074d 0x2ee432c88110bba 0xd94390862d0d06))))) (q (q (q (q (w 0x7b21b2c8a70b32 0xe640f28153029e 0xd2c1b98a7b06d6 0xdae062843c83db) (w 0x2b042ab8b39105d 0x196440886c30e82 0x1a0c5dc8a0709c6 0x1c84316864f0b5a)) (q (w 0x166457d8049114e 0x1bc407386cf0062 0xdcc0f6887a86e7 0x229c129885906ca) (w 0xa8467988ff15f6 0x233447380c71f36 0x1bc436780310b32 0x1248b180e70092))) (q (q (w 0x2ec408483a883db 0x1c3451586c515f6 0x3c8c36b82c9062e 0x229c2cc88ff0b56) (w 0x3af460287ee86cb 0x3fc1c18acb1d1a 0x1a0c24b849110f6 0x1bc46ed862d0d12)) (q (w 0xdc43a289590542 0x24542de825310b2 0x7b41b288cd12aa 0x39c01880c71262) (w 0x7b60248cff0092 0x33cc47f831b214d 0x1244538ca711ce 0xc42cc85ed2032)))) (q (q (q (w 0x265c2da425381ce 0x94c81a81af1fce 0x229c0f685ed2032 0x39c01885990092) (w 0x1241c980308093 0x7b60dc8f5a8093 0x209c129c1691095 0x38bc38980c686cb)) (q (w 0x16641de85b32176 0xc407385eb067a 0x65c75140318092 0x23245ae88e28093) (w 0x2442063c9351266 0xc44ad80e78062 0x25421b9c9c1067b 0x23321c9c9531c66))) (q (q (w 0x9f2299c74f04fa 0x14cc1c9827d8e9e 0x184c3a786f1018e 0x23fa063c3730c2a) (w 0x1d3c0f880c704fa 0x31e1b986150c26 0x210413ec15f110d 0xe4e866882886e7)) (q (w 0x233441a8adb1261 0x14ce0638e8712a6 0x18b44d1855121f1 0x5dc41b8197191a) (w 0x5dc41c4553a2fe 0x154e06385530b57 0x37a42d6c84717d5 0x20d40b488590aa2))))))) (q (q (q (q (q (q (w 0x154c4a8895b11fe 0x14cc06380310de2 0x5dc3a188408a67 0x154e29980c70062) (w 0x14cc2a9874312b5 0x5dc41845338062 0x14cc49880c70aa7 0x2c7c063c0c70726)) (q (w 0xb540188fd88727 0x14ce018839312b6 0x14cc6c390931069 0x5ac43245338726) (w 0xe4c501803112b6 0x45441c946338a66 0x14ce3198533149e 0xb94319ce331211))) (q (q (w 0xc446c89671176 0xb940b5884085cb 0x280c018895b10ca 0xd146c3837485cb) (w 0x13a21bac6130726 0x155c76b8b9f0cb2 0xf4446180f309ea 0x23fc54c890689d3)) (q (w 0xd141ba84e9168e 0xe4c299861305ca 0x1ad45b842e587a2 0xb9c01d871709c6) (w 0x259c576831705d2 0xc480882c90062 0x259c46c863306e6 0xc4172839312b6)))) (q (q (q (w 0x32e2172c2e50e86 0xc44b88d871406 0x1d0c172839312a6 0xb9601882e512e2) (w 0x24c401891511279 0x2b3c2ab8d2a86e7 0xd1447d81c901e6 0x361c41883730c26)) (q (w 0x24d4018893d0726 0x24f43a182e51192 0x2102172c03105ca 0x191c5f84373a156) (w 0xb96172874705ca 0xdd619e874f1c02 0x126c1508c59185d 0x329c5018c368727))) (q (q (w 0x1c7c1b490da89d3 0xb92299c6f117d6 0x444429944e989d2 0x13a445388351a1e) (w 0xcf436484e7194e 0x4562274c37505ca 0x43c42d685511e56 0x1bc419e82e506ea)) (q (w 0x16b61ba8bee8a67 0x16b42a88f2b0685 0xd0e19e83750a66 0xcf619e874309d2) (w 0xb943a88e0117e1 0x55c44342e5867a 0xcf21bac8651082 0xc444d44e997e2))))) (q (q (q (q (w 0x1d1c274833d05ca 0xd3416d433d867a 0x3b9c3c5819f0f26 0xbdc0808f1d03a6) (w 0x74e15f82ff188e 0x28fa274c56b09f9 0x126c49c45338ad6 0x17bc68945ad92ea)) (q (w 0x191e047812a8c67 0x1a4e310861f0b85 0x188c30e8d3f12f5 0x97c34886528d33) (w 0x2b0c6748c530b5e 0x24da1a2c3451786 0x188c69f45ad8b5a 0x187c2e245af8c3a))) (q (q (w 0x19945e646218c42 0x1a4667e83a48ca7 0x2132379c90f1111 0x1c4e192870d9602) (w 0x10f238ac1c31e99 0x143af87c10a52 0x1c4c48d8dc08e43 0x1d2c3a489588e27)) (q (w 0x1d2c46647138e26 0x21ea389c3270e26 0x1b7438983831c0e 0x1db63a588fe8e27) (w 0x2112389c31f0e26 0x56443147a982ca 0x56444447ad910a 0x56443e47d390ce)))) (q (q (q (w 0x211e08683128fab 0x11be694846f2279 0x37438a80ef05f1 0x482077c2bf01ae) (w 0x634362487381ca 0x5743ff489b8316 0x17c189491982e6 0x172e2e5859a9237)) (q (w 0x24e62da825d1cf5 0x16642f281892181 0x11e400d83f49293 0x274e2b48de4932f) (w 0x44a274c6d109d1 0x3edc1cc49ef801e 0x2816620897493ef 0x205e368856b102d))) (q (q (w 0x1b242cc85e90bb5 0x201c04a88e29443 0x29ee04a87fe94c7 0x3cba580c12f10ee) (w 0x137202fcf7300be 0x422a582d0ff0a82 0x1b0c6f94b2986be 0x2d1e8be911e9673)) (q (w 0x13f25b8c5270861 0x143a5d8c6df1b4a 0xd2c173450f893e 0x2f262f485b69787) (w 0x2f3637686eb1e81 0x2fae5958c3f09e9 0x89c75a808d21b1 0x2fbe800831b03be)))))) (q (q (q (q (q (w 0x30de2b8856f1f89 0x222c20d880b0d21 0x2392348c3e50daa 0x1d54700480b8062) (w 0x30fe1ac8a4c9117 0x9340fe4c4b857e 0x2e4a126c193191a 0x19525c9c18d0312)) (q (w 0x22ac2db85b50776 0x8d44e088bf1b46 0x344c45c818d030e 0x346c50d4c598c02) (w 0x4c030812b01ca 0x2de43fb81c90402 0x746d182a11156 0x1fde15f80190026))) (q (q (w 0xe6464cc38310d5 0xa943de4cb986b2 0x223465c87bd851e 0x338445c84e70fee) (w 0x214c50f87f5117e 0x74365876f1fba 0x40923fbc0190026 0x1bf46d188ab0bd2)) (q (w 0x22e40c68187046a 0x1bc4267889a943f 0x453c50f8cb9917e 0xc9c3ec86cb115e) (w 0x643fb832510a6 0x21d2670c01d0026 0x1fd467081c9161e 0xc9418f87d910a6)))) (q (q (q (w 0x4c00e87f7064e 0xc9417447f78032 0x26d2670c1870316 0x38cc3ef4ced8e92) (w 0xc7c3ec87f52292 0x1b1c3a48ced064e 0x4c00c87f71146 0x33ce45d914f003a)) (q (w 0x22ec679914d1155 0x338479a885299e7 0x64009801d1176 0x1b1c3a1907e9a67) (w 0x172432c89209a73 0x14ac382492187a2 0x15640378f41130e 0x1aa44538985152a))) (q (q (w 0x171c3a5865b0d46 0xf444908ebb0b92 0x368c4558c590fbe 0xe041be8d39117e) (w 0x8ec0e48d3306f6 0x33cc45c88b31132 0x214c3fb88a30b7a 0x7441288bb19c2)) (q (w 0x451a4c3c0190026 0x326415d88bf0e86 0x261c44683270f7a 0x33cc45c8ce110a6) (w 0x6400e88250d8e 0x1dba3dec8bb0026 0x18348314987863e 0xe6c3ed8da3111a))))) (q (q (q (q (w 0x229c2ae8993113e 0x261c45f85d90e96 0xc7c85f887501ca 0x228c36387bd0fea) (w 0x22ec67088530fee 0x22e400e80130032 0x28322ecc82519e6 0x6480783270bee)) (q (w 0x27023dec18d0312 0x22fc4e182e50bd2 0x22bc3de87d9143e 0x33844298cf30bb2) (w 0x209445d87f71146 0x176600c8013003a 0x37cc29a90ff0791 0x133c00984df09c2))) (q (q (w 0xa3c690888c8f7b 0x126c7808e49080e 0x229a3fbc189030e 0x4c3ef87f70f7a) (w 0x2e5c45c801d0032 0x17741e583eb0cb2 0x6340c486d50bc2 0x6462147bd915e)) (q (w 0x1ef4367818d0312 0xbac44847bd915e 0x61c0c5834b06b2 0x13cc0a8886a8fef) (w 0xc445f8d3b09de 0x22bc36785e50796 0x13ba44fc189031a 0x403245dc4cb0a16)))) (q (q (q (w 0x92c7bb4a0d889a 0x17b42f987db1172 0x4c00e8cc1111a 0x22cc44c87bf0032) (w 0x18bc33f8c028497 0x15e42be8ea68cff 0x1fb434e874d114e 0x92c482862d0cfe)) (q (w 0x14943fb8399051e 0x226450687c10f5e 0x1b3c2f283cb1176 0x22fc0c4818d115e) (w 0x4c00e80190062 0xdfc43547af9166 0x54c0a784f4943f 0x11e444f87af10ea))) (q (q (w 0x62436785e50796 0x22fc3fb88af031a 0x4c00e80190062 0x743de87df08d6) (w 0x17923d7c0190026 0x228c3d783f30d9e 0x64457818d0312 0x1bdc6f984428f5f)) (q (w 0x394c68a489f899e 0x227c0b288a70ad6 0x4c120823b10ea 0x2e4c1f58019003a) (w 0x1ebe45787af0daa 0x22aa44fc56b1c11 0x1a04446862f0bda 0x229c24d8c599c92))))))))) (q (q (q (q (q (q (q (q (w 0x1964331889f1172 0x4c3ef8cb90b9a 0x173400c8d43003a 0x227e45787bd0f5e) (w 0x43fc1e186f72289 0xa84341862d0b72 0x4c00e85ed0fb2 0x32660c681870032)) (q (w 0x1a0c48286eb0495 0x32643ed862f16ce 0x22e462c84970922 0x4c00e86630cda) (w 0x1fdc2e686590032 0x227c4518031117e 0x743ef87bd0f5e 0x92e45780190026))) (q (q (w 0x1f642e6c2a11a9d 0x17c42fc87db1172 0x64009801d0bd6 0x1234731888c8f5f) (w 0x1a0c34083ad0542 0x1fb23dec62f1562 0x43243ed87bd172e 0x4c00e87af0fee)) (q (w 0x92c45781870032 0xe4440b88a68f5f 0x90411d82ef02ca 0x7400980310fe6) (w 0x1cd427f423b8032 0x8ec3fa8847021a 0x1fcc0c4818b10d6 0x64009801d0062)))) (q (q (q (w 0xc43f986d507ca 0x7432c87af117e 0x92c45780190026 0x1ebe1f28b928477) (w 0x1ef627285250e15 0x1f6c45c87f70c5e 0x17942f585f1081a 0xc445f86cf0bba)) (q (w 0x92c11d87af1146 0x740c68189115e 0x229a11dc0190026 0x3aec411839f0a4e) (w 0x1aec0e491450b8e 0x2bb426f87f50d6a 0x1f640cc81971122 0x2d9c2d387ed0c16))) (q (q (w 0x1f6c1d683b90b2a 0x11442928e2f09ca 0x4c00e87070e12 0x21aa125c8b30032) (w 0xba418b87f517be 0x7400c81870316 0x2dd4385439f8026 0x182c45c862f1ac2)) (q (w 0x37443ed8a4d111a 0x92c353839f10a6 0x22fc11d81870fee 0x64009801d0062) (w 0xe7c52688528497 0x14943ec87090d4e 0x139c81b84e50132 0x61c52887db0fee))))) (q (q (q (q (w 0x22fc11d85bd031a 0x4c00e80190062 0x229c2a2814a8f5f 0x26340b681791092) (w 0x26411282b51006 0x214c1bb8a4d111a 0x9040c48235073e 0x324c31787ed0fee)) (q (w 0x22fc11d87af075a 0x61c52887db0062 0x64009801d031a 0x1fd418d90628483) (w 0x740cb82bf111a 0x229a1bbc0190026 0xb1c411876716e2 0x451463b819919aa))) (q (q (w 0x1ad435d87d90fea 0xba426f8321062e 0x1c2429283771122 0x18e43f682410d4e) (w 0xee464985a70c5e 0x1f6c2ca87af075a 0x61c0c58a510fee 0x8ec4598899031a)) (q (w 0x4c00e8031117e 0x90612583f90032 0x92e0c681870b69 0x1840fc82251119) (w 0xa3c34d848d080e 0x264a1bbc189030e 0x197c1c58c8f05e6 0x1e743c987f10f46)))) (q (q (q (w 0xddc62b8399143e 0x18b4317863b0fda 0x16543fb83d11166 0x3a845e082730cb2) (w 0x7400c8031117e 0x8fc7e543778026 0x276c3e0878f0326 0x2e7c27784770f7e)) (q (w 0x16941d986a50dd6 0xddc6498707120a 0x3a845e08d1904e6 0xf4445988990b2a) (w 0xdde01888bf0fee 0x19dc7328b9b0b8d 0x1a8c3758a0d1a52 0x1c1c38584030caa))) (q (q (w 0x16dc31683ad0786 0x8d41bb88ab0496 0x22cc44c818d030e 0xc445f87f707a2) (w 0x19f462b8eb6846b 0x1eac32f8c030936 0x11dc3df87950fde 0x39942e384ef04e6)) (q (w 0x1a8c35286eb141a 0x22cc44c87070e16 0x92e01888bf07a2 0x1f640fc8c5710d5) (w 0x8d433c87ed0bfe 0x16e41d684050806 0x61c3fb824b0c5a 0x8ec1e888ab031a)))))) (q (q (q (q (q (w 0x9043ef8031117e 0x6400988250bb2 0x162445341f9803a 0x13bc29285770aae) (w 0x170c35186a90e12 0x16e41d68403091a 0x61c3fb824b0c5a 0xc445f88ab031a)) (q (w 0x15dc251437787a2 0x1c2427780731176 0x17fc35186a90fb2 0x19e40fc87ed0b8e) (w 0x1014225846f06ee 0x18b42dc83ad0806 0x6340c388ab0496 0x1fdc1e888b31132))) (q (q (w 0x1f7c11a8031117e 0x742ec823b0482 0x63641280190026 0x7e638488bb13a9) (w 0x7e42de86eb13a9 0xf442de889908de 0x22fc2ca8d190fee 0xc8417441f98062)) (q (w 0x1e6a0c3c1870316 0x16840ce8765120a 0xa477a8a6f01b2 0x61c429897d0806) (w 0x7e420380430c2a 0x1b6c2ce860f0cee 0x22cc1e882350b7a 0x2f0413988990fee)))) (q (q (q (w 0x9043ef818d1d42 0xc445f88250476 0x176400c8013003a 0x13cc266875c8317) (w 0x62c7598eeb0f16 0x10c0c3885312fa 0x7e420384030052 0x183c13981f30cee)) (q (w 0x16547508bc10c2a 0x1fdc11a818d0b3a 0x22fc12087df07a2 0x7445988990062) (w 0x16f436d80190026 0x61e2ec88250476 0x4347298d6b0a05 0x1ef20c5c4cf0db2))) (q (q (w 0x33620c6c3ad0b42 0x1b4444d41f9899e 0x137c29287090dd2 0x21aa11ac4cf0fee) (w 0x22fc6f7802102b2 0x6400e8013046a 0x64009801d0fe6 0x8ee2a48a14846b)) (q (w 0xcaa120c79f054d 0x8d2125c1291b3e 0x54c2bf4187830e 0xdde23c83f4846b) (w 0xe4a1c5c54116ad 0x2e3c64e439f80ea 0xf6c2e144a3823e 0x149c67c43db8b8a))))) (q (q (q (q (w 0x176647087048b43 0x1392307c34b0e15 0x17a4703467d8a8a 0x1e8e3748b668f1f) (w 0x740c3815d10e9 0x162a009c0190026 0x27aa3d7c5650a6a 0x14d422147bd8a8a)) (q (w 0x1b2c27e44438a82 0xe9c36884fc8fb3 0x1f7e2b580130752 0x4c1d483a70a05) (w 0x5947448a1b0da2 0x10fc3ef8f0302ee 0x139c00984350872 0x1fb63a18bdc8fbf))) (q (q (w 0x33ea3fbc56b0fb1 0x180451348038bea 0xea41d284e0908f 0x18bc44b48498026) (w 0xd7c0ce8fd09133 0x1b24401489b962e 0x227e1918e449007 0x16e4455c25b1685)) (q (w 0x17dc58848af9e22 0x1dba459c6c9194e 0xd8457748b9864e 0x176c0ef861891c3) (w 0x3d54277497d8bca 0x15642bf4a158996 0x1a942794a1f8936 0x1b14290801e95df)))) (q (q (q (w 0x39025a1c59907d6 0x7b463885b70bce 0x166458583c70372 0xb8c38885b896af) (w 0x1da4269834685c7 0x1c4637b9142868f 0x2dd618a81dd0441 0x106c5c9ccb3144d)) (q (w 0x2e6e0848c4c972f 0x313608281090fe5 0x315e043807b0fe5 0x3166040808d0fe5) (w 0x21223aec0d70eb9 0x3a2c00f8c99802a 0x16442b38cb38962 0x32e63a5858b1b62))) (q (q (w 0x1382670c35d0e15 0xbb42d8cdf30b62 0x296652c8a4c99e7 0x1b7a5f8ce1917e1) (w 0x1ad435d845f1ab2 0x345626f84e51346 0x160e03680650b05 0xb82690c3cd0f7d)) (q (w 0x1392699c0db06c2 0xef46e74d398076 0xd645374d519bae 0x35ae019812e9ab3) (w 0x13d26c3c2a10575 0xec2704d9f8ab6 0x15044cb403b899e 0x265e2c5858f0a6a))))))) (q (q (q (q (q (q (w 0x140c28a847f21fd 0x369636a84cf1a0e 0x1b542ed848509f9 0x37468308cfa9b8f) (w 0x37962a7853d0029 0x2cce36a83eb1665 0x34e42a085350029 0x398e29a84de9bd3)) (q (w 0x171c4d98273043d 0x1504820421f8b2a 0x39f61bd89a49cdb 0x50274dc59917c1) (w 0x146c09c4eb38196 0x1c5275fc14b1d6b 0x3bb432f4edd86a2 0xd8c31b870a9dd3))) (q (q (w 0x3bae2ab8f6686c7 0x2c760a18b1d0295 0x1840fb8a31024d 0x3bb622383b69463) (w 0x137a5e4c5991791 0x1a8c3804ef58a7a 0x3cae18f81288e03 0x1664363898b1441)) (q (w 0x23c1fe83f69317 0x352c4ae43fd801e 0x3e1c2704a218ede 0x3d162ba8a209e6f) (w 0x4bc26f80351825 0x304e2a2867d1ae2 0x106406685b105d1 0x4a46b8812f074a)))) (q (q (q (w 0x35c41d4441989c2 0x3cda20cc41909a6 0x106620c8d6b1002 0x32426b5c0b11635) (w 0x173c5cc4c918e9a 0x15ac39d87370606 0x350c181873c9733 0x1aec7128bb30fee)) (q (w 0x1d2c3668df11732 0x1c2a5cccd4b0ad6 0x14942a48f37981a 0x3f1447485870c5e) (w 0x1204300841111e2 0xc0c39e8d431762 0x1bc45d987f711ea 0x1b3435d8e250dee))) (q (q (w 0x10466a5856b0e96 0x104439d83030305 0x15ac3a586cd1a96 0x2bfc47344119c0e) (w 0x1a3c48e84690a82 0x13bc2dc85b30bfe 0x23a435485930c86 0x1a3e32c8ea11cca)) (q (w 0x2bfe32185ff0d41 0x2ec65ff89b311d1 0x1a7432c8d9b15fe 0x1a3a57fc8eb096e) (w 0x238c5ff861521fe 0x198c47584370866 0x17ec5d846158db6 0x23ac35086590c0e))))) (q (q (q (q (w 0x1a3e25b869d0cc6 0x2bfc30a854113ad 0x198c350868f11e6 0x140a30ac4b70d3a) (w 0x10ec2aa468f820e 0xf7c00a4aff8866 0xf0c70243df87ce 0x2ec62a2859087cf)) (q (w 0x366e25c84ad1f89 0x340a569c60315a5 0x1aec4cc8d4307da 0x3942b5850109fe) (w 0xe0c56582fb11ca 0x237456988c10392 0x17ec70188eb03e2 0x381c43786c70c02))) (q (q (w 0x152405343ed8e96 0x113478a40a7886e 0xa2e14580b095a7 0x3822702c74b2119) (w 0x366c2c84f4d8d96 0x3dde0b088069eb7 0x3f142a0874b1eb6 0x3d6e2b3856d10de)) (q (w 0x21327c3c5411f89 0x3e6e4038f9982da 0x3cda7d0c5430b15 0x18bc2c585250a8a) (w 0xfb44748fa111ea 0x214a1f6c8f11eb6 0x3ddc4374fa1820e 0xfb67ad83ed1126)))) (q (q (q (w 0xfb27adc10b1f41 0x59443743ed8e96 0xfb47dac8e71f43 0x3eee0bc88069f73) (w 0x2c6a7e0c4831635 0x3f3604784a92072 0x30ca7e8c76f11e9 0x153429d8fc518be)) (q (w 0x1b1c3a18d1517da 0x19dc7e8831f0b3a 0x37ac4784bed91ea 0xfb419380c717da) (w 0x31e47a859d0b7a 0x2faa5f6c60d0dbd 0x3cc5f68fd197fe 0xbbc06388290652))) (q (q (w 0x23d43a186f10d8e 0x2fb647a876f0b7a 0x22cc7eccdf10679 0x1d0c2ce8bed11d6) (w 0x1b1c7e84bed91ea 0x20a482c80f311d6 0x2fb44748e031f72 0x23d43a186f10d8e)) (q (w 0x3f142a684dc97db 0x3644619856f21fe 0x133c47a87430d8e 0x239c54e85029fa3) (w 0x20a419484110606 0x3f447dc88c10d8e 0x180c30088f111c6 0x27745ee84cf0bf6)))))) (q (q (q (q (q (w 0x3f12208c8f50e86 0x1a2c29d8ed70ae2 0x41ac62989cf0e3e 0xc7c6f79055210e) (w 0x1d0c4ee8bdd0de2 0x317a4e7c41111ea 0xca430484df0aa2 0x23d43a189dd17ba)) (q (w 0x273e4e78411099e 0xc0c36285cb0a05 0x1bc436389cf05fa 0x23d43a189dd17ba) (w 0x137a17ec411099e 0x30cc2b78fc50a9a 0x1b1c26782fd1b22 0x383217ec8f50e86))) (q (q (w 0x26c45f484dd0d16 0x23d44e087430db6 0x237420b83108823 0x17d433a828717da) (w 0x10446c882fd11ca 0x2b3436d89b10d16 0x1b1c6198aab1382 0x2e7a188c8f50e86)) (q (w 0x23ac41488dd01e6 0xb94459832713c2 0x1044264831111c6 0x2b3417e88e50ede) (w 0x1d0c3638c331556 0x2fb446e42e591ea 0x23943a189e10623 0x20a2208c8f505fa)))) (q (q (q (w 0x23d40638acf01e6 0x105c57e8a3c882f 0x19b447584111182 0x23a417e88e5090a) (w 0x150c4738aab0ede 0x57c51e441191ea 0xd0c2fa88ea882f 0x3a3c41480c7228e)) (q (w 0x3b5c2ab886f082e 0x1b1c2a188e70822 0x23a417e88e50e86 0x1dbc4e082e506f6) (w 0x281c18840c791ea 0x224417280c717d2 0xbf447288f50e86 0xbf45f688e4818f))) (q (q (w 0x154458188e685cb 0x238a188c8290a86 0x21bc076899320b2 0x2fa45038d910aae) (w 0x23740f888290622 0x31c70188eb05ca 0x1b1c44882fd11ca 0x912063c8f50e86)) (q (w 0x1d3c8a442e58512 0x16442b28d9a85fb 0x15247e243118b16 0xc46188853913a6) (w 0x1aec7128d430fed 0x17ec70343438ad6 0x1a7c13182e48823 0x22c2172c33b0d42))))) (q (q (q (q (w 0xb1438a441787e2 0x172e0178764890b 0x2132345c3ad1645 0xa6c344469f82b6) (w 0x1fde5828fc48537 0x14646d280cd0d89 0x1b5426784df09c2 0x190c7d640cd8b32)) (q (w 0x2ccc73187f69163 0x4406648b3899e 0x133c61b8e0a9363 0x214a4e7c4370daa) (w 0x22444d889cf1476 0x37cc7e249cf899e 0x20a24e7c4cf139e 0x28ec7ad49d382be))) (q (q (w 0x273c6f3886f13a6 0x1b5426788b311ce 0x273e61b89a89167 0x274e26a8e4307e9) (w 0x1d7a145c4890515 0x239a244c06d00ca 0x1b646b149e182ca 0x3dcc02f83f2953b)) (q (w 0x2b3e6ff87409557 0x3e6a57ec999131d 0x239c2a285351b36 0x2c160b988069607) (w 0x2f7623e847915f9 0x2c0a5f4c6451f59 0x1afc4234b039f42 0x3cfa423cdd7077a)))) (q (q (q (w 0x30825f6c43b0aca 0x2b046064c33992e 0x5744144c378696 0x134458184de98bf) (w 0x36960ac884c9ac7 0x20a2692cc8b1a49 0x1d1c1884dffa16e 0x584473884d100e)) (q (w 0x202c188c16502b2 0x21bc37e80c711e6 0x35a60478d689daf 0x199c2b886d118f9) (w 0x342e3a28d0a98fb 0x3c7a62dc08918b5 0x162a78fc5990bda 0x37327cdc58f1606))) (q (q (w 0x43c1874dcd87e2 0xf4a7d6c6d905a2 0x36921e9c08507c6 0x2ddc7ad4fd18a8a) (w 0x3f467e8886e96ef 0x2dde2678bb316ee 0x3eee7ad80871f75 0x133c4e7854f0d3d)) (q (w 0x1a7e4f58fbb10de 0x1a7e34f8b7711cd 0x23a25bbcfb911e5 0x2be46fb8707202a) (w 0xcac2a280a1186e 0x1b6c0b288e7025e 0xbdc3538f771b4a 0x21bc5bb88dd0706)))))))) (q (q (q (q (q (q (w 0x1a7c0728f5b021a 0x1a7c18888f48d3f 0x37cc4e7431190de 0x340a188c311099e) (w 0xf1c64e469f8dee 0x2dde3988308939f 0x30de87f864308d1 0x1cec74882890ba9)) (q (w 0x37de3a28da58de2 0x3e1a748c3111bfd 0xc9c4214f5b8a6a 0x3743ae4f8791b6) (w 0x1d0435e830a8ebb 0x11b42374fb98da6 0xcec12b8cd288df 0x132c2668f048677))) (q (q (w 0x2a843538b2899a7 0x3e767ce84689f77 0xed24eac5bd13a9 0x11fc67543b58052) (w 0xdfc3b14ceb87e6 0x36c4bb4fe1870a 0x3fa6487894e9fcf 0x377e36b83e91bbd)) (q (w 0xc4a26cc4d9145d 0x2a4c36242898512 0x1b5c2cc82c909a6 0x28be11b823d003a) (w 0x6d42da826305d5 0x3fd40c082449feb 0xb242cc801d145e 0x16dc56e83a4945f)))) (q (q (q (w 0x40260dc8848a003 0x3fd45035001a002 0x7a45f0805d0626 0x28bc16485992002) (w 0x2fa517c6d70026 0x132c2794be18972 0x1eac3d987951ec2 0xbc77684970922)) (q (w 0xa8455282171536 0xc5c8218b3e9feb 0x24ba806c2c91e46 0x403e4658833154a) (w 0x4034808d0b3107d 0x179c36b80130ba6 0x8cc5035013945e 0x21b47fa8876a02b))) (q (q (w 0x28140a983a11042 0x16741cc8ac909e6 0xf2c2f685eb0b32 0x179c009900d0b9e) (w 0x174c18980e52026 0xe8616486d7145e 0xfcc241828d051e 0xb2480a831300ba)) (q (w 0x174c36b85cf0bd6 0xa361a58a2f0026 0x91489282610175 0x27457d83410742) (w 0x120c23c8b57074e 0xc4c02e83f30866 0x17a42f582c90b32 0x40347ca834b2026))))) (q (q (q (q (w 0x28ac2f685d30dae 0x28bc2f38013051a 0xe6415083648743 0xa3455983a106f6) (w 0x1b5c80685ed0696 0x404c51780130ba6 0xd968068f74851b 0x4c2e985ed0542)) (q (w 0xe8680986d7145e 0x1324502c5b105d5 0x28bc2f582c9051a 0x80c08e88209593) (w 0x13bc0a882eb031e 0xb241b28ac909e6 0x174c80683cb0bda 0xa3436b8a2f0026))) (q (q (w 0x3af4341411d8742 0x16e43d5862d0f86 0x63c01784911dda 0xeb450c82171536) (w 0x20cc497900f0542 0x16f42ce811d1196 0xf2c2f685eb0b32 0x4c2e986d7201a)) (q (w 0x5208ed013145e 0x273c0f6851908c6 0x138c2a78136851b 0xd1c5a185210786) (w 0xa341d3810f0ed2 0xfc41f584cf0d8a 0xb242cc86d7023a 0xa3659a811d8026)))) (q (q (q (w 0xbac38784631c81 0xd964e781b903da 0x7a428387330bc9 0x1f7a1d0c6d70222) (w 0x1b141d08365051a 0xb242cc86d7099e 0xa3608e8a2f0bce 0x9144a481e50511)) (q (w 0x47400982c90dae 0xbac1b681368513 0xd1c2908289036a 0x1b5c57d82c90ed2) (w 0x3fb441042898b32 0x25221b2c919068f 0xe861a08245175a 0x4c16489e3157e))) (q (q (w 0x166436b8afb023a 0x1c3e0098ed48a33 0xd04144811d060a 0x14642cc86d715f6) (w 0x95c13080b68e67 0xa2c008809d0e66 0x1b5c28c83050bca 0xd9400b811d0b32)) (q (w 0x17ac2f68289020a 0x134c1648a05145e 0x3b5204eca2f0bd6 0x1bdc6e542898df2) (w 0x7b41d281e90bca 0xbac1b6826305c6 0xb242cc86d7036a 0xb8e04e811d0026)))))) (q (q (q (q (w 0x1b1408e80130511 0x146636b85990592 0x25241a0900905d5 0xb8c28c85d103d2) (w 0x1b1404e811d145e 0xb8e36b85990592 0xb8c55f83a105cd 0xb242cc86d70d8a)) (q (w 0x2522171c11d0026 0x47400986d71662 0x63c80288448683 0x1d4150820302d2) (w 0x21b4442882110ee 0x118c27243a18026 0x14661e1818f0b72 0x392407283ff09e5))) (q (q (w 0x179450386590626 0xa8410181fd0382 0x20cc4138831107e 0x14640ae80130dae) (w 0x17b42f582c90b32 0xa3408e8a2f0bce 0xb241d082e30992 0x28bc2f685e70bd6)) (q (w 0x3a4a11ec341047a 0x42411e428d836a 0xb240f48a071f1a 0x16641e1828d0026) (w 0xea4791823c8743 0x27400982e30742 0x8f62cc83c3051a 0xa3633687110035)))) (q (q (q (w 0x8f408e81e90bca 0x47636b85990592 0xd02171c1091739 0x2d5c175864f06d2) (w 0x212479181b903da 0xb242cc823d023a 0x27604e8a2f0bd2 0x4761648abf17ed)) (q (w 0x8f6408816110f5 0x19441a0d0ff0b65 0x6ac874824486d3 0x1b5c2f68e370302) (w 0x17402981268743 0x116c7ce45199092 0x116e232846708c2 0x281c19786511afd))) (q (q (w 0x43fc59c8313167e 0x7a4009809d0dae 0x1464424805d0036 0x119487f83a088cb) (w 0x21240f4801300ba 0x1b5c1f78dd48743 0x1344270446583d2 0xd0470a8bc888cf)) (w 0x14662f4859921fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,548888),(4,100617462030469),(5,1139537157682946135),(6,1805979735667294212),(9,163),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,16979533911),(29,14429757573),(36,454892702778335261),(44,1035941177416278159),(47,132506655170695),(49,391835709247488007),(56,8560302670631463428232),(63,8560226109437932347527),(69,15089733919008555704326),(78,127008962437301),(79,100066027552793),(83,1013422626637496453),(86,684600475513184280),(89,1648379043718479911),(99,136901278269492),(102,69823915677937120580886660),(104,100067639189659),(105,6789226072426266509462),(106,968373436022988947),(115,139104864706647),(119,65965089389670053909351535265074847765),(123,119989355976491107170377732),(129,16321605477540953080250372),(142,828762948898144406),(153,9224371956933029240979),(170,139103590686926),(190,224307217989731),(191,138554573168781),(192,1044962122512392367),(193,136904097587350),(194,16980386007),(195,1335320),(197,8486470657789723353222),(198,563005483389517861),(208,10773132750418941878276),(209,10773348923201055662084),(210,10773348927599370608644),(217,828761848849604741),(221,810742502202318980),(222,1026915284316102788),(223,1040435979809628329),(232,262460819745340580137078677510),(233,17614340000019892293831591029203386408),(234,10847144912193109417990),(245,819750800968704134),(246,1062975421308903557),(247,1035923583082487942),(248,140754199961753),(252,125358755610756),(258,486445391383273513),(259,1121523314164293729),(260,563012082607030308),(261,4612194981816908029993),(262,33551602663459632861003820),(263,16712007864),(266,508963386433019940),(267,328789163828871193),(269,51682885427231),(270,34155954870289455863111705),(271,277330609134629154882717171756),(279,77380476935363089733926934),(280,32038858770779428822024222),(282,436899746759041055),(284,53332152868895),(285,1013431975708008605),(286,15033565280),(287,14647106643980540108804),(288,119687788433222472697184272),(289,14610298722576773791788),(290,102266259734690),(293,9150490384152678047894),(294,463926289976598566),(297,92369446043673),(309,247725470584791078),(312,30239925592079),(314,14765629641),(318,136347495702553),(324,75868618594502413506625698),(325,16040190086),(326,74357756490422699838292103),(333,508966136889843753),(340,18135916674773720695455750),(342,8892168410377017901201),(349,68723637919792),(361,837769598330101906),(369,8523224525002509590663),(370,633898146454972586095898132642),(382,1139547611433148617),(383,34088551882790),(388,855785096552431766),(390,609136019573626447386241253544),(392,118209580834868),(409,30830818381368988665061396),(410,16107003945),(411,609138438975003871660595593416),(412,4501275802401721540631),(413,105016045478050),(414,1139536063473451095),(416,8707908163813708087502),(417,75869282735855107216957640),(418,77380587629335038781726882),(419,10201727000),(425,68725651234845),(433,563012082002665501),(434,1245328),(436,70126147164367627486863533),(437,1033125767164584837124),(439,125354795368473),(441,16644243576),(442,136349912072312),(443,1035942826683719814),(453,140752589529289),(457,4169419077551936315400),(461,1121522214787014809),(463,4169419077551936315417),(464,571997517196726891597939228804),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,15435874329),(472,3800461672582050406425),(474,1459208065542299657),(475,1459221259950268420),(480,8560320698774204096645),(484,1026932878649892996),(487,508963389319012425),(489,8449545648294411444359),(492,554003234219024457),(493,98531513046213137300832328),(494,12027736546106405347334),(495,8043748802220925706402),(499,15369773261),(502,1121520014354227252),(505,963883583378350214),(506,1035941177416278150),(507,1035945575865442438),(509,76473081297118850762317849),(510,4645201700444790253693602452676741),(520,136905372770529),(522,105010944245801),(523,127008022913159),(524,1049439880395112601),(534,51130982113309),(536,15053020595190753755202),(538,923326993851793540),(540,932334193106534532),(542,1033125766064871882756),(543,986377388634980484),(544,56630687752199),(545,123709890871459),(553,255041945181172799619350069264),(557,8449626711986783191181),(562,1040455772629557383),(563,1794244),(567,56630687965263),(578,2150098842696874520912291057254404),(580,14647043593583743614985),(593,8117535710337451630613),(606,1013431976714641553),(609,594281345004146902877802709192),(611,594281344819589377503037358216),(618,14698602694),(620,9076816019291618295955),(628,123709488251078),(630,9261373541367915528358),(636,9076653869361651949718),(637,122608969900183),(639,122060220711062),(642,14094508165),(647,614090803484090946724127121425),(648,1031445274437165220),(652,5050891988826462662457761843183748),(654,846777897163497605),(655,140752589643931),(665,135255031472278),(681,109961364119624),(697,756652569845473320),(705,2089330851720652086720658160164873),(715,10469777438),(717,15436906723),(719,1062975420302393508),(720,68726725288027),(721,1031448572972048548),(724,59380405968901),(725,126454038577249),(726,131954817982561),(727,8389484597),(728,128107199135909),(741,14942173484365392265222),(742,563012083211083817),(746,1153060609338491102),(747,9298019301845659697308),(748,69219341984054532276961372),(751,589329584920792348176835461254),(753,1071984270166769830),(775,103912238317660),(778,5192893616968688497256179782311988),(781,136905708339425),(784,7181492262),(786,2287666511357753573417),(787,508960090515800137),(788,17614319690372888063741565640026431525),(789,98531217785703672605704233),(793,16712081639),(798,13429734148748914294828),(799,1365185175439622160390),(803,905324690440110213),(804,125354795368545),(809,74357830281905344760897734),(810,1135039063399170220),(811,1135037413527748780),(815,1648379043718479918),(816,1648378493358686254),(820,144296839149656701945826493130459018575876),(821,77380144848956864553672879),(824,9076838540037728886919),(825,8560329695528098078856),(826,1080995317645164718),(830,15101100189),(831,802222928558244470100425490481),(834,4169450593401734242312),(837,1761349),(839,9076766473646993776787),(840,4706091021332848757699276466045081),(841,7181492294),(842,62128782958640),(844,16912310325),(847,77380329334410901586665678),(856,1130507972356915350),(887,2150190453584401461496005454520324),(889,1134975281657208885),(890,77378262682007271071334422),(896,563017580164972605),(902,12080873524),(903,8523413684433733386406),(905,77682782190751096599945312),(906,2150098843603716459575852614696964),(909,74355948493304302285168775),(910,563017031214735413),(912,20771337599837721755763337266649415684),(915,17614360195764021198591594200123359236),(917,1157556511042060466),(926,140753462083774),(927,963869838073323654),(940,1751936540138848260),(941,391858252256043033),(942,14499438108649850052614),(943,1787965337157812228),(944,8412679136658873753686),(945,1751958533056086060),(946,1823994134176776196),(947,1842008532686258180),(950,1157562005646475318),(951,16980582584),(952,3350793),(955,3318037),(956,3350805),(957,6825997952935096811548),(960,1301598570319036460),(962,3219749),(963,3252517),(966,3252519),(967,136904701681889),(968,3350823),(969,1769972931565568044),(970,14352044320389790793794),(971,1783483730447679532),(972,14499618272979467206722),(973,1819512527466643500),(974,1842030525603495980),(976,463924642386993193),(977,1130472233530859580),(978,1139547059999326328),(979,9334863232799689334808),(980,10469777436),(982,16107405424),(983,140752589643991),(984,3318085),(987,3252551),(988,3318087),(990,15101255837),(991,14942340130748496445506),(992,14610298737421724516418),(994,13422567496),(995,3318111),(997,1031438677367398553),(999,262463237929061735117369688068),(1001,16912711804),(1002,15301640221),(1003,136905372786914),(1004,1121518367436062918),(1005,1026900988382969956),(1006,277331515939669825596911108140),(1007,118207298977924),(1011,1134987379439861884),(1014,139104932921559),(1017,963850593599782998),(1018,819735405523927094),(1019,69219305189670870863740980),(1020,684627416702812184),(1024,116010826244260),(1025,616563963369035775440288284806),(1029,1139528365549494324),(1035,139103322169534),(1041,132506252443855),(1046,9187550532977523703905),(1047,1008886589873487968),(1054,495452590168531017),(1059,9298280541413594202313),(1060,9798992004),(1065,810728206269186100),(1072,1012666085185398941849200246788),(1076,56629077106735),(1081,83014805782536),(1082,80273342496798),(1089,441403896880578610),(1093,136905372786913),(1095,136903627759766),(1097,1153054010859307153),(1099,486444288650321940),(1100,4612194980714175078420),(1101,563012082606710829),(1102,490936345016475656),(1103,136904701288617),(1104,9224493560170953719986),(1106,1720413),(1108,15369691337),(1109,120957890240669),(1110,828755250437603461),(1111,8449626720234194182301),(1112,1085494519158907076),(1113,1040457422433845300),(1114,68727664844845),(1115,238717171281231877),(1116,139104932405401),(1117,51133398310982),(1118,1121528810648707225),(1122,1035941177416278183),(1123,1139534414273069190),(1130,727939572700690847966047551493),(1136,563000534513197081),(1143,391858250309730311),(1147,1491011),(1148,1031432077814243388),(1154,68726724984891),(1159,47832447229983),(1160,16643981409),(1161,486444289657053225),(1163,454900949786730537),(1164,1179673),(1165,74356280566225577106915463),(1166,98967322140813),(1167,2150098844208105591415719610859524),(1168,9445588706299178721318),(1169,2150098844208105591415721020260358),(1170,900773258164101192),(1171,1085493419378811016),(1172,1116972980930379896),(1173,103366375415977),(1174,1117012568181407864),(1180,71335183677961894102368397),(1195,463918594066292767),(1201,88255274414892394825711620),(1206,62129655382033),(1211,454892702174257172),(1212,463922444504735795),(1214,41211057936378048837614619307072340151),(1218,463922444504809545),(1219,139104932520089),(1220,95118830051482),(1221,1121527164670107877),(1222,108313439240333),(1223,118211594543302),(1224,463909248217432086),(1225,463922444504735766),(1226,1071984270166614182),(1227,9445768917363543572679),(1228,140753462083795),(1229,16980386011),(1230,990911775326224524),(1231,67624126308374),(1232,51682885394454),(1233,140754468831452),(1234,34088551882774),(1235,391847256133115935),(1236,122060220809366),(1237,1013430877135978650),(1238,30240126771225),(1239,139104932954332),(1240,8523427206779433664659),(1241,60480052568134),(1242,17181909176),(1243,277332120402534598015944507438),(1244,1139534412461129885),(1245,136904768676024),(1246,833250051756556328),(1247,1139534415548293293),(1248,16980582632),(1249,139104932913353),(1250,8264699857353216622664),(1251,8596867351469420511256),(1252,8707894651363880632489),(1253,15053034108739421585474),(1254,123709152665801),(1256,21761550277852453192908804),(1257,74357424408493128867758280),(1258,2271884921785777626877429379833922),(1259,1153054010859290825),(1260,30240126828564),(1261,262470492037476332793191841836),(1262,140754200223928),(1263,1121523862712123545),(1264,123157382332447),(1266,1121531560635859113),(1267,7933005284632488460420),(1268,7047480494406002557085),(1269,1802455),(1270,855785096552530070),(1271,819738705199775877),(1272,454903698095767557),(1273,9445872513899069612189),(1274,16980263069),(1275,14905446626106859192364),(1276,9335097462319832539309),(1277,833250047327371304),(1278,75264155698215245596508328),(1279,105015844151461),(1280,13758963869),(1281,140754468380829),(1282,8597128604234179584178),(1283,105015642783906),(1284,11275567144),(1285,139104932921528),(1286,51132458672198),(1287,950360688727212182),(1288,828762948696850582),(1289,7268841412844082880644),(1290,563009333156831302),(1291,1121531562716209305),(1292,328789163828887577),(1293,689133764974657566),(1294,7932928714643804045462),(1295,4169401060405856100425),(1296,136901546704992),(1297,1040445326731427912),(1298,29140413816852),(1299,76171182117838041390874820),(1300,32989040254996),(1301,1139514621721690274),(1302,10201341976),(1304,5644951412025170632713),(1305,110511187476625),(1306,12349284361),(1307,14362091606),(1308,115457110523964),(1309,15369650309),(1310,1121498015665127448),(1311,135254830145686),(1312,10200784920),(1313,10470227992),(1314,1802309),(1315,1080925489730347063),(1316,123151745278007),(1317,8117549280517546025106),(1318,454896551270432809),(1319,15033171993),(1320,1044961022799585444),(1321,454892702644117542),(1322,1605779),(1323,105007051849766),(1324,4612140932571314167849),(1325,5608247095405817937944),(1326,90712930852902),(1327,75264709114030112413909144),(1328,108307264643142),(1329,6641516992599805034512),(1330,310770916827136005),(1331,563003286044147789),(1332,76171182117838041390874757),(1333,563012082606932016),(1334,508960089106333764),(1335,32989040255012),(1336,67627213692964),(1337,101167352160420),(1338,62129655382057),(1339,65894242622850079749456006),(1340,7674768858908179153032),(1341,905307646935154704),(1342,15301640289),(1343,9224412492627606724791),(1344,8560226109437798129797),(1345,10773389486384832880644),(1346,616568495512473054213994610712),(1347,8855464076159572877366),(1348,9445818464106941382829),(1349,140754200363239),(1350,9445818464106941358256),(1351,9298244508218461790415),(1352,833265998501306502),(1353,138000387637410),(1354,62125158744072),(1355,117658684162199),(1356,4169401049959085973529),(1357,360328107062009881),(1358,999917328870596761),(1359,30240126844950),(1360,68727664943149),(1361,8855464086055177527368),(1362,328801260268757017),(1363,563017029805252677),(1364,846777897297813668),(1365,8892371100950370828488),(1366,130300517498972),(1367,136901480063140),(1368,563009333827764284),(1369,851279847053607069),(1370,563012082607030325),(1371,1108016362968539231),(1372,1157562008733712484),(1373,141303955292272),(1374,508962286787174438),(1375,101167217918125),(1376,990895282651799685),(1377,1121499673590669476),(1378,3800421132488487018521),(1379,30239120154649),(1381,47832447107103),(1382,1153060609338491070),(1383,75566940523902166312435782),(1384,64684910555966184312061977),(1385,262472305979671133940831764508),(1386,1121531562716225717),(1387,60480052420678),(1388,391851654179504150),(1389,3800421132487614603289),(1390,1044961022799282309),(1391,47833453846550),(1392,1135045107491635356),(1393,136901815623861),(1394,3726571094801937383449),(1395,7674638263315883761806),(1396,563000534983155732),(1397,562979093835128857),(1398,8412539555860442194052),(1399,67625804152854),(1400,563003283292266521),(1401,562980193548083225),(1402,609122116668293273752850309140),(1403,8892267487367984693388),(1404,15369732229),(1405,1126035161940942995),(1406,9445804944510825390278),(1407,1135030266232430748),(1408,828746448907780112),(1409,121510062096436),(1410,98965710602265),(1411,8302025735048751358085),(1412,1008859098927800343),(1413,125906363785385),(1414,8560226109437798293637),(1415,30240126844959),(1416,1121531562716111001),(1417,16979828883),(1418,563017031214735452),(1419,563017031214342189),(1420,6494042135699504857224),(1421,7674552683927042113669),(1422,9298149904035226034316),(1423,16980410593),(1424,423386198426705951),(1425,1761476),(1426,12214607926),(1427,67626274054214),(1428,562979093835259945),(1429,495452589698629654),(1430,1121523316177813670),(1431,117657945956485),(1433,1040455223410835663),(1435,135254360244374),(1436,1679539),(1437,5608368697541545656344),(1438,60480052568102),(1439,609126650177158998776142250116),(1440,6789217039384729919580),(1442,56630419439654),(1443,232759022629158868273273552900),(1444,136904701452472),(1445,9150409303414520447096),(1446,495452588557656105),(1447,9076626847213796139143),(1448,828761849185116293),(1449,423386198426673174),(1450,67627347927110),(1452,1153060607928934601),(1453,454917443333464069),(1454,633901773896041289189075361833),(1455,1153054010859307215),(1456,1153054010859249871),(1457,4990042272347147856988088550359193),(1458,110513267875973),(1459,563017031214735420),(1460,9076870067985174544455),(1461,9076838540034976899143),(1462,576949881706115761722038304918),(1463,9261373532570748764310),(1464,1010196854899879905402200621122),(1465,14093983877),(1466,55315034761450421757214855),(1467,9482630857770965188758),(1468,136904701681848),(1469,508946894630821896),(1470,508946894631018513),(1471,8523251547150365376687),(1472,14905446623357811671084),(1473,846777897163235461),(1474,101166278189191),(1475,8855401035659521876039),(1476,9076843046387410083975),(1477,9445804949457486725286),(1478,1121528813467279513),(1479,108307264643080),(1480,124806919266468),(1481,76171182117838041390915780),(1482,77380587633869427754934492),(1483,623994323909329235073845215428),(1484,9187528014429228294327),(1485,824258248953766023),(1487,463918595878494230),(1488,8301940153461154889864),(1489,1080963973643952151),(1490,495452589698654246),(1491,1153058410314768537),(1492,1135011021691650204),(1493,1031425481885761669),(1495,238718270792957957),(1496,140752589553821),(1497,123709488251030),(1498,117659959222405),(1499,131951059410985),(1500,508966136420106257),(1501,6789226077374270161046),(1502,990895283188768901),(1503,56631627399206),(1504,463926292795432998),(1505,101167217918013),(1506,8892371098750475092104),(1507,792725353370058887),(1508,1121523316177797284),(1509,16980386002),(1510,37783470270965980770877486),(1511,70126147164342885991891080),(1512,8892371098750474584199),(1513,1135007172124975158),(1514,77380329338910101019656354),(1515,1135017067729715261),(1516,1135007169977704471),(1517,125355601207437),(1518,1153043564827648207),(1519,47832447205407),(1520,8301958167859664371848),(1521,10469212185),(1522,77380144857964065217847501),(1523,123710025072775),(1524,1085494519158833325),(1525,77380476935315260978020374),(1526,9187514500331408646344),(1527,70126220757662197494333593),(1528,1153060609539834081),(1529,138001058799772),(1530,900821092691943571),(1531,6789226075725002719382),(1532,4612194980715517313041),(1533,563012082606874641),(1534,262470492037476332793527459884),(1535,8486403092793753395252),(1536,819740898182479925),(1537,11953940563712092479558),(1538,122407650373614628820762655),(1539,8855256872091256266783),(1540,574464933503090080909326614660),(1541,40878608940755437874414784485063458950),(1542,98966516506685),(1543,522466313918402277334697787524),(1544,1153054010859290831),(1545,1013411082101039257),(1546,120957151789188),(1547,109963377180735),(1548,8892371076209278525576),(1549,1085494515803168934),(1550,108309143920738),(1551,6752319063033396625460),(1552,279808000370424893023302664236),(1553,9187514494832574906515),(1554,14765670469),(1555,4612194980714644938793),(1556,4989928379747692025207719558480007),(1557,68916889132204192324452509),(1558,563009333827960868),(1559,508960089106317320),(1560,3800452665382795665449),(1561,2535581008457013753881659217297452),(1562,91812442480676),(1563,596756318056275521535634677900),(1564,279253417023758361),(1565,123314603042287727034376258),(1566,495452590638030889),(1567,563005482315694121),(1568,7584178224),(1569,609136625549358436973267959942),(1570,14499618258134516482092),(1571,47832917008403),(1572,9150589481488167305336),(1573,563005482449936425),(1574,7896030706402270937174),(1575,124809201172684),(1576,7674777890300112208007),(1577,139104932700348),(1578,118211594543305),(1579,7895895594564756512854),(1580,7895967656007152246870),(1581,7674638261116860506245),(1582,391843407506776071),(1583,98966247473183),(1584,563012082607079492),(1585,16912310332),(1586,1010196855527141268650463993922),(1587,8412706204991721275549),(1588,8389484636),(1589,68725651243067),(1590,1126030763626258622),(1591,508963389318750249),(1592,9150431836806961201304),(1593,90712461066248),(1594,486444287844851717),(1595,463926292795170823),(1596,127008492937417),(1597,2804229396311583113222),(1598,139104395911375),(1599,4899495977),(1600,7181475876),(1601,30239858483222),(1602,77379443638467942919012514),(1603,8389361723),(1604,68726255394893),(1605,56631425687559),(1606,59380540940324),(1607,463924644064911433),(1608,8892375605650248040624),(1609,59380540940356),(1610,17614035657403322253988199937570127876),(1611,8389492795),(1612,981897982155833478),(1613,56631627014151),(1614,14765711556),(1615,108312969494662),(1616,22542538678277),(1617,1026940575633997924),(1618,76171551124778208997392574),(1619,1139537711398584407),(1620,91812442480648),(1621,139104328884425),(1622,17614299425299583302691257629165535298),(1623,1135030266031128732),(1624,69822882502617717389164677),(1625,1013429776953229513),(1626,423386197419933721),(1627,18777597042969886963020647366941409296),(1628,136904298954953),(1629,68915708509054978114166938),(1630,2271899778577775274351287710793772),(1631,9076883579334148505766),(1632,1819512527466668073),(1633,463922444773285961),(1634,981902380337037398),(1635,1108016365452378302),(1636,15302459539),(1637,9150670546281123864696),(1638,115453620437000),(1639,454903699236659205),(1640,56631627382820),(1641,153825243883983492761725020421144304754694),(1642,463926292258414633),(1643,9150670547930928717944),(1644,125358420066436),(1645,923346238124040346),(1646,136905372795095),(1647,74357129229057802105979026),(1648,68726725247005),(1649,8412697195593711812805),(1650,1026940575902449864),(1651,125351036969015),(1652,139104932954300),(1653,75566940487878873294815366),(1654,16712081592),(1655,138001058799780),(1656,9076798001593969074199),(1657,8597128604234179608757),(1658,486444291670548557),(1659,14430052485),(1660,68726725247067),(1661,609136625549358428175966994566),(1662,1044949476249747589),(1663,15033630816),(1664,136904701305001),(1665,77380476935390587122335950),(1666,7674750867053080666247),(1667,8523395679379461947524),(1668,990904630581108881),(1669,16980517069),(1670,563012082606932009),(1671,1139547607204798626),(1672,6789217068525882196125),(1673,16712081640),(1674,1153060609539834076),(1675,1108013616337707209),(1676,563005485335814217),(1677,30239925461014),(1678,30239925461017),(1679,1067478469435760772),(1680,1002763471676183598563062243394),(1681,56628540227631),(1682,463924641380319239),(1683,144296838723706290810587421937615168020501),(1684,56631426162767),(1685,423386197419933718),(1686,1765472634030112814),(1687,1139547610023387289),(1688,1013422626637562001),(1689,562979092895604761),(1690,563017029805056045),(1691,9076883578784056942790),(1692,14765301893),(1693,68725651431484),(1694,1121527164670107874),(1695,68727664902197),(1696,1076486768202145926),(1697,1076488417469587590),(1698,119859250946199),(1699,1008859098928046118),(1700,16846127300),(1701,16711950520),(1702,1035950524204638342),(1703,563012083211083824),(1704,8560320685028899356804),(1705,122601385640006),(1706,16980385988),(1707,463918595274367007),(1708,68723168157732),(1709,828761847507263621),(1710,563012082606833724),(1711,633900867054688160109261545606),(1712,563012082606833717),(1713,120410550468660),(1714,101165338599557),(1715,136905372795064),(1716,7785431311701242953865),(1717,515045322442602434675325583493),(1718,1787970838340345860),(1719,1049447026616762533),(1720,12349284487),(1721,8412544059460740776068),(1722,262473513614020486333089488900),(1723,8892375604550803300525),(1724,423386197419876377),(1725,262470492037476336092465086468),(1726,1085497268072390820),(1727,1121526065091354820),(1728,626472924587516475052981297320),(1729,1004359347591520278),(1730,1080995317645303982),(1731,563012079989465129),(1732,508966138030923824),(1733,1121527164602982497),(1734,17614177713508382658974751463701684228),(1735,563012082741321796),(1736,139104932839614),(1737,123155772080159),(1738,9113718503640827076776),(1739,125908847050953),(1740,1035925232349929606),(1741,8302016732799110881332),(1742,1139545961628704990),(1743,436896997912920086),(1744,9224480049372071608498),(1745,563012082606710825),(1746,9445872511699845349538),(1747,7584178217),(1748,887312493034512518),(1749,5839020087),(1750,9445818456959444811977),(1751,14765596805),(1752,140752589652175),(1753,1085491220154384529),(1754,9076883578784056991945),(1755,1044962122311262409),(1756,1153058959735447774),(1757,123709958094929),(1758,5839020054),(1759,623994323909329235073576566948),(1760,62126568210473),(1761,1153052361591742654),(1762,1153054010859184318),(1763,70126220951342273326080198),(1764,463926291520200745),(1766,1040449725516660871),(1767,70126147096801536703266948),(1768,609136625549358428175966994583),(1769,905324691513876630),(1771,15369650377),(1772,8523251547150365376678),(1773,1139548160517439645),(1774,262473513798478917671705632772),(1775,8560329705973458854023),(1776,1062977070777835684),(1777,1121531560635736217),(1778,121509860581509),(1779,1108003719927685270),(1780,123708883902597),(1781,16712081609),(1782,16980304077),(1783,16980304029),(1784,140754200355017),(1785,1720525),(1786,68723033915428),(1787,9335160519311417376930),(1788,127008023134415),(1789,463901001544704022),(1790,463901001746030623),(1791,12080840756),(1792,140754200436967),(1793,140754200355045),(1794,9187519003931237310671),(1795,16712007905),(1796,135254830145734),(1797,1108007568553951367),(1798,1080994217999245484),(1799,136904097587335),(1800,1121531563320606945),(1801,1062975421309026341),(1803,6308945987),(1804,1153060609539743969),(1805,9445746396606627364932),(1806,26391030702085),(1807,1085487370991116421),(1808,139102650998985),(1809,8892375592454497796232),(1810,138003609215111),(1811,14027391043),(1812,1071984270166999238),(1813,15101214877),(1814,1153045214564843677),(1815,15369732297),(1816,1802387),(1817,3800484190580187258921),(1818,15369576595),(1820,139104328909025),(1821,10268885001),(1822,140754468610253),(1823,62129789542417),(1824,1135039063399170237),(1825,1108007568822427783),(1826,136904701313193),(1827,1153058408234393753),(1828,62129789599785),(1829,136905372655817),(1830,16107044893),(1831,8560329696078257004680),(1832,609136020754357694537387278470),(1833,122060220588185),(1834,122610245058756),(1835,139104396026057),(1836,8892375602350102446216),(1837,69823915520293541906776200),(1838,463918595274121235),(1839,12818284592),(1840,9335174032860353724600),(1841,15101288658),(1842,495452590436966473),(1843,65894242622850078675615876),(1844,139104060448988),(1845,16980476129),(1846,140753663434957),(1847,8523224525002509721750),(1848,887310291930628229),(1849,136904768413849),(1850,1085495069048881318),(1851,136905372401833),(1852,1044949476249731207),(1853,71335183677961894102401192),(1854,105007051874326),(1855,118478530806414892184436742),(1856,1040457421293019305),(1857,4612235519709502054470),(1858,1179745),(1859,1245281),(1860,981897982155882520),(1861,1013429776953188487),(1862,423386197889835030),(1863,423386197889835033),(1864,14429880372),(1865,8449626711987856973988),(1866,124809670926537),(1867,1008928926910300366),(1868,563000534513369133),(1869,8560329707622524969126),(1870,391858251249369095),(1871,12027736547755672788998),(1872,495452590638293065),(1873,29140413874205),(1874,30240126787609),(1875,8116990778631300653126),(1876,391843405828882440),(1877,9297992278594801811480),(1878,1277977),(1879,132506252402833),(1880,136904298651829),(1881,846763051743076492),(1882,121508518387858),(1883,262472306053458110236139733022),(1884,1026935627428962436),(1885,47832447107091),(1886,1648378493358686247),(1887,6936813527567548170380),(1888,118209849270419),(1889,463918595744276548),(1890,3800466176181677580310),(1891,563009333559263261),(1892,4612194980717128024093),(1893,563003286044237904),(1894,67706598095883976588689504),(1895,563012082606768164),(1896,563012082606833700),(1897,10470162529),(1898,69823804902881143901438114),(1899,16980017204),(1900,83568722632727),(1901,13422362649),(1902,170158797070203461017491916287379673071620),(1903,122060220457095),(1904,8117549285463402102917),(1905,15235514564),(1906,136904567087273),(1907,252559716987521837668862312452),(1908,277332119369408825901073874948),(1909,123709018054751),(1910,1459221260285812740),(1911,68723436593188),(1912,71939646596753318401589398),(1913,1071983720276615337),(1914,14698561693),(1915,8892402627796626940069),(1916,34088820334630),(1917,1319590975911280644),(1918,2028404386586195586886435954900998),(1919,824258248752439446),(1920,508967237542551600),(1921,1008926177124515936),(1922,153825243944818340661019213899207897399302),(1923,436896997912944708),(1924,495452587550908438),(1925,454892702778335252),(1926,51130847756317),(1927,1153060607928180777),(1928,130306893258909),(1929,9076622342514455814294),(1930,262472305979671133941301526556),(1931,8707908163811694452869),(1932,423386199232208969),(1933,1035883995898503223),(1934,55528894382125),(1935,1040457422433755271),(1936,119687567288493311217205314),(1937,1031424932129742981),(1938,9224444015624163000482),(1939,391847256133115929),(1940,454892702644117512),(1941,136901479833750),(1942,963883583378350217),(1943,132506655170726),(1944,2150098843603384418180325745795078),(1945,3210062261837581459476),(1946,463904850171043881),(1947,810733703223148636),(1948,463901001410486280),(1949,100617461989529),(1950,55528357437448),(1951,9187514498681872695496),(1952,309519165997544756919495245870),(1953,463901001746030614),(1954,136904298659964),(1955,3800484172986658979881),(1956,4058770141607484596265),(1957,1153058959534121150),(1958,136904097587398),(1959,1085494517279801510),(1960,391851654649405465),(1961,3210048751038498021398),(1962,68726725271643),(1963,549493036447842323),(1964,549493033964576787),(1965,1013431426019131444),(1966,51682885427219),(1967,2068969203979667413389927084244996),(1968,15089828501747556081668),(1969,968375085223272584),(1970,62129655373895),(1971,123709957996701),(1972,68726724976693),(1973,9076653868811761819798),(1974,29140078370836),(1975,68727060545581),(1976,119989097659022580941733892),(1977,132506655170758),(1978,11275534376),(1979,98965710602271),(1980,391843407708020761),(1981,743162665576996924),(1982,262474118076930293647676858374),(1983,563017031214809165),(1984,52232104517700),(1985,170161456479589615759885613378070143942700),(1986,623997346814250650898217566430),(1987,9298280511169976664088),(1988,262472305979671133941301526549),(1989,8707894637619850805385),(1990,855784546461073558),(1991,14610330271413866733609),(1992,9335137994714801275044),(1993,1783483730783207455),(1995,68726725247027),(1996,98966515908625),(1997,1153045214564614196),(1999,1107989974287311011),(2000,12080390196),(2001,1153058959735447742),(2002,391853304319385607),(2003,8264965587876461969504),(2004,76167972019532010070442038),(2005,3800421132487614603286),(2006,968375087236694163),(2007,16321605477540953281576964),(2008,8892362059112338210840),(2009,1013432525396541492),(2010,15033860148),(2011,1819512527802261548),(2012,8781650082668976988326),(2013,563012079385419817),(2014,981897982156128310),(2015,1135026966690889852),(2016,62871780468309880617443461),(2017,391858251249393671),(2018,981897982156111924),(2019,981897982156013608),(2020,1153060607727411379),(2021,88859848212345678522023959),(2022,62569327638966539927036037),(2023,68726725247029),(2024,123709890658356),(2025,2028404387190916764624879892971526),(2026,1819512527668027438),(2027,563000534983155748),(2028,77380587629360880324771927),(2029,391858252457369607),(2030,12349513891),(2031,8523251547150365376681),(2032,1751958533391613983),(2033,140752388079727),(2034,101166412406929),(2035,454892702174257177),(2036,9298122851643283644447),(2037,1116958681976946713),(2038,83572547641368),(2039,74357719596934552620417159),(2040,14315123785353289572356),(2041,9445859000900963131591),(2043,981897982155915292),(2044,1040457421896999081),(2045,77380587633858429484122274),(2046,141302344679536),(2047,702645114417979416),(2048,70126147164347283568476294),(2049,10847144917140509089798),(2051,490925348289396781),(2053,508963386433019912),(2056,16107372656),(2059,7047484998006234005660),(2061,9150598490336890331256),(2062,1153054010859290769),(2065,896268008732377110),(2067,6789217066326187851933),(2068,9335174029560946065580),(2069,508963389318815791),(2070,1013431426018943123),(2071,62129655373872),(2072,139103724904655),(2073,1117016417612955768),(2075,70126184003803232857030790),(2077,9298240007367076315293),(2078,1121531562514907305),(2079,1010193228122421062065371955266),(2082,139100570427549),(2083,17614360195764928077432756408097587204),(2084,837766848812695697),(2085,62129655382077),(2087,136904298537113),(2089,1044961022799544357),(2090,12819284141),(2091,18777495628445988958152673955387047944),(2092,1153058410315161801),(2093,1085494517682479270),(2094,119860593524766),(2095,423386199232012295),(2099,981897982156275784),(2102,139104932864184),(2103,79792683087188193097859076),(2104,123155772080153),(2105,810742502202318983),(2106,71335183677961894102442152),(2107,1116958684124471349),(2108,1067456477390938266),(2109,1026875697132134455),(2112,72543223797123918272233608),(2113,262463237855265752722788368388),(2114,77380587633869427754893521),(2116,4169459596754308898825),(2119,328789163828887559),(2120,1139547610426384585),(2123,1121498023382663192),(2124,860244157368016937),(2125,8560226109437932413063),(2126,84122707042437),(2127,136904701681871),(2128,139104932995303),(2129,1842034377115516977),(2131,70126220762173494240026786),(2133,16643981337),(2135,11275083816),(2136,1139547611433074913),(2137,16107044889),(2138,15301640217),(2140,123157516566553),(2142,75264155698159163523276841),(2143,1107986675685154966),(2145,60451899299897103981346840),(2148,127008962584740),(2149,62127776047141),(2150,123157382332441),(2151,40134926172177),(2153,15032631321),(2154,1835033),(2155,1044962122512277637),(2158,936857034120347781),(2161,12214255641),(2162,85772107767832),(2163,8560320698224447987848),(2165,32989308690452),(2166,15033630744),(2167,1008859098928046130),(2169,684594975807545368),(2170,30240126902292),(2171,423386197420032007),(2172,85772108308504),(2174,30528181174660752589791238),(2175,125908712800453),(2178,51683154124822),(2179,15235514437),(2180,391853304252145685),(2181,8264961052936457592857),(2182,1747451636101980164),(2183,364833905914200072),(2185,139104932913377),(2186,1121523315573915849),(2189,69822882358438749249249304),(2193,16643981341),(2194,92368641335345),(2195,30240126787606),(2196,16980517089),(2197,990847447385677865),(2199,1008859098928046103),(2201,454896551404675113),(2205,1182078346348020445500741730946190732085747743),(2207,90716957892709),(2208,1116958684795822135),(2212,1153058410315260105),(2213,900773257627107383),(2214,16712081637),(2217,15906603213),(2218,5192923331761425220963174599852246),(2219,69521499255630490960830505),(2220,1139533865859792992),(2222,1008859098928046133),(2223,9445858998152788189403),(2224,15033663584),(2227,15033761832),(2228,8264605268565895340073),(2229,9445746397716005118153),(2231,633901773749012336485741346912),(2232,33551602487808252008824862),(2233,1035883995227152437),(2234,9335137996915435036834),(2235,950316152532951113),(2236,1278049),(2237,16107044961),(2238,232759023551496071958751133700),(2239,92369178075176),(2241,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193e29a85411f8d 0x27fa388c3591561 0xc241148733859e 0x2fbc18d80991cde) (w 0xef45f447698bf2 0xff61fe81ba8f87 0x25261dc84b30849 0x2b623b4c1df0ed1)) (q (w 0x262a022c0450086 0x1ab47ed498b8bd2 0x2efc05989b2939f 0x14ce36885328167) (w 0x278e17b900305f1 0x2b3a4ffc7471b49 0x4562517c6e90d46 0x17b486b4ac98a86))) (q (q (w 0x2e2de800a959f 0x386256cc10d1899 0x179c3294b318ea2 0x2cd63a88bf08ca7) (w 0x3812347c4d70d1d 0x15c45ee4b438ada 0xd163a1834496af 0x371a053c011014d)) (q (w 0xcec1724b9d87d6 0x2bf62b88afc85cb 0x1a42144c6b90511 0xf346cf41898312) (w 0x4767ee811c8d23 0x3da583cdaf160d 0x1b5c4be40f79c2e 0x160e03a858292fb)))) (q (q (q (w 0x3242287c1f30a1d 0x96c0a54bad8976 0x2c7212dc91d163a 0x2c7248ec17f1e22) (w 0xeec4584bdd931a 0x1d3437b915e9163 0x1b4c5038bd497d3 0x2fc60098a0697ab)) (q (w 0x1ae4549827b0bb9 0x8cc5d44c4d8d9e 0x1bac28587089753 0x11a632584688a17) (w 0x20ba135c26b03f9 0x194a6cfc1070216 0xea400d8a2707de 0x138452a846309a2))) (q (q (w 0x352a1f7c59909ca 0x382a6e3c8e3064a 0x419a6e5c6d10ad6 0x16da6eac5350a82) (w 0x2c4334e059dc6 0x385601888da8017 0x172270cc17720dd 0x10122e4c26f04ee)) (q (w 0x31a71bc4071dda 0x3d347f44e6f974e 0x115c29a8fbf08f2 0x133c7f445818b02) (w 0x346a7cac45509ba 0x3efc2b2894f17b2 0x23d415f858b1b62 0x7c44858f45064a))))) (q (q (q (q (w 0x22242c08f951112 0xc9447a81f11216 0x347444445819e8a 0x16042c74d1b857e) (w 0x1606421856b0e96 0xde25abcb570b1d 0x1af437c82eb20aa 0x1cdc39e8d1d8b62)) (q (w 0x383c68b87bd1a86 0x1d2c36584cf1e9a 0xbbc70380c70ad6 0x31e48585811a36) (w 0x1bdc1a183df0fb1 0xc0c39d873d0d76 0x1d2c3658e071a96 0x15ac0c180c70ad6))) (q (q (w 0x115c2c740c7917e 0x1d2c2b580c70b16 0xd0e57c8518818f 0xc2a2c0c74b0b15) (w 0x1bcc48547d9986a 0x253c3638e6f03e2 0x23c09340c7818e 0x31e3a580c6986b)) (q (w 0x210c68bc15d1111 0x2222063c0c71a37 0x15146d74d4381da 0x3e561e38b229cdf) (w 0x365a7cec1c91321 0x33ea7edc4d10a6a 0x348c3344fdd87e6 0x3fa676288888cd3)))) (q (q (q (w 0x1f9a022c0410089 0x35ca3f3c10b020e 0x2de46b9ccd90d86 0x2f9c60a4ff59692) (w 0x219c2a28b070b12 0x10cc0b08159103a 0x3a32583c889117e 0x16244a7855717b2)) (q (w 0xe0c18b854113d6 0x2f6608c8eab1112 0x2f62755c4d11cc5 0x2f662a084e508aa) (w 0x22fc5ec8c130fa5 0x20742568b068fa7 0x3aac3e98fbf02c2 0x22223e9c95d1112))) (q (q (w 0x1f4e3e988bf82ca 0x2eca50ec2c91439 0x108a26bc10709ae 0x44fc1744b0787c6) (w 0x38c44294bb38c5e 0x23e471808f0106 0x21bc7cc854513c1 0x26da047c08f14c6)) (q (w 0x26de237849b092a 0x1e64244910f080d 0x1fae32f87e90fd6 0x1d347368fb31f35) (w 0x18d46108e6494c7 0x1c2438586a30dd6 0x19b472f874097b3 0x2f3447582970d9e)))))) (q (q (q (q (q (w 0x1c243858bd90dd2 0x11ac46f836306a6 0x1a1c13b839886a7 0xa5c3e48f990942) (w 0x1bac31a8bcd0f2a 0x237c47687090e16 0x3d6c235835306c7 0xc44472813b0a4a)) (q (w 0x239c7cd874d11e2 0x12863a68dac86a7 0x2c523e4ced711e9 0xed41cc87010afa) (w 0x3af4330820104ee 0x1efc3ca87ef0f56 0x237c47685a10936 0x322423882a10c5e))) (q (q (w 0x35ec380457d8f92 0x2c5438581990dd6 0x1692330c62f185a 0x1a8c37582770c52) (w 0x11c44828b670732 0x29d464482a11a9e 0x15b47b346298c5e 0x12345008fc5120b)) (q (w 0x142447388e3181a 0x1984314835d1e2a 0xa846a784710afa 0x1f243178a751912) (w 0x178a284c8df11da 0x19861e583ff1952 0x9cc38084010401 0x285478a89db162a)))) (q (q (q (w 0x14241fc86190cc2 0x18a41ae834f06b6 0x19642388c890afa 0x3a444728d4f14ea) (w 0x7cc2ce88df11da 0x1f24475862f0cee 0x20b2200c6db0542 0x280436186bf051a)) (q (w 0x214c2fa86c9114a 0x21342928daf1c62 0x238a284c7c90a5a 0x1f2431785091b12) (w 0xfb46ff45098542 0x23ac28488e707db 0x23ca284c40111e6 0xfa403f457d87da))) (q (q (w 0x106c2c98c1c80ff 0x14f47e283e11b6e 0x238c2fa8a01222a 0x1f24317848d0936) (w 0x239c79b868911e6 0x1f2431785090afa 0x100647584010542 0x353a284cf6509dd)) (q (w 0x239a2bec62f1e92 0x322461085a10cfa 0xd3c1ad8a750afa 0x324c31483ad181a) (w 0x100431788df11da 0x111c34444018f92 0x18bc2d08c3a8afb 0xebc64484088c53))))) (q (q (q (q (w 0x1c062f78e108cc3 0xbda3e4c5451971 0xf142724adf95be 0x8dc1308a4a878b) (w 0x986272899d17ba 0xab2525c5f71c0d 0xfb47da42ad8566 0x2f6636e8d5e87db)) (q (w 0x1afc6e7803314a1 0x30863a481f0983b 0x1e82654c35d1d91 0x11641fe4cb98d56) (w 0x35fc5138b9704be 0x33ac67d43fd9792 0x32c60d48cb0972f 0x214a57bc0a315ed))) (q (q (w 0x19f47cc4cfb83d2 0x49c0438035100e 0x17b40d58bee9abf 0x14946128ed097df) (w 0x202c47a862f185a 0x141a6c4c3ed11e6 0x36241f8897d0e6a 0x1b5c0c781a910a6)) (q (w 0x2fbc474876911e2 0x8824bec3ed1122 0x2fec40380932092 0x25f4188880b11ea) (w 0x1da44718bef11d2 0x224406983ed11e6 0xb443608a0f0612 0x284460d88f1059e)))) (q (q (q (w 0x34e4378c5f03be 0x3e2c04d80351e2d 0x88c72d82af04b2 0x17485381ab17de) (w 0x26e0ef8e810bda 0x2340448b051051 0x202c5fc88f48113 0x201c0b98829021a)) (q (w 0x884478828f055e 0x26c47481df1832 0xfb4479889101a6 0x1da660f8dfe8137) (w 0x34c471809b0112 0x2240d487688113 0x13ec3a0408981a6 0xb3c1228ed50cde))) (q (q (w 0x281c7ef86bd0d82 0x77c36b88910112 0x32c43b4408981a6 0x34c04485f9214e) (w 0x37fa044c1df1122 0x2240f982ef13f6 0x26e35887408113 0x1aec2648d530e81)) (q (w 0x3e8453188e681a7 0x224460840111e2 0x43fc7498fc48353 0xcc4264905689f7) (w 0x7041448ed514fe 0xbbc0c781b703fe 0x29fa198c5990b7a 0x289a3b4c2451526))))))) (q (q (q (q (q (q (w 0xef427285b308c6 0xfb4479880b12fb 0x16643e18768941f 0xf2c06985eb0302) (w 0x17ac50786631ee6 0x166447286d71122 0x16d23e1c1a911d2 0x11e454986451dee)) (q (w 0x3dcc55581e519d6 0x1b5c797805f0bce 0x157c0814a0f8b32 0x3c1427984ef00de) (w 0x30c7d28cd3080a 0x29a45138853075a 0x7a41f9843308d6 0x23b471485dd0796))) (q (q (w 0x166446086d711be 0x202c478808905de 0xfb447988e511c6 0x1ac451d8c1e9423) (w 0x174c2cc846519d6 0x34c6ff81191422 0x6a44748a0f0796 0x1b5c47287c31122)) (q (w 0x3d2c2b387569477 0x4241d086b10e82 0x28ec1f98017001e 0x284440586d70ba6) (w 0x22441f688f3141e 0x23a46ff81190f86 0xa8452e45d38352 0x2bec3b486f709f6)))) (q (q (q (w 0x23c4460885309a6 0x1f0c4488089141e 0x17940f481e50382 0x23a42cc86d70ba6) (w 0x6dc27d4a118352 0x13ee44886f71526 0x202c7e283e70ead 0x13ec7a58891141e)) (q (w 0x174c2f281e51422 0xfb447987c30dae 0x28ee0d488e90b32 0x1d0451d84d11ca9) (w 0x79450883c709f6 0x166436b85d30bca 0x213227dc1a911d2 0x58c403815b1636))) (q (q (w 0x121c2b6886f11ce 0x14942ec415b88f6 0x1ba454984e3036e 0xf1c0ad87410d76) (w 0x3bec0d2415b9122 0x7f4100806f00ce 0x134c3b482470542 0x13ec0ad88530186)) (q (w 0x17940e081e503d2 0x224450788f10ba6 0x23d446086d711be 0x238c6ff85991016) (w 0xfb404488f30f86 0x3f120adc1a911d2 0x214c57d86f706d2 0x166436b81e90ba2))))) (q (q (q (q (w 0x1ec09341638cda 0x2bec71f8853100e 0x22443b481630d62 0x6a447485990dae) (w 0x198c478866f0cb2 0x307c3e188e302b6 0x33ec18941639bfe 0x307c0b186c309a6)) (q (w 0x2be20b1cdff0dae 0x121e1e385b308c6 0x13cc01e90890661 0x3e346ec80e50246) (w 0x3f1422d84870ba2 0x224436184c909a2 0x19642cc88c111da 0x2394471866311e2))) (q (q (w 0x6a447483c71bfe 0x58c00783f30112 0x13843e1815b0cda 0x6a44748163078e) (w 0x20a453190cc8247 0x23a420088f10622 0x2240adc8c11166 0x224c40341238246)) (q (w 0x52a0b1c74d02c2 0x30340d4c5450146 0x5841cc88070696 0xacc7bb43318542) (w 0x15b47e2864b0c2a 0x23c45f4874d02c6 0x202c47a88e50662 0x56c4f083ed11e6)))) (q (q (q (w 0xdec5f8886f1182 0x10c2044c0890246 0x3094201412388de 0x23941e88589091a) (w 0x23ac2ab8fb51d22 0xd4c414415b8112 0x15144268c0d02d2 0x155c7da857502b6)) (q (w 0x58e2a189fe82b7 0x155c0b1815b11e9 0x56e44886d31f6a 0x31821a9cfd11f69) (w 0x23a44788595184a 0x238c1a98d970942 0x155c0b188f502b6 0x23ac44886d31f6a))) (q (q (w 0x30341b1415b8112 0x14947ad854508d6 0x23044fd8dd282c7 0x365c60f88e90802) (w 0x23c447182ef1b5e 0x3ed42ba88f102c6 0x23cc188880b11ea 0x70404d416387da)) (q (w 0x1b4c2e185c70cb2 0x12c4047841c8137 0xf2c5ff83d10772 0x23947da808911d6) (w 0x30ca047cdff0622 0x22d453188f10c5e 0x13bc4d986a50996 0x1fdc22288e9011e)))))) (q (q (q (q (q (w 0x237c2b3856d1f8a 0x3ed40ad808911d6 0xc4440588f511ca 0x23e1f688f31bfe) (w 0xcc40e8834f0671 0x19741bd8bf110de 0x2a8473285c70136 0x1a9435480e51916)) (q (w 0xf444c289930d5a 0xbbc47688f102c6 0x23c472815b1f6a 0x202c47a808911d6) (w 0xfb44798dff0622 0x303a047cfb514c6 0x224446089fb115a 0x26e04784d305de))) (q (q (w 0x16246af84db1b9d 0x185c28788071b36 0xfb40f984d107f2 0x56e478840111d2) (w 0x56c4718d69024d 0x13cc2ab80e50136 0x134c264889109de 0x22404784cf11ca)) (q (w 0xefc581841c82b7 0xef430841639b5e 0x3a2c84d81f3083a 0x58c60f88530136) (w 0x56c1e58bff1ad2 0x134c04483ed1122 0x23c26788e509a2 0x2267da8dff14c6)))) (q (q (q (w 0x1d8a047c0a50179 0xbc101409b8702 0x18dc14d415b8052 0x124c2ad857e82c7) (w 0xc461c08f408537 0x5b44268e3104c1 0x3ed46b18d9b100e 0x2c0c1f688f31016)) (q (w 0x3ed47b3870c8663 0x86c43743318662 0x22446e83310aae 0x412c383408991ca) (w 0x1a7a198c4970c6a 0x3a4404443398876 0x16624180588113 0x2d7a135c1c304d5))) (q (q (w 0x113455343538ada 0x159c2b68cc486c7 0xfce0168d7a87db 0x10062cc85e71aed) (w 0x111636786f70e75 0x47222dc9cf18b9 0xe041214487862e 0x1e1c3bb80e1188e)) (q (w 0x90e01581a30f12 0x24ba249d0f7168d 0x15c462444db8062 0x100c5b5868689f7) (w 0x17666e688488ba7 0x37321e2c5410789 0x2fcc04446158216 0x121616384848c97))))) (q (q (q (q (w 0x262a34fc56f0671 0x4cc4f346d78cc6 0x31aa099c6f70ade 0x149452c470d86a2) (w 0x13b627687408f0f 0x269417c826f208d 0x20c42447c3857e 0x9d23fbcc35024e)) (q (w 0xf8c20d42758a82 0x202e6d48b22900f 0x4a2004c0090111 0xc44c04829821a) (w 0x214e1618f56909b 0x21be088810f1091 0x195a448c5451c61 0x8cc32b48ad88c6))) (q (q (w 0x230675f81409167 0x210a46ec25105c1 0xc44a248df8fa6 0x2396018894091c7) (w 0x17a42cc8dbf1791 0x17a470390b891cf 0x239a474cb79212e 0x118c1a148e78376)) (q (w 0x39ec32a8433086e 0x16d413190788687 0xda47de48eb9312 0xb4c00b8b9686d3) (w 0x1344513872b077a 0x166411b8369086e 0x427c1a1872f0e4a 0x20b44748e030d92)))) (q (q (q (w 0x1d2447f85e90b32 0x96c2da43439c06 0xca43898545123a 0x16641a185750eaa) (w 0x23a45bc8e030bd2 0xf041f78d7e84b7 0x17a42cc86c9077a 0x380c85e876c8687)) (q (w 0xd0c47d88e91186 0x1d2412d8895120e 0x37446e6425b9c06 0x43fc52a434387e2) (w 0x2e7444a87f5019a 0x17a447484cf0686 0x2b721b4c6c90b32 0x17a42cc83690076))) (q (q (w 0x96e2f489c104b6 0x35fa1b4d0bd1195 0x2be453483c708c6 0x21241f7c5e90b32) (w 0x1c942cc86c915f6 0x1b5c7018599105a 0x377c86143f18bd2 0x20fc41382a107e2)) (q (w 0x19647728e7302ee 0x1b5c2f48599105a 0x1c4e32a8e7a87e3 0xda67728369125d) (w 0x252a392cee51b01 0x2741f88ca706d2 0x1b2473987250fda 0x96c1f885e90b32)))))))) (q (q (q (q (q (q (q (w 0xda612d83f12142 0x33fa1f8c6a71a7d 0x380c2f48e730e96 0x1cae063895c8e4b) (w 0x96e12d83690e49 0xda637d85171141 0x20aa28bc5251f9d 0x23fc58886fb82ee)) (q (w 0x292c68085f70d92 0x1cbe71888488e4b 0x63c2d2476d9b5e 0x270c19e482d85d6) (w 0x230c4838da31216 0x225612d89010e4a 0x1084450c3bf1091 0x6140b888fe91d3))) (q (q (w 0x368c4858def109e 0x2bf2476c901120e 0x23f2478c66d07d6 0x438c51e889511da) (w 0x225639288c304b6 0x1c8a476c4b90b21 0x3434485454b8a96 0x39c459147238ede)) (q (w 0x23ce5a4825b03f2 0x230c12d87231201 0x241c47f849b0e4a 0x1c8e44a8b4911f6) (w 0x22487184191055 0x41b4372890b1b46 0x241c46188950e46 0x4c12d86c91202)))) (q (q (q (w 0x225675887238e4a 0x209c47ac31f1a95 0x1c8c44a80891b46 0xd6c3ce498b8e4a) (w 0x20dc47a87229367 0xb724c5c25b1316 0x27861ac89cf87e2 0x11542c849fb8c5e)) (q (w 0x1d2c5a18df119c6 0x137c27284d10a8a 0x381a4ffc25b0a8a 0x368c42d4a0f8bea) (w 0x96c12981691423 0x2244ff898b0e4a 0x2e648584253912a 0x2cd406348958d92))) (q (q (w 0x252a129c2531317 0x22566978ca7112a 0x235c3c3c7872255 0x22444a80c706b2) (w 0x96c1298eb112ca 0x218a063c7230e4a 0x281c5bf8ab302e2 0x25640098ae3157e)) (q (w 0x2dfa129c2c90632 0x5dc4ac4895871e 0x28ee5a4833c93ff 0x259452ec3590f0d) (w 0x31c129808911ae 0x28ec531c9810e46 0x1762534c25b0e4a 0x43447945d990de))))) (q (q (q (q (w 0x29fe52e898091e7 0x1c945314aa791ae 0x23cc3914a6384b6 0x5a44fa886291e7) (w 0x298c26788f3107e 0x2db2531ca691296 0xb4643785d905a2 0x5a4431855114fd)) (q (w 0x1766267896509be 0x17644a583fb154d 0x224531831f107e 0x96c4b288d704a6) (w 0x94e06387230e4a 0x20cc6d18ca71085 0x94c12d8177106e 0x1c8c18c8089063e))) (q (q (w 0x1c8c18f872522fe 0xd5c6f7881e87f7 0x245c41b8da31086 0xc6404483fb0d16) (w 0x209c129825b106e 0xfee3928723063e 0x17661a5862d19d1 0x236c317851713d5)) (q (w 0x368c49f4517919e 0x5dc1fd4a639266 0x4c44a8d1087f7 0x224654884b0592) (w 0x1dbc46d88cf0a2e 0x94c391872504b6 0x81c5bb451787f6 0x133c4ee81830a06)))) (q (q (q (w 0x60e1fd87230d92 0x2abc04481971859 0x133c01d84df0a4a 0x210a103c8370c5e) (w 0x43443782070ede 0x94c391825b0306 0x2aba0c1c51707f6 0x5dc0c1403b8076)) (q (w 0x24bc19e8a628307 0x145e6d1894e840f 0x368c4218a350725 0xfec0c182070ede) (w 0x5dc129825b0e4a 0x4140438848840f 0xe4e795812f1ae2 0x20dc1c981791025))) (q (q (w 0x1c8c1fd8177040e 0x81e1fd8b4904b6 0x20124eeca3b1195 0x23248bf839317f6) (w 0x277446d87231692 0x233c12983fb0306 0x81e392825b040e 0x32a442588951565)) (q (w 0x2d2419e8ae311b6 0x232c46782c90026 0x298e2968ce093bb 0x18bc531839f10a9) (w 0x298c654881e94c7 0x17443a046498c92 0x34e41858aff1d2e 0x2bb4739901717e6)))))) (q (q (q (q (q (w 0x2d2468886491e76 0x343c16488950d92 0x237a2e8c9dd0026 0x4c68785d102ee) (w 0xfec0c182070112 0x31c391872504b6 0x3dec557418384a6 0x81e4a88ae30696)) (q (w 0x25041038a3b12b9 0x26ec01d82d0840f 0x1caa01dc207099e 0x23cc4a0833d1b46) (w 0x254401d8089119a 0x1c9439182531692 0x81e0c180c704b6 0xec0448da31199))) (q (q (w 0x254412987250e46 0xb46063825b0306 0x25046f78fe710b1 0x20d4168895d194e) (w 0x1c8c01d8089040e 0x233412d895104a6 0xee39280c70306 0x81e044868b122d)) (q (w 0x2502168cdef10b1 0x368c4ae8ca7040e 0xd5c16842078112 0x25746538941040e) (w 0xc7c18c80891b46 0x60c4a888cd0076 0x1c9439180c704a6 0xefc540403b84b6)))) (q (q (q (w 0x5203fc07f105e 0x3d2a063c5490a72 0x52a0c1c6630d72 0x297448042079566) (w 0x96e459869a84a7 0xea168ca9103d6 0xd6452c43fb9c02 0x19266f284de8ba3)) (q (w 0xee01d874907f5 0xbaa1fdc2630cad 0xd645144723859a 0x427403d83a88e4b) (w 0x156488248b3824e 0x26ee1b08ec691e7 0x74a4eec64919b1 0xc9c74341d384d2))) (q (q (w 0x28ec30d88349477 0x28ee2fb86c9064e 0x3edc080802b0ec9 0x3aec16d82dd1e3a) (w 0xbbc47b82ff05f2 0x28ec7224a63857e 0x29a608588489477 0x36c42c884551d11)) (q (w 0x29fe26f84e509a2 0x14942a28ce1103d 0x20dc3178a7f1503 0x1e3c3a5888b107e) (w 0x1cea548d1131086 0xe0410647a38f46 0xbdc24282fa954f 0x3a22242c2ef11ee))))) (q (q (q (q (w 0x2a4441a4aaf895a 0x2bb63368dc29523 0x368c39590910679 0x21f4436888510f2) (w 0x1e8c4424afd8ad6 0x3644395835910fa 0xe0c5d3808915fa 0x1b243a586331c06)) (q (w 0xec524837b0076 0x3fd23d1ca911476 0x2fec4088afd9aca 0x368c0448b491262) (w 0x1dbc3958b7912a2 0x2c0e466863312b2 0x40a429f905522dd 0x44cc1a5871f18a6))) (q (q (w 0xbbc364804910b2 0x1d0c378803b057e 0x25644a88da30e56 0xc9404488cd0c66) (w 0xaec39540499606 0x22402485e91382 0x25641508b03064a 0x1e8c54888cd0c66)) (q (w 0xafc31240499476 0x1cac312c3590a7f 0x12401d87a32226 0x1c7c38088d68e3f) (w 0x1c0651d80490d92 0x285a38fca691a0d 0x1c0404483250832 0x1c060c38a910d92)))) (q (q (q (w 0xb7414b80471e61 0x3dbc17f82f705b6 0xafc17788f70732 0x233c38e86ed06b2) (w 0x2e9c0448e0311a6 0x361c01d86c90e96 0x1c043a58ba70112 0x1e8c36491130e56)) (q (w 0x12654880491476 0xff2380c80b0111 0x166436485f5142e 0x23dc1af8edc87fb) (w 0x1e8e16d871d85de 0x202e84f83bd07f9 0x41ca169c23705a5 0x289c7ee8a170ca2))) (q (q (w 0x17a484f8d7f1792 0xec17786c90b32 0x1c7c0838d068ca3 0x234e39683ef0e3f) (w 0xf8482d909b05a1 0x122168c665094e 0x164c4164665945a 0x3bd2416cdb70d82)) (q (w 0x6347674a6989a2 0x41d2548c62f1562 0x1a340bf4b0384b2 0x1b246f88a171272) (w 0xa320bfc5e90b32 0x1a34473828d85a6 0x1b242da89df0dbe 0x166451d803b05de))))))) (q (q (q (q (q (q (w 0x5c0248d8b0bd2 0x6d46ac808885a7 0x6ea346c18f0076 0x1b24169868d142e) (w 0xb4e2f486fd1476 0xbbc3648c0b1a79 0xc9457e468d8076 0x14fc62e87ce9273)) (q (w 0x1f3e15f82ef11ee 0xfa45968bc7098d 0x17a42cc86c91712 0x103c05d8e84898f) (w 0x131c401828b0816 0xff41dd87131606 0x1b240bf8a17213e 0x15d451d803b05de))) (q (q (w 0x17a42cc86650dfa 0x146205dc0491b16 0x285c21984371476 0x2ec605800f05a6) (w 0x28ec01d82ef0d92 0x362c2f485990cca 0x29f42cc87d70092 0x29c469f40bb8092)) (q (w 0x45ec6d190ae82ff 0x22449c8e8485a7 0x28ec02480bb05a6 0x221205dc6770cca) (w 0x12405d81650c66 0x35946b887de8177 0x35aa169c3251d82 0x1cb4261871f001e)))) (q (q (q (w 0x27f4701909f0cde 0x21f42cc85e91b16 0x3a1416980891b46 0x2084442886d108a) (w 0x15d451d803b05de 0x1240b880bb030e 0xb4e296843c8177 0x18cc05d81650091)) (q (w 0x314c1a583988177 0x390c5ec43fd8542 0xff2205c4d50ade 0x102c4788ca319ce) (w 0x1dbc4e086f11be2 0x25a44b288cf1572 0x2ec01d8a3b0d92 0x270446943fd8c66))) (q (q (w 0xff42f48d8b1c06 0xff60c380490c66 0x239c1e180170519 0x202c1f786510d1a) (w 0xbbc3648a171382 0x17a42cc8a3b0076 0xa3636b80491b16 0x25a44a18ab91fb1)) (q (w 0x2ec51d83fd051a 0xb2c1b48e88851b 0x28ac7fd824518a6 0x282c337832913f2) (w 0x362c84f86f10e86 0x20dc42185990bd2 0x28ec01d82ef051a 0xa3605d81870092))))) (q (q (q (q (w 0x22fa1b4c6bf19b1 0x27721f7c0490176 0x3b521fec4cf1bf2 0x1d0c6d241e783ce) (w 0x14ec6fc8ce28817 0x133c59189eb1bda 0x103e1f7828d0b3a 0x215a21bc17110ad)) (q (w 0x12468a81710aa2 0x103c19e87432142 0xa342ce8a3b07de 0x44e0898de6867b) (w 0xcf21f7c4b50849 0xb447df440f9386 0x3a8c4338a691402 0x17d4372859d05de))) (q (q (w 0xec15f833d0d92 0x210c3e98089032e 0x28ec20788db051a 0x70455e42d18176) (w 0x3efc1f0866d0bc6 0x5c44338a691402 0x1f4c04482d11302 0x28ec207884311b6)) (q (w 0x17d414680bb0092 0xd746e04049867a 0x12947458a768177 0x54733428d8962) (w 0xcf600983a685a3 0x2564207c62f19c1 0x14f439588590c66 0x2712258c5250a76)))) (q (q (q (w 0x16f436d8aff0dfa 0x2544258801f07f2 0x12d652a83b9077a 0x2564317860f1059) (w 0x254439585f50c66 0x12d42a88a55077a 0x2544258801f0a4a 0x12c652a83b9077a)) (q (w 0x12c425ac1770091 0x1fc2548f028963 0x21644088a690a9e 0x12c425a816902e6) (w 0x283c04485f50092 0x130e534801a8963 0x2044500807f0952 0x20bc0b4817310b2))) (q (q (w 0x17d46d78e310092 0x1fe50784b1096a 0x79a258ca4f0091 0x64559836d06ce) (w 0x35bc11b81388033 0x118400c814905d6 0x3c71884e50792 0x1240bb84b08033)) (q (w 0x79e15182028293 0x137a151c78f0291 0x21e2263c1491686 0x1242b5851982ba) (w 0x161c24686888c1f 0xa8430781f90ec2 0x252c0a4874b0546 0xa8c0fc889f1196)))))) (q (q (q (q (q (w 0x21120fcc1491116 0x408c00c460f9af2 0x336459c84c90d7e 0x640b4860e8033) (w 0x155c2b38be701e6 0x16062c081488033 0xa8c703889f0031 0x1242ba872b03f2)) (q (w 0x52471888490076 0x660a491130b02 0x134427283c519c5 0x524263801909be) (w 0x66044807f0546 0x52626f8d391001 0x1cda0fcc35d10ad 0x1b245a18aed1a3a))) (q (q (w 0x19b4545803b05de 0x1d2c2a185450ada 0x131e00d8c988547 0x1d2c7018cc90546) (w 0x2502151c5410a6a 0x5dc498458182ee 0x12415190708c1f 0x22403f8019096a)) (q (w 0x289c84f90fe8ca3 0x21f2332c5990bd2 0x21b443b8885073e 0x227c0248a4f02be) (w 0x14f42a786330cca 0x2812151c2a30aa2 0xe7e39b89990d7a 0x22400c82a30ca1)))) (q (q (q (w 0x14e4263401980fe 0x131a03fc549205a 0x156476542a3803e 0xb4600d82d0898f) (w 0x26bc6d2864d07d9 0xca2328c7511146 0x1b2454586e30bee 0x12408c803b05de)) (q (w 0x19963a1801905aa 0x153629d854d0545 0x12401d89ad0031 0x21e40ac88568d1b) (w 0x1c4e57588588daf 0xafc53481770e56 0x1994024803b0032 0x1344282472d803e))) (q (q (w 0x1cb41f4833d002a 0x78410888e8867b 0x1cb4194833d0bc2 0x12408c803b05de) (w 0x1b24372801905aa 0xcf62fa8db70bea 0x6415f81770e25 0x313c53480490076)) (q (w 0x5cc408433d867a 0x178c1088673096a 0x46417783290cda 0x12401d801905aa) (w 0xf842fa86c90dca 0x5dc3954211867a 0x19940248211067b 0xfa625a872a8423))))) (q (q (q (q (w 0x25c1f745e18cca 0x20440b9804887df 0x8442fa83b907de 0xbbc3648a5f096a) (w 0xec00c82d50232 0x84650785f50092 0x244a1f7c0dd1e15 0x1e8c17c457d8afa)) (q (w 0x43fc67145f5857e 0x27ac27085350a82 0x19ce2678b330422 0x4400781130c91) (w 0x46401d82ef0d92 0x7a089c4cf0092 0x21240668e310a9e 0xd042318c9c8e27))) (q (q (w 0x8406690ff1fee 0x2b3c5ce80130e26 0x3c7c2f48599099e 0x1cb60e08e74819b) (w 0x2164267811319b1 0x1c4a339c2110ce6 0x133c08980cd0686 0x166401d82ef0d92)) (q (w 0x229c339909f0bd2 0x12d4339878f10b2 0x292c46540cd8d1a 0x222c4a580190a2e) (w 0x250a089c0cd0cca 0x44e06681130f1e 0x33408984b51281 0xbbc1948b78819b)))) (q (q (q (w 0xb5402481190076 0x3bc79941138032 0x70c17788f70f2e 0xd0e15f80f305f2) (w 0x4432339c37d1e4d 0x19cc1a1468d8f2a 0x2582339c2bf1652 0xec0f986730226)) (q (w 0x44e00c80cd0092 0x233c4a885f70c35 0x44e25a81130d92 0x44c7bc878f10f5) (w 0x33400c803b096a 0x381c25841138092 0x3de443644b1896a 0x334024803b0032))) (q (q (w 0x12c625885f78bee 0x36c4339c5670545 0x1c52389c8ed0b16 0x3c2c1a880d71902) (w 0x309c5728b2907de 0x23dc08984b1032e 0xec02482bf05de 0x3de443b41138032)) (q (w 0x33400c80490076 0x17d2089c2110226 0x3c2c1f7819701ae 0x199408983e88423) (w 0xd7c80387068227 0xafc594834287d3 0x28a407787968687 0xafc17788f71652))))))))) (q (q (q (q (q (q (q (q (w 0x25d4108896487df 0xafc2f785e90bee 0x44c01d80f30032 0x6602480cd0bc2) (w 0x12d4319861b12b1 0x6608986c90032 0x20c201dcff31a05 0x21dc827804982ba)) (q (w 0x222066ce070c1a 0x3a2c58341138646 0xdf404d42118546 0x40dc0078d508137) (w 0x138435a8d69142e 0x38d41de86010032 0x12c61df90368647 0x137a25ac5511b5d))) (q (q (w 0x444f745e18a76 0x644cb8f4c8bd3 0x1b1c2b383388bdf 0x43fc64e43398032) (w 0x17522fbc54d0beb 0x1b442b8898f0902 0x3bf431c87c08bab 0x36406f8e9d0ebe)) (q (w 0x28a438586a50dd6 0xafc1b08e990e12 0x1c242368b268c37 0x2ab2236c3610c36) (w 0x18ce39b869d0dd2 0x15fc11a81511349 0x199635d84e0846b 0x1b2603680dd0241)))) (q (q (q (w 0x163c2c8856d0c9d 0x3f1c2b3858a8ec3 0x39b43b084ab0c9e 0x158e28585628ec3) (w 0x28223c7c5f11759 0x2e9a3cac9eb0a8a 0x15cc4de47a38e96 0x26d418f88c30db6)) (q (w 0x1f5e5d980888ae7 0x1c2a401c52515d1 0x15bc4e9480b8c6a 0xb34044482d8876) (w 0x21b618f8b4e859b 0x1022445cae30111 0x9e2204c363092e 0xdb4044427184e2))) (q (q (w 0x69e0d3808884f3 0x222192c3250111 0x6cc04442e985d2 0xdb627c80888367) (w 0x222173c2e70111 0xbac04443198632 0xbb6176808885d7 0x22227cc51d0111)) (q (w 0x6b404443218642 0xc5618a8088835b 0x22218bc3170111 0xb2c04442c98592) (w 0xd9e1b380888597 0x2220d7c1af0111 0x6e404441b5836a 0xcbe16a832e8373))))) (q (q (q (q (w 0xcaa194c2d50651 0xb540dd432b85aa 0xdc61b880888377 0x22228ec9bf0111) (w 0x2b0c044489f9552 0x234e55980889187 0x222068c2d501a1 0x2e0c04448db942e)) (q (w 0x23a655f808891cf 0x2222ebc5d70111 0x2eec04448ed9456 0x244e5a8808891e3) (w 0x22249ccbab0111 0x1cfc04449619722 0x25d663880888e7f 0x2224cbcd110111))) (q (q (w 0x30ac04449af93e6 0x26fe65d8088937b 0x22206ac0d50111 0xb546e749c39c8e) (w 0x274e5858088938b 0x2224efca730111 0x280c044492b9256 0x27ce5fa808893df)) (q (w 0x2224fccf130111 0x3dac04449fd9e46 0x281677f80889407 0x222507cb410111) (w 0x27a40444a179f92 0x28ae813808893d3 0x22251dd0450111 0x365404443c18782)))) (q (q (q (w 0x6fe0df80889497 0x2223d3c2d50f4d 0x2f0c04441ed83da 0xd161a2808894bf) (w 0x92a538c2d5194d 0xb5458e424b85aa 0x29de679808894e7 0x222545cb9b0111)) (q (w 0x10640444aa996ea 0x27604e80888833 0x222556ceb10111 0x4004044411d823a) (w 0x2ae616a8bdc9567 0x247255fcd770111 0x2874044491d85aa 0x1f4e3e98088943b))) (q (q (w 0x3072561ccef0111 0x20040444ae385aa 0x98616a82609003 0x222575cd5b0111) (w 0x2b540444afd9e76 0x237e46f808895ab 0x222243c4870111 0xb546a847238e46)) (q (w 0x1006200808885ab 0x222581cba70111 0x5240444b059ae6 0xe7e1cf80888293) (w 0x2223d1c7a30111 0x6441704089840e 0x14f42a782a2840f 0x2c2e06e8bae960f)))))) (q (q (q (q (q (w 0x2a362ee8a8d189d 0x15fa30dc52d0c35 0x188c30d855b08da 0xbbc47b852d0e12) (w 0x357441f446d86c2 0x18bc540452d906e 0x3a24421856d22d6 0xce441f8275166a)) (q (w 0x1b1c3a59059106e 0x32ac4c1461b9082 0x5a443246239316 0x38bc42385451503) (w 0x9d431186fd0c36 0x21941ae8a90963b 0x2c744b3897f164f 0x5cc40d46238c46))) (q (q (w 0x9d48198545097a 0x163a25ec61b0c46 0xce4151856d094a 0x12f613a84bd0e96) (w 0x3b3a30dc4a51965 0x32244ed46238696 0x173453a827708e2 0x27a40df44718c5e)) (q (w 0xb2c1b382ea837f 0x9ec14280be86cf 0x146c09b4b1d91a6 0x146e35f8dd6826f) (w 0x106c21280531566 0xd3c4d94b2d94aa 0x1c5484787649367 0x202e295880a966b)))) (q (q (q (w 0x14e62b385391b65 0x211259cc4cf18a9 0x2ce400f4b4186c2 0x2d0e4f585410a6a) (w 0x110c00a83a709d1 0x15045a18b390036 0x5626789eb0a6a 0x2222221ccb905e9)) (q (w 0x1adc17444e98062 0x2d262b58b569687 0x2d32221c1c90885 0x2d46221837b1fc6) (w 0x2d5e24680b115cd 0x2d7e0e380fb05f1 0xeec32185fd0b65 0x190e35a84e08777))) (q (q (w 0x1d443aa85171295 0x2db6228863c96d7 0x2dd61ac87091a7e 0x2dde2fe8e1f0849) (w 0x2de61928b431605 0xa7c47a8f3911f9 0x232c0308019128a 0x25040468c57101e)) (q (w 0x1cfc0954b7f8022 0x2e0e5fd880e8e7f 0xc9c0974b899fca 0x2ab628b8aac9723) (w 0x2ab44a5875503e1 0x232c0958bb51a5e 0x152c4a74aad9722 0xd2c1ab835910ae))))) (q (q (q (q (w 0x152e102862d2266 0xc7c19288fd16d6 0x232c00c8945155a 0x2c3c43c4aad9722) (w 0x25145c888cb0392 0x1cfc49c4b918032 0x23f239fc00f064a 0x2ab44a1873f1722)) (q (w 0x15d45bf473f91ea 0xa7c100473f8e7e 0x7c447e493980c2 0x25144658b6b0a96) (w 0x253482789430032 0x252c5c48f448a97 0xc944a180cd171a 0x2c1452586e4819b))) (q (q (w 0x228c06683250832 0x3364a6854b0e7e 0x106636385430ca1 0x224487f84ad04c1) (w 0xce433e8bb10a8a 0x56443c42618822 0x106413086d68a97 0x3343a58d4b064a)) (q (w 0x1ad42d840cd929a 0x2ed466c426196f2 0x106436187d68833 0x180c62c89430256) (w 0x378c4a58b1113e6 0xc9c00c89451cee 0x336220cc2ef129a 0x2a444a1465189a6)))) (q (q (q (w 0x2c4473b86031296 0x10641ac894d064e 0x1b5e04d8ff08833 0x10664a686c70831) (w 0x10644a688b9129d 0xc9c4f2892e8833 0x253420c88fd0d9a 0x23f445e894c8e7f)) (q (w 0xe4c5c147d78832 0x250c19387d71296 0x1cfc20c88fd1dca 0x1dbc4a74419929a) (w 0x10664a683270832 0x4a239fcad90239 0x2d744a147d7976a 0x22f64c3894c9173))) (q (q (w 0x3c044a69059125d 0x3344a08f471286 0x22f447e8019128a 0xa844a687430d8e) (w 0x261e20c88cb1296 0x261c32c90991599 0x10644658019128a 0x1d0c36388bd11fa)) (q (w 0x17ec4e04987929a 0x1bc43a189871172 0x232c4a68019128a 0x22e645e88fd0832) (w 0x23f245ecc211299 0x145c4a588bd2266 0x253c1ac88cb1286 0x25348a684191172))))))) (q (q (q (q (q (q (w 0x7245188a948a2f 0x22e44a7835914de 0xafc4a68019128a 0x106446585171296) (w 0x5e41c9880e8833 0x253420c88fd063e 0x2c0a20cc0cd1282 0x59450d45178e92)) (q (w 0x106419281289173 0x1f5c45c48bd929a 0x250420c8325117a 0x244a066c94d019a) (w 0x334164894d064a 0xc94066873f0832 0xbfa066c94d0832 0x35d220cc27304ee))) (q (q (w 0x3a6438586ed0c5e 0x1064343473f8e12 0x28dc4a047d78526 0x56442b88a31826) (w 0x22e638c86549147 0x2db2451c8a310f1 0x8b47778f69032e 0x2ed4195812a845b)) (q (w 0x16e4132803c917b 0x3c9445e403d836e 0x11fc1d386bf007a 0x1094300848107c6) (w 0x35a43e583bd083a 0x4c35d84cf1c6a 0x7b445c82ea84cb 0x38bc01e82650372)))) (q (q (q (w 0x1b0c21983e3074e 0x10942fe841d0d7e 0xef471a80131ad2 0xfdc02e8126807b) (w 0x10942f584cf007a 0x4c6b483bd083a 0x3fc54f403d9c6a 0x11e416841b98392)) (q (w 0x18144e4842108b2 0x35a426886bf077a 0x99601e8e350026 0x256c2a8816f10c9) (w 0x203a0b7cf851036 0x1d5c01888e502f2 0x12a423d816f0e6e 0xc8c16884a708fa))) (q (q (w 0xa341328e2f08ae 0x1aec26884cf007a 0xf671a80130d6a 0x15047458c510545) (w 0x20c6cb83bd1fb6 0xf42828e351092 0x5be1ac8ae88107 0xd0201ec03d1bad)) (q (w 0x9962aa8c4f0c82 0x5d640f81750ff9 0xa3640e81671085 0x216440881671069) (w 0xf45788ffe8647 0xc8c0ba803d051a 0x12fc25382650a76 0xef420d84570976))))) (q (q (q (q (w 0x375a0bac5fd007a 0xfdc458855509a2 0x5d4273803115fe 0x5ac421428d8aea) (w 0x215c0b588328647 0xa3601e828d1152 0x34ca1a0c54311c9 0x2bfc1fb90c9031e)) (q (w 0xf44ae8859106a 0xa36146834102ea 0x375a20ece35074d 0x10861de809115c6) (w 0x4c1468927083a 0xa3645481750bfa 0x219401e8d331081 0x395c1468983031e))) (q (q (w 0xd8406d8802883b 0x219420e8f911306 0xa3401e83bd1082 0x1d543219148851b) (w 0x1d3c34b441d877a 0x120420e8aff0c82 0x6481b83f70826 0xef40ba88a9051a)) (q (w 0x249c2aa41758bfa 0xb5435f80850776 0x3c2338dd71cae 0x13942fe83bd02ea) (w 0x388c00d4175877a 0x27141d483bb010a 0x2be471886bf09a2 0x17f41de801309ba)))) (q (q (q (w 0xea425383d2851b 0x4c26982d1138a 0x201a16ac5fd077a 0x375a1ddc01b094e) (w 0xa342a7853d05aa 0x10845bb42d582ea 0x5d4146853d05aa 0x10e20bac5fd077a)) (q (w 0x1afc16883bb0782 0x4c5008dd714d2 0xef40ba8a550bfa 0x137425d8264851b) (w 0x10d421c83a90836 0x29542fe8013074e 0x39e2132c28d077a 0x141216ac3bb0966))) (q (q (w 0x9921d3c3c10d7e 0x5d41d383bd05aa 0x3ffc41a42658bfa 0x21640b3881085ab) (w 0xa3401e82d51da6 0x10fc73c84bf1fb6 0x295400985fd074e 0x59e13283bd02ea)) (q (w 0x5d626984d105a1 0x331a132c05d1235 0x1494771428d8d66 0xb568a0895a85a3) (w 0x23b21d3ca070e71 0x2d521d4c7170cd6 0xeee38587090cf2 0x196c1eb8ad709dd)))))) (q (q (q (q (q (w 0xc641a243c18ab6 0xf4e3a68760868b 0x104e25689051411 0x212a20ec74d1b89) (w 0x1086209880502da 0x305221ac173104d 0x49c36785d300b6 0x1844688af90b32)) (q (w 0x18bc5bd8ec3119e 0x123430d86891192 0x10d433e83ad0b12 0x15b441188d7224a) (w 0x104c40284210a8a 0x1e544658e15111a 0x5d426f44138876 0x104c32784e508aa))) (q (q (w 0x52c1a58a908843 0xa8c87f8461119e 0x193c33e85890ace 0x38541e988d70826) (w 0x282421087951196 0x104e0da82ea87a7 0x379a1e9c3d322cd 0x153c68444218da2)) (q (w 0x10fe2ea85f6886b 0x542b5874b0bdd 0x236485788cd08ab 0x1b1c205445787a6) (w 0x116630089c08817 0x236422b85731195 0x3f4a22bcf7507a6 0x1d2c22b4461988e)))) (q (q (q (w 0xf4c46c90af119a 0x115e3668ad487a7 0xa7416d82510d05 0x12c0e8429d86aa) (w 0xd361a690ea86ab 0x2692233c01917d9 0x3a6223dc2ff008e 0x197c1ed447d8d4e)) (q (w 0x25321edc7b50fd2 0x1e6a254c93d1326 0x12ce17788f7166a 0x26943c583811889) (w 0xafc00380c513c6 0xbcc2668b9e897f 0xbce17788f70cd2 0x1e7c0b68cb7054d))) (q (q (w 0xe64623823f087a 0xf4475082f315be 0xbbc47b8d230882 0xe041be84b2854f) (w 0x15ce28c88328aab 0x34e42728a13090d 0xe1c4d345d395fa 0x17be4ff883e8bab)) (q (w 0xb2436989e90615 0x2242a288348bef 0x24ac4ba8bdb1d0e 0x17f636d882511a6) (w 0x11343ce87d10a61 0x3f3c64b82970dd6 0x14b474382bb1a7e 0xe3c41d85fd06b2))))) (q (q (q (q (w 0x19dc4128a07048e 0x20dc3178159103e 0x28fa320c37b1042 0x3bcc567873510de) (w 0x1b4c1bd8d8707a6 0x2f3a321c641013a 0x6ac2d18ff91e5a 0xf4c0ef85ed1d02)) (q (w 0x2742cc86431b0e 0x2094503837b0c82 0x1f45ab84068b47 0x5d4612464180c2) (w 0x30424684b91d86 0xf442a280a30c82 0x441c57d46419072 0x18421c8729080a))) (q (q (w 0x30462d858d009a 0x1904256856d15ce 0x1514288883107a2 0x1fec0d588350146) (w 0xa3c15283d302ca 0x56415d8d87103e 0x281c1c786d306f6 0x168c41c8821104a)) (q (w 0x37041a589748a23 0x14440da89d307a6 0x209450386db06f6 0x5943758ad2836b) (w 0x207c2fe8d3f1f9e 0x18bc6c7918302b2 0x20ec00281b5106e 0x168c41c8821071e)))) (q (q (q (w 0x3a1c3de8834836b 0x208487281b51066 0x15b42928632836b 0x2c41458c110a23) (w 0x28c57380c1009a 0x20d43fd84c10e9a 0xe647438161051e 0x168e4108159103e)) (q (w 0x2c414585110295 0x1d3457380c1009a 0x28c74388350982 0x20840ac87fb103e) (w 0x6d441f85a30696 0x1b4c1c78825140e 0x5843fd82ad06f6 0x20fc4108825071a))) (q (q (w 0x19bc1c840b1836a 0x1b6c06685728517 0xe4624f896c855b 0x127e451831711f9) (w 0xf4a115c22b07a5 0x1b0c17341af835e 0x15ce16682e88a23 0x168e083810b1251)) (q (w 0x1d021a4c2cb0691 0x144428145fd9a82 0x1446085812b00a6 0xf4a319c6bd05cd) (w 0xcc4244641a07a 0xf4a321cd71025e 0x41c61140818102 0x2e94498464f8032)))))))) (q (q (q (q (q (q (q (w 0x23ea334c951007a 0x21fa335c901007a 0x89c1e946798032 0x3bb42758f04844f) (w 0x1f5c3d58a9f0922 0x65c64a87590e3a 0x133415f8c5d032a 0x1012275c3510996)) (q (w 0x1bc01684091a42 0x2764135843d0f36 0x132c154835109d6 0x317400286a5099a) (w 0x802135c2bf1652 0x3dcc4a944eb87fe 0x2544359c3cb07a2 0x155417f471d832e))) (q (q (w 0x1eac71b81f703f6 0x13cc07c875903f7 0x23dc0ca81970e3a 0x2ca462e895505de) (w 0x1c740fd4555857e 0x65c2aa84cd0eb2 0x31745948d59032a 0xafc4aa82ef11ee)) (q (w 0x155607f8d2a83f7 0x3d4a10dc21b1281 0x176c2ee83cb0382 0xf2c39645db81e6) (w 0xdec7a882fb0e3b 0x198c07985db051a 0x74c17f47298d9e 0xbfe0e08d4683a7)))) (q (q (q (w 0xf7a0bfc19702fd 0x17862678e210bc2 0x11ec1b5c02b06d5 0x75c469472d934a) (w 0xc541648f9f0616 0x28404380b68e6b 0x424082828510ea 0x23c439a8b630616)) (q (w 0xb2413c88d317e2 0xb2417383170da6 0x61c42287ff062e 0x5c40b281791d0e) (w 0x2f845578b1c8ec3 0x8040c7806112ea 0x1d3441f82a103fa 0x61c792873d0dee))) (q (q (w 0x23a3cac1c107a6 0x15b4744808f8972 0xa1c14287950ace 0x2a146cc81ef0466) (w 0x1b4c16482ef0626 0x210418c830e8f2b 0x1e541c780b103de 0x1e5640f86d30592)) (q (w 0x230c18c82551851 0x2c413c80a31082 0x95636982c9140e 0x2f9c0a385210e81) (w 0x12e403f86750036 0x2f1c05c82b3095a 0x1fe02b80510146 0x10742608a790035))))) (q (q (q (q (w 0x2fc256801a828f 0x4d40a382b917c2 0x1fc54982450692 0x14402b81e311a6) (w 0x1e5412a80578626 0x207c0c386d30592 0x2fc25684c280ff 0x1484792413597c2)) (q (w 0x26745f382330502 0x2d425c80890286 0x6a05ac545002e 0xa042458f250dee) (w 0x2945f38db30572 0x4d405a80b90146 0x15402e804f0a8a 0x1fc40f81870037))) (q (q (w 0x56459d81610ff6 0x2d63b088351042 0x9e40518eb31181 0x159c7924135846e) (w 0x12b425c8e890dee 0x50e05b80b90502 0x2e40a184c10571 0x1fe205bc187016e)) (q (w 0x51e41a81439122 0x20d40a387bd165d 0x2cec41a807f016a 0x1fec0ac881f0ec2) (w 0xd2203fc82102c2 0x18cc12287f90196 0x1cd40eb813509f2 0x1b4c4f485f706da)))) (q (q (q (w 0x2aa205ac315103e 0xc2c50382af034e 0xc5405a81dd00fa 0x5640b087fb00fe) (w 0x61c36982c91042 0xb240d382e880ff 0x2442440b5862e 0x61c05a88f1020a)) (q (w 0x2603f8a8b062e 0x27e45028b8503dd 0x51e18b86d3016b 0x4240828d6510e9) (w 0x5b40ac87ff028e 0x78e004807f062e 0x359409789390ffd 0x6cc503830b0382))) (q (q (w 0x51c084810510ea 0x61c36982c9108a 0x19f20a3c3d3062e 0x41408480211426) (w 0xc5c0978aeb0043 0x1fc0f181870367 0xc2c58c830c84ab 0x4d40438a0716c6)) (q (w 0x2164408882f0142 0xb24084810504aa 0x58418b81870da6 0x1fc00481e3028e) (w 0xc5c00480b50ec2 0x3ab4004c6d300fe 0x21dc0308ba080ff 0x22141508a190402)))))) (q (q (q (q (q (w 0x4172043c73d0e9a 0x21c2b3856d011e 0x36641c78285050e 0x21e1e981c103de) (w 0x23e50382790351 0x246404380b59f1a 0x574164807f10d6 0x21ac04740878012)) (q (w 0x2464435808700ae 0x240ae86d30592 0x42fc4f4405780fe 0x1fc02b83151406) (w 0x5740bb887b0da6 0x12b42c440578012 0x34c44d5905d0ada 0x2cbc43a80cb019e))) (q (q (w 0x17da00dc86b0036 0x6c18a899703ae 0x1ef443582c90a8a 0x57402b887b1232) (w 0x2114004811902ee 0x26004815d02d2 0x17945f38e950c31 0xa2432c8f250bc6)) (q (w 0xc444481350b9a 0x221c43e8879110a 0x64369815d1232 0x4c1e98009013a) (w 0x3c9200dc05d00b6 0xa2405b80a517ce 0x17402a805b026a 0x173432c8fed009e)))) (q (q (q (w 0x20dc41f8b3b1042 0x2404e81150036 0x4c1e9813b0aea 0x22543218a2a8037) (w 0xb24009801b062e 0x8dc1d3401b8012 0x2f6c0a086331a8a 0x4c44a8a2b11a6)) (q (w 0x27436982c9062e 0x2a425b846880ab 0x35145f38cdb0a92 0x281c1c6873704f2) (w 0x1742f28b8b0d72 0x15454b811500b6 0x6c3318be90e9a 0x265a00dc0090da6))) (q (q (w 0x15e44a80558026 0x24164801b062a 0x234c4c482ec8037 0x1fe181838f140e) (w 0x234c7598bdb05d9 0x6fc04e82c9112a 0x8ec00f4087803a 0x17743a6861907c2)) (q (w 0xa3439e86f70512 0x23e00e80190e82 0x15b400f8d3106c9 0x234c337808f0ace) (w 0x21c18289bf04f2 0x41406581bf00fe 0x1b4c164801b003a 0x290200dc009013a))))) (q (q (q (q (w 0x2f8c40f401d82d2 0x5640d9401f803a 0x1ffa03fc01b003e 0x211443a816d1aca) (w 0x4c03f4087803e 0xc5c1718105010e 0x24164801b003e 0x239c2c290808037)) (q (w 0x3214469874d137a 0x6fc04e82c9112a 0x1be43a0407f8142 0x5040638eb50cda) (w 0xa8a043c0a11582 0x1d0437b828907d6 0xc1404388d30cde 0x2c409a807f80fe))) (q (q (w 0x1fe459d87fb014e 0x5740b081871082 0x15d400480190da6 0x74088810f0ad6) (w 0x21e00d810d003e 0x29c09a8a0700fd 0x208443588751232 0x43c088801f010e)) (q (w 0x1b4c00d810d0ad6 0x3a1c67f401b8012 0x15a043c01b00ff 0x241648087062e) (w 0x21e8bc916080af 0x21d200dc0570036 0x28c1228ac10262 0x234c2a281450296)))) (q (q (q (w 0x2d443581e903ca 0x6c43589190592 0x50a02bc00902ba 0x79446985451582) (w 0x2c43fd831303d2 0x21044108b3b02c2 0xb242ba8057030e 0x2400d80190da6)) (q (w 0x121c03f801f0276 0x3a1411e40098036 0x15e01888568037 0x23e31c83631925) (w 0x23f2050cc7f1219 0x15c415140a38062 0x112478a40a78ade 0x2d600983a48153))) (q (q (w 0xfb205bc60b07a5 0x1d2c19c40c78ad6 0x33e00c8f3e8197 0x20b2087c6d10d3d) (w 0x59c42341118da2 0x50618f83928263 0x8320a1c0130e3d 0x1b3443641458c3e)) (q (w 0x61e36983a6828f 0x32920d4c61d0fb9 0xd6452f41b38032 0x78e0098ab2837f) (w 0x35ea106c61d1979 0xe741f9423b873a 0xa0630f8aa684ab 0x3b82142c6cf1885))))))) (q (q (w 0x1ad406940118022 0xa1e38c83a881a7 0x19fa144c1951929 0x18c42be42b38c6a) (w 0xb8e19383d28573 0x18241e943038dce 0xabe15783d2860b 0xf4a158c2b107a5)) (w 0x1a7834e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,548888),(4,1499188),(5,5755942663878540451868),(6,1805979735667294212),(8,990911778010669189),(9,163),(10,15101255881),(12,2040039),(13,1835152),(14,1245213),(15,1278104),(16,68008829591321131181178908),(24,16979533911),(29,77380476935390587122335943),(30,15369576601),(34,47832446869511),(36,109961363914783),(42,828760199649271860),(43,1139528363938881564),(44,126457260597391),(47,132506655170695),(49,391835709247488007),(56,8560302670631463428232),(63,1835160),(64,84121834545192),(65,125909182521497),(67,1835164),(68,8117351107838344265780),(69,15089733919008555704326),(71,563017030543646797),(77,1751958533391704108),(78,127008962437172),(79,100066027552793),(80,13422321705),(81,1139528365683712054),(83,14967038156),(84,262472305979671135590703185948),(86,684600475513184280),(88,7047480478460130828312),(89,13503521121745284743238),(90,108311694327940),(91,132506789158952),(93,563012079989366813),(99,123710025072726),(101,136905305628891),(102,117658012811350),(103,1121518367436030152),(104,100067571884085),(105,1071972722542305350),(106,968358592548855860),(115,139104864706647),(119,65965089389670053909351535265074847765),(123,14647138180724011819012),(129,16321605477540953080250372),(135,1153053461439013079),(136,126458535796936),(137,136901614182452),(142,101167351906356),(145,1010191112391524742975638306882),(152,1135044010664624329),(153,544759813907196506535418372228),(154,779209057332502580),(155,121508518396059),(160,136901479833745),(161,1040453574142926980),(162,4095636594410358423596),(163,1121496924475826311),(164,120958628175924),(170,139103590686926),(173,37936372719621),(177,563012081197359145),(179,16175112393),(183,68725651185684),(186,14161658060),(190,224307217989731),(191,563009333827641385),(192,1044962122512392367),(193,1153054011262001342),(194,16980386007),(195,9445858996500299088034),(196,574474001627545014367587459225),(197,8486470657789723353222),(198,563005483389517861),(208,10773132750418941878276),(209,10773348923201055662084),(210,10773348927599370608644),(211,95118829191208),(212,33853944789819433645621292),(214,92919806599220),(215,125905154768936),(217,9298285040065083850942),(218,57732960079545391746261016),(220,3800421122591875735583),(221,774711505958502453),(222,1026915284316102788),(223,101167016157245),(232,262460819745340580137078677510),(233,17614340000019892293831591029203410984),(234,10847144912193109417990),(241,8560320698770512724020),(243,508929300297293832),(245,819750800968704134),(246,1062975421308510260),(247,1035923583082487942),(248,140754199961753),(252,963856090553565245),(253,4888615349400126452207059758129193),(258,486445391383273513),(259,270245117720600596),(260,563012082607030308),(261,4612194981816908029993),(262,277331515718263861816842534956),(263,16712007864),(264,70125999554378543873982599),(266,508963386433019940),(267,328789163828871193),(269,8265105168125003227167),(270,34155954870289455863111705),(271,277330609134629154882717171756),(275,8560118003803140194344),(277,8560118009300698333224),(278,110016861775403971802210345),(279,77380476935363089733926934),(280,32038858770779428822024222),(282,3579082725449527631903),(284,53332152868895),(285,32039854985043498058162180),(286,15033565280),(287,14647106643980540108804),(288,119687788433222472697184272),(289,17614299400528691672187350071822712853),(290,102266259734690),(293,9150490384150866083893),(294,463926289976598566),(297,8412535021466838016041),(298,32039854985043498058162197),(301,5111763979158803083382923770331311),(304,77380440046402189026074676),(306,9076694405056833142919),(309,170159960956060538310209020462287934423064),(312,33247747683392912806502438),(314,15101173961),(316,103915459944500),(318,136347495702553),(320,33551454981412405790564396),(322,70126220951341722898841734),(323,5132046386948660105942762339450932),(324,2150150837085366486082543937691666),(325,1076487317353873590),(326,130857119236286),(333,508960090381541455),(334,508967234589573165),(337,14631420108),(339,79328026404319143784193816997221708350167594773422084),(340,18135916674773720695455750),(342,16711860310),(343,97318390079528),(344,132503030833192),(345,97927603583770076715204657),(348,4169419066555477917737),(349,68723637919792),(356,12282388532),(357,12550823988),(358,12013690932),(360,15235317853),(361,309514329703673219129381273604),(362,1117015860943970359),(369,136901614051368),(370,77380144830929270763659426),(371,103366442500148),(372,101167016476724),(373,103366039732276),(374,103366442385460),(377,17614360247762943494430723688135712772),(382,1139547611433148617),(383,1008898132195074103),(385,1153058409375014952),(386,136905372803112),(388,855785096552431766),(392,2535581007851886648684505389809719),(394,101717107875892),(395,101717107744820),(400,101716168220724),(401,1134990677303369757),(402,136901614051380),(404,833265997897203765),(405,1116994424628641845),(407,1116994423688986677),(408,563017031214538825),(409,30830818381368988665061396),(410,16107003945),(411,609138438975003871660595593416),(413,105016045478050),(414,138555176222745),(416,1139532216121892960),(417,2535563670041617366103649683841049),(418,1139547607204642868),(419,10201727000),(422,3959857172),(425,140753663434959),(426,262464748901864310168371920935),(433,68727664648261),(435,102815344336948),(436,125359560917124),(437,1365185175439756402694),(439,125354795368473),(440,139100905775156),(441,16644243576),(442,136349912072312),(443,1035942826683719814),(453,140752589529289),(456,62129655324689),(461,1121522214787014809),(463,633899657833720640300733923380),(464,571997517196726891597939228804),(469,15435874329),(472,3800461672582050406425),(474,1459208065542299657),(475,1459221259950268420),(477,37783101291039164658663484),(480,508963389251969103),(482,15101173893),(484,1026932878649892996),(487,508963389319012425),(489,1376296),(492,554003234219024457),(493,970578844523158024369690181678),(494,12027736546106405347334),(495,8043748802220925706402),(499,15369773261),(500,563017027187785773),(503,2535563661880814667870792604524569),(504,68726724927539),(506,1035941177416278150),(507,1035945575865442438),(509,1135037413527748797),(510,1040456872678195357),(512,1085494519158644788),(516,4612235519709502054408),(517,1139547609822363810),(519,563012082607030301),(520,136905372770529),(521,1031427680707649588),(522,105010944245801),(523,127008022913159),(524,61026586763311),(526,132506252337342),(528,118211594543254),(534,51130982113309),(536,15053020595190753755202),(538,112712559599761),(539,117658213949526),(540,932334193106534532),(542,1033125766064871882756),(543,9445872502353728037074),(544,56630687752199),(545,463909248687333417),(546,1153048513099817150),(553,255041945181172799619350069264),(554,16711950551),(555,136904768413748),(556,139104932896969),(557,391853303446970375),(560,16617114680373791856355710668324012038),(562,1040455772629557383),(563,1121520016971981000),(566,37782510923150869070675997),(567,56630687965263),(568,20771479608898340179036984503186063401),(573,34088551882759),(574,563017579560869933),(578,32038821863774984626946052),(580,14647043593583743614985),(585,1906761920934667505250779770560516),(591,963854438668615732),(592,1085491220154384585),(593,8117535710337451630613),(596,74961296923356459604623382),(600,70126184003803228830482565),(601,17613751703668870946134825588492484612),(602,139101711081605),(606,1080987619117170808),(607,262474117966281354402810994707),(611,563003285842878544),(618,14698602694),(619,123709487784083),(620,9076816019291618295955),(621,1139528366891671624),(628,68177841807390),(629,2988701341749629755430),(630,74357719596932352993378470),(637,1117015317564457080),(639,122060220711062),(642,14094508165),(644,4169450601101000327247),(645,68725852823612),(647,74962256284648831390654481),(648,74356870853029284635795508),(651,1121531563319959604),(652,14362001433),(653,15369789641),(654,1139534415548227636),(655,140752589643931),(662,72543961576791229438853144),(665,15101255830),(668,1085491219952541841),(671,279256165937225769),(677,14362001437),(678,16980353230),(681,109961364119624),(682,423386197419933727),(689,105785621334696276439564318),(697,101166076813364),(704,123159664312345),(705,255045269985431162929767718921),(715,10469777438),(717,15436906723),(719,1062975420302393508),(720,68726725288027),(721,9150553418602596302968),(724,59380405968901),(725,126454038577249),(726,131954817982561),(727,8389484597),(728,128107199135909),(740,56629546967087),(741,14942173484365392265222),(742,563012083211083817),(744,563005484932964393),(745,990892534208340020),(746,391845606865674271),(747,9298019301845458190388),(748,139104931913789),(749,609138438975003871652071530521),(751,589329584920792348176835461254),(752,1139528916715233442),(756,100065759912069),(759,131956428963952),(762,1031445275578392782),(766,619044377067098620131995533446),(775,123158724673561),(778,1040449725516685447),(781,123709689569481),(784,7181492262),(785,851249056633888804),(786,562984041973194793),(787,508960090515800137),(788,1010196855158174859230102298690),(789,98531217785703672605704233),(798,13429734148748914294828),(799,1365185175439622160390),(800,1121531562514907176),(801,101166143971474),(803,905324690440110213),(804,115462546628741),(805,138001058594868),(807,1121514518138265747),(808,125357748543620),(809,9076883578784258318534),(810,1135039063399170220),(811,1135037413527748780),(815,1648379043718479918),(816,563005483926495240),(818,2056388),(820,554643383071198244680485232678),(821,819739251532431414),(824,9076838540037728886919),(825,123710025089228),(828,16710942750),(830,15101100189),(834,4169450593401734242312),(837,1761349),(838,262473514794756239832709087236),(839,1108003719121936531),(840,436896997912944662),(841,7181492294),(842,62128782958640),(844,16912310325),(856,1130507972356915350),(857,72846230249426265678880839),(868,328791911534084101),(875,262473513798528459466831339524),(887,2150190453584401461496005454520324),(889,1134975281657208885),(890,77378262682007271071334422),(893,100065759469622),(896,968377286326796340),(902,68725651234869),(903,8523413684433733386406),(904,563009333827764277),(905,140752589652113),(906,2150098843603716459575852614696964),(909,74355948493304302285168775),(910,1085495069047840807),(912,20771337599837721755763337266649415684),(913,103365100068916),(914,68723168157716),(915,17614360195764021198591594200123359236),(916,72846340961485174560186393),(917,138555176222816),(918,18740379584585983353618453),(919,14765047940),(921,860288146155643045),(926,140753462083774),(927,170159960956072910758540519196124294455300),(940,1751936540138848260),(941,391858252256043033),(942,14499438108649850052614),(943,1787965337157812228),(945,1751958533056086060),(946,1823994134176776196),(947,1842008532686258180),(948,69823804956922690296709282),(950,14765596806),(951,16980582584),(952,3350793),(955,3318037),(956,3350805),(957,6825997952935096811548),(960,1301598570319036460),(962,3219749),(963,563005482785480745),(966,3252519),(967,1085494518890438832),(968,3350823),(969,1769972931565568044),(971,1783483730447679532),(972,14499618272979467206722),(973,1819512527466643500),(974,1842030525603495980),(976,463924642386993193),(977,1121531562246217780),(978,1139547059999326328),(979,9334737104521325355032),(980,10469777436),(982,16107405424),(983,140752589643991),(984,3318085),(987,3252551),(988,3318087),(990,15101255837),(991,14942340130748496445506),(992,14610298737421724516418),(993,17614360195764928077464281604348329988),(994,13422567496),(995,3318111),(996,136904298799261),(999,2150150837689829395888759013261316),(1001,138548733771828),(1002,15301640221),(1004,609123930094064865852847890468),(1005,1026900988382969956),(1007,118207298977924),(1011,9298127371192272715900),(1013,152464945569180218110223820248575415361554),(1014,139104932921559),(1017,963850593599782998),(1018,819735405523927094),(1019,110511187476626),(1024,116010826104884),(1029,563012082338471996),(1035,139103322169534),(1041,132506252443855),(1044,118209849516185),(1047,1008886589873487968),(1054,495452590168531017),(1060,9798992004),(1062,1080932088410931287),(1065,549493036447866899),(1072,1012666085185398941849200246788),(1076,56629077106735),(1079,118209782145156),(1081,83014805782536),(1089,441403896880578610),(1093,136901815623732),(1095,136903627759766),(1096,15100780691),(1097,1153054010859307153),(1099,486444288650321940),(1100,4612194980714175078420),(1101,563012082606710829),(1102,490936345016475656),(1103,846777897297674292),(1104,110514140233862),(1105,117660093456470),(1106,1720413),(1108,15369691337),(1109,120957890240669),(1110,1135037413527888044),(1111,8449626720234194182301),(1113,7785255666367771852945),(1114,68727664844845),(1115,238717171281231877),(1117,51133398310982),(1119,16912449633),(1122,1035941177416278183),(1123,1139534414273069190),(1129,851275997957562420),(1130,727939572700690847966047551493),(1133,1121531562715979828),(1134,490925348289355796),(1135,138546787024920),(1136,563000534513197081),(1137,1139537163924217958),(1138,1139533865389334624),(1140,101167016550452),(1141,8560320698772324851866),(1143,391858250309730311),(1145,53332421566486),(1146,136904298651801),(1147,1491011),(1148,1031432077814243388),(1159,47832447229983),(1160,16643981409),(1161,828760198239789108),(1163,454900949786730537),(1164,1179673),(1166,9298240007367076061237),(1167,2150098844208105591415719610859524),(1168,9445588706299178721318),(1169,2150098844208105591415721020260358),(1170,900773258164101192),(1174,1117012568181407864),(1188,1085495067304075400),(1195,463918594066292767),(1200,124806919127092),(1201,88255274414892394825711620),(1211,454892702174257172),(1212,463922444504735795),(1214,9298240004618901536969),(1218,463922444504809545),(1221,136905305628796),(1222,108313439240333),(1223,118211594543302),(1224,463909248217432086),(1225,463922444504735766),(1226,1071984270166614182),(1228,140753462083795),(1229,16980386011),(1230,990911775326224524),(1231,67624126308374),(1232,51682885394454),(1233,140754468831452),(1234,34088551882774),(1235,391847256133115935),(1236,122060220809366),(1237,1013430877135978650),(1238,30240126771225),(1239,9445872513899069415476),(1240,8523427206779433664659),(1241,1842040974185308206),(1242,17181909176),(1243,18445188631978662678325043727153250350),(1244,1139534412461129885),(1245,563009333559205917),(1248,16980582632),(1249,1153058408234164276),(1251,8596867351469420511256),(1253,15053034108739421585474),(1254,123709152665801),(1255,563009331076177940),(1256,21761550277852453192908804),(1258,2271884921785777626877429379833922),(1259,1153054010859290825),(1260,30240126828564),(1261,262470492037476332793191841836),(1262,1026936177587454109),(1263,101167352021044),(1264,68726724927508),(1267,7933005284632488460420),(1269,1802455),(1270,855785096552530070),(1271,140754468184116),(1272,454903698095767557),(1274,16980263069),(1275,14905446626106859192364),(1277,563012082606710804),(1278,1031424930250530868),(1280,13758963869),(1282,824250001542791220),(1283,105015642783906),(1285,139104932921528),(1286,51132458672198),(1287,6788964831207722025012),(1288,68914527665196939723743260),(1290,563009333156831302),(1291,1153060607727394868),(1292,328789163828887577),(1293,689133764974657566),(1294,7932928714642998607924),(1295,4169401060405856100425),(1296,136901546704992),(1297,1040445326731427912),(1298,29140413816852),(1299,76171182117838041390874820),(1300,32989040254996),(1301,6789185535631103860788),(1302,10201341976),(1303,9076797987844235518022),(1304,5644951412025170632713),(1305,110511187476625),(1306,12349284361),(1307,14362091606),(1308,115457110523964),(1309,139100570230836),(1310,1121498015665127448),(1311,135254830145686),(1312,10200784920),(1313,10470227992),(1314,1802309),(1315,1080925489730347063),(1316,123151745278007),(1318,454896551270432809),(1319,15033171993),(1320,1044961022799585444),(1321,454892702644117542),(1323,105007051849766),(1324,4612140932571314167849),(1325,5608247095405817937944),(1326,68726255165481),(1328,108307264643142),(1329,32040260853936719080628262),(1330,310770916827136005),(1331,563003286044147789),(1332,1794205),(1333,563012082606932016),(1334,508960089106333764),(1335,32989040255012),(1336,1139537709519003701),(1337,9298149899636172750901),(1338,62129655382057),(1339,8597128604234179608628),(1341,905307646935154704),(1342,15301640289),(1343,1153045214430167064),(1344,136349911810073),(1345,10773389486384832880644),(1347,8855464076159572877366),(1348,9445818464106941382829),(1350,42540285934638844825996181465808109734),(1351,9298244508218461790415),(1352,68727060865084),(1353,138000387637410),(1354,62125158744072),(1356,4169401049959085973529),(1357,360328107062009881),(1358,999917328870596761),(1359,30240126844950),(1360,68727664943149),(1361,8855464086055177527368),(1362,328801260268757017),(1365,8892371100950370828488),(1368,563009333827764284),(1370,563012082607030325),(1371,1108016362968539231),(1372,76170444090417765338447925),(1373,141303955292272),(1374,508962286787174438),(1375,8892375604550803234868),(1376,990895282651799685),(1377,138001058660404),(1378,3800421132488487018521),(1379,30239120154649),(1380,139103053660256),(1381,47832447107103),(1384,64684910555966184312061977),(1388,824242854582845526),(1389,3800421132487614603289),(1390,1044961022799282309),(1391,391851654649405462),(1392,1135045107491635356),(1394,3726571094801937383449),(1396,563000534983155732),(1398,1153048513301045438),(1399,67625804152854),(1400,563003283292266521),(1401,562980193548083225),(1402,609122116668293273752850309140),(1403,8892267487368790024334),(1404,15369732229),(1405,1126035161940942995),(1406,100616321048628),(1408,828746448907780112),(1409,1153058410314539060),(1411,14832746653),(1412,1008859098927800343),(1413,238718270792998917),(1414,8560226109437798293637),(1415,30240126844959),(1417,16979828883),(1418,563017031214735452),(1419,563017031214342189),(1421,7674552683927042113669),(1423,16980410593),(1424,423386198426705951),(1425,1761476),(1426,12214607926),(1427,9150287690829338124389),(1428,562979093835259945),(1429,495452589698629654),(1430,70126147083293487673917492),(1432,139104932896993),(1433,1040455223410835663),(1435,135254360244374),(1436,14430101705),(1438,60480052568102),(1439,609126650177158998776142250116),(1440,702630265440608286),(1441,135802035404852),(1442,56630419439654),(1443,232759022629158868273273552900),(1444,140752589611215),(1445,9150409303414520447096),(1446,495452588557656105),(1447,9076626847213796139143),(1448,9445732821486113579049),(1449,423386198426673174),(1452,1153060607928934601),(1453,454917443333464069),(1454,633901773896041289189075361833),(1455,247725470047789063),(1456,1153054010859249871),(1458,110513267875973),(1459,563017031214735420),(1460,9076870067985174544455),(1463,9261373532570748764310),(1464,1010196854899879905402200621122),(1465,14093983877),(1466,110016861820450416187842604),(1469,508946894630821896),(1470,508946894631018513),(1472,14905446623357811671084),(1475,8855401035659521876039),(1479,108307264643080),(1481,76171182117838041390915780),(1482,77380587633869427754934492),(1487,463918595878494230),(1489,1080963973643952151),(1490,495452589698654246),(1492,138551150108828),(1498,117659959222405),(1499,131951059410985),(1500,508966136420106257),(1502,990895283188768901),(1503,56631627399206),(1504,463926292795432998),(1506,8892371098750475092104),(1509,16980386002),(1510,37783470270965980770877486),(1512,8892371098750474584199),(1513,1135007172124975158),(1514,9445818455307559731362),(1515,1135017067729715261),(1519,47832447205407),(1521,10469212185),(1522,77380144857964065217847501),(1523,123710025072775),(1524,132506655138011),(1525,77380476935315260978020374),(1528,12819292332),(1531,6789226075725002719382),(1533,563012082606874641),(1534,262470492037476332793527459884),(1536,819740898182479925),(1537,11953940563712092479558),(1538,122407650373614628820762655),(1539,8855256872091256266783),(1540,574464933503090080909326614660),(1545,1013411082101039257),(1547,109963377180735),(1555,4612194980714644938793),(1558,563009333827960868),(1559,508960089106317320),(1560,3800452665382795665449),(1563,596756318056275521535634677900),(1564,279253417023758361),(1565,123314603042287727034376258),(1566,495452590638030889),(1567,563005482315694121),(1568,7584178224),(1571,47832917008403),(1573,563005482449936425),(1574,75868876875959185482023074),(1582,391843407506776071),(1584,563012082607079492),(1585,16912310332),(1586,1010196855527141268650463993922),(1587,8412706204991721275549),(1588,8389484636),(1590,1126030763626258622),(1591,508963389318750249),(1593,90712461066248),(1594,486444287844851717),(1595,463926292795170823),(1596,127008492937417),(1597,2804229396311583113222),(1598,139104395911375),(1601,30239858483222),(1603,8389361723),(1604,68726255394893),(1605,56631425687559),(1606,59380540940324),(1607,463924644064911433),(1608,8892375605650248040624),(1609,59380540940356),(1611,8389492795),(1613,56631627014151),(1615,108312969494662),(1616,22542538678277),(1622,17614299425299583302691257629165535298),(1623,1135030266031128732),(1626,423386197419933721),(1631,9076883579334148505766),(1632,1819512527466668073),(1633,463922444773285961),(1636,15302459539),(1637,9150670546281123864696),(1638,115453620437000),(1639,454903699236659205),(1640,56631627382820),(1642,463926292258414633),(1643,9150670547930928717944),(1644,125358420066436),(1646,136905372795095),(1647,74357129229057802105979026),(1648,68726725247005),(1650,1026940575902449864),(1653,75566940487878873294815366),(1654,16712081592),(1656,9076798001593969074199),(1658,486444291670548557),(1659,14430052485),(1660,68726725247067),(1662,1044949476249747589),(1663,15033630816),(1666,7674750867053080666247),(1669,16980517069),(1673,16712081640),(1674,1153060609539834076),(1675,16912449561),(1676,563005485335814217),(1677,16912679036),(1679,1067478469435760772),(1681,56628540227631),(1682,463924641380319239),(1683,144296838723706290810587421937615168020501),(1684,56631426162767),(1686,1765472634030112814),(1689,562979092895604761),(1690,563017029805056045),(1691,9076883578784056942790),(1693,68725651431484),(1695,68727664902197),(1696,1076486768202145926),(1697,1134975281656963095),(1700,16846127300),(1701,16711950520),(1702,1035950524204638342),(1703,563012083211083824),(1706,16980385988),(1707,463918595274367007),(1708,68723168157732),(1710,563012082606833724),(1712,563012082606833717),(1715,136905372795064),(1718,1787970838340345860),(1720,12349284487),(1726,1085497268072390820),(1729,1004359347591520278),(1730,1080995317645303982),(1731,563012079989465129),(1734,17614177713508382658974751463701684228),(1735,563012082741321796),(1737,123155772080159),(1739,125908847050953),(1742,1139545961628704990),(1743,8265109703064537825376),(1744,9224480049372071608498),(1745,563012082606710825),(1746,9445872511699845349538),(1747,7584178217),(1749,5839020087),(1751,14765596805),(1752,140752589652175),(1753,1085491220154384529),(1754,9076883578784056991945),(1756,1153058959735447774),(1757,123709958094929),(1758,5839020054),(1760,62126568210473),(1763,9187491968584946090036),(1764,463926291520200745),(1765,123709488251015),(1770,1013431426019295304),(1772,8523251547150365376678),(1773,1139548160517439645),(1774,262473513798478917671705632772),(1776,1062977070777835684),(1778,121509860581509),(1779,1108003719927685270),(1780,123708883902597),(1781,16712081609),(1783,16980304029),(1785,1720525),(1786,68723033915428),(1787,9335160519311417376930),(1788,127008023134415),(1789,463901001544704022),(1790,463901001746030623),(1794,1044961022396891300),(1795,16712007905),(1796,135254830145734),(1797,1108007568553951367),(1798,1080994217999245484),(1799,136904097587335),(1800,1121531563320606945),(1801,1062975421309026341),(1803,6308945987),(1804,9740317759665520820228),(1805,9445746396606627364932),(1806,26391030702085),(1808,139102650998985),(1810,138003609215111),(1811,14027391043),(1813,15101214877),(1814,1153045214564843677),(1815,15369732297),(1816,1802387),(1817,3800484190580187258921),(1818,15369576595),(1819,11953940559863398596612),(1820,139104328909025),(1821,10268885001),(1822,140754468610253),(1823,62129789542417),(1824,1135039063399170237),(1825,1108007568822427783),(1828,62129789599785),(1829,136905372655817),(1830,16107044893),(1831,8560329696078257004680),(1832,609136020754357694537387278470),(1833,122060220588185),(1836,8892375602350102446216),(1838,463918595274121235),(1840,9335174032860353724600),(1841,15101288658),(1842,495452590436966473),(1844,139104060448988),(1845,16980476129),(1846,140753663434957),(1847,123708548292741),(1849,136904768413849),(1850,1085495069048881318),(1852,1044949476249731207),(1854,105007051874326),(1855,118478530806414892184436742),(1857,4612235519709502054470),(1858,1179745),(1859,1245281),(1860,981897982155882520),(1862,423386197889835030),(1863,423386197889835033),(1868,563000534513369133),(1869,8560329707622524969126),(1870,391858251249369095),(1871,12027736547755672788998),(1872,495452590638293065),(1874,30240126787609),(1875,8116990778631300653126),(1876,391843405828882440),(1877,1843419),(1878,1277977),(1879,132506252402833),(1883,262472306053458110236139733022),(1884,1026935627428962436),(1885,47832447107091),(1886,1648378493358686247),(1889,463918595744276548),(1890,3800466176181677580310),(1893,563003286044237904),(1894,67706598095883976588689504),(1895,563012082606768164),(1896,563012082606833700),(1900,83568722632727),(1901,13422362649),(1903,122060220457095),(1905,15235514564),(1907,252559716987521837668862312452),(1908,277332119369408825901073874948),(1909,123709018054751),(1910,1459221260285812740),(1911,68723436593188),(1912,71939646596753318401589398),(1916,34088820334630),(1918,2028404386586195586886435954900998),(1920,508967237542551600),(1921,1008926177124515936),(1923,436896997912944708),(1924,495452587550908438),(1925,454892702778335252),(1926,51130847756317),(1927,1153060607928180777),(1928,130306893258909),(1930,262472305979671133941301526556),(1932,423386199232208969),(1933,1035883995898503223),(1934,55528894382125),(1936,119687567288493311217205314),(1938,9224444015624163000482),(1939,391847256133115929),(1940,454892702644117512),(1942,963883583378350217),(1943,132506655170726),(1945,3210062261837581459476),(1946,463904850171043881),(1948,463901001410486280),(1950,55528357437448),(1952,309519165997544756919495245870),(1953,463901001746030614),(1958,136904097587398),(1959,1085494517279801510),(1962,68726725271643),(1964,549493033964576787),(1966,51682885427219),(1967,2068969203979667413389927084244996),(1968,15089828501747556081668),(1969,968375085223272584),(1970,62129655373895),(1971,123709957996701),(1972,68726724976693),(1974,29140078370836),(1975,68727060545581),(1976,119989097659022580941733892),(1977,132506655170758),(1980,391843407708020761),(1982,262474118076930293647676858374),(1983,563017031214809165),(1984,52232104517700),(1985,170161456479589615759885613378070143942700),(1987,9298280511169976664088),(1988,262472305979671133941301526549),(1990,855784546461073558),(1991,14610330271413866733609),(1993,1783483730783207455),(1994,15369691269),(1995,68726725247027),(1998,463909248217456662),(2001,1153058959735447742),(2002,391853304319385607),(2003,8264965587876461969504),(2004,76167972019532010070442038),(2005,3800421132487614603286),(2006,968375087236694163),(2007,16321605477540953281576964),(2008,8892362059112338210840),(2011,1819512527802261548),(2012,8781650082668976988326),(2013,563012079385419817),(2016,62871780468309880617443461),(2017,391858251249393671),(2021,88859848212345678522023959),(2022,62569327638966539927036037),(2023,68726725247029),(2025,2028404387190916764624879892971526),(2026,1819512527668027438),(2027,563000534983155748),(2029,125909182669001),(2032,1751958533391613983),(2036,76166901892176011747467286),(2037,1116958681976946713),(2039,74357719596934552620417159),(2046,141302344679536),(2053,508963386433019912),(2056,16107372656),(2061,9150598490336890331256),(2062,1153054010859290769),(2069,508963389318815791),(2071,62129655373872),(2072,139103724904655),(2073,1117016417612955768),(2077,9298240007367076315293),(2079,1010193228122421062065371955266),(2089,1044961022799544357),(2090,12819284141),(2093,1085494517682479270),(2095,423386199232012295),(2104,123155772080153),(2107,1116958684124471349),(2109,1026875697132134455),(2113,262463237855265752722788368388),(2114,77380587633869427754893521),(2119,328789163828887559),(2125,8560226109437932413063),(2126,84122707042437),(2129,1842034377115516977),(2133,16643981337),(2137,16107044889),(2138,15301640217),(2140,123157516566553),(2148,127008962584740),(2149,62127776047141),(2151,40134926172177),(2153,15032631321),(2154,1835033),(2158,936857034120347781),(2161,12214255641),(2163,8560320698224447987848),(2165,32989308690452),(2166,15033630744),(2167,1008859098928046130),(2169,684594975807545368),(2170,30240126902292),(2171,423386197420032007),(2172,85772108308504),(2174,30528181174660752589791238),(2175,125908712800453),(2180,391853304252145685),(2181,8264961052936457592857),(2189,69822882358438749249249304),(2193,16643981341),(2195,30240126787606),(2196,16980517089),(2197,990847447385677865),(2199,1008859098928046103),(2201,454896551404675113),(2205,1182078346348020445500741730946190732085747743),(2208,1116958684795822135),(2212,1153058410315260105),(2213,900773257627107383),(2214,16712081637),(2217,15906603213),(2218,5192923331761425220963174599852246),(2219,69521499255630490960830505),(2222,1008859098928046133),(2224,15033663584),(2228,8264605268565895340073),(2232,33551602487808252008824862),(2233,1035883995227152437),(2234,9335137996915435036834),(2235,950316152532951113),(2236,1278049),(2237,16107044961),(2238,232759023551496071958751133700),(2241,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4a186c60307a5 0x17fc1e943198c1a 0xce62f683d2864f 0xf4a1a4c60507a5) (w 0x17e41e943658be6 0xc7618e83d286db 0xf4a15ac2b507a5 0x24c1e942ab8556)) (q (w 0x25e04b83d28127 0xf4a04cc09907a5 0x1f41e9408d811a 0x21604283d280fb) (w 0xf4a0d6c1ad07a5 0xc541e9431b8636 0x75e0eb83d2862b 0xf4a0ecc1d907a5))) (q (q (w 0x7841e941db83b6 0x77e0ef83d283c3 0xf4a0d5c1ab07a5 0x2441e941b18362) (w 0x84e10983d28123 0xf4a10cc21907a5 0xc841e941dd83ba 0x44e08983d28643)) (q (w 0xf4a111c22307a5 0x8a41e942218442 0x89611283d28453 0x7ba0f5c1f303d5) (w 0x7cc0de41ef83e6 0x6ee0f981ba837b 0xcb215bc1f3056d 0x7cc30b432d83e6)))) (q (q (q (w 0xe760f986128727 0xcba1d2c1f30c21 0x7cc194432f83e6 0x7ce0f9832a8653) (w 0x1faa195c6770a1d 0x6bc2db43a78c3e 0x16dc12f81ba8753 0xb8c372425f8b66)) (q (w 0xfb61f88df487a7 0x34ea1f8c6cf1a6d 0x7aa064c0c905a6 0xc5c17342838506) (w 0x1b1c28b42d38592 0x77c1b28cbe87e7 0x43f435688ee88d3 0x21843f8448785b6))) (q (q (w 0xf444ea80b30996 0x1b2477340b39cba 0xb7a261c04b07a2 0x13e606e8121004e) (w 0x2122287c1ab0449 0x145e18d808d1f5a 0x912290c8ef1ebd 0x12c22a4c2b10556)) (q (w 0x2dc211400f801e 0xcc70244b18132 0x15f63d98e368067 0x16161188c050f35) (w 0x136060804d0179 0x2a7a05ec80109c5 0x1aa4079875b0b7e 0x138e15e82ea8183))))) (q (q (q (q (w 0x178e1e88b45173d 0x210a2f6cee30b71 0x1bc46a45f38062 0x3de3c680f70002) (w 0x3bbc16e802b0345 0x1e143c983510582 0x14d42a08e888bef 0x17fe29a82a28bf3)) (q (w 0xb0c37780471ebd 0x65c78589f10242 0x36ba301cae500ea 0x29a478146059bca) (w 0x135429e81328c13 0x2562099cb390c0a 0x23fa305c9511aba 0x2c6c00d460d9f3a))) (q (q (w 0x379c23c84831b3e 0x250436884cf131e 0x133c6f98609106a 0x39430646099282) (w 0x263c6f38a9d0796 0x254c0888f030ae2 0x250436884cf106a 0xc2439886e28c1b)) (q (w 0x2a7418f8503118a 0x18463638019021a 0xe7417146139bce 0x185e00c86e30dbe) (w 0xe3c3988edf03dd 0x39cc18789ed061a 0x64086831f03e2 0x63c31146198d8e)))) (q (q (q (w 0x24404288488c3b 0x1d0c2a88d14810b 0x187e6f5872b0123 0x188e317801922ad) (w 0xb8c319c3190dc9 0x19d66f589588cdf 0x8f233fc7bf13ed 0x21ea11ec8ff0282)) (q (w 0x8f434fc1c9161e 0x29da11ec01912a6 0x6fe1a581bf0d86 0x1b8e2a783c309c9) (w 0x137c48e86bf0b69 0x134c0a388488df3 0x133c21f41478d86 0x2ea40f7830a887f))) (q (q (w 0xb241698b4f0bae 0x31b20f7c6d3062e 0x1e8432c86ab14ae 0xf4a2ebc1c9169a) (w 0x1c6618683d38d8e 0x2cfa181c7490605 0xa3c110471f820a 0x6c456e4731831e)) (q (w 0x4aa39ac3390b32 0x3d484147619812 0x2c0c13086e681eb 0x6b41764261864a) (w 0x2bf40a385b08dcf 0x18ca2d8c9fd08ae 0x1afc12f4785863a 0x13c0298b368f2b)))))) (q (q (q (q (q (w 0x145e0ef85168f3f 0x332416681af05d1 0xd6454847a18642 0x1ed40df8a908f6b) (w 0xb8c3638a210dca 0x25641828302837f 0x6fe38c8951037e 0x8a2181c08d025d)) (q (w 0x1cce184830f0e66 0xb3c18481d70489 0x8aa167cbf7140e 0x112475b47cb8562) (w 0x6fc18c83d28893 0x644a99169037f 0x222c30e82e88fa3 0x1dbc4ae8da30592))) (q (q (w 0x18044a887d111fe 0x6fc107860712b2 0x18766d186748c0f 0x2574378874316b9) (w 0x23fc01e89510c3a 0x254c303831f064a 0xe72303c1bf0032 0x640f88e730e92)) (q (w 0x181c4988e3311fe 0x644a9859d037e 0x16c411e81be8c3b 0x18744a887d111fe) (w 0x3c3b041bf8c0e 0x16c60d789de847b 0xc840e184e305e9 0x70c0fe44e385da)))) (q (q (q (w 0x181e0c781a70522 0x2b2c0e1832105cd 0x181c122887b0596 0x99c453838109c6) (w 0xc84049812489c7 0x320c148881101ca 0x23fa303c39902da 0x181a271c2d309c6)) (q (w 0x216400488ff0702 0x229c271834b11a6 0x74c7e944e384ce 0x11ec1cc8c471a46) (w 0x74e1c082bf0a7e 0x181e0ef83650451 0x6c40ee8ecd059d 0xc9c11582290356))) (q (q (w 0x181c4a98b3d12a2 0xa544ac88110126 0xa3c1368269052e 0x21ea0d8c31b114e) (w 0x6c4134c399070a 0xa4413441b186b2 0xd640e988ff0362 0x25744aa891509c6)) (q (w 0x6fc4ad84e711ca 0x9a659e86688363 0xa4c6a7827314a5 0xbc01689d884db) (w 0x138e1a890ea852b 0x13c230ec1451efd 0x2542334c4f308e6 0x19d6498803d1b46))))) (q (q (q (q (w 0x1d860b181450d01 0x34b23e8cd831f71 0x2f044c285f708ee 0x25740d8895504d2) (w 0x6fc4ad84e711ca 0x1f5c23489528faf 0x1b4c33b86c10592 0x1f5c2d8895088d3)) (q (w 0xc3c0ef89531782 0x91c369867708d2 0x11a6453831b059e 0xd9433181df1de1) (w 0xb7407e836a8b63 0x21ec15e815905b6 0x464502830f06b2 0x139c472895d0da6))) (q (q (w 0x3f607281bf12b6 0x3f40e08b4508d1 0x3942d8895307a2 0x178c4a944698636) (w 0x321a2f1c1c103be 0x91c3cc8793141a 0x1f4432f8bf10fd2 0x264c32c84cb08ee)) (q (w 0x1f461e88b2b173e 0x39d44ca808d0e3d 0xd9433186070b62 0x11a42f187d112a6) (w 0x25744aa88a7122a 0x139c0df895b11ca 0xc6c36986770362 0x2dc303823c88d3)))) (q (q (q (w 0x229c23489310132 0x336211ec31b09ce 0x11a642484d31e5e 0x10143d9818d1dd9) (w 0x11041e88767080e 0x2124061846912a6 0x20404c808d1262 0xd6448a822500c2)) (q (w 0x3564392802b031e 0x257411e88ff0642 0x6fc4ad84e711ca 0x298c78e82a6831b) (w 0xd94498895112a6 0xac0c680b7064e 0xd6415f8d590e4a 0x23fc08c89550642))) (q (q (w 0x139c472895d047a 0x21220c6c1bf12b6 0x20404682190ae6 0xa9e17882f28433) (w 0x24c44a98d5710f5 0x8f447f80b706ca 0x21246ac87a085e3 0x20404c808d031e)) (q (w 0x63417882290446 0x6fc4ad88e512ba 0xbfc11e88ff09ce 0x6a0c6c23d11fe) (w 0x261200dc18d056a 0x33aa0a8cb9f02a2 0x35f47b986451526 0x254c79781e503d2))))))) (q (q (q (q (q (q (w 0x139c453887b02a2 0x63601e89310da6 0x21ec797815112a5 0x3c3421e41e98602) (w 0x11440d482991c3a 0xfb47eb8eef0586 0x6340c788ef1bea 0x167401e893103d2)) (q (w 0xd6433b81b10232 0x139c4ad88e512ba 0x7a60df801b03e6 0x256c4728a5d12b9) (w 0x1f6211ec4e7037e 0x6a41238299140e 0x3f5c77782bd08a2 0xad636983591bea))) (q (q (w 0x35f44a9815110f5 0x229c31682b5031e 0x7ec47f86770362 0x6c4a8803d1262) (w 0x6fc4ad88e512ba 0x35f44a942b589ce 0x2fc443d864502a2 0xad41f6818f031a)) (q (w 0x7a449881fb11fe 0x6c11e8951007a 0x6fc4ad88e512ba 0xf5c601418d89ce) (w 0x1ec449889531a52 0x1f8c01e8d7d0f7e 0x63c4a8862d08a2 0x293469f870916ea)))) (q (q (q (w 0x1aa42658df51652 0x24540c686ad0d4a 0xd6400d867712aa 0x6fc4ad88e512ba) (w 0x343ba418d89ce 0x328422d800d81c6 0x70447f81e99d76 0x46448a8f2f013a)) (q (w 0x63401e89310036 0x7a60e481e883f7 0xc5c4fe8fa70239 0x7ec4a981e911fe) (w 0x46448a803d1262 0x23fa08ec18d0036 0x328477441e98012 0x72461e8cd51d76))) (q (q (w 0x6c448a8c7703d2 0x25440c6801b0cee 0x3cf47db41fb823a 0x1d64080804505f6) (w 0x3aec07187730eee 0xdec1468b6881c7 0x3e4623855709e6 0x71c0068f5d099a)) (q (w 0x3636780e30382 0xf2c2f884051261 0x169c2c985e50bba 0x328401680250382) (w 0x340f440e38332 0x254c367866301c6 0x63408e895103f6 0x6c08c8955122a))))) (q (q (q (q (w 0x38e1d684e0801b 0xdf438a81990b4e 0x133417c82f7116a 0x1ab435284c90d52) (w 0x23944ae8955122a 0x4760df895b09ce 0x1aac7db8b5b0ec9 0x116c75d82f905f6)) (q (w 0x179445a89310382 0x245435c86e907e2 0x23944ae801b12aa 0x1b3c0df895b09ce) (w 0x2d6c498418d8cc6 0x70445a87151e9e 0xbec4cf86ab058a 0x6cc1bd8c4705ee))) (q (q (w 0x13c41e58557031a 0x255448a811d09e6 0x139c472895d0036 0x4760f481bf12b6) (w 0x3be20c6ce3b0401 0x7ee14c8cc11f6e 0x7a44a9912f0239 0x4760f4801b22d2)) (q (w 0xedc1e68f8109dd 0x1bac0bd852f0f82 0xd6c383870b0d4a 0x7f403981a51506) (w 0x1df43c181fb12c6 0x1d643b2875f0f66 0x4644aa89150ece 0x254401e893108b6)))) (q (q (q (w 0x23944ae8acb1d76 0x6960df895b09ce 0x179c0e08c730b6d 0x6920fdcf2f0b32) (w 0x7ec4a981c914ca 0x7a400d8405075a 0x254401e89310d66 0x3cbc4a941fb823a)) (q (w 0x1bc0d281c10392 0x254401e893103f6 0x47600d81e9023a 0x138c0cb84510351) (w 0xb847b689e115d2 0x6c006811d06b2 0x23944ae81b10cee 0x3627381bf12b6))) (q (q (w 0x214c0bd815102f9 0x248c3b2813d099a 0x1ecc3bf83b71f4a 0x24543ce87930f36) (w 0x3eec0d8811912aa 0x254433a832b06b2 0x1bfc00689590c6a 0x6fc4ad88e512ba)) (q (w 0xdfc43d401b89ce 0x23944ae8d870036 0x256c006895909ce 0x3e2208ec195037e) (w 0x278481784970dd6 0x245408e8a750e0e 0x256433a82a112aa 0x23944ae8359001a)))))) (q (q (q (q (q (w 0x47627381bf12b6 0x1c245e686951e31 0x6961ac8d3b1f9e 0x3bbc1708e1d0035) (w 0x19d40d2811d07da 0x25640d889150542 0x23944ae8359001a 0x6e0df895b09ce)) (q (w 0x1614118814f1341 0x3bbc6fa8d590576 0x4761f686370c6a 0x6960ef83391d35) (w 0xacc73283cb12a6 0x23944ae803d1262 0x19ec27381bf12b6 0x1ecc08e800d12b2))) (q (q (w 0x23fc35586370f3a 0x35646fa83ed1dde 0x25640d88955122a 0x139c472895d001a) (w 0x1c1a08ec1bf12b6 0x9a47e5867b0d46 0x24c44a985e307a2 0x8841a483390382)) (q (w 0x257447f831b0456 0x139c0df895b11ca 0xa944088093051e 0x11820f4c00d12b2) (w 0x68c3c1809b08f6 0x7a415f87250056 0x245412485f70f16 0x25741ac81b112aa)))) (q (q (q (w 0x6fc4ad84e711ca 0x254400d811d031e 0x1a94072822e83d3 0x91c55082cf0dd2) (w 0x8c6ee41fb8da6 0x424082882f10f6 0x361439c422f92aa 0x8cc35e81df0e76)) (q (w 0x8bc16789ed0612 0x23fc369831b03f6 0x7a415d837b22ba 0x2574453801b023a) (w 0x2394006875712b2 0x25440df84e712b6 0x23fc15e90ee8037 0x6bc19089df05d2))) (q (q (w 0x1efa08ec9510036 0x157c162879b0662 0x3fc7b7899f0d2a 0x21ec1c1821b17be) (w 0xa840d88955122a 0x24c427388e512ba 0x344ac811d007a 0x4764a881bf12b6)) (q (w 0xd741a7878102f5 0x2408e88fe82f7 0x64c238401b8036 0x149405e83211b82) (w 0x1c2c375818f075a 0x24545b38ecf0c16 0x18bc64b859d12aa 0x172c64640bd92b2))))) (q (q (q (q (w 0x40bc0a284411926 0xe5c3cd8c470d06 0x18bc64b835b072a 0x3405e801a823b) (w 0x256c27388e512ba 0x2a4400d40bd837e 0x23944ae800d12b2 0x4740df895b09ce)) (q (w 0x6c0d88955122a 0x23944ae800d12b2 0x4760df895b09ce 0x23fc05e834b05a5) (w 0x77c07e40bd823a 0x276c8c1866912a6 0xc6c22686a50dd6 0x35847e78d3f1136))) (q (q (w 0x255448a80bd1b46 0x6c3178c970362 0x23944ae800d12b2 0x23fc0df895b09ce) (w 0xc14730400d823a 0x15448aa840a8037 0x1d0c186816910b2 0x20d44538a0b0de2)) (q (w 0x1b34273801b001a 0x2f639982268037 0x1e1207ec3051acd 0xc7400d411d8d9a) (w 0x6c603588b68037 0x18041de879509b9 0x18ec0ce85a483d3 0x36942b78f0283f7)))) (q (q (q (w 0x31f44538d0b1592 0x86e4ae88e50da2 0x14412281a70455 0x15742aa41d983b2) (w 0x8be3f389a8844f 0x36942a385370545 0x191415886a0847b 0x372c7284249864e)) (q (w 0x2ca134c6d10ad6 0x3464667840708de 0xa962ca83d10b06 0x2f9213fc27f056d) (w 0x2a2462642b38bce 0xade3318c91056b 0x382439e848104d1 0x17fa167c56b099e))) (q (q (w 0x2172169c4df1be6 0xbc64b9883915e6 0x16320ecc1d90445 0xa8a111c5350ace) (w 0x39b415142f38956 0xc065b087af05ff 0x1ab42658b0b1b19 0x14d430d4309930a)) (q (w 0x15b415143318b16 0xcc6198858e876f 0xe2c198856d0ce5 0x1ad435d87388663) (w 0x1cf42b382a3139a 0x234424438b883a 0xba2230c08107db 0x344a04469835a)))))))) (q (q (q (q (q (q (q (w 0x10c6851843088e3 0x13f2277cac30e6d 0x1cf435d8e251a82 0x20aa29bc6d10e76) (w 0x160e0bb85478012 0x8aa286c50d1105 0xd9c15581d907da 0xc842b983271456)) (q (w 0x1d1410d41d9835e 0xc84451421b92ba 0x29405782a28457 0xa8a026c04d017e) (w 0x134057c4b9095a 0x34fc1e78f40809b 0xdfc35286a90996 0x2fe1e885c902a2))) (q (q (w 0xaec69f867b1cc9 0x54405f86a50d52 0xdfe13981d0817f 0xf5407d81cf1321) (w 0x73e32c8c6c81f7 0x30bc013802513b1 0x3943e14025852a 0x138c0d489e0852b)) (q (w 0xfb62bc8e9887ab 0x8c2256c6391f9d 0x12e627182dd10d2 0xafc12183ed0925) (w 0xfb63928d590056 0x216a249c1a70f95 0x1bc44d745858faa 0x264190812e8b1b)))) (q (q (q (w 0xc1c19d82208b4f 0x22240af8842860f 0x16c623888348677 0x11ee36b847b1df9) (w 0xe3423085490c0d 0xc6c7788dd9020a 0x198c1b281df132a 0xaac0ed8228871b)) (q (w 0x176c47f41db86ca 0x8f204ec599013a 0x1dca114c56b0e8e 0xac070872d0136) (w 0x674155c4bf047b 0x14c02e80bc833b 0x166419c8e9b050a 0x3df205ec1df0d9e))) (q (q (w 0x298c7b486a51f86 0xd64317889b16ce 0xafc6fa86d70a93 0x178e22f8e408b97) (w 0x3941e58b6f0e75 0x3cd47a18b5106f6 0xf2c2eb45e58da2 0x1b4428084ff0d76)) (q (w 0x17de7a184ff81ca 0x1064149838904e1 0x14fa138c2bf0386 0xe0c0e189a501ea) (w 0x3d615f8b5f161e 0x73a20cc64d1cd1 0x72417d8f0906f6 0x14fe5de82ea839f))))) (q (q (q (q (w 0xb2c0d9828b0e6d 0xe243cb428b8d7a 0xa8a1c4c485070e 0x17fe35d86f71666) (w 0x163213cc2790825 0x13fc0e744138e8e 0x186c063858e839f 0x13fe3a3899b16b2)) (q (w 0x101c23ac4751c91 0x3d622c6c0750922 0x1e7407086e902fa 0x38740b887770e76) (w 0x3edc1bd837d0702 0x3eec6c387250bca 0xa843688da3057e 0x4841c380ee8c0f))) (q (q (w 0x3ae0758c390712 0x3d92077c6850ec1 0x29bc1ee82350e06 0xa2413587b71876) (w 0x3d7427887970f3a 0x5644798f431642 0x3fc2ae82710baa 0x8d615f8b2918ba)) (q (w 0x3b0c53a844f1e41 0x27443af849b1862 0x85479c8ebb004e 0x5e415081c90882) (w 0x5147a0868284d7 0x70c0e484730abe 0x3dbc56f8e8d058a 0xe0c07f8bdf1596)))) (q (q (q (w 0x112427842718542 0x1bac53a902f0e16 0xd6c55086370d4a 0x1a542b143878542) (w 0x1ac70e8ea88713 0x3d741ca838880d7 0x1f1c1be82a10e2a 0xe2607983871f6e)) (q (w 0x3aec10080450ec9 0x5741c38fb70712 0x1214150806b01e6 0xa840ae838700d6) (w 0x2f34341406b81e6 0x16fc1eb85c110a6 0x1c26681d509ee 0xb740258b52800f))) (q (q (w 0x248a025c0e10ebe 0x12a0eac0011c3a 0xf72003c78d000e 0x3012025ce9f08ea) (w 0x12c27b85610c3a 0x71c4d9879b0f76 0x1a9c35681c30392 0xd3c07f8bdf1596)) (q (w 0xb1c06282f88097 0x240c54e8838838f 0x1e3c2f882b4870f 0x12ec3a686631f46) (w 0x3cbc02f8282856b 0xe2615f8b288507 0x202217acf9705e9 0xd641f743d79d5e)))))) (q (q (q (q (q (w 0x121a1eec38106fa 0xacc15143ef832e 0xace331874d17d2 0x27ac38b85110e01) (w 0x37bc8bc88fe8893 0x17f2239c6db0eae 0x133c3688e091c16 0x121e0728e7c88eb)) (q (w 0x37cc053850108ea 0x13de37884cf0da2 0x11cc27b83210891 0x11ce36886db0eae) (w 0x1402288cb2511fd 0x133c3688537090e 0x2a44371887c890f 0x2214444835922f2))) (q (q (w 0x121c05384f702ca 0x35641b589a48a6f 0xe0c0ac80fb0e4a 0x14dc4a9887b12ba) (w 0x356229bc4f70232 0x1c940ac85638e5a 0x14dc49f8c1710ee 0x144423984f70232)) (q (w 0x120464f84ee8a6f 0x29c1518e091c16 0x27ac190845d0f42 0x44423985371646) (w 0x382222ec4cf0da2 0x1b4471080a70bc2 0xee459144738026 0x11cc3ab810f0546)))) (q (q (q (w 0x43e36d845d1672 0x23fa22ec6fb11fd 0x43c03f44ef8b06 0x14de2b18724821f) (w 0x1fa2b1c7b11805 0x1e7c09645839ca6 0x1b440c5831b021a 0x247a096c10f00fe)) (q (w 0x3d8c4f3418b9faa 0x43404c86470a06 0x4c03f84cf0636 0x43e087812d0da2) (w 0x31f46fb853b0545 0x2222096c6d11a16 0x3a1229dc90b224e 0x41c42491791636))) (q (q (w 0x1404705805906ee 0x16fe26786d11c12 0x18246c945d580fe 0x435427385d510f6) (w 0x21247ca89008bab 0x241c4158a9109ae 0x28e22fec4cf1b96 0xdec304cc6d0dd2)) (q (w 0x133c1ac85fd134a 0x3824240853301ca 0x14cc072853b0da2 0x1b4470484811b3a) (w 0xd645178a388bfb 0xe1c41f8843036a 0x133c2fe82ef1ca6 0x38242408d9d0796))))) (q (q (q (q (w 0x17f626782690da2 0x23ec5e983bb0805 0xeea305c9071206 0x135c391883f0696) (w 0x2c8c0d783c7016a 0x133c6e584df0a4a 0x3344128821e8777 0x20c210fcd8f1926)) (q (w 0xeec05a840309ae 0x1ef410f8585078e 0x31a46438b23075a 0x133c6e584df0a4a) (w 0x21fc0ac885c816b 0x133c134846b016a 0x11a205ac8df0f7a 0x87e43782c9062a))) (q (q (w 0xf2c6ce85fd0169 0x43c1348e090902 0x3ab205ac4cf0da2 0x382423c80b51ece) (w 0x1b4408784cf04d2 0x946578884e816b 0x5408743bb91fe 0xc8c43340b5816a)) (q (w 0x2c41ac8608821f 0xc8e72984cf1086 0x133c6fc854d09bd 0x17f60bb90ec8b0b) (w 0x6ca304c5850169 0x29b41bd83ad0cca 0x18768bd8b25134a 0x187447d8c171349)))) (q (q (q (w 0x25743da89508c3b 0x1cd4072861d12b2 0x38240a185010796 0x2d463c84cf0da2) (w 0x293c2fe861d8c12 0x13b22fec61d21da 0x269454f837b0382 0x19b41f5850701ca)) (q (w 0x276a276c4cf0da2 0x368230ecf151d32 0x17d437b852301a2 0x2402068c4cf0da2) (w 0x148e4858a870e22 0x1a1c1578a730f59 0xa3c2c4848d098a 0x1d0432c85cf044a))) (q (q (w 0x269454f837b0382 0x13941d680390a46 0x37a42ff82a30a6a 0x50c23083c50e6a) (w 0x382463c84d7030a 0x2d42678b330da2 0x148e2fe853301ca 0x8a600986d10451)) (q (w 0x173e29190e31055 0x3442ffca91106d 0x210c41f85f906b2 0x2d42678b330452) (w 0x3ae231bc5230bfa 0x34427285890bd2 0x2ccc2998c790a8a 0x148c05a84cf0bfa))))))) (q (q (q (q (q (q (w 0x18dc4d68ea5108a 0x148e2c180d18b9e 0x219a2e7c5f909bd 0x14cc43784cf0c92) (w 0x2a4443e42298452 0x18de1ac815d0bfb 0x8a431b864910c5 0x21bc2e7873502d2)) (q (w 0x394c2918b330a66 0x34626780b501a2 0x43b419084690285 0x1d5c05a86d10516) (w 0x435430480d10db6 0xc5410f8a1c8453 0x2ccc169421f83be 0x34410f8229099e))) (q (q (w 0x28041ef40b5816a 0x21c068c0130266 0x133c36885d509fa 0x4ce1dd882a810f) (w 0xdec0e0828d0bbd 0x140407282f7153e 0x31e426786d10c2a 0x3a1c10fc4ed057e)) (q (w 0x2d41b28663164a 0x57410f88348453 0x198c11488ff10f6 0x21e05a808706ca) (w 0x35640b882ab0e49 0x8a626c8cae843f 0x279c06884df059a 0x59c67b84fd0b36)))) (q (q (q (w 0x4c09684cf0da2 0xa2e05a80870baa 0x1e84146c3031091 0x1fc26786150642) (w 0x160c043828b18f2 0x43e087895c810f 0x2d4043874d0601 0x300420a8906810f)) (q (w 0x1bc46f784f708ea 0x133c28080e50a76 0x121a05ac0870da2 0x1bf436d8b250eae) (w 0xfd4219860d016a 0x382408c808709ce 0x141426786d11c16 0x140470581071092))) (q (q (w 0x175a05ac4cf0da2 0xa2e3688f4319e2 0xcec378845d0b56 0xaae04380b5099e) (w 0x23fc4a986f10515 0x21c26782ab12ba 0x20fc303882a8517 0xaae04381770b5e)) (q (w 0xaac47f85e512a5 0x21c05a86db0eae 0x21ea05ac28b0dfa 0xafc1c48b0b01d6) (w 0x255447f883500ea 0x17dc17840eb9262 0x3392087c10f0266 0x6cc222866521fe))))) (q (q (q (q (w 0x1d5c59289a506f6 0x3946fc85850db6 0x31e436884cf0a02 0x368c4ae4133816a) (w 0x3e54099895112b2 0x2d404385850286 0x23dc07a88208517 0x31e414580250b5a)) (q (w 0x141a012c087016a 0x1d41e584a310e6 0x1b4424d80251532 0x21c276854d099e) (w 0x1bec19d8553016a 0x404405a8c790516 0x961458cff0516 0x3aa155c3dd0c49))) (q (q (w 0x31e414580250266 0x160c04388f7016a 0x2d63d58e36804b 0x8bc444802301e9) (w 0x4b44bd8087099e 0x242c19d8013004a 0x4c47b8025025a 0x6cc37b8ce48047)) (q (w 0x26941bd85bf09da 0x394012812d164a 0x140408388491f2a 0x4c26786d11c16) (w 0x7040e48fb081d7 0x44cc11e8837038e 0xd646ac872502e2 0x3ac41583891076)))) (q (q (q (w 0x5dc0118025010e 0x94096810e8047 0x2122075c013010e 0x34407581070a0a) (w 0x31e451f8e0b09fa 0x160c26786d10046 0x3ae52486248047 0x21c075858311fd)) (q (w 0x94096802312ba 0x73c4b740238026 0xf2c1d68a6d120e 0x21c3688e091646) (w 0x5dc01188df0de2 0x8c2c288de804b 0x237a012c02502ee 0x9409680eb82ee))) (q (q (w 0x45e2012c0130046 0x9449f80f59bde 0x3aa012c0230012 0x1b4401284fd0bc2) (w 0x960098023099e 0x2024324848d1f81 0x213c08388490806 0x382c1e583ad02f2)) (q (w 0x382459181710a02 0x2112075c4cf1056 0x21fc0b883eb1bca 0x41c4248f9d02ca) (w 0x140470583cb01ca 0x133c3688e0913d6 0x1b440758a2d010e 0x43e3bc87b281d7)))))) (q (q (q (q (q (w 0x3ae3e2817701d5 0x137c166859b0451 0x13f44f388a901a2 0x133c3688c7919ee) (w 0x24075412d8026 0x9401186fd025a 0xa8c6fc8952804b 0xf2c29e80e51f3a)) (q (w 0x27ac2808df322c2 0x21c26786d11c12 0x8c004802511fe 0x960c2890a8047) (w 0x26941bd88170a75 0x8c29980e5004a 0x21247ca8252804b 0x133c6e5882b09ae))) (q (q (w 0x6540fb80b481d7 0x16bc52e8d590136 0xe243688e090796 0x9407589a5153e) (w 0x21c011853301ca 0x943458aa4804b 0x1b4470483cb010e 0x237c1eb860a804b)) (q (w 0x135c86e88488137 0x26c7ce8839102a 0x39400a840500e6 0x120c29287bd0a66) (w 0x2c8c1d68aa508f2 0xa8c59981850796 0x9426f85351be6 0x133c3688e091b96)))) (q (q (q (w 0x24d2012c0870046 0x137c6ea8b331f3a 0x54043802511f6 0xf2c29980e5099e) (w 0x9601186d11c12 0xbbc1c38b330b9d 0xc8a04dc4cf1ca6 0x26c2de82690902)) (q (w 0x6143688e09002a 0x151c0128023099e 0x26e0128e5305de 0x133c04d80e31549) (w 0x1b4470483cb010e 0x21dc7298048810f 0x8c00a8087004a 0x962678df28047))) (q (q (w 0x8c2b8856f0546 0x2dc04c89488047 0x21e0ef8e748093 0x26e72491711b0d) (w 0x19e03381cb03fd 0x13ea05ac6d90f09 0x4c3688df71a16 0x3ae29289ea81c7)) (q (w 0x29a096c3390b69 0xc3437041338772 0x72e7c38632838f 0x43430c86c30c25) (w 0xa8a0e7c6cb0736 0x448c43242298c9a 0x1641bb80b8845f 0x2e61af820680b3))))) (q (q (q (q (w 0x81e2b285690be9 0x8f61a8835f0f2d 0x38a13ec27d12b5 0x912071cc7d0f4a) (w 0x4c54942458026 0xb4e00988c68517 0x3c92178c0130871 0x4c4dc43018026)) (q (w 0xc8e00991748607 0xb9219dc0130689 0x4c4d842e58026 0xdde0098bd4868b) (w 0x1da21c3c0131899 0x4c459439b8026 0x22600980888777 0x304a1ebc0131659))) (q (q (w 0x4c0c343dd8026 0xf7e009840a830f 0x279a143c013050d 0x4c01043f58026) (w 0x102e00985d28043 0xe320ecc01303b1 0x4c183438d8026 0xade00982b6860f)) (q (w 0x622009c0130569 0x3d3c26a86bf19ae 0x24444ad418987e2 0x62215ac22f0f7a) (w 0x1b7a0c4c5f107ca 0xa2c18043e5861a 0xc0655a88368517 0x4441f8c743087d)))) (q (q (q (w 0xe744e044158032 0x9a43a58b488867 0xad4267801900fe 0x10e62a082a284d3) (w 0x4ba103c569040e 0x184221fc2e308c2 0x1116267810d111e 0x9a415a864f087d)) (q (w 0xbc40858de688bb 0x1d0c1f8861685e3 0xfc600c81110d96 0x1f7c7078df3014d) (w 0x11d626784699f2a 0x257a053c0a71c1d 0x644b98da308d2 0x11d453e4469899e))) (q (q (w 0x1a7c6fe88891b46 0xfc632783f108d2 0x11541f884450a21 0x25bc6fe888487e3) (w 0x73c1ce8e7288ab 0x6422a41cf8032 0x9a41f881cf120e 0x1c20e7c45d056a)) (q (w 0x4cc26e4071812e 0x2ce40688b071e9a 0x22a418040d1899e 0xc644e081771086) (w 0x21644d688348267 0xc6470380d10266 0x4ce15a81cf01d6 0xc644e0811d1215))))))))) (q (q (q (q (q (q (q (q (w 0x47406882508603 0x47447f40d18602 0x34618c8e0701a2 0x4cc06880b51055) (w 0x381c2f782b5039e 0x2d615a81cf0632 0x2542068c0151069 0x1cac00a89590c46)) (q (w 0x476454817708e6 0x2d408e8e8701a1 0x19ba05ac2b5039e 0xf405a40d18d96) (w 0x11cc4b9411d839e 0x644b7895f1b46 0x29342ec88888267 0x37f443e8da3040a))) (q (q (w 0x242a099c133057e 0x4cc4808da308e6 0x4cc18f88288267 0x17444c0413381a2) (w 0x4cc4b280d108e6 0x3ac0e780b5023a 0x342c15140b5856a 0x17a444740d198fa)) (q (w 0x4442678cd919ca 0x392c13440eb8032 0x257a08ec0b5056a 0x4ce48189731896) (w 0x73e0e48b0f1111 0x73c6fe8c3f10f9 0x94c48541cf857e 0x3441828133039e)))) (q (q (q (w 0x4448a6844519ba 0x2d408e8e4b0032 0xdc53940b5856a 0x24741e385b9115e) (w 0x23cc81f40379092 0x4462cc812c81a3 0xf9c01b84651259 0x177208ec5450b32)) (q (w 0x4b62cc81df0672 0x265413286b919d5 0x151425041338bba 0x177435f84de839f) (w 0x2dc369866303be 0x9462ae84a8840b 0x4ba11fc23f0909 0x99604c82538636))) (q (q (w 0x36c471e901b0989 0x2532134c5430b22 0xad605a890920ee 0x4bc180c10508c1) (w 0xdcc15a831b0252 0x1116082812887e3 0x9a222ac1f307b9 0x1be2134c7471336)) (q (w 0xe4c55c899d04ba 0x29a4010811d0776 0x259c57c889109be 0x19f413489831b46) (w 0xdcc117813b0a8a 0xad41f8891112b6 0x39b4819411d92fe 0x256c3a6858b0e9a))))) (q (q (q (q (w 0x2192134c11d1222 0x40cc44942b582da 0x206c22ec74d1cda 0x474488895b056a) (w 0x22441dd84de823b 0x4ec21d80110042 0x151413442b58cfa 0x476488895b023a)) (q (w 0xdca041c08312cd 0xfc4488895b08aa 0x2c4c5a587f684d3 0x4744c18269096a) (w 0x368c041426986e6 0xfc4117826912fe 0x4741b9891112b6 0x8be3a683308107))) (q (q (w 0x24444ad811d0106 0x47683885b08107 0x1b1c18c89c10395 0x210c01e89688397) (w 0x20e401e895e84d3 0x2d48bc811c86e7 0xfc60668832823b 0x352a21dced91e85)) (q (w 0x1b1c1f2431d863a 0x3c3a1f2c751163e 0x20c39583e50ea2 0xb8c6a543e58aea) (w 0x1f3a22ac1591042 0x2ca416e80d901be 0x163a06fc357057e 0x1c4c0578541076e)))) (q (q (q (w 0x5b440444618e96 0x310406f80cb08c2 0x20c1f284550542 0x2d40b483f1023a) (w 0x37e0ac88768197 0x721f2c093025d 0x474065808311ea 0x3de4422401d9c9a)) (q (w 0x207c3bd8d4a8197 0x215c18e884f0196 0x7408e8083016a 0x213c6fe88448197) (w 0x74065801910ba 0x23d440f40cb8106 0x7408e80cb17c6 0x57c43f401d8106))) (q (q (w 0x47618c89c08197 0x20e40afc2e30edd 0x644a9897302ee 0x5dc00d910a863b) (w 0x6e05a8083055a 0x2d41568fe90639 0x20c00d872b127e 0x20c05a82ad1a86)) (q (w 0x474041401b8036 0x6e041801b067a 0x4766c1855107bd 0xcf6378874317d5) (w 0x6c041815f1061 0x1fc171812882bf 0x57a08ec11d01ca 0xab418e811d0396)))))) (q (q (q (q (q (w 0x2d400d8083003a 0x2d400d85b1117e 0x4766d781e88037 0x2b6c47f86cd0679) (w 0x57e00c895307a2 0xab40af861f1261 0x2c24041872b016a 0x2d4156801d02ee)) (q (w 0x720afc01b0106 0x62a048c0830122 0x197421e87651eda 0x3ce407c8f0100de) (w 0x40600282a10202 0x62e00c8fe912e5 0x72e0a081791039 0x4ec0c581011216))) (q (q (w 0x210c4bd801912e6 0x137c6d781468317 0x72e0e5808283d3 0x65c0e582151215) (w 0x210c0c5893f04d2 0x57c2d8809112e6 0xab400e80190036 0xe7200dc0b50106)) (q (w 0x39cc0f4814715f2 0x2aec68a40918032 0x7400d89810aa2 0x6e041898b0106) (w 0x32b20a3c63514e9 0x15e47e7415f87a2 0x1c64499418b8c5e 0x202c0af41cb9062)))) (q (q (q (w 0x140e5849b06b2 0x20c33c85af0316 0x2d41f885b10aba 0x19e20afc01b21aa) (w 0x1dc403b418b82ca 0x300c20387b30052 0x2be4424803f14da 0x10fc718849b106e)) (q (w 0x1372014ce3102f2 0x165463083ad22ee 0xf44292852b0052 0x72a014c18b0c4e) (w 0x20c1ac80291522 0x43542d8801b07e2 0x2082014c15f016a 0x4354014831907a6))) (q (q (w 0x43542d881650106 0x4046fd4029816a 0x51c6564077857e 0x4066d183d10936) (w 0x51e00c855d10fd 0x189453a837d0621 0x3b2c40a81411206 0xa8c235814702f2)) (q (w 0x257c534849b0dc6 0x1400c8839126a 0x24443841479b46 0x189c292816509be) (w 0x1409d80770202 0xfc42d78147145a 0x16c401480830036 0x1de00e90d5016a))))) (q (q (q (q (w 0x24682f836b09e1 0x132c33f849914cd 0xe243928a6f0122 0x5e4406814111f6) (w 0x1b8c151846b124a 0x1409d80771266 0x29a46d182a106b2 0x6c1f885af145a)) (q (w 0xa486a80b50b62 0x83a03bc01d0106 0xfe40418329138e 0x40601e887c8123) (w 0xdcc1778dfd0122 0x1dc014801b1b46 0x24686a80830032 0x4c20a3c66b1055))) (q (q (w 0x1bf441b811d0a9e 0x58443e411d9b46 0xf40a081319026 0x368c0488147023a) (w 0x20c014807707f2 0x45ec86a801b003a 0xa605a90d50b62 0x20c3a587131231)) (q (w 0x1de00e80290a8a 0x29fa048c2e307b9 0x24408ec5450e96 0xa400e808300ee) (w 0x16d445581ba8123 0x2be487f8db10dba 0x151426f86bf14d2 0x5043a586168283)))) (q (q (q (w 0xf7426f891d0d6a 0x151437e811d0cfa 0x20c00d809100ee 0x20c3e4801d0052) (w 0x221200dc01d0052 0xb64385401d980e 0xc146894029985a 0x20a03bc0830036)) (q (w 0x464194801b19da 0x3844498409180ee 0x452208ec1670bf6 0x47449989510eaa) (w 0x50661b82a2823b 0x15f20afc7492291 0x1514895418b9ec2 0x21ec208887c8377))) (q (q (w 0x72e04181770036 0x72a0f4c2730b8d 0x1c4c3ff41cb82ba 0x21142a28f29053e) (w 0x1d2403b807510f6 0x5a40ae80830036 0x2fc20e5c1770396 0x83e20e86671512)) (q (w 0x57e00c815f1269 0x21dc0ab81bb10a9 0x1b7c191872b06b2 0x4743a491491262) (w 0x24436681cb00ee 0x2460bb80830036 0x16ea08ec5771959 0x6ac322848d14c2))))))) (q (q (q (q (q (q (w 0xfc20abc3d10492 0x7c448180b51e36 0x1d2400c80911072 0x2ff20d5c0830036) (w 0x21220ddc2f711e6 0x24451641cb8ca2 0x24040dc887c8493 0x7c405a809107e2)) (q (w 0x6ac124914d0e92 0x6e600d808300ee 0xb8e2ac855b13a9 0x7c40dc8e331649) (w 0x2d404883f10492 0x1dc041801b0e92 0x59c41b41ab8356 0x9a449f41b99062))) (q (q (w 0x23ec3788b5c83e3 0x924625893e8493 0x20c4499831f11f6 0x45346f589b502be) (w 0x20c00d87490d8e 0x1de03b80910356 0x5d429a851f1355 0x1d5473683530546)) (q (w 0x24403b85b10036 0xb6a00dc083016a 0x1de355859320a6 0x20e20d8e7907ed) (w 0x219a048c8e312e5 0x54c75b405780ae 0x13d424884970996 0x9bc26184070eb6)))) (q (q (q (w 0x3c9c06b811f153e 0x2a6a05ac33301e6 0x264a0afc3cd0922 0x287a0d5c3d10dea) (w 0x8c46c342498a4e 0x170c1aa85c4860b 0x75e0eb830a8623 0x6c18cc0230a31)) (q (w 0xa5c33d8310863b 0xa5e35584b90576 0xc463c688d50ebd 0x3e3c50c826f0575) (w 0x46c2be42bb8f2e 0x1f047b88404863f 0xca620483238d1a 0x3c541e68491080d))) (q (q (w 0x18d4077433d8cc2 0xca419186ed092e 0x1f32077c15f00ea 0x1bac298833d0912) (w 0x18bc5b383af1f9e 0x3c520afc3591ac2 0x460c68c8029142a 0xf4434985950c5e)) (q (w 0xca60188d168647 0x240219ec01b063a 0x21721aac9030222 0x4441b7437382d2) (w 0x2d9c383862d06e6 0xb7417086a7031e 0x5cc40a436f86b2 0x204c0c7811086e7))))) (q (q (q (q (w 0x27840b982e10c5a 0xdce1b989fb06b2 0x18b4317818f06a9 0xd561ac89e105c2) (w 0x13441cd82af0a1d 0x19b479680170742 0x4b40d282850302 0x1b3c2cc87350672)) (q (w 0x27ec85a401783be 0xdcc1d58355002e 0xc7427383f90666 0x5cc3fe41a5867a) (w 0x16bc05a90e2850b 0x57c43e40b58aea 0x2d41d5801702ba 0x35c88485af1232))) (q (q (w 0x15d41fc81a501b6 0xcf418e84e700fe 0x318c09f8530816b 0xaec214842f18d2) (w 0x48407483110f9a 0x138c05c8f3300c6 0x4fe03a83f90142 0x13c43578f6102f9)) (q (w 0x3bc37584cb0a16 0x85c79482d905ae 0x37403a83f90142 0xc409f82a101ae) (w 0x15d405a801b0b5e 0x2d619e831d00fe 0x22ec35583cf1e29 0x27840b782dd0c6a)))) (q (q (q (w 0x3be1ac83d10d26 0x34ec32d8e831e29 0x2e7c5958aef0a16 0x4fe1e886931326) (w 0xc7a08dc11b0315 0x57c077808b01ba 0x5a4428813f01e2 0xf443498e5d06b2)) (q (w 0x3a0c1a8861c82bf 0x1ab4265865b0cba 0x2e7c5958aef027e 0x3ba09fc3d10d26) (w 0x46a077c13b0aea 0x4fc07780dd0646 0x3be09d83d10aea 0x3bc7138eeb1c2d))) (q (q (w 0x1fc2ba83f902be 0x2d605a833d063a 0x42ca077c0230035 0x1f9411640b5816a) (w 0x116c1a1808b0e1a 0xc443f0408b9e66 0x180c228863d01d2 0x5bc7b689e10242)) (q (w 0x3a6045807500c6 0x20ca090c0231295 0x6c05a813f8046 0x91c25f800282bf) (w 0x18b422f8c970caa 0x166419c81110b6e 0x63c0158549106e 0xafc3928d5903a6)))))) (q (q (q (q (q (w 0x20e441d883f000a 0xe3d3884306b2 0x18bc0c78111106d 0xd644f082e10c5a) (w 0x196471f87fa82fb 0x20fc1fc812d002e 0xc41585ff0d9e 0x139c3d3884306b2)) (q (w 0x2d441f883902be 0x5e09f801a8007 0x140c5c0bf1041 0x6c001883f0be6) (w 0x3702001c0b502be 0x132c75b41a595ea 0xffc7d784f309ea 0x125c1378201211e))) (q (q (w 0x1404d82310922 0xa8470e8d871f76 0x85e05a882083a7 0x85c00282711055) (w 0x1e9c421883f0006 0x3e4a157c0b502be 0x361c07bc15301ee 0x85c15782ef1f76)) (q (w 0x20fc0af87a71086 0xe00180b51076 0x2d400d85f302bd 0x85c0c5815e842f) (w 0x2d441f80050006 0x2d6894894e8007 0x2d20afc0ef0b01 0x23f20c5c01b0046)))) (q (q (q (w 0x62c0af42178046 0x8c4a2415f8006 0xabe01189468317 0x57e00d832902bd) (w 0x21e215dc6ad0a41 0x8c4a042d78046 0x21e099808685b3 0x3c9c2ed837b0305)) (q (w 0x61a099c6630d9e 0x2a3c35c8a8d0562 0x21c40ef812d0bba 0x198c3a68be90266) (w 0x434c43f83650d9e 0x57c18e86fd0006 0xaec526412d82ba 0x208c5554133832e))) (q (q (w 0x4cc422887d0a8a 0x35c43f817710f6 0x22c074816901ba 0x1d41ac815d0b5e) (w 0xc74273812d0142 0xc33b83f902be 0x3a615f8d268117 0x6a096c4b705e5)) (q (w 0xc44ae41338436 0x28e051890a82bf 0x1d643d880651c6d 0xdfa032c7830f12) (w 0x39942e38b9f008e 0x68c16f86ab0d5a 0x1f0a023c3d10d26 0x276451486c9049e))))) (q (q (q (q (w 0xf443498e5d01e6 0xdfc2e3418389c6 0xb7c1af86ab1cca 0x1b4202802f05c2) (w 0x138c1e886930002 0xd7c46e89ce80db 0x1b40328047030f 0xf442718183054a)) (q (w 0x6c33b83291cba 0x132c64783a6808f 0x1d6c4c98b2b0b92 0xf440798f270182) (w 0x7a41d340659cba 0x2cac35484cb08ee 0x39741e88993173e 0x46c3ae8e7e80db))) (q (q (w 0x374032806d01e2 0x11e1e88677008e 0x9cc3c887f10cbd 0x36f473285c71f96) (w 0x11c21583a31b56 0xc33b831d07a2 0x3ff471640478116 0x5a40b781330016)) (q (w 0x12342bd8eb71176 0x2b1422383090aae 0xf443498a9b08de 0x6c050806d01da) (w 0x46a005c67707f2 0x1b400580dd0166 0x2b1454d846f088e 0x11c050831d07a2)))) (q (q (q (w 0xc33b83f90116 0x11e00d813f0017 0x21a032c00b21e6 0x1b3c1b281df0162) (w 0x194415406d8cc6 0x139c3d3884300da 0xfe400d8839008e 0x2612032c00b0006)) (q (w 0x1a943908e6508ee 0xfa40cd8a0d0d46 0x43d453780f91d32 0xd7c1e882bf0882) (w 0x1d7c0b6824080db 0xa9c62383990552 0x1c946ac802b0e4e 0x1415f84411a46))) (q (q (w 0x283408e408786b2 0xf444c98b9f1a76 0x28608e89788117 0x2ce1e88ae905ba) (w 0xdac77e80a11fad 0x22c05980c507a2 0x10466640ed800a 0xa8c33380ed01a6)) (q (w 0x22c1e886e314d2 0x113c38540d3800a 0x3c624a852b0806 0x20ac05880d3106d) (w 0xc33b883b010e 0xd64078817121f2 0x11c1e8800b0be6 0xb72069c01b00ca)))))))) (q (q (q (q (q (q (w 0x133464d8df50c7e 0xb8c4c289930d5a 0xf440b880f101a6 0x11c00d85f306b2) (w 0x19dc005800500ca 0x19645f240d38006 0x155c2b3883d0546 0x1d34193815706ee)) (q (w 0x704358873881f3 0x20dc7508bc10cb2 0x10740d580e501f2 0x1b4c06988350e9a) (w 0x19dc043882b0162 0x2c2f9883b0006 0x34e00d8065008e 0xafc0368aef07d1))) (q (q (w 0x1a9445a406d87a2 0x155c07c8985106e 0x20ac0588377083a 0x3a1c41a874d00da) (w 0x11c2f980d3048e 0x20ec001801b00ca 0x83c14140658016 0x2aac2f384ab15da)) (q (w 0x35247d140d38e9a 0x20ac1d685250162 0x20dc899891714b2 0x3a1c41a874d01a6) (w 0x20e4273800307f2 0x2c03285f306b2 0x48a07cc0470036 0xf440d48c03142a)))) (q (q (q (w 0x158a08dc79d0f66 0x8b410687e308de 0x1c347b48a0d1176 0x17241cc411d87a2) (w 0x197c1ec41238522 0x109c50687f10e12 0xf4408e811b0f3a 0x29341d986ee8237)) (q (w 0x46e08d8dc91782 0x38745cf81510205 0xa6403386ad0586 0x64405c83891652) (w 0xf441ac81230236 0x19402385f301f2 0x19dc00580051076 0x1a02001c01b0006))) (q (q (w 0x250a005c63119ea 0x2c1c10240478046 0x13fa032c1df20b6 0x8c47284db0062) (w 0x8c49740678036 0x3e601188568173 0x2dc2081c3491bc1 0x63c081411d8a56)) (q (w 0x4ce23e8d348207 0x20c2b383b90545 0x21f41d68d608107 0x21142a28e2f09ca) (w 0xdba0a8c15d10ee 0x21ec0a8813b01b6 0x38bc43e415182ba 0xd2487341578a8a))))) (q (q (q (q (w 0x55c142885b012e 0xa5c16e40979522 0xd644f0834d030e 0x25c43b41578b5e) (w 0x5440ab887b01b6 0x3a7204bc15d06b2 0x172c7738b170d4a 0xe046d582bf0b5e)) (q (w 0x143432d80a882a3 0x304074829d2196 0x13e439f80d702a2 0x1c941be8381153e) (w 0x26b46d58f2701e6 0xd6404b82bf1ab2 0x208c33940978b5e 0x211413a8545039e))) (q (q (w 0x5a443b80a9910a 0x5dc04b8a4f02ba 0x10e204bc003067a 0x59c2508a8f0a6a) (w 0x5428c40c1816e 0x5dc04b80b905b2 0x17b204bc01b0006 0x3da4292818f0c5a)) (q (w 0xf5206bc70d1dde 0x2c3412f40e9830e 0x54686485990bd6 0x3740abc44d1ad9) (w 0x2264768823d0052 0x309c0cb826d0c5e 0x21f40b388848053 0xfba06eca5d02ba)))) (q (q (q (w 0xd640bf8a5908a2 0xcf404b831d02df 0x2940a0417f8006 0x14e42a288230546) (w 0x5a440688550982 0x24ec0bf893302e6 0x25c19e800301ba 0x18b42cf8d96814b)) (q (w 0x23844e7818f0a4a 0x21141de80db1a66 0xcf45a08da310fa 0x38ba06dc0a5012e) (w 0x368c43e80db0a8a 0x574052833d012e 0x268433489ca814b 0x1ab416180e50ece))) (q (q (w 0x2ba416e81a50362 0xa841ac8063139e 0xc0528eda80c7 0x36e0bb8950814b) (w 0x5bc06d81670bdd 0xc7404b833d0006 0x294001860f014a 0x804137830481b7)) (q (w 0xef4031811f01ae 0x23fc48a89510da6 0x37040ae8177065e 0x1b6c1ac82a10556) (w 0xc7405280291f76 0xcf404b80db0036 0x183c19e85af0006 0x20c2014c003014a)))))) (q (q (q (q (w 0x5a031c003002a 0x2f4445040178052 0x25e05b80851cb2 0x8bc41a806521f1) (w 0x19601480031062 0xa441d8f1d043d 0x20d4032882b057e 0x29c442181b9045e)) (q (w 0xa441880170b7a 0x2a3c04140658006 0x12ec01881670182 0x5c273801b106a) (w 0x1940018831016e 0x212032ce870052 0x3f6c30d84251c6a 0x20fc3da8837077a))) (q (q (w 0x17cc001883100ca 0x20e00d80170052 0x2961a487b5106d 0x29401480831069) (w 0x5c00188310be6 0xa4032883f0036 0x1942cc897c8107 0xa4418836d0dfa)) (q (w 0x155c28440a58006 0x1a9429581b304aa 0x34fc7e78d610dd2 0x15d441d81b502fa) (w 0x18bc2d080030dfa 0x6c00b8065107e 0x20c01480a5106e 0x3f0c1b5866881b7)))) (q (q (q (w 0xb4352852b0476 0x29bc5b3870b0a5a 0x26ec41d80031452 0x20dc41f862f0b42) (w 0xa4410402d8052 0x155489d89a681bb 0x20ac15f80dd0aba 0x18bc44d8f6901b6)) (q (w 0x20fc41d80a5106e 0x5c041802900ca 0x196455b40a58b7a 0x126400583630afe) (w 0x16840cf823b0a56 0x16543178d8f0b4a 0x6c0da883b0006 0x40a005c6d30052))) (q (q (w 0x14947e78fd70c5a 0x2c41b83591c5e 0x29441c80830782 0x20c4032883f002e) (w 0xb2005c0030052 0x1cfa016c59d06b2 0xac8158a5105a2 0x28a45378077031e)) (q (w 0xef41a482bf1076 0xb441b80031062 0x20e4041800b1056 0x19441f8017014a) (w 0x2d8052 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,10201145397),(2,548888),(3,163330187921093769133973378269978485142620683236971500296078540804),(4,1499188),(5,824242303081553960),(6,123155570753623),(7,8560325195776761331845),(8,990911778010669189),(9,1085494518890438846),(10,15101255881),(11,10201251893),(12,2040039),(13,983093),(14,1080963973643952181),(15,1278104),(16,8301859076023881072668),(17,1761401),(18,1761485),(20,10200981529),(22,684615866864017448),(24,16979533911),(25,8560320695475333308549),(27,5111761500558420021503735356244021),(29,77380476935390587122335943),(30,15369576601),(34,47832446869511),(35,125352446558294),(36,1085480223628271656),(37,170159960956060534985404789127723247542303),(38,68010120926458884253614215),(42,828760199649271860),(43,963856090486743068),(44,69520614221766711202349190),(47,132506655170695),(49,1013428123859329048),(50,132501352128552),(51,139094663954485),(53,2535581006945413685434814132723737),(54,2535563674877837220950224660701208),(56,8560302670631463428136),(62,79723788034088),(63,1835160),(64,84121834545192),(65,83569326596136),(66,110510717607976),(67,170159794802600680485907859269831547486232),(68,990887586070364212),(69,20771337624603172408525829687942283286),(70,84121834528808),(71,563017030543646797),(72,1035945570361876582),(73,84122371432488),(75,8892371098750474666024),(76,110511187370024),(77,20771479608891992137838338288581419038),(78,40878588658345834333469803795362250777),(79,100066027552793),(80,144296839413404788143858258057688716427315),(81,963870384137904182),(82,1040415085195337768),(83,136903627735175),(84,1013420424593391644),(86,684600475513184280),(87,123709689569425),(88,7047480478460130828312),(89,1393940871747577351132312455727274069624004628),(90,1085491219616727126),(91,132506789158952),(92,109959283654728),(93,563012079989366813),(94,69823915655410877583515688),(95,309519165776170314487319404575),(96,9298244504369768243240),(99,123710025072726),(100,309514329334900468891244347396),(101,126450683093017),(102,117658012811350),(103,1121518367436030152),(104,8275502924778873340439526856212502),(105,72846304058991485677797417),(106,968358592548855860),(107,1031432075196457013),(110,10200981534),(111,13422362653),(113,1139547061341577336),(115,139104864706647),(116,37783064384031420385181716),(117,9187505487633320427672),(118,766327098459337611563979592473865709458758282032672079878),(119,1761333),(120,4612122909927340032060),(122,16980303969),(123,17614339965353339842755797790524514335),(124,85770027843612),(125,463910897484816391),(126,136905372401704),(128,110511187066910),(135,2662677),(136,1062976521021718568),(137,136901613223976),(141,1393949039022904774540557588998359804214083625),(142,123315045764145496264917058),(144,131949516423254),(145,463909248553050153),(150,132506252427473),(152,15302000740),(153,68725651185709),(154,779209057332502580),(155,121508518396059),(159,83571004588056),(161,1040453574142926980),(162,4095636594410358423596),(163,819710112595099672),(164,120958628175924),(168,69823915628389830379348009),(170,139103590686926),(171,1787980184189181956),(173,37936372719621),(175,1008874494372872279),(177,563012081197359145),(179,16175112393),(183,4612140929823340404777),(186,14161658060),(189,2535563672761257684329551911649296),(192,1044962122512392367),(194,16980386007),(196,74962293187200261748367480),(197,126451958202454),(198,689133209581330470),(206,17614340000010220407560238990272692245),(208,10773132750418941878276),(211,95118829191208),(214,90718635196456),(215,125905154768936),(220,1085451079791476760),(221,17614238553306833221347586552627560470),(222,1026915284114505769),(223,1121519462786007127),(227,9445854497301805334568),(229,125357748437124),(232,262460819745340580137078677510),(233,11419241678047072103851504317471908848232197980181),(234,2150098844208105600424019988127749),(235,74355948497810652570968104),(236,8892362054164602585128),(237,8892371076208741384232),(238,100616522227752),(239,127005875298344),(240,127004801294376),(241,8560320698770512724020),(243,508929300297293832),(245,819750800901324841),(246,1062975421308510260),(247,76170812962240048384081961),(248,1134975282529763352),(249,1116994424627699753),(252,963856090553565245),(253,563005485335617581),(259,1031448024693031127),(260,563012082607030308),(261,4612194981816908029993),(264,70125999554378543873982599),(265,101716705189928),(266,508963386433019940),(267,100063679004726),(268,8597011484801921089576),(270,34155954870289455863111705),(272,6789194543930004275240),(273,140752589643984),(274,8560081975006121230376),(275,436896996302045215),(276,1139541013222342862),(277,963854438668599336),(279,16175079625),(280,32038858770779428822024222),(282,170159960956085298319662293265383157915672),(284,53332152868895),(286,14610384314609596538926),(287,8052379082234613485014668005416964),(289,17614299400528691672187350071822712853),(290,12483674284),(292,4612194978517702336585),(293,9150490384150866083893),(294,463926289976598566),(296,5030567480493147071129817943629846),(297,100615582711848),(301,5111763979158803083382923770331311),(303,70126147164355527891656745),(304,1153058407227531316),(306,110513200767016),(308,1135017615338274840),(309,2292174759634386173800774067626008),(310,4612194980714175127593),(312,37783101218967275224506399),(314,15101173961),(316,1031422182813835316),(318,136354475212825),(319,797231701709414441),(320,33551454981412405790564396),(321,8892371100948827127849),(323,626470506219318860588716105780),(324,2150150837085366486082543937691666),(325,1071978769387208876),(326,828746453874688040),(330,25091328610893871687006314351854501892),(333,508960090381541455),(337,14631420108),(338,2535578530158825217407878577963033),(342,16711860310),(343,8121049174),(345,1085494519159070926),(346,68010194853061061996912785),(347,77380513806356338425209040),(348,4169419066555477917737),(356,12282388532),(357,12550823988),(358,12013690932),(359,77380329289372156063973566),(361,139103322054790),(362,1117015860943970359),(363,8120877086),(364,123153423269974),(369,2271884921786035917328206134845506),(370,9445818460806795747517),(371,103366442500148),(372,101167016476724),(373,103366039732276),(374,103366442385460),(376,74356870952121120821756036),(378,4612172457768839995430),(382,1139547611433148617),(383,1153054010859274446),(384,824242854582886440),(385,139103321833629),(387,472950223541218124266982146088),(390,136904835899432),(394,101717106917416),(395,101717107744820),(396,8120877081),(397,101717107744808),(400,101715093651496),(402,136901614051380),(403,132506789388328),(405,9150616447001911697425),(406,1116994424628510761),(408,17181712585),(410,16107003945),(411,609138438975003871660595593416),(412,128108608659496),(413,139104932519988),(416,1139532216121892960),(418,1040457422702567571),(419,10201727000),(420,128108474212392),(422,3959857172),(425,140753663434959),(434,132506789404712),(435,102815344336948),(436,125359560917124),(437,1365185175439756402694),(438,128108608430120),(440,139100905775156),(442,136349912072312),(451,9261337509272361509036),(452,562980193548214313),(453,9445818464106471563454),(454,1085494516071473192),(456,62129655324689),(457,9150666052579047833641),(461,8523413691030601842860),(462,8855486620552901754921),(463,633899657833720640300733923380),(466,9150666052579048063017),(468,8560320698773867495464),(469,15435874329),(472,3800461672582050406425),(474,1459208065542299657),(475,123710025187532),(477,950343644082225297),(480,508963389251969103),(482,15101173893),(484,1026932878649892996),(491,8560320688878599569460),(493,970578844523158024369690181678),(494,123707407442073),(498,101165338599464),(499,15369773261),(502,170158797759894528895957642506553476218904),(504,117655797940248),(505,136905372147764),(506,968384434159108228),(509,1135037413527748797),(510,1040456872678195357),(512,1085494519158644788),(517,120958561230900),(519,563012082607030301),(520,136905372770529),(521,139103321694260),(522,1139547610292084936),(523,127008022913159),(524,1139536614907412685),(526,132506252337342),(528,118211594543254),(534,51130982113309),(536,279806488733480985624857493553),(537,76473745650164372365443113),(538,112712559599761),(539,117658213949526),(541,5608274117001770082345),(542,1033125766064871882756),(545,463909248687333417),(546,101167351931027),(548,77682819070744939690401844),(553,255041945181172799619350069264),(555,136904768413748),(556,139104932896969),(558,1117025213839712376),(562,1040455772629557383),(563,1121520016971981000),(566,37782510923150869070675997),(568,123159664861280),(569,16980304073),(573,1182075619436239447877977903349492772235264004),(585,72846340749789057327202344),(591,963854438668615732),(596,74961296923356459604623382),(598,563005484933161013),(600,8892267502764704342056),(601,17613751703668870946134825588492484612),(606,1080987619117170808),(607,262474117966281354402810994707),(611,563003285842878544),(620,9076816019291618295955),(621,1139528366891671624),(628,68177841807390),(629,2988701341749629755430),(631,1008906382290108468),(637,1117015317564457080),(642,14094508165),(651,69823399006939383589814312),(653,15369789641),(654,1139534415548227636),(662,72543961576791229438853144),(667,4611965271844411637784),(671,8117414167029220417588),(675,83566508015640),(677,14362001437),(678,16980353230),(682,423386197419933727),(697,101166076813364),(710,508950193501446169),(715,10469777438),(717,15436906723),(720,68726725288027),(721,9150553418602596302968),(723,110511186673704),(724,59380405968901),(726,131954817982561),(727,8389484597),(728,123159664394264),(742,563012083211083817),(753,1135039063399112893),(761,684615321202122776),(764,1013431426018902040),(766,1026889442101002270),(770,113263187828869),(775,123158724673561),(778,1040449725516685447),(781,123709689569481),(784,7181492262),(786,562984041973194793),(788,1010196855158174859230102298690),(789,98531217785703672605704233),(793,1121531560635858984),(800,1121531562514907176),(801,101166143971474),(805,138001058594868),(807,1121514518138265747),(809,9076883578784258318534),(810,1135039063399170220),(811,1135037413527748780),(815,1648379043718479918),(820,47834259382294),(821,819739251532431414),(824,9076838540037728886919),(830,15101100189),(838,262473514794756239832709087236),(839,1108003719121936531),(840,436896997912944662),(844,16912310325),(883,846777893941313576),(889,1134975281657208885),(892,623994323909329231772826968117),(902,68725651234869),(903,8523413684433733386406),(909,74355948493304302285168775),(910,1085495069047840807),(913,103365100068916),(914,68723168157716),(915,17614360195764021198591594200123359236),(916,72846340961485174560186393),(917,138555176222816),(919,14765047940),(920,6789149491433337847845),(922,127008962027560),(927,170159960956072910758540519196124294455300),(943,1787965337157812228),(945,1751958533056086060),(946,1823994134176776196),(950,14765596806),(951,16980582584),(952,3350793),(963,563005482785480745),(969,1769972931565568044),(972,14499618272979467206722),(973,1819512527466643500),(974,1842030525603495980),(976,900804047979053096),(977,1121531562246217780),(980,10469777436),(982,16107405424),(986,68727060865077),(988,3318087),(990,15101255837),(991,14942340130748496445506),(992,14610298737421724516418),(994,13422567496),(1001,138548733771828),(1005,1026900988382969956),(1014,139104932921559),(1017,963850593599782998),(1018,819735405523927094),(1024,116010826104884),(1041,132506252443855),(1054,495452590168531017),(1060,9798992004),(1062,1080932088410931287),(1096,15100780691),(1099,486444288650321940),(1102,490936345016475656),(1103,846777897297674292),(1106,1720413),(1108,15369691337),(1110,1135037413527888044),(1133,1121531562715979828),(1135,138546787024920),(1138,1139533865389334624),(1140,101167016550452),(1141,8560320698772324851866),(1143,391858250309730311),(1145,53332421566486),(1147,1491011),(1148,1031432077814243388),(1159,47832447229983),(1160,16643981409),(1161,828760198239789108),(1163,454900949786730537),(1168,9445588706299178721318),(1195,463918594066292767),(1200,124806919127092),(1211,454892702174257172),(1218,463922444504809545),(1222,108313439240333),(1223,118211594543302),(1225,463922444504735766),(1228,140753462083795),(1229,16980386011),(1230,990911775326224524),(1231,67624126308374),(1233,140754468831452),(1236,122060220809366),(1241,1842040974185308206),(1243,18445188631978662678325043727153250350),(1249,1153058408234164276),(1258,2271884921785777626877429379833922),(1259,1153054010859290825),(1261,262470492037476332793191841836),(1262,1026936177587454109),(1269,1802455),(1271,140754468184116),(1274,16980263069),(1280,13758963869),(1285,139104932921528),(1287,6788964831207722025012),(1288,68914527665196939723743260),(1291,1153060607727394868),(1293,689133764974657566),(1297,1040445326731427912),(1298,29140413816852),(1299,76171182117838041390874820),(1300,32989040254996),(1302,10201341976),(1304,5644951412025170632713),(1305,110511187476625),(1306,12349284361),(1307,14362091606),(1309,139100570230836),(1310,1121498015665127448),(1312,10200784920),(1313,10470227992),(1314,1802309),(1315,1080925489730347063),(1318,454896551270432809),(1319,15033171993),(1325,5608247095405817937944),(1326,68726255165481),(1332,1794205),(1333,563012082606932016),(1335,32989040255012),(1338,62129655382057),(1341,905307646935154704),(1342,15301640289),(1344,136349911810073),(1351,9298244508218461790415),(1352,68727060865084),(1354,62125158744072),(1359,30240126844950),(1360,68727664943149),(1361,8855464086055177527368),(1365,8892371100950370828488),(1368,563009333827764284),(1372,76170444090417765338447925),(1373,141303955292272),(1374,508962286787174438),(1375,8892375604550803234868),(1376,990895282651799685),(1377,138001058660404),(1379,30239120154649),(1381,47832447107103),(1384,64684910555966184312061977),(1388,824242854582845526),(1389,3800421132487614603289),(1391,391851654649405462),(1392,1135045107491635356),(1396,563000534983155732),(1399,67625804152854),(1403,8892267487368790024334),(1405,1126035161940942995),(1406,100616321048628),(1408,828746448907780112),(1409,1153058410314539060),(1411,14832746653),(1418,563017031214735452),(1423,16980410593),(1424,423386198426705951),(1425,1761476),(1426,12214607926),(1427,9150287690829338124389),(1432,139104932896993),(1436,14430101705),(1438,60480052568102),(1441,135802035404852),(1443,232759022629158868273273552900),(1458,110513267875973),(1459,563017031214735420),(1465,14093983877),(1469,508946894630821896),(1470,508946894631018513),(1472,14905446623357811671084),(1475,8855401035659521876039),(1479,108307264643080),(1481,76171182117838041390915780),(1482,77380587633869427754934492),(1487,463918595878494230),(1489,1080963973643952151),(1490,495452589698654246),(1498,117659959222405),(1499,131951059410985),(1500,508966136420106257),(1503,56631627399206),(1504,463926292795432998),(1506,8892371098750475092104),(1509,16980386002),(1510,37783470270965980770877486),(1513,1135007172124975158),(1515,1135017067729715261),(1519,47832447205407),(1523,123710025072775),(1524,132506655138011),(1525,77380476935315260978020374),(1528,12819292332),(1533,563012082606874641),(1547,109963377180735),(1555,4612194980714644938793),(1559,508960089106317320),(1560,3800452665382795665449),(1582,391843407506776071),(1584,563012082607079492),(1585,16912310332),(1586,1010196855527141268650463993922),(1587,8412706204991721275549),(1591,508963389318750249),(1594,486444287844851717),(1595,463926292795170823),(1597,2804229396311583113222),(1603,8389361723),(1604,68726255394893),(1605,56631425687559),(1606,59380540940324),(1609,59380540940356),(1611,8389492795),(1623,1135030266031128732),(1626,423386197419933721),(1633,463922444773285961),(1636,15302459539),(1637,9150670546281123864696),(1640,56631627382820),(1644,125358420066436),(1647,74357129229057802105979026),(1648,68726725247005),(1653,75566940487878873294815366),(1659,14430052485),(1660,68726725247067),(1662,1044949476249747589),(1666,7674750867053080666247),(1675,16912449561),(1676,563005485335814217),(1677,16912679036),(1679,1067478469435760772),(1681,56628540227631),(1682,463924641380319239),(1701,16711950520),(1702,1035950524204638342),(1706,16980385988),(1707,463918595274367007),(1708,68723168157732),(1720,12349284487),(1726,1085497268072390820),(1731,563012079989465129),(1745,563012082606710825),(1747,7584178217),(1751,14765596805),(1753,1085491220154384529),(1754,9076883578784056991945),(1756,1153058959735447774),(1757,123709958094929),(1760,62126568210473),(1763,9187491968584946090036),(1772,8523251547150365376678),(1773,1139548160517439645),(1781,16712081609),(1786,68723033915428),(1788,127008023134415),(1798,1080994217999245484),(1799,136904097587335),(1801,1062975421309026341),(1804,9740317759665520820228),(1805,9445746396606627364932),(1806,26391030702085),(1813,15101214877),(1816,1802387),(1817,3800484190580187258921),(1819,11953940559863398596612),(1820,139104328909025),(1821,10268885001),(1825,1108007568822427783),(1831,8560329696078257004680),(1841,15101288658),(1845,16980476129),(1846,140753663434957),(1847,123708548292741),(1852,1044949476249731207),(1858,1179745),(1862,423386197889835030),(1863,423386197889835033),(1872,495452590638293065),(1875,8116990778631300653126),(1877,1843419),(1878,1277977),(1883,262472306053458110236139733022),(1885,47832447107091),(1886,1648378493358686247),(1889,463918595744276548),(1890,3800466176181677580310),(1895,563012082606768164),(1896,563012082606833700),(1900,83568722632727),(1901,13422362649),(1920,508967237542551600),(1923,436896997912944708),(1926,51130847756317),(1928,130306893258909),(1930,262472305979671133941301526556),(1934,55528894382125),(1943,132506655170726),(1948,463901001410486280),(1953,463901001746030614),(1958,136904097587398),(1962,68726725271643),(1971,123709957996701),(1975,68727060545581),(1977,132506655170758),(1985,170161456479589615759885613378070143942700),(1990,855784546461073558),(1993,1783483730783207455),(1994,15369691269),(2002,391853304319385607),(2004,76167972019532010070442038),(2005,3800421132487614603286),(2007,16321605477540953281576964),(2011,1819512527802261548),(2013,563012079385419817),(2022,62569327638966539927036037),(2023,68726725247029),(2029,125909182669001),(2032,1751958533391613983),(2037,1116958681976946713),(2039,74357719596934552620417159),(2046,141302344679536),(2053,508963386433019912),(2056,16107372656),(2061,9150598490336890331256),(2062,1153054010859290769),(2069,508963389318815791),(2071,62129655373872),(2072,139103724904655),(2073,1117016417612955768),(2077,9298240007367076315293),(2090,12819284141),(2093,1085494517682479270),(2109,1026875697132134455),(2114,77380587633869427754893521),(2119,328789163828887559),(2125,8560226109437932413063),(2126,84122707042437),(2133,16643981337),(2137,16107044889),(2138,15301640217),(2140,123157516566553),(2148,127008962584740),(2149,62127776047141),(2151,40134926172177),(2154,1835033),(2161,12214255641),(2166,15033630744),(2171,423386197420032007),(2172,85772108308504),(2175,125908712800453),(2189,69822882358438749249249304),(2196,16980517089),(2197,990847447385677865),(2208,1116958684795822135),(2213,900773257627107383),(2214,16712081637),(2217,15906603213),(2233,1035883995227152437),(2236,1278049),(2237,16107044961),(2238,232759023551496071958751133700),(2241,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7342e086a51f05 0x155459088f309e2 0xd4406e80ff0aba 0x2c415802d06be) (w 0x1405288390782 0xa4032883f1076 0x5c2f980170106 0x20d2005c01b0052)) (q (w 0x6e2016c02900c6 0x20cc2f9800b14ba 0xa4001801b005a 0x186c1de815080c7) (w 0x20fc6d188371fb6 0x20cc2f9800b00c6 0xc418801b005a 0x1e2032c029106a))) (q (q (w 0x1514100876d007e 0x7543b58773000e 0xe147f08f93003e 0x5640a7815302c2) (w 0xa846c3835901ba 0x20c441a883b000a 0x18c41f8fbb0006 0xa401688330be6)) (q (w 0x20e421d801b0016 0xa4016883300ca 0xc0b740078016 0x2c00b80290be6) (w 0xc41f81b90036 0x31d40ab402d8052 0x9b4104823d112e 0xc613862f1da2)))) (q (q (q (w 0x5c01485f31076 0xfe005801b005a 0x107c26483cb14b5 0x6dc23180330736) (w 0x289c2d9825f1726 0x16641de90c90302 0x446c01f88370bd6 0x1c33b80031062)) (q (w 0x17cc005802d0dfa 0xce00d8029002e 0x5c1de80d70be5 0xc01488310036) (w 0x132c0a68512807f 0x15743ce89db01a2 0x276c08e8cf880c7 0x1a0414984990f3a))) (q (q (w 0x3eec41d80050d06 0x20dc01f80070782 0x5c2f9802d0416 0x196014800b0036) (w 0x4743828c650afd 0x14032865d0f3a 0xfc1e08fbb1076 0xcc41c820b106e)) (q (w 0x2c00d85f3005a 0x5c06e855d0052 0x4740314065800e 0x18e31a879d179a) (w 0x7142c98e1303f9 0x18b4031829318de 0xef401f80dd00ca 0x20e410583c1106e))))) (q (q (q (q (w 0x20c441d80050066 0xb47dd80070006 0x2c01480170be6 0x8d441040038036) (w 0x2c2f980031056 0x5c41d8005000e 0xe014801b005a 0x36e2003c0b508e1)) (q (w 0x1594103400b856e 0xc00bc7350286 0x288c25284228053 0x2fa402482a2805b) (w 0xc1fc8099005a 0xda2016c94506ca 0x2a3c1518337078a 0xce5f486cf0cc6))) (q (q (w 0xb437e894506ca 0x11c44a580071296 0x6a01fc0ef0006 0xd045ca40638316) (w 0x1ed44a787470de2 0x11c400d89430cee 0xfe077803f0006 0x2e255856d0015)) (q (w 0xce40168aab0e9a 0xb601f89451296 0xfc016802900c5 0xb618d80bc8053) (w 0x195412384bf08f5 0x29bc0c7802b0222 0x1bf41ac8a2907ce 0xc2ce8119000a)))) (q (q (q (w 0x266c1144065857e 0x1944a78e6b2062 0x251401e802d11fa 0x19dc01f8003128e) (w 0x5c01f40298052 0xb6403180030052 0x398c15140178036 0x12404b83e109a6)) (q (w 0xa60018099178a 0xbfa01fc38d0005 0xd945f4874d151e 0x22140b0881880c7) (w 0x18c483831b07ca 0xa401940638006 0x3401884e706ca 0x7400d80170006))) (q (q (w 0x34018806305de 0x7600d8003002e 0x139c05187b51201 0x99400140298036) (w 0x21f45fd88768067 0x204a031c7ff1112 0x15a03bc7b502c2 0x18c03b815907ba)) (q (w 0x139c18d83e50066 0xce00d80030062 0x2f7c43e87b51111 0x740198029057e) (w 0x5c006801b0062 0x2c159401d8006 0xce19c800b8e9a 0x1840498b7b1011)))))) (q (q (q (q (q (w 0xdc109804c80ef 0x15144488a690df2 0x5844048159109e 0xeb44388077025e) (w 0x19ac48383e7144e 0xc42cc83390b3a 0x34019802d0036 0x5c273801d007a)) (q (w 0x1a6403240378006 0xdc019801b0062 0x5c001800d003a 0x6c01880370de6) (w 0x4a4001401d802e 0x20540b0887e8067 0x74001831b07ca 0xdc8b98902806f))) (q (q (w 0x4aa00bc017003a 0x7618d810d0a2e 0x6c01bc16505ad 0x28dc20b801c809b) (w 0x5c001801b042e 0xb4001401d8b7a 0x16f45928016805b 0x74273802d00cb)) (q (w 0x24c3988a6a805b 0x18c1ac849b1d9e 0x222443b887d110a 0xfc0ef81650006) (w 0x5c00180650636 0x6c00e80310b7a 0x94c032401d805a 0x7600e80030132)))) (q (q (q (w 0xc08c846d07d9 0x11b4392819d0472 0x5c00181191ab2 0x8e434c8889005b) (w 0x6c2de80170062 0x59400b401d803a 0x6c2de801d05ae 0xb6c1b582dc803b)) (q (w 0x45f201fc0030232 0xac001811921ee 0x19615f82dd05b6 0x1e743df811d0959) (w 0xdf47db855b0ab2 0x3c741ac853700ca 0x4640028d2307da 0xb423682bf0006))) (q (q (w 0x2f7c00d80310d32 0x5e42294077857e 0x1e600181190af6 0x5e426589b708a5) (w 0x348c03c8985107a 0x1a6403b8091127e 0x740018119000a 0x1e600d8031057e)) (q (w 0x2a4439f813d0485 0xc08c806d010e 0xac1ac82bf1a46 0x21da036cd590e4a) (w 0x1a6400b806d121e 0xc4379801b0062 0x28dc036c0790036 0x3ec01f82f680f3))))) (q (q (q (q (w 0xd6415f81590706 0x1064063858a8107 0xd0458f80878e8e 0x25e4a0801b129e) (w 0x1e404b808310f1 0x74036818b0172 0x25ac016406d8036 0x2a2016c01d12e6)) (q (w 0x1e6001803d0bfa 0x92c0998c870529 0x46400286db085a 0x28a406c82ef0006) (w 0xac03c83590036 0x28a44878a6f0d32 0x6c018802d06b2 0xc036807708e2))) (q (q (w 0xb600d80310de6 0xe641c18a1b0495 0x3c0e08225051e 0x63c01580b70e4e) (w 0x1ed43928a6f0242 0x46400286db06b2 0x34944a3809905de 0x11c15f8f1d0b2a)) (q (w 0x62c001806d007a 0x3e00d801d005a 0x3c4a78a3700cd 0x3e016806d07f2) (w 0xc09783010065 0xb60b2887e8057 0xb8a00bc01d002e 0x144c98aef16ce)))) (q (q (q (w 0xce1e880030232 0x322c01f82c103a1 0x2f0468c82730066 0x1f142ca81fb1d42) (w 0x382019c17106b2 0x40208e37021e 0x2840994001818a 0x2cc00080ed007e)) (q (w 0x141e8808b01e2 0xcc3e280030232 0xc434c817106b2 0xce00780170036) (w 0x19f42a283ad1c35 0x213c0ac8870807f 0x241c3a6803f0083 0xae18d802a807f))) (q (q (w 0xc1ac8a91007e 0x2f9c6dd403f87a2 0xf1c1e184030fea 0x19f42a28891075a) (w 0xfc1e889010082 0x23ea01fc0030056 0x11c4001803f0056 0x3c00180170066)) (q (w 0x5c01580a2802f 0x5e00d800f0006 0x12ec5f38d4d0845 0x12459284710182) (w 0x740148907016e 0xf400d8031001e 0xac00180170132 0xac47e40178006))))))) (q (q (q (q (q (q (w 0x8c00b8003001e 0x13a443c400f8036 0x239200bc0ef0036 0x253c02b816507ba) (w 0x3bc0018bdf02b2 0x7cc00b82bf0036 0x3bc051800f0db6 0xe0c16b401d8036)) (q (w 0xa6007801b0c4a 0x3f3c225889d0c55 0x6ec0fa81f709e6 0x3d0c54f80c9023a) (w 0x6543ce87b90ab6 0xdf47db806506d6 0x1c946fa81710702 0x464002862506b2))) (q (q (w 0xafc62e83890006 0x742d78029001e 0xecc477843c8057 0x245c17086ad0586) (w 0xc08c8197149a 0xac5924033801e 0x19f447c885a8057 0x35c40978849006a)) (q (w 0x63c14480c301b2 0x29741c0837d14de 0x3c31283590e4a 0xa400180ef08e2) (w 0x3c36d85af03e6 0x76015801b003a 0x11c400e83dd0081 0x1b6c00181f30056)))) (q (q (q (w 0x7600d800f01de 0x21f4001803d10ed 0xae08088768053 0x3bc2388165002d) (w 0xe3c18140358006 0x212409380510626 0x4435a86c315b2 0x19f444889f514d2)) (q (w 0x253c2a18003003a 0x5a008c03501de 0x4442b801782b2 0x3f34302401181de) (w 0x134238403f877e 0x5d2026c00301de 0x15141f384df1046 0x19e52e800e80cb))) (q (q (w 0x119409c839311d5 0x1fcc1dd8ab9046e 0x29a456c86bf02ea 0xf1c03284df1122) (w 0x19c4a1803d07ce 0x6c36d867d0a8a 0x215c00886fd001e 0x3bc001801d009a)) (q (w 0x3ea2008c0ef0a96 0x2540938105007e 0x3ff44eb404d85de 0x6c00880311302) (w 0x35f404840658a8a 0x65c202896907a2 0x24fc8678073031e 0x207455c8f1100ca))))) (q (q (q (q (w 0xc44c0800f01de 0xeb42a2801b0022 0x29a487f40658cfa 0x1947fe901c80cf) (w 0xc44c080350a8a 0x6c07780570022 0x8471d81e680cb 0x4641348e6f032e)) (q (w 0xc400e800f0006 0x6c07780570022 0x1b45be893e80db 0xeb40088031001e) (w 0x6c07780570cfa 0x1de2a282b480db 0xd2c21a8ac10791 0x1dc03389692256))) (q (q (w 0x1514036881d009a 0x15c03280350cfa 0x3c00e80ef0006 0xd600d80110062) (w 0xc0778e8508e1 0x16740b2802a809b 0x1ec42440578006 0x38740008fae80cb)) (q (w 0x3c408d80e90532 0xbbc1e8808b0246 0x141ac8165003a 0x3c00880030232) (w 0x120c57b828a8003 0x3dcc25781e508fe 0x21fc3318aab1e5e 0x2214001803d01de)))) (q (q (q (w 0x167402b81650002 0x740778471006a 0x6c00880310d32 0x1f6a000c003009a) (w 0x49c0828109007e 0x3c0b78933012a 0xfe0018011003a 0x401f803314f9)) (q (w 0x3bc238803506b2 0x1ea402680110006 0x600180ef08e2 0x44007803302dd) (w 0x3e945a3403386b2 0x35c0ea8579075a 0x26c13b834d190e 0x14014849b1e02))) (q (q (w 0x1a6400e82ef0232 0x5947dd82a10066 0x11c40008d870062 0x6c008800301de) (w 0x21f401a8359001e 0xc238803302ca 0x2052000c03501de 0x2edc406811b0ca6)) (q (w 0xdec1cc829f0522 0x14c02882470626 0x1ad436181271572 0x137c010884900ee) (w 0x224453483c721fe 0x464002867d0a8a 0xc40078699003a 0xd41ac801b0022)))))) (q (q (q (q (q (w 0xa6001803d0002 0xce01481611089 0xd4c73682230545 0x136260803f8e9a) (w 0xa443180330ffa 0x297409880298002 0x25940268035001e 0x3c0008a5d0052)) (q (w 0x1c6c0934029806a 0x8442486b50d86 0x19f41e3889109be 0x24ca019c5450006) (w 0x29740b0810116fa 0xcc001867d075a 0xd40148d8706f6 0x14600e8001001e))) (q (q (w 0x39bc04a8021024d 0x2fc07b40218006 0xbbc0018119000a 0x3c6c38fbb003a) (w 0x24cc43e80538022 0xcc02888130042 0x29740188699003a 0xa46c3837b0002)) (q (w 0x3c01a801b0022 0x215402988448003 0xa40008a11007a 0x3c0018699006a) (w 0x600d80110062 0xc077847102e2 0x24fc11789808043 0x8400d80110062)))) (q (q (q (w 0x1e1c0ac802a8053 0x401483610067 0x31ea014c003001e 0xae4101804301b2) (w 0xa8455e8977122e 0x7c4007819706ae 0x4401880030232 0xa601480010036)) (q (w 0xa41b080330005 0x1ffa014c00f0002 0x134000816d02b2 0x56400040338042) (w 0x2019c033110a 0x1c340e94017802e 0xbbc001811915d2 0x14c0108575003a))) (q (q (w 0xc4007836118c6 0x5c014801b0022 0x1d7a010c0010066 0x124413787c1211e) (w 0x289404d82310586 0x3c3409e8195069a 0xa8401085290a5e 0x46400280531b0e)) (q (w 0xa400e82ef0006 0xd8463180331f76 0xc40078001002e 0xbc2000c01b0022) (w 0x6bc19087a11686 0x47ca84cf007a 0xfac34788488007 0x1122007c6d50c2a))))) (q (q (q (q (w 0x44e183250d96 0x3e542d184208023 0x4426789eb0a9a 0x4600087d30046) (w 0x1f4c0188a37000d 0x376a003c0010022 0x1bc421b800106e2 0x136c24d8a750c5a)) (q (w 0x21a00bc0311296 0x1c00b84710682 0xf43e980310456 0x982003c0010022) (w 0x449e801b8e9e 0x6e000801a803b 0x448883250edd 0x2e7c81889708043))) (q (q (w 0x1324484888701fe 0x5545e5840b127a 0x8423885431662 0x1c00080cd007a) (w 0x1e00087d30022 0xc409f40119a36 0xc62010c0070022 0x8601080110062)) (q (w 0xa600081130c81 0x6144ad40338d96 0x10e4548414806b 0x4401080071082) (w 0x14e03a900a80a3 0x8401a817700a1 0xd600880430022 0xdd2021c0211221)))) (q (q (q (w 0x1c021895b0826 0x8600080211306 0xd40038a2d0b61 0x1e00880211662) (w 0x10e089830d1415 0x1d0c4f7816b10a9 0x24c2028c00108b2 0x1460288b3108b2)) (q (w 0x10e0008adb0085 0xcec4f7816b109d 0x1c02880430e86 0x8401a82ad0022) (w 0x44c0e340438002 0x1d0c19d88ff15b6 0x14459880430d8e 0xd41568011000e))) (q (q (w 0x254a01ac0010042 0x1c01a80438196 0x8400c80111662 0x212428a8e42800f) (w 0x3e545a185730546 0x6bc190800313d6 0xde2001c0250002 0x419381d9157e)) (q (w 0x88402d812a8023 0xf1c12b88490102 0x15cc27082cb06f2 0xbb440082e907ba) (w 0x6bc00386fd0642 0x186c1eb40218002 0x41de83491fb6 0xd1400790fe806b)))))))) (q (q (q (q (q (q (q (w 0x2c8c26786151092 0xdec221400f9f2a 0x4442f185b680a3 0x6bc00386fd0672) (w 0x8e401540578002 0x11c411580678b3a 0x1b600080030042 0x25bc5c38ba317d5)) (q (w 0x4402b8ac31686 0xbb437e82e90596 0xf419081af12c2 0x400380030456) (w 0x101c034868c80ef 0xf04761845301e2 0x126c17788f707a2 0x1b403b8249005a))) (q (q (w 0x8ac177859d18c6 0xc01084710696 0xba4165801100ae 0x258417680070dfa) (w 0x1d5c0008321035e 0x258417682cb0022 0x6bc010832105d2 0xe00080070dfa)) (q (w 0x3aac15184ab007d 0xdc16c801187ce 0x2a8463784b28043 0x1a9c35582c5058e) (w 0x85479c80271462 0x9e09082a1055e 0x7040f68fef0e5d 0x3e4100862d0a8a)))) (q (q (q (w 0x2e40b680730722 0x19b42cc82a1007a 0x1b3c75583e70546 0xe045e640698002) (w 0x1b66e087090e16 0x3d9c2c481f90a4a 0x31c034880f015e 0x11ac013818b001e)) (q (w 0xb6475583e70546 0x2e40108121006e 0x1c01e82ef11ee 0x860018067001f) (w 0x1fc43cc89b301e1 0x110c1c0865f0fd2 0x18845d2855b0ab2 0x23dc0e48c3107a2))) (q (q (w 0x26cc08e402785de 0x1a6c31687070e0a 0x7ac374838704ce 0x198c235847919d6) (w 0x3cbc02f82830d9e 0x100447b8aab1ee6 0x21fc44080010bce 0xf41778239004e)) (q (w 0x19dc003800f09ce 0x1bc7db823e80bf 0x3c1c61787c10f7e 0x3a9a033c2ef11ee) (w 0x156c14d83cd0a4a 0x18d4033815b0d1a 0x9240b18a7500cf 0x8e444282a10936))))) (q (q (q (q (w 0x16b417788f70b3a 0x3c01e802100be 0x2032010c0070006 0x1674026802b02c2) (w 0x12c6e0405f807a 0xbbc47b83831ede 0x17c49d802b00d3 0x1c01e859d126e)) (q (w 0x2bc7b3403d801e 0x3a3440c88630aae 0x9c40ac838302c2 0x17e17788f701fe) (w 0x2114292835d00d9 0x1ffc0578f670b12 0x632036c2ef11ee 0x2b7c0bd80e50386))) (q (q (w 0x1be1508f6f1b82 0x15b4442832b00d9 0xf9c151846b00be 0xf400880071d56) (w 0xc0078021001a 0x13ec2d189a8801f 0xfc426780251f2a 0x139c11c84708023)) (q (w 0x25fc05d88648043 0x206c22e901b1ece 0x40cc1c18eab02c2 0x221c003802107ce) (w 0xe001800f0022 0x8c41980ad1069 0x20c2007c0031082 0x355c4104011806a)))) (q (q (q (w 0xc9c0058839007b 0x1b601188330022 0xf6011803d1065 0x1fec0f0807d0449) (w 0x1c8c1c8825903c6 0xea4316845f0caa 0x166419c811100ae 0x1b441f803d1072)) (q (w 0x1c00881af0dfa 0xc420800f0002 0x20ec03488208023 0x20fc01ec0231066) (w 0x1b6003859d0372 0x7241e880511241 0x20cc069874d1072 0x9c4410405187f2))) (q (q (w 0x8c41982ef11ee 0x70c5c040779082 0x20fa03cc2fb05ee 0x3c036805100ee) (w 0xc42080230022 0x3fc7624003800e 0x465278002801f 0xa028c3190005)) (q (w 0x3b6a008c01102ee 0xd449d406d82ce 0x2c1d5407780da 0x1dc2ba83b10017) (w 0xc02890b3064e 0x15c81d40778022 0x1c37e85990222 0x15141d58001035e)))))) (q (q (q (q (q (w 0x3b6c1d8815d108a 0x15d418c8677006a 0xc008807702d2 0x1aa008c0032156) (w 0x23dc0369011066a 0x5dc003811905de 0x15e56d83aa806b 0x179c36786630139)) (q (w 0x15c2f3800b0002 0x404401a8adb02ee 0x369c035400b8232 0x1c02881770016) (w 0x4400182ef11ee 0x2c85580028017 0x424f88328007 0x16c2005c0030046))) (q (q (w 0x2c00184e7164a 0xf4433889028023 0x1844c684050112 0x1ad41d681270776) (w 0x162201ac0010d7e 0x26742ab80ab015e 0x9e401a80e509e2 0x137c39786c30992)) (q (w 0x19f42a28891078e 0x475583e70546 0x20ac0a380110082 0x2e00580030b3a) (w 0x22008c0010a8d 0x36cc41f40358002 0x2e01a800a80a3 0x2e005800321c5)))) (q (q (q (w 0x2a02bc0df10a9 0x24484400b806a 0xe000800b0006 0x193c01280a71091) (w 0xc4548f9521da 0x2124327801e8017 0x119c3de82071c1e 0xfc47ca88a90016)) (q (w 0xa005c0030db6 0x2b1c442401fa29a 0x13bc30781c900a6 0x400c81190086) (w 0x4154570839e80a7 0x1d2c16786df0076 0x120400c87bd0d96 0x81c00080cf1e9a))) (q (q (w 0xcc00f805308ce 0xc00386fd1152 0x44c5a180288067 0xa60008003035e) (w 0x18041eb851b1725 0xc00386fd077a 0x252c56880078002 0x23f401481c9003e)) (q (w 0x640058033128a 0x1ef403f400b8006 0x20c44ab802a8067 0x2e8c76288848057) (w 0xec51a8a948077 0x3b6400081c9064a 0x1c2ce802b1f56 0x2c0018029003e))))) (q (q (q (q (w 0xc1928d4a803f 0x255c410402b8002 0x139c00f85b10056 0x6fa00fc0290016) (w 0x20e41928d4b005a 0x2c0018019003e 0x305c17d401f8002 0x2b6c015c1c901e6)) (q (w 0x2c014801f02ce 0xc00c84110086 0x1c015403b803e 0x2c00f8adb0076) (w 0xeac00f40078052 0x1e0018019000e 0x4a40728ec510e1 0x51c51e80191206))) (q (q (w 0x2c001882b0b3a 0x16c200fc001000e 0x139c51e801f1a96 0x400180070016) (w 0xc00390e28007 0x140a001c0010012 0x1e42483f50216 0xbaa004c00105d1)) (q (w 0x4176400b8002 0xa600082cc803f 0xb22015c0010341 0x4165403b8002) (w 0x1b6000851c80a7 0x236a03bc001113d 0x4474407b8002 0x1fe000891280fb)))) (q (q (q (w 0x152041c0010c95 0x406a40558002 0x22600089ee810f 0x285a045c001141d) (w 0x417340918002 0x25e0008dc6812b 0x115a04dc00115f9 0x446f409d8002)) (q (w 0x29600087228143 0x2c0a053c0011475 0x418b40ab8002 0x2ce00087a2815f) (w 0x52205ac0010649 0x41b340b78002 0x2f600082868177 0xc8205fc0010225))) (q (q (w 0x409a40c18002 0x31600081ac8187 0x69a063c0010629 0x41f940c98002) (w 0x33600082188197 0x169a067c0010dcd 0x424940d18002 0x35600081ee81a7)) (q (w 0x112206bc0010a7d 0x1b1c05940018002 0x49c84e80648167 0x14e029824480cb) (w 0x25e41880971279 0x256a06cc72b1305 0x20d400680db85b2 0xcfc0de80a4801b))))))) (q (q (q (q (q (q (w 0x27ac0438137046e 0x36d415140878006 0x3160628008814b 0x4a408581070519) (w 0xf8c42440dd8182 0x12c426f8e3102ea 0x152024c0491b5e 0xd940ed80d300a6)) (q (w 0x2c11981bc80a7 0x2f684d80bd03d6 0x153482d83e1094e 0x1ad435b84df0a0a) (w 0xee405240d38006 0x137c27286bf09a2 0x1b0467e80bc814b 0x416c1f08db5094e))) (q (q (w 0xc06980a50a9a 0x1f603e81bc814b 0x6e49d801b1061 0x242205ec5f31081) (w 0x21344bf40a38146 0x37e3618cd881a7 0x38600180351201 0x337a074c0c107b9)) (q (w 0x3b600184cf1992 0x2dc68f84bb0091 0x1d4c2a18d551346 0x3342024c0030182) (w 0x1d940cc81ff076a 0x2de3ce879b0f66 0x35c005825d0379 0x1e63df80788017)))) (q (q (q (w 0x1b0c001800b0295 0x1f4004400b98ce 0x264097407d8006 0x3be0018b1e81af) (w 0xae3b187830055 0x3c605f80c11081 0x25441ee815910b5 0xc06080470472)) (q (w 0xc4b3883710fa 0x3dc00190b481ef 0x3c207bc0031202 0x25fa07dc0c1027e) (w 0xb62071c3f101c6 0x38c09091792252 0x12a2081c0fb014e 0x3fc006855d01ae))) (q (q (w 0x28c06088870092 0x139c05e803101a6 0x3e2024c0a10206 0x29c081c2d702b2) (w 0x404840a781f6 0x1b4437884fb0d8a 0xfc442084cf004a 0x16f42cd80fb014e)) (q (w 0x35c49e40018006 0xc4443800d001e 0x28c71c80c10002 0x19dc00084e7017a) (w 0x600180a10092 0x30404a80cf01bd 0xc468d40258006 0x4024c1190632))))) (q (q (q (q (w 0xaf47f589088123 0x16f42cd84cf0d8a 0x1b444c186f10002 0x60018091129a) (w 0xb5204ac7470661 0x24244c18001163e 0x40a000c0030122 0xdc16c809187ba)) (q (w 0x2102053c0fb027e 0x29e053894d01ba 0x2c1c4f540cf8632 0x32bc01484d881bf) (w 0x36a014c84909be 0x4164a6801502ee 0x29a083c79307b5 0x29a082c0cf020a))) (q (q (w 0x464076410982ee 0x15ac08286d1014e 0x33c4a6810901b6 0x33e0688820814f) (w 0x318441f40db8472 0x139415183ad1046 0x151413a80d114d2 0x42ca80db001a)) (q (w 0x3206dc0a701ee 0x20c406083dd2296 0x330a06dc0a701b6 0x123c24d89d505c6) (w 0x165468c817908a6 0x34074882081db 0x23dc06d8d5701da 0x36e07b80a70002)))) (q (q (q (w 0x207c06081791601 0x3b611c817101da 0x4160ac80d1103d 0x56442a40cf819e) (w 0x5b43ff41099aae 0xd2c5488885009a 0x20840848025108a 0x3b400680cf0212)) (q (w 0x29c00088f701b6 0x2c9400640cf81ee 0x20ac06dc0c107ba 0x1060678041019e) (w 0x5dc0ae80a9149d 0x322478a40a98276 0x2a84865870b0dd6 0x18bc64b802b06b6))) (q (q (w 0x460c815802f1102 0x2a43178c61191a 0x4ec0bb815d0b2a 0x5dc1d8887711ee) (w 0x2c94015cead02ba 0x29a441182a2805f 0x241c15288fb04ea 0x3182054c54511ee)) (q (w 0x16542a280a9148a 0x27c015802f11fe 0x3dc00080410056 0x22b48a94001814e) (w 0xae00183fb04c6 0xbe27380ff04a1 0x106424808315f5 0x31c01d838f03ad)))))) (q (q (q (q (q (w 0x1b4c020409f8da6 0x32418380768083 0xc3c185804f17e2 0x31402a804103ba) (w 0x27c36980c70076 0x16f42cd80010083 0x5c400640018006 0x24401b800c809f)) (q (w 0x156011883301f6 0x39bc04282111091 0x1de4488a691402 0x3441c881f06da) (w 0x21600080d1015a 0x5b41d680710ff5 0x5c4006822f0a5a 0xd74000883906da))) (q (q (w 0xc01880a1010a 0x246082887e80e3 0x186c048836d1c9d 0x26413a8eab0546) (w 0x21409d8071009e 0x344415404f8002 0xa8c30d8e4e80e3 0x1540278070810b)) (q (w 0x23404081ca809f 0x14e00180c100a6 0x49421880e50d21 0x325c0498a6b0a56) (w 0x18c24d82490116 0x21dc43e88850c5e 0x14c00185ad0182 0x28447b800110fe)))) (q (q (q (w 0x1540188239009e 0x14e02a8239108a 0x1c2438386391e29 0x3a344cf85610abe) (w 0x21141a580ff0706 0x3a4012885b10be 0x28447b8053001a 0xc02780550062)) (q (w 0x2c5402887fa80a7 0x157c68c8f1502c2 0x267c35585570ac2 0x3fc1c18bdf1d1a) (w 0x20ec41b80310142 0x2084001881f0a8a 0x14c41880ad001a 0x146027805511ee))) (q (q (w 0x14441580db109d 0x198c096869680a3 0x2a44442874d06ca 0xac0ac887d10fe) (w 0x2841ae8eab004a 0x3452080030062 0x144027800102e2 0x13e18c802b80aa)) (q (w 0x5dc52780771089 0x5a40ae83ab06da 0x13d2028c02b0002 0x1ca42ab8cb50e3a) (w 0x3ada029c0f306ca 0x40bc74784971eaa 0x1561cb83950d12 0x1a9437586691e29))))) (q (q (q (q (w 0x2ac45b3870b075e 0x2204808862f00aa 0x574079811910fa 0x5dc68b8edb0006) (w 0x23dc01883ab00a6 0xac02780510002 0xaa027c02b02d2 0x37a015c04f21c6)) (q (w 0x4504053404f9672 0x92028c02b1212 0x4b406b873905ca 0x1b3c1b286630e9a) (w 0x9d404240539d56 0x156755836d0132 0x2c7c40d8bfb1305 0x25fc02a893d07ca))) (q (q (w 0x2104074808300a6 0x44b8896701e2 0xc015805112b6 0x102000c02b2156) (w 0x106001802b8b36 0x37645f880c90011 0x31c01d804103be 0x3741f840018002)) (q (w 0x3c43e40098db6 0x10600189011266 0x13245cf8a911275 0x139c0728bb519b2) (w 0x6fc1a580410006 0x240df802d1a96 0x18cc012876f0142 0x352c07e86c70032)))) (q (q (q (w 0x2fc0958001017e 0x33437240098002 0x405f86c70012 0x1b6c07583f08013) (w 0x3c41040258006 0x20ac00c8839004a 0x1b1c3198831106a 0x352c00080bf0012)) (q (w 0x4352004c001017e 0x405f80091a96 0x400c802a8013 0x7a000c0030012) (w 0x2a44646834b031e 0x34c4a540098c5e 0x2242a8874513d6 0x139c01180e2801f))) (q (q (w 0x25340b880f8803f 0xc45658886804b 0x7c00681c9004a 0x292012c0010142) (w 0x2514497802b8be2 0x106000894b1066 0x2f400e802b12e1 0x94020803101a6)) (q (w 0x4050800f003e 0xbf4055883e801f 0x2843638abb0036 0x7c00780a28037) (w 0x11a007c0a10036 0x6e001896720f6 0x76011804f1279 0x7e1c0837d020d))))))))) (q (q (q (q (q (q (q (w 0x5e40728a33101d 0x724126801f05f6 0x449789470b2a 0x7ac13d825a803f) (w 0x17c482d83e12136 0x129c333801f0316 0x29a450082a308d6 0x7437e894d125e)) (q (w 0x49a00fc0010006 0x23c05b402594f6 0xbe41c0837d0d4e 0x5e401280e505f6) (w 0x3aec113824d0c42 0x21dc0008c770392 0x1400081c9044e 0x393a015c01b003e))) (q (q (w 0x8e443f8a7b0be2 0x280453482a3094e 0x7c01581792296 0x2b4419401b8036) (w 0x252a00dc01d0036 0x6e00e801b148e 0x332c67b859b0051 0x25340c484cf0da2)) (q (w 0x1bf4081897f127a 0x4fc420401d8006 0x8e42cb401d803a 0x3c00d801d001a) (w 0x3e0068b25001a 0x6e41880cb1275 0x13c67b8087000d 0x2562003c001099e)))) (q (q (q (w 0x6c6f5801da2f6 0x1f2007c035001e 0x1f200dc0af00fe 0xedc7b3401f96ca) (w 0xa675582750c36 0x24ec015c12d007d 0x122a01fceab0052 0x195c206869d04fe)) (q (w 0x2a3c4cc905509c2 0x1d34026841d0cce 0x9d4151856d0c36 0x10600180011d56) (w 0xfc08180310f5a 0x3c01f8057001e 0x13401d801a809b 0x44a4020401b8002))) (q (q (w 0x1042f880d48083 0x2cc4bf9129151e 0x6c04b82750546 0x40078eab007e) (w 0x1b0c03e401b8006 0x47158e6f065a 0x45201fcdeb1486 0xa8c7c683b91a0a)) (q (w 0x170c2b381c10796 0x38c42c38595167a 0xe2c2fc88390cb2 0xec058841d0026) (w 0x20cc42080bd007e 0x5425d874d1bd6 0x6c4188837107e 0x5dc007c003001e))))) (q (q (q (q (w 0x42cc117800f149e 0x3b6c0074013801e 0x1afc387400f8026 0x336402d805d0176) (w 0x2ed408b80c3037a 0x40018cc900ca 0x211443f81790ffe 0x8c11c80271042)) (q (w 0xc4050817107f2 0x436d800d006e 0x3c36d800d164a 0xfc45c78b228027) (w 0xbc000849d00e6 0x221c48483f912e2 0x6e065800d1036 0x6c01083fd07e1))) (q (q (w 0xfe40658909110e 0x16200dc3470006 0xe4085898f1bf2 0x19466c89dd16e6) (w 0xfc42678b231992 0x32c48488870042 0x6e001801b07f2 0x2104075823907e1)) (q (w 0x6c41a882b1042 0x3200dc00307f2 0x8600d80cb22f2 0x6c01090f91069) (w 0x4001800a8037 0x3c009801a8017 0xe72009d0d5006a 0x25fc00dc07b0032)))) (q (q (q (w 0x20fc4a581210da2 0x72010c0010006 0x3aac01540138026 0x17c442401d8026) (w 0x8475580b301a6 0x42cc00083f9107e 0xe7436f4021920e 0xc00c86c70e96)) (q (w 0x111432140278002 0x84808809b015e 0x3e009800f003a 0x40bc24c828100f1) (w 0xd6c1a780e50b42 0x943178a6b0b9a 0xa84410887d1522 0x5e411c80030002))) (q (q (w 0x369c01880a104d6 0x436d800d11ee 0x1142d48e188027 0x1dc43f78ebd0402) (w 0x40bc24c86290f7e 0x2a8c53585cd0b42 0x19dc13580131266 0xc405088f70542)) (q (w 0x1b6c00680371b4e 0x3459280030002 0x103a009c00f0db6 0x28441b881f114a) (w 0x133c0278473000e 0x24f2003c0030da2 0x400188310036 0x1e33b86d1000e)))))) (q (q (q (q (q (w 0x21f200dc9110b61 0xb400181650012 0x2ac05a87430142 0x16c400d80190d8e) (w 0x4c00385b1145a 0x1ac0af4007801e 0x369c47b817705b2 0x1a004d0b90002)) (q (w 0x2bc00f4007806a 0x39e2009c0010076 0x1bc403690851c1a 0x1d1c2a18e6b05a6) (w 0x7e4548401b8006 0x7600180470052 0x108c1e58bbf0201 0x72479c806900c2))) (q (q (w 0x19dc2de83a50542 0x3aac30d8da70db6 0x2a4200fc0030002 0xa400f890117a6) (w 0x1b6c2de83a50036 0x7e00080030cee 0x7400f803d1055 0x16f41d2801b0142)) (q (w 0xc00086db0cee 0x324c1d6867c8037 0x2845488aa317ae 0x3c33b893309b6) (w 0x7e00180070046 0x6c00982ef0021 0x1c011800f003e 0x6e0018e388023)))) (q (q (q (w 0xc480806910f9 0x149417a401f8002 0xa040a285890386 0x17345e9835b069e) (w 0x15b400f8a910c5e 0xa430d82a308d6 0x369c0008eab04ea 0x19dc00d80a1003a)) (q (w 0x8c00780350002 0x21da008c011000e 0xd41ad88fb0096 0x2e426d80a11522) (w 0x8c0088933126e 0xc0008005001e 0xc71c80a08023 0x24244ab88868037))) (q (q (w 0x12f400080b30026 0x4404b801507e2 0x4e0078677000e 0x2cc0148b2712cd) (w 0x6441c40158006 0x6c00980151082 0x3c33b8011012e 0xd40044007800e)) (q (w 0x293c0bb80068023 0x25406c4013800e 0x24fa00ac0490aea 0x4c003801501de) (w 0xc6403590e2802b 0x23dc00785751b4e 0x46433b84bd0002 0x4c0078015000e))))) (q (q (q (q (w 0xd447d401b806a 0x9c49e80b900d6 0x5400d8937121a 0x3c33b80130aea) (w 0x259a003c001000e 0x5a009c003008e 0x253200ac0010046 0x19dc050801501ea)) (q (w 0xfe4007800d01ce 0x10ca00ac0a1000e 0x19dc05080150032 0xc00383f9001e) (w 0x2413e40158002 0x25043f6895c8013 0x2b6c021401782ee 0x874481401b8002))) (q (q (w 0xe7400b801b11fe 0x19dc00a80090032 0x400383f9001e 0x4a004c0350006) (w 0x3424d82a114d6 0x19c48040158002 0x369c0b18a6b0d12 0x3c24d82a1098e)) (q (w 0x540018001000e 0x3c0068009000a 0x29ac0704005800e 0x1c007849b0542) (w 0x3400282ef0002 0x29ac41b40058012 0xc000849b0542 0xe74363807b106a)))) (q (q (q (w 0xfe433b80050032 0x40078009000e 0x4413e40058006 0x2162004c005001e) (w 0x2b6c0b489410066 0x4640bb88ff12a6 0xe7404e80010032 0x19dc00280090032)) (q (w 0x400383f9001e 0x3bc05040058006 0x2e2a2800a8013 0x8c548834b03f2) (w 0x21942928ce0801b 0x344a687bd13d6 0x241fc80130c5e 0x360078007000a))) (q (q (w 0x2404755805f10f9 0x3c00280090cee 0xe0018001001a 0x51403781c309d5) (w 0x15d4548835b0502 0x17346d38c971772 0xa84317902f0d12 0x9c441080011c66)) (q (w 0x46000800911ee 0x2a441a5800b17a5 0x2437e83f90022 0x1c007800d0006) (w 0x3bc68b4003800a 0x16340a285cc8013 0x64c0e481c3192e 0xa8410b82030402))))))) (q (q (w 0x2e000862f00ea 0x2c4a687bd1501 0x21c2005c0090026 0x15d40ae8da700d6) (w 0x24005800111ee 0x14003800f0006 0x19dc0134001806a 0x1400383f9001e)) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h122 h127 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3898,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1831,Z2687⟩,⟨⟨Z175,(R Z3975 u79 79),Z175,Z175⟩,(R u85 Z1159 85),(R u101 Z1996 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z532,Z4057,Z532,Z532⟩,Z1372,(R Z2219 u108 108),Z3167⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4163,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u32 Z1558 32),Z2463,Z3473⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3919 u79 79),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1036,(R Z1868 u108 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z284,Z3997,Z284,Z284⟩,(R u32 Z1200 32),Z2033,Z2911⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4092,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1434,(R u101 Z2322 101),(R Z3209 u122 122)⟩,⟨Z904,(R u37 (R u1 Z1677 1) 37),Z2560,Z3602⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3937,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1069 85),(R u101 Z1901 101),Z2790⟩,⟨⟨(R Z405 u80 80),Z4017,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u57 Z1242 57),Z2057,(R u121 Z2943 121)⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4124,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,(R u85 Z1482 85),(R u106 Z2366 106),(R u127 Z3263 127)⟩,⟨Z936,Z1754,Z2613,Z3665⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R Z2832 u63 63)⟩,⟨⟨(R Z481 u42 42),Z4037,(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R Z3100 u122 122)⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4142,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,Z1519,Z2400,Z3322⟩,⟨Z972,Z1797,Z2644,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3902,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1019,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2691⟩,⟨⟨Z179,(R Z3979 u79 79),Z179,Z179⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z546,Z4062,Z546,Z546⟩,Z1388,Z2276,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1570,(R (R Z2483 u80 80) u108 108),Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1040,(R u37 Z1876 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z293,Z4001,Z293,Z293⟩,Z1214,Z2044,(R u57 Z2926 57)⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4098,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,(R Z1441 u96 96),Z2339,(R u127 Z3241 127)⟩,⟨Z921,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3942,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1077 21),(R u37 Z1907 37),Z2794⟩,⟨⟨(R u1 Z415 1),Z4022,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1265 121),Z2064,(R u121 Z3027 121)⟩,⟨⟨(R Z722 u74 74),Z4128,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1496,Z2370,(R u127 Z3295 127)⟩,⟨Z945,Z1761,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨Z154,(R Z3961 u79 79),Z154,Z154⟩,(R u21 Z1130 21),Z1957,(R u127 Z2841 127)⟩,⟨⟨Z516,Z4042,Z516,Z516⟩,(R (R Z1338 u74 74) u122 122),Z2181,Z3105⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z4146,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,Z1533,Z2413,Z3328⟩,⟨Z982,Z1801,Z2675,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3909,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,Z1850,Z2695⟩,⟨⟨Z183,Z3984,Z183,Z183⟩,(R u32 Z1187 32),Z2017,Z2896⟩,⟨⟨Z558,Z4083,Z558,Z558⟩,Z1392,(R u37 Z2290 37),Z3193⟩,⟨Z894,(R (R Z1600 u79 79) u96 96),(R (R Z2487 u80 80) u108 108),Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3928,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),Z2765⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4006,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1221,Z2048,(R u121 Z2935 121)⟩,⟨⟨Z650,Z4105,Z650,Z650⟩,Z1447,(R Z2351 u42 42),(R u127 Z3247 127)⟩,⟨Z925,Z1725,Z2583,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3947,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),(R u37 Z1913 37),Z2798⟩,⟨⟨(R u65 Z449 65),Z4027,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1277 121),(R u121 (R u106 Z2096 106) 121),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R u16 Z731 16),Z4133,(R u16 Z731 16),(R u16 Z731 16)⟩,Z1507,(R u106 Z2374 106),Z3302⟩,⟨Z957,Z1773,Z2627,Z3749⟩⟩,⟨⟨⟨Z158,(R Z3965 u79 79),Z158,Z158⟩,(R u21 Z1141 21),(R u37 Z1961 37),Z2851⟩,⟨⟨Z521,Z4046,Z521,Z521⟩,Z1352,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4151,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,Z1545,(R u127 Z2425 127),Z3359⟩,⟨Z988,Z1811,Z2679,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1031,Z1860,Z2699⟩,⟨⟨Z187,Z3991,Z187,Z187⟩,(R u32 Z1193 32),Z2025,Z2907⟩,⟨⟨Z565,Z4087,Z565,Z565⟩,Z1424,(R u101 Z2310 101),Z3204⟩,⟨Z899,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u121 Z2516 121),Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3933,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1064 85),(R u101 Z1894 101),Z2770⟩,⟨⟨(R Z401 u80 80),Z4010,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1230 u96 96),Z2052,(R u121 Z2939 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4109,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R Z1470 u157 157),Z2359,(R u127 Z3259 127)⟩,⟨Z929,(R u106 Z1749 106),(R Z2592 u122 122),Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3952,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1106 85),(R u101 Z1934 101),Z2806⟩,⟨⟨Z465,Z4031,Z465,Z465⟩,Z1305,(R u121 Z2109 121),(R u121 Z3041 121)⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4137,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,(R u32 Z1513 32),Z2383,Z3317⟩,⟨Z968,Z1785,Z2640,Z3756⟩⟩,⟨⟨⟨Z163,(R Z3971 u79 79),Z163,Z163⟩,(R Z1154 u151 151),(R u101 Z1985 101),Z2862⟩,⟨⟨Z528,Z4052,Z528,Z528⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2209,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4157,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,(R Z1550 u96 96),(R u16 Z2439 16),Z3420⟩,⟨Z995,Z1818,Z2683,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3899,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2688⟩,⟨⟨Z176,(R Z3976 u79 79),Z176,Z176⟩,(R u85 Z1166 85),(R u101 Z1997 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z533,Z4058,Z533,Z533⟩,Z1373,(R Z2220 u108 108),Z3178⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4165,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u32 Z1559 32),Z2464,Z3488⟩⟩,⟨⟨⟨Z35,Z3920,Z35,Z35⟩,Z1037,(R Z1869 u108 108),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z287,Z3998,Z287,Z287⟩,Z1201,Z2035,(R u57 Z2923 57)⟩,⟨⟨Z599,Z4094,Z599,Z599⟩,Z1435,Z2325,(R Z3210 u122 122)⟩,⟨Z906,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3608⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3938,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1073 85),(R u101 (R Z1904 u69 69) 101),Z2791⟩,⟨⟨Z406,Z4018,Z406,Z406⟩,(R u57 Z1245 57),Z2058,(R u121 Z2944 121)⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4125,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,(R u85 Z1484 85),(R u106 Z2367 106),(R u127 Z3291 127)⟩,⟨Z941,(R u106 Z1755 106),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨Z149,Z3957,Z149,Z149⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u127 Z2837 127)⟩,⟨⟨(R Z483 u42 42),Z4038,(R Z483 u42 42),(R Z483 u42 42)⟩,Z1325,(R (R u106 (R Z2168 u74 74) 106) u122 122),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R u16 Z786 16),Z4143,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1520,(R Z2406 u63 63),Z3323⟩,⟨Z979,Z1798,Z2645,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3905,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1020,Z1845,Z2692⟩,⟨⟨Z180,Z3981,Z180,Z180⟩,(R u85 Z1171 85),Z2009,Z2886⟩,⟨⟨Z547,Z4063,Z547,Z547⟩,Z1389,(R u37 Z2278 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1579 u63 63),(R (R Z2484 u80 80) u108 108),Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3924,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1041,(R u37 Z1878 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z296 u69 69),Z4002,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1215,Z2045,(R u57 Z2927 57)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4099,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R Z1442 u96 96),Z2343,(R u127 Z3242 127)⟩,⟨Z922,(R u101 (R u65 Z1704 65) 101),Z2571,Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3943,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1078 21),(R u37 Z1908 37),Z2795⟩,⟨⟨(R u65 Z443 65),Z4024,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1268 121),(R u57 Z2076 57),(R u121 Z3028 121)⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4129,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,Z1500,Z2371,(R u127 Z3296 127)⟩,⟨Z946,Z1765,Z2623,Z3742⟩⟩,⟨⟨⟨Z155,(R Z3962 u79 79),Z155,Z155⟩,(R u21 Z1131 21),Z1958,Z2842⟩,⟨⟨Z518,Z4043,Z518,Z518⟩,(R (R Z1339 u74 74) u122 122),Z2185,(R u57 Z3111 57)⟩,⟨⟨(R u16 Z790 16),Z4148,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1536,(R u127 Z2414 127),Z3351⟩,⟨Z983,Z1808,Z2676,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3910,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1026,Z1851,Z2696⟩,⟨⟨Z184,Z3985,Z184,Z184⟩,Z1189,Z2019,Z2903⟩,⟨⟨(R Z559 u79 79),Z4084,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1393,(R Z2299 u173 173),Z3198⟩,⟨Z896,(R u32 Z1608 32),Z2488,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u101 Z1889 101),Z2766⟩,⟨⟨Z372,Z4007,Z372,Z372⟩,Z1224,Z2049,(R u121 Z2936 121)⟩,⟨⟨Z651,Z4106,Z651,Z651⟩,(R u21 Z1449 21),(R Z2354 u42 42),(R u127 Z3251 127)⟩,⟨Z926,Z1728,(R Z2588 u122 122),Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3948,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),(R Z1931 u166 166),Z2802⟩,⟨⟨(R u65 Z450 65),Z4028,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1282,(R u121 (R u106 Z2100 106) 121),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨(R u16 Z734 16),Z4134,(R u16 Z734 16),(R u16 Z734 16)⟩,Z1510,Z2375,Z3304⟩,⟨Z959,Z1774,Z2630,Z3752⟩⟩,⟨⟨⟨Z160,(R Z3967 u79 79),Z160,Z160⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u127 Z2852 127)⟩,⟨⟨Z522,Z4047,Z522,Z522⟩,Z1358,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4152,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,Z1546,(R Z2430 u79 79),Z3412⟩,⟨Z989,Z1813,Z2680,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3915,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,(R Z1865 u108 108),Z2700⟩,⟨⟨Z189,Z3992,Z189,Z189⟩,Z1195,Z2028,Z2908⟩,⟨⟨Z567,Z4088,Z567,Z567⟩,Z1428,(R u101 Z2311 101),(R Z3205 u122 122)⟩,⟨Z900,Z1659,Z2537,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3934,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1065 85),(R u101 Z1895 101),Z2771⟩,⟨⟨Z402,Z4012,Z402,Z402⟩,(R Z1232 u96 96),Z2054,(R u121 Z2940 121)⟩,⟨⟨Z671,Z4110,Z671,Z671⟩,(R u85 Z1475 85),(R u106 Z2361 106),(R u127 Z3260 127)⟩,⟨Z930,Z1750,(R Z2593 u122 122),Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3953,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),(R u101 Z1935 101),Z2812⟩,⟨⟨Z471,Z4032,Z471,Z471⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 Z2148 106),Z3052⟩,⟨⟨(R u16 Z781 16),Z4138,(R u16 Z781 16),(R u16 Z781 16)⟩,(R u32 Z1515 32),Z2387,Z3318⟩,⟨Z969,Z1787,Z2641,Z3774⟩⟩,⟨⟨⟨Z172,(R Z3972 u79 79),Z172,Z172⟩,(R u85 Z1156 85),(R u101 Z1986 101),Z2863⟩,⟨⟨Z529,Z4053,Z529,Z529⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2214,(R u121 Z3150 121)⟩,⟨⟨(R u16 Z799 16),Z4158,(R u16 Z799 16),(R u16 Z799 16)⟩,Z1553,(R u16 Z2444 16),Z3424⟩,⟨Z1001,Z1819,Z2684,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3900,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1016,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2689⟩,⟨⟨Z177,(R Z3977 u79 79),Z177,Z177⟩,(R u85 Z1167 85),(R u101 Z1998 101),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z541,Z4060,Z541,Z541⟩,Z1375,(R Z2221 u108 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u32 Z1561 32),Z2475,Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3921,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1038,(R Z1870 u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z288,Z3999,Z288,Z288⟩,(R u32 Z1202 32),Z2042,(R u57 Z2924 57)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4095,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,Z1436,Z2329,(R u127 Z3239 127)⟩,⟨Z908,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3940 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1905,Z2792⟩,⟨⟨(R u1 Z408 1),Z4020,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1248 57),Z2060,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4126,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,(R u85 Z1490 85),(R u106 Z2368 106),(R u127 Z3292 127)⟩,⟨Z943,(R u106 Z1756 106),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨Z150,Z3958,Z150,Z150⟩,(R u85 Z1112 85),(R u101 Z1940 101),Z2838⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,(R Z1336 u122 122),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4144,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,Z1525,Z2409,Z3325⟩,⟨Z980,Z1799,Z2646,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,Z1847,Z2693⟩,⟨⟨Z181,Z3982,Z181,Z181⟩,Z1180,Z2011,Z2887⟩,⟨⟨Z548,Z4079,Z548,Z548⟩,Z1390,(R u37 Z2281 37),Z3188⟩,⟨(R u85 (R u65 Z875 65) 85),(R u127 Z1592 127),(R Z2485 u80 80),Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3926,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1046 21),(R u37 Z1879 37),Z2753⟩,⟨⟨Z332,Z4003,Z332,Z332⟩,Z1218,Z2046,(R u57 Z2928 57)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4100,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R Z1445 u96 96),Z2345,(R u127 Z3245 127)⟩,⟨Z923,Z1712,Z2579,Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3944,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1080 21),(R u37 Z1910 37),Z2796⟩,⟨⟨(R u65 Z446 65),Z4025,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1271 121),(R u57 Z2080 57),(R u121 Z3029 121)⟩,⟨⟨(R u16 Z725 16),Z4130,(R u16 Z725 16),(R u16 Z725 16)⟩,(R u32 Z1501 32),(R u106 Z2372 106),(R u127 Z3298 127)⟩,⟨Z954,Z1770,Z2625,Z3745⟩⟩,⟨⟨⟨Z156,(R Z3963 u79 79),Z156,Z156⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R u127 Z2849 127)⟩,⟨⟨Z519,Z4044,Z519,Z519⟩,(R (R Z1340 u74 74) u122 122),Z2188,(R u57 Z3112 57)⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4149,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,Z1543,(R u127 Z2416 127),Z3352⟩,⟨Z984,Z1809,Z2677,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3911,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1027,Z1854,Z2697⟩,⟨⟨Z185,Z3986,Z185,Z185⟩,(R u32 Z1190 32),Z2022,Z2904⟩,⟨⟨(R Z560 u79 79),Z4085,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1422,(R u101 Z2304 101),Z3199⟩,⟨Z897,(R u32 (R u16 Z1609 16) 32),(R u57 Z2490 57),Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3931,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1061 85),(R u101 Z1890 101),Z2767⟩,⟨⟨Z395,Z4008,Z395,Z395⟩,Z1227,Z2050,(R u121 Z2937 121)⟩,⟨⟨Z654,Z4107,Z654,Z654⟩,(R u21 Z1458 21),(R u106 Z2356 106),(R u127 Z3257 127)⟩,⟨Z927,(R Z1734 u42 42),(R Z2589 u122 122),Z3644⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3949,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1103 85),(R u101 Z1932 101),Z2803⟩,⟨⟨(R Z455 u74 74),Z4029,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1288,(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨⟨Z743,Z4135,Z743,Z743⟩,(R u32 Z1511 32),Z2379,Z3307⟩,⟨Z962,Z1775,Z2636,Z3753⟩⟩,⟨⟨⟨Z161,(R Z3968 u79 79),Z161,Z161⟩,(R u21 Z1143 21),(R u37 Z1970 37),Z2855⟩,⟨⟨Z524,Z4048,Z524,Z524⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨⟨(R u16 Z795 16),Z4154,(R u16 Z795 16),(R u16 Z795 16)⟩,(R Z1547 u96 96),Z2435,Z3417⟩,⟨Z990,Z1814,Z2681,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3916,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1033,(R Z1866 u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z191,Z3993,Z191,Z191⟩,(R u32 Z1197 32),Z2029,Z2909⟩,⟨⟨(R u16 Z570 16),Z4089,(R u16 Z570 16),(R u16 Z570 16)⟩,Z1429,(R u101 Z2313 101),(R Z3206 u122 122)⟩,⟨Z901,(R u37 (R u1 Z1666 1) 37),Z2541,Z3525⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3935,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1066 85),(R u101 Z1896 101),Z2776⟩,⟨⟨(R Z403 u80 80),Z4013,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1235,Z2055,(R u121 Z2941 121)⟩,⟨⟨(R u16 Z684 16),Z4111,(R u16 Z684 16),(R u16 Z684 16)⟩,(R u85 Z1478 85),(R u106 Z2362 106),(R u127 Z3261 127)⟩,⟨Z932,(R u106 Z1752 106),Z2594,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3954,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),(R u101 Z1936 101),Z2813⟩,⟨⟨Z473,Z4034,Z473,Z473⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3096⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4139,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,(R u32 Z1516 32),Z2389,Z3319⟩,⟨Z970,Z1788,Z2642,Z3810⟩⟩,⟨⟨⟨Z173,(R Z3973 u79 79),Z173,Z173⟩,(R u85 Z1157 85),(R u101 Z1987 101),Z2869⟩,⟨⟨Z530,Z4055,Z530,Z530⟩,Z1368,(R Z2217 u108 108),Z3158⟩,⟨⟨Z830,Z4159,Z830,Z830⟩,(R u32 Z1554 32),(R u16 Z2450 16),Z3469⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1822,Z2685,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3901,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1017,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2690⟩,⟨⟨Z178,(R Z3978 u79 79),Z178,Z178⟩,(R u85 Z1168 85),(R u101 Z1999 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z542,Z4061,Z542,Z542⟩,Z1384,Z2222,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1565,(R Z2482 u108 108),Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3922,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1039,(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z291,Z4000,Z291,Z291⟩,Z1205,Z2043,(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4096,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,Z1440,Z2332,(R u127 Z3240 127)⟩,⟨Z920,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3612⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R u37 Z1906 37),Z2793⟩,⟨⟨(R u1 Z414 1),Z4021,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1251 57),Z2061,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R Z721 u80 80),Z4127,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u85 Z1493 85),Z2369,(R u127 Z3293 127)⟩,⟨Z944,(R u106 Z1758 106),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨Z151,Z3959,Z151,Z151⟩,Z1129,(R u101 Z1941 101),(R u127 Z2840 127)⟩,⟨⟨Z515,Z4041,Z515,Z515⟩,(R (R Z1337 u74 74) u122 122),Z2170,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u16 Z788 16),Z4145,(R u16 Z788 16),(R u16 Z788 16)⟩,Z1532,(R u127 Z2411 127),Z3327⟩,⟨Z981,Z1800,Z2674,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3908,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,Z1848,Z2694⟩,⟨⟨Z182,Z3983,Z182,Z182⟩,Z1182,Z2016,Z2891⟩,⟨⟨Z554,Z4080,Z554,Z554⟩,Z1391,(R u37 Z2284 37),Z3192⟩,⟨Z883,(R u127 Z1597 127),(R (R Z2486 u80 80) u108 108),Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3927,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1049 21),(R u37 Z1885 37),Z2764⟩,⟨⟨Z333,Z4004,Z333,Z333⟩,Z1220,Z2047,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4104,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,(R Z1446 u96 96),Z2349,(R u127 Z3246 127)⟩,⟨Z924,Z1724,Z2580,Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3945,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),(R u37 Z1911 37),Z2797⟩,⟨⟨(R u65 Z447 65),Z4026,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1274 121),(R u121 (R u106 Z2093 106) 121),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R u16 Z730 16),Z4131,(R u16 Z730 16),(R u16 Z730 16)⟩,(R u32 Z1504 32),(R u106 Z2373 106),Z3301⟩,⟨Z956,Z1771,Z2626,Z3746⟩⟩,⟨⟨⟨Z157,(R Z3964 u79 79),Z157,Z157⟩,(R u21 Z1140 21),(R u37 Z1960 37),(R u127 Z2850 127)⟩,⟨⟨Z520,Z4045,Z520,Z520⟩,Z1341,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3129 u63 63)⟩,⟨⟨(R u16 Z792 16),Z4150,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1544,(R u127 Z2420 127),Z3357⟩,⟨Z985,Z1810,Z2678,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,Z1856,Z2698⟩,⟨⟨Z186,Z3990,Z186,Z186⟩,(R u32 Z1191 32),Z2023,Z2906⟩,⟨⟨(R Z564 u79 79),Z4086,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1423,(R u101 Z2307 101),Z3200⟩,⟨Z898,(R u32 (R u16 Z1620 16) 32),Z2511,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3932,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R u101 Z1891 101),Z2768⟩,⟨⟨(R Z400 u80 80),Z4009,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1229 u96 96),Z2051,(R u121 Z2938 121)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4108,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u21 Z1462 21),Z2358,(R u127 Z3258 127)⟩,⟨Z928,(R Z1737 u42 42),(R Z2591 u122 122),Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3951,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),(R u101 Z1933 101),Z2804⟩,⟨⟨Z462,Z4030,Z462,Z462⟩,Z1296,(R u121 Z2106 121),(R u121 Z3040 121)⟩,⟨⟨(R u16 Z778 16),Z4136,(R u16 Z778 16),(R u16 Z778 16)⟩,(R u32 Z1512 32),Z2382,(R Z3316 u96 96)⟩,⟨Z967,Z1782,Z2639,Z3755⟩⟩,⟨⟨⟨Z162,(R Z3969 u79 79),Z162,Z162⟩,(R u21 Z1144 21),(R u37 Z1972 37),Z2859⟩,⟨⟨Z525,Z4051,Z525,Z525⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2196 u59 59) u171 171),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4155,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,(R Z1548 u96 96),Z2437,Z3418⟩,⟨Z992,Z1817,Z2682,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3918,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,Z1867,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z247,Z3994,Z247,Z247⟩,(R u32 Z1199 32),Z2030,Z2910⟩,⟨⟨(R u16 Z576 16),Z4090,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1430,(R u101 Z2317 101),(R Z3207 u122 122)⟩,⟨Z903,(R u37 (R u1 Z1672 1) 37),Z2548,Z3547⟩⟩,⟨⟨⟨Z88,Z3936,Z88,Z88⟩,(R u85 Z1068 85),(R u101 Z1898 101),Z2778⟩,⟨⟨(R Z404 u80 80),Z4014,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 Z1239 57),Z2056,(R u121 Z2942 121)⟩,⟨⟨(R u16 Z687 16),Z4112,(R u16 Z687 16),(R u16 Z687 16)⟩,(R u85 Z1481 85),Z2365,(R u127 Z3262 127)⟩,⟨Z934,(R u106 Z1753 106),Z2610,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R Z2830 u63 63)⟩,⟨⟨Z476,Z4036,Z476,Z476⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u16 Z784 16),Z4141,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1518,Z2395,Z3321⟩,⟨Z971,Z1796,Z2643,Z3811⟩⟩,⟨⟨⟨Z174,(R Z3974 u79 79),Z174,Z174⟩,(R u85 Z1158 85),(R u101 Z1995 101),Z2875⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,Z1369,(R Z2218 u108 108),Z3166⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4162,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u32 Z1556 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3470⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1825,Z2686,(R Z3897 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
