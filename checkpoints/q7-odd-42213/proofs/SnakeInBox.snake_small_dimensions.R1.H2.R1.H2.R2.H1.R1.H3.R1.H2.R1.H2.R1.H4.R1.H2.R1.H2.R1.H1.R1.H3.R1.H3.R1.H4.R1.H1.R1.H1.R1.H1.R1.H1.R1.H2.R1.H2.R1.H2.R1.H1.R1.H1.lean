import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (lf 57349) (lf 100617327796375) (lf 123710025179345) (lf 3293523)) (node (lf 12013723795) (lf 5167947781) (lf 68726792429613) (lf 139652339056726)) (node (lf 1368103) (lf 14027448463) (lf 2023635) (lf 1368103)) (node (lf 7449468967) (lf 9076798001593970114710) (lf 9445881518900173848766) (lf 7449468967))) (node (node (lf 13221568645) (lf 9224227824150620029082) (lf 59380406698020) (lf 1179664)) (node (lf 118209782145171) (lf 127008023109831) (lf 1957999) (lf 138555109113976)) (node (lf 127004935774343) (lf 7583965201) (lf 16577781943) (lf 127004935774343)) (node (lf 62125695672361) (lf 8389369947) (lf 17249050865) (lf 62125695672361))) (node (node (lf 11208417415) (lf 1564735) (lf 60480052314150) (lf 2031736)) (node (lf 14966595735) (lf 1794255) (lf 132507191861423) (lf 14966595735)) (node (lf 1044931881915957412) (lf 1761491) (lf 16980598971) (lf 1044931881915957412)) (node (lf 8855234388183685070992) (lf 53332690001999) (lf 3211543) (lf 8855234388183685070992))) (node (node (lf 11745239183) (lf 12819292335) (lf 132506789388457) (lf 131953475846196)) (node (lf 55528894308389) (lf 15906611405) (lf 132507057660081) (lf 55528894308389)) (node (lf 7315234853) (lf 1761367) (lf 1139548160517701820) (lf 7315234853)) (node (lf 32988906012692) (lf 140202699612375) (lf 3309873) (lf 32988906012692)))) (node (node (node (lf 1204359) (lf 1107986125593821334) (lf 9445746397716005126304) (lf 3309923)) (node (lf 3556941843) (lf 15369543813) (lf 139104396091621) (lf 136354475212896)) (node (lf 56628540153895) (lf 16040845519) (lf 2056371) (lf 56628540153895)) (node (lf 11879702695) (lf 16711950553) (lf 141304359002337) (lf 11879702695))) (node (node (lf 1543577607) (lf 8389107771) (lf 130307766132901) (lf 117657408552976)) (node (lf 118209782145159) (lf 117661570228358) (lf 69826572574799) (lf 118209782145159)) (node (lf 819750800968704134) (lf 123709085573265) (lf 140754200477928) (lf 819750800968704134)) (node (lf 11879702697) (lf 8389369933) (lf 17249018081) (lf 11879702697))) (node (node (lf 1122313) (lf 1432213954964701230) (lf 9076870068535266394278) (lf 100066832859176)) (node (lf 999903581619568782) (lf 6241787981) (lf 140203773255855) (lf 999903581619568782)) (node (lf 385069) (lf 14430134419) (lf 1144052860663316666) (lf 385069)) (node (lf 3557187603) (lf 69825364418639) (lf 3227941) (lf 3557187603))) (node (node (lf 26940249612297) (lf 17248542897) (lf 1080992019110461608) (lf 123157516910646)) (node (lf 10773348923201055662084) (lf 5436465223) (lf 9445818464107209818288) (lf 10773348923201055662084)) (node (lf 15906250925) (lf 52232641372183) (lf 69827243532351) (lf 15906250925)) (node (lf 103366241173668) (lf 14967038159) (lf 3178821) (lf 103366241173668)))) (node (node (node (lf 2483101701) (lf 4094124083) (lf 6913040483) (lf 3211631)) (node (lf 98966046916740) (lf 6912860231) (lf 139104396091565) (lf 131956697071716)) (node (lf 10846928735012546469894) (lf 6510223439) (lf 17114800375) (lf 10846928735012546469894)) (node (lf 12819226791) (lf 4501428942933745877018) (lf 17249067257) (lf 12819226791))) (node (node (lf 4764917767) (lf 8389107757) (lf 1044961022799544484) (lf 1376296)) (node (lf 4093911067) (lf 5436383241) (lf 13503521126143398363182) (lf 4093911067)) (node (lf 26940786663461) (lf 1080987069898670284) (lf 2056315) (lf 26940786663461)) (node (lf 11879686313) (lf 15101305037) (lf 3195139) (lf 11879686313))) (node (node (lf 2751537157) (lf 12819292335) (lf 9076870067985174806694) (lf 126455112319016)) (node (lf 6509830161) (lf 7315628109) (lf 62129856946257) (lf 6509830161)) (node (lf 1532077) (lf 14832836757) (lf 68727664902236) (lf 1532077)) (node (lf 12550840499) (lf 140202833862875) (lf 3162411) (lf 12550840499))) (node (node (lf 7674638256168252833928) (lf 104466222547104) (lf 1941613) (lf 138550679928886)) (node (lf 99517145063557) (lf 7449731143) (lf 1007699) (lf 99517145063557)) (node (lf 15906349229) (lf 51682885550102) (lf 69827176415294) (lf 15906349229)) (node (lf 103366241058964) (lf 53332690051153) (lf 3227975) (lf 103366241058964)))) (node (node (node (lf 4630814725) (lf 12819325083) (lf 1876069) (lf 3342703)) (node (lf 1252030384766599174) (lf 6912794631) (lf 139104127393965) (lf 136354877866086)) (node (lf 96218610196615) (lf 7583965261) (lf 17114783975) (lf 96218610196615)) (node (lf 16040452239) (lf 9224371956933029675162) (lf 141304224751857) (lf 16040452239))) (node (node (lf 13355786375) (lf 12685058221) (lf 61029808365607) (lf 1835104)) (node (lf 6241624097) (lf 5369266184) (lf 132507192058063) (lf 6241624097)) (node (lf 22542538801160) (lf 1728595) (lf 8523833435) (lf 22542538801160)) (node (lf 132503030833297) (lf 1135030266232520908) (lf 3293443) (lf 132503030833297))) (node (node (lf 92918464454789) (lf 17114325167) (lf 136905372803303) (lf 100067638165556)) (node (lf 15100813457) (lf 15906513101) (lf 62129789599792) (lf 15100813457)) (node (lf 3288703013) (lf 120960776290452) (lf 139105067180253) (lf 3288703013)) (node (lf 837769598330101906) (lf 15101321431) (lf 3309867) (lf 837769598330101906))) (node (node (lf 10134659219) (lf 140750240481440) (lf 68727060930637) (lf 126458199326806)) (node (lf 125906229502117) (lf 4058707078566841466894) (lf 679987) (lf 125906229502117)) (node (lf 4228259887) (lf 8191327264458147414166) (lf 9445881521099734106334) (lf 4228259887)) (node (lf 34088551858214) (lf 436900847076114464) (lf 3244363) (lf 34088551858214))))) (node (node (node (node (lf 141838207991812) (lf 855784546461073558) (lf 123710025179297) (lf 3211615)) (node (lf 12013756563) (lf 6778560517) (lf 13429734148748914294828) (lf 125359358771296)) (node (lf 30239724216359) (lf 14966972615) (lf 2023603) (lf 30239724216359)) (node (lf 4228243471) (lf 15101272279) (lf 9408965512754617893054) (lf 4228243471))) (node (node (lf 11074183301) (lf 1548349) (lf 55531914428452) (lf 92368640737296)) (node (lf 12282159239) (lf 118211393151111) (lf 69826572574823) (lf 139654620758136)) (node (lf 127005875364007) (lf 62128917192721) (lf 16577650871) (lf 127005875364007)) (node (lf 62125695639569) (lf 68725987057741) (lf 17249050849) (lf 62125695639569))) (node (node (lf 13355901063) (lf 69823216705591) (lf 128108608413863) (lf 2064508)) (node (lf 855771900466610318) (lf 14631420108) (lf 140203773452495) (lf 855771900466610318)) (node (lf 1044928033423917192) (lf 1794259) (lf 17114816731) (lf 1044928033423917192)) (node (lf 1466419) (lf 69825498701911) (lf 3227927) (lf 1466419))) (node (node (lf 13892722831) (lf 140200551833775) (lf 136904835899561) (lf 138550545711156)) (node (lf 29140078338053) (lf 14832738445) (lf 9445818464107210014928) (lf 29140078338053)) (node (lf 7315365933) (lf 52232641470535) (lf 1153060608667254972) (lf 7315365933)) (node (lf 29140413874196) (lf 14967070935) (lf 3211583) (lf 29140413874196)))) (node (node (node (lf 9798992004) (lf 1107989974220062870) (lf 9445746397715736690848) (lf 3342691)) (node (lf 3556941829) (lf 125358017388676) (lf 132507057823949) (lf 138553498501216)) (node (lf 56627600613383) (lf 16040714383) (lf 1859763) (lf 56627600613383)) (node (lf 12819243183) (lf 136354476007638) (lf 17249067261) (lf 12819243183))) (node (node (lf 2617319431) (lf 4094074925) (lf 130307497435301) (lf 125353990062096)) (node (lf 14698111123) (lf 126457663250566) (lf 69826572574767) (lf 14698111123)) (node (lf 1035923583082487942) (lf 132505178595473) (lf 140754200477912) (lf 1035923583082487942)) (node (lf 97318524493969) (lf 15101305051) (lf 17248952545) (lf 97318524493969))) (node (node (lf 22541129293831) (lf 12819325111) (lf 8781695141208057757862) (lf 117659019165736)) (node (lf 999903581619536014) (lf 7315529805) (lf 1080995317645164718) (lf 999903581619536014)) (node (lf 483373) (lf 14564352149) (lf 2072701) (lf 483373)) (node (lf 3959873587) (lf 12913288357932669026382) (lf 3309861) (lf 3959873587))) (node (node (lf 6493974569610265067656) (lf 17248542881) (lf 1117020816129425576) (lf 125356540198966)) (node (lf 10773348927599370608644) (lf 6376005711) (lf 9445818464106941382832) (lf 10773348927599370608644)) (node (lf 12684992677) (lf 51682885648454) (lf 69826438225983) (lf 12684992677)) (node (lf 103366241173652) (lf 17114587351) (lf 3227973) (lf 103366241173652)))) (node (node (node (lf 4630585349) (lf 4501284810151336230938) (lf 194620404039779) (lf 3244399)) (node (lf 1237015) (lf 5302181895) (lf 139104127590605) (lf 138553766936676)) (node (lf 10847144907794660253702) (lf 7583965263) (lf 16712130791) (lf 10847144907794660253702)) (node (lf 11745419407) (lf 14967087323) (lf 141304358904033) (lf 11745419407))) (node (node (lf 4765048839) (lf 12685107381) (lf 1062975421309026468) (lf 1474612)) (node (lf 4093911061) (lf 5369282628) (lf 13503584177088541343790) (lf 4093911061)) (node (lf 26940786663433) (lf 1080978823360118928) (lf 8523849851) (lf 26940786663433)) (node (lf 132503030833321) (lf 16980386013) (lf 3227907) (lf 132503030833321))) (node (node (lf 2751602697) (lf 1564855) (lf 132506789404901) (lf 131952670539816)) (node (lf 1319057) (lf 3984911095072614285324) (lf 62129722499121) (lf 1319057)) (node (lf 1532079) (lf 14564237461) (lf 68727664902204) (lf 1532079)) (node (lf 12148170899) (lf 15101321435) (lf 3195179) (lf 12148170899))) (node (node (lf 1204243) (lf 140750240579760) (lf 68727060930661) (lf 139650191573046)) (node (lf 125906229469349) (lf 5302181903) (lf 1007667) (lf 125906229469349)) (node (lf 15906218125) (lf 119311441649815) (lf 69826371108926) (lf 15906218125)) (node (lf 1499191) (lf 53332689952801) (lf 3293511) (lf 1499191)))) (node (node (node (lf 9463472261) (lf 16845889723) (lf 59930162520101) (lf 3252619)) (node (lf 1252047976952643590) (lf 56630687948871) (lf 1080994217999302828) (lf 136355548954736)) (node (lf 127005338443943) (lf 62128917192781) (lf 17114783959) (lf 127005338443943)) (node (lf 8781505959783715618958) (lf 1810525) (lf 141304224751841) (lf 8781505959783715618958))) (node (node (lf 10134610055) (lf 16980091061) (lf 60480052543558) (lf 1867876)) (node (lf 6241624085) (lf 181425459019852) (lf 132507192058031) (lf 6241624085)) (node (lf 26391030841352) (lf 6107619411) (lf 8523833403) (lf 26391030841352)) (node (lf 11879653521) (lf 1826911) (lf 3326211) (lf 11879653521))) (node (node (lf 79174032212100) (lf 2089151) (lf 132506789404841) (lf 123157382692916)) (node (lf 1351717) (lf 14027432077) (lf 62129655382064) (lf 1351717)) (node (lf 4094042157) (lf 118761350267028) (lf 1153060609606910172) (lf 4094042157)) (node (lf 1482805) (lf 140202833862863) (lf 3326251) (lf 1482805))) (node (node (lf 10403094675) (lf 140750106263712) (lf 68727060930605) (lf 131955757547606)) (node (lf 125906229436549) (lf 14027448519) (lf 67076786634802) (lf 125906229436549)) (node (lf 7449485359) (lf 9076798002144061571222) (lf 9445881521099734106302) (lf 7449485359)) (node (lf 34088551858198) (lf 53332622934048) (lf 3293515) (lf 34088551858198))))) (node (node (node (node (lf 1106053) (lf 1107989974220161190) (lf 9445746397716005191888) (lf 3318163)) (node (lf 7748434236364146507923) (lf 1459221259950268420) (lf 13429788193594314162220) (lf 126458870415456)) (node (lf 56628003282983) (lf 16040714439) (lf 2056419) (lf 56628003282983)) (node (lf 7449600047) (lf 16711885015) (lf 141304359002361) (lf 7449600047))) (node (node (lf 13221666949) (lf 4094124085) (lf 59380406452260) (lf 98965710602256)) (node (lf 14429642887) (lf 127007486173319) (lf 62129856897103) (lf 139654889193596)) (node (lf 127005338427527) (lf 101553901350691461298487312) (lf 2039929) (lf 127005338427527)) (node (lf 11215841098488869093392) (lf 6510321741) (lf 141303956250849) (lf 11215841098488869093392))) (node (node (lf 13356032135) (lf 69823216672815) (lf 131407143297191) (lf 2080894)) (node (lf 999887088542466190) (lf 1679437) (lf 140203773452463) (lf 999887088542466190)) (node (lf 1044931881915957384) (lf 1728659) (lf 17114816699) (lf 1044931881915957384)) (node (lf 3691421747) (lf 69825498701903) (lf 3277079) (lf 3691421747))) (node (node (lf 113811198713999) (lf 17114325175) (lf 136905372803241) (lf 139650057355316)) (node (lf 55528894341157) (lf 15906480269) (lf 9445818464107210014896) (lf 55528894341157)) (node (lf 11879686309) (lf 52232641470487) (lf 2089087) (lf 11879686309)) (node (lf 32988905898004) (lf 17114587355) (lf 3277119) (lf 32988905898004)))) (node (node (node (lf 1089541) (lf 9076653868811560468630) (lf 9445746396616225063072) (lf 3178861)) (node (lf 12147925139) (lf 1630279) (lf 132507057823917) (lf 139653010145376)) (node (lf 56628540203047) (lf 8781650092566125265038) (lf 1728691) (lf 56628540203047)) (node (lf 11879702671) (lf 1794139) (lf 141304358969585) (lf 11879702671))) (node (node (lf 4764803079) (lf 68723570810925) (lf 1062977070778040516) (lf 136349106503696)) (node (lf 119859250946194) (lf 126458200121478) (lf 69826438291535) (lf 119859250946194)) (node (lf 1035927981531652230) (lf 132506252353741) (lf 136905708339416) (lf 1035927981531652230)) (node (lf 11879702673) (lf 139103322218715) (lf 3162371) (lf 11879702673))) (node (node (lf 2751537159) (lf 1564859) (lf 9076843046387410583718) (lf 123156577386536)) (node (lf 999903581216882830) (lf 6241755205) (lf 1144046262788145326) (lf 999903581216882830)) (node (lf 163831125229612) (lf 14161584277) (lf 68727732019293) (lf 163831125229612)) (node (lf 3691405331) (lf 12913288357382577635406) (lf 3227943) (lf 3691405331))) (node (node (lf 7674638256168252850316) (lf 17248526513) (lf 1117024664621465768) (lf 126456051843126)) (node (lf 99517413531813) (lf 7449747535) (lf 9445818463007429755056) (lf 99517413531813)) (node (lf 15906218149) (lf 51682885648406) (lf 69827176546398) (lf 15906218149)) (node (lf 99517749035156) (lf 17114587343) (lf 3293509) (lf 99517749035156)))) (node (node (node (lf 2483200005) (lf 12819341499) (lf 15504023779) (lf 3285391)) (node (lf 47832446984211) (lf 6912925767) (lf 139104127590573) (lf 139653278580836)) (node (lf 10847144912193109417990) (lf 62128917192783) (lf 16712130775) (lf 10847144912193109417990)) (node (lf 16040452263) (lf 14832853147) (lf 17249067249) (lf 16040452263))) (node (node (lf 10134560903) (lf 16980091067) (lf 1062977070777794724) (lf 1490998)) (node (lf 6241394709) (lf 4698177544) (lf 13503584176538181550126) (lf 6241394709)) (node (lf 26940786647049) (lf 1080987069898670224) (lf 8389615707) (lf 26940786647049)) (node (lf 11879686289) (lf 139103322218701) (lf 3252619) (lf 11879686289))) (node (node (lf 9740061023700435124228) (lf 17114325175) (lf 136904835916005) (lf 138549740404776)) (node (lf 15100813457) (lf 14027432133) (lf 62129789829200) (lf 15100813457)) (node (lf 12483674284) (lf 14832672917) (lf 68727664771132) (lf 12483674284)) (node (lf 12550856883) (lf 123710025162959) (lf 3244331) (lf 12550856883))) (node (node (lf 1543675923) (lf 140750240579744) (lf 62129722662989) (lf 123159664394326)) (node (lf 125905424130181) (lf 7449862223) (lf 811091) (lf 125905424130181)) (node (lf 1433647) (lf 122609976533143) (lf 141304358887615) (lf 1433647)) (node (lf 34638307680279) (lf 53332555735073) (lf 3162443) (lf 34638307680279)))) (node (node (node (lf 10000343173) (lf 12550824091) (lf 59930162274341) (lf 3187075)) (node (lf 12282159251) (lf 56630687883271) (lf 1135039063399170220) (lf 138554572243056)) (node (lf 100616656707719) (lf 7584096337) (lf 17114783927) (lf 100616656707719)) (node (lf 1450033) (lf 68725987057755) (lf 17249050873) (lf 1450033))) (node (node (lf 11208351879) (lf 16980091053) (lf 60480052543526) (lf 1884262)) (node (lf 10805797015) (lf 1695949) (lf 140203907735759) (lf 10805797015)) (node (lf 26391030824968) (lf 5839151123) (lf 17114833147) (lf 26391030824968)) (node (lf 16174686377) (lf 53332690034775) (lf 3350935) (lf 16174686377))) (node (node (lf 112161729912964) (lf 140200551866551) (lf 136904835915945) (lf 125356405981236)) (node (lf 29140078370853) (lf 14832738501) (lf 132507192107185) (lf 29140078370853)) (node (lf 7315267629) (lf 120960373522580) (lf 1153060609606910140) (lf 7315267629)) (node (lf 33538661720085) (lf 15101321423) (lf 3178801) (lf 33538661720085))) (node (node (lf 12013707411) (lf 1613893) (lf 62129722466349) (lf 136353804124246)) (node (lf 810742502202318980) (lf 14966989007) (lf 2056439) (lf 810742502202318980)) (node (lf 4228243495) (lf 9076770979996205891734) (lf 9445881521099733975230) (lf 4228243495)) (node (lf 30239925518358) (lf 53332622835744) (lf 3342667) (lf 30239925518358))))) (node (node (node (node (lf 1204357) (lf 1107989974220161174) (lf 9445746397716005191840) (lf 3228003)) (node (lf 1220629) (lf 15369609413) (lf 13429788191944442740780) (lf 131956428636256)) (node (lf 30239321546759) (lf 13893165199) (lf 2056403) (lf 30239321546759)) (node (lf 4058562945784431820814) (lf 136904298930391) (lf 141304359002353) (lf 4058562945784431820814))) (node (node (lf 13221798021) (lf 68723570860085) (lf 130307766132933) (lf 100065222246416)) (node (lf 14429905047) (lf 127008023044231) (lf 62129856897071) (lf 14429905047)) (node (lf 127005875298439) (lf 132506252353743) (lf 1153058410315186392) (lf 127005875298439)) (node (lf 11216124826914795126800) (lf 8389402717) (lf 17249018097) (lf 11216124826914795126800))) (node (node (lf 7305658333200028598407) (lf 1432179320012849198) (lf 9076870068535266394310) (lf 98967321215016)) (node (lf 999903581619568790) (lf 5436448837) (lf 131407143362735) (lf 999903581619568790)) (node (lf 1044931881915941000) (lf 14698602707) (lf 16846119099) (lf 1044931881915941000)) (node (lf 3959857203) (lf 69825364451415) (lf 3178789) (lf 3959857203))) (node (node (lf 113811198697607) (lf 17114325167) (lf 1117024664621465828) (lf 117659958689846)) (node (lf 55528894275589) (lf 1695823) (lf 8892402629997261095088) (lf 55528894275589)) (node (lf 12685025453) (lf 47834326425623) (lf 69827243663455) (lf 12685025453)) (node (lf 103915996995749) (lf 140202699579599) (lf 3309887) (lf 103915996995749)))) (node (node (node (lf 1409359877) (lf 4228358203) (lf 1859683) (lf 3309933)) (node (lf 12147925125) (lf 5839118407) (lf 139104396091597) (lf 126459138850916)) (node (lf 56628540137479) (lf 1712209) (lf 1126035161941164210) (lf 56628540137479)) (node (lf 16040468655) (lf 6376104027) (lf 141304358969569) (lf 16040468655))) (node (node (lf 2617434119) (lf 8389107765) (lf 1062977070778040484) (lf 139647641436176)) (node (lf 2214813717) (lf 5436399625) (lf 69826438291503) (lf 2214813717)) (node (lf 1384489) (lf 123709085556881) (lf 140754200363224) (lf 1384489)) (node (lf 16174686383) (lf 16980353243) (lf 3187075) (lf 16174686383))) (node (node (lf 22541129293829) (lf 17114325179) (lf 9076870068535266164902) (lf 125355600674856)) (node (lf 1318945) (lf 7315497029) (lf 1974385) (lf 1318945)) (node (lf 1433773) (lf 14832836805) (lf 68726792364093) (lf 1433773)) (node (lf 12282405043) (lf 123710025195735) (lf 3309863) (lf 12282405043))) (node (node (lf 7674638256168252850312) (lf 17248526497) (lf 1117024664621449384) (lf 131953610063926)) (node (lf 125905692598437) (lf 6375989319) (lf 1007715) (lf 125905692598437)) (node (lf 12684992653) (lf 47834259308566) (lf 69827176546366) (lf 12684992653)) (node (lf 846776247694688404) (lf 1843297) (lf 3162439) (lf 846776247694688404)))) (node (node (node (lf 4630683653) (lf 16845873339) (lf 15436906723) (lf 3309935)) (node (lf 47832446984199) (lf 5839052807) (lf 130307497500845) (lf 131956831289446)) (node (lf 100617059377319) (lf 6510223437) (lf 16712130743) (lf 100617059377319)) (node (lf 16040583343) (lf 16846119067) (lf 17249067233) (lf 16040583343))) (node (node (lf 11208302727) (lf 139100906021045) (lf 1892455) (lf 1753174)) (node (lf 4093911053) (lf 5369282568) (lf 140203907735783) (lf 4093911053)) (node (lf 26391030841380) (lf 1080987069898653840) (lf 8389615675) (lf 26391030841380)) (node (lf 16174686381) (lf 16980353229) (lf 3260675) (lf 16174686381))) (node (node (lf 92918464454791) (lf 1564847) (lf 128108608659625) (lf 139649252048936)) (node (lf 1843361) (lf 14832771277) (lf 62129789829168) (lf 1843361)) (node (lf 1417261) (lf 120960776290500) (lf 68726725247036) (lf 1417261)) (node (lf 12282388627) (lf 140202833862871) (lf 3260715) (lf 12282388627))) (node (node (lf 3422740499) (lf 1153025970829394080) (lf 62129722662957) (lf 125358687682646)) (node (lf 99517413499013) (lf 7449731087) (lf 811059) (lf 99517413499013)) (node (lf 3288719399) (lf 9076798002144061571270) (lf 140204578824383) (lf 3288719399)) (node (lf 34638307581975) (lf 53332622934096) (lf 3195211) (lf 34638307581975)))) (node (node (node (lf 11074084997) (lf 16845856923) (lf 59380406698052) (lf 3219847)) (node (lf 14429642899) (lf 12027736550504854511622) (lf 1135037413527748780) (lf 139654083887216)) (node (lf 127005875314855) (lf 6510223377) (lf 16577781975) (lf 127005875314855)) (node (lf 62125695688745) (lf 6510321755) (lf 141304224686305) (lf 62125695688745))) (node (node (lf 13355835527) (lf 139100905971885) (lf 56631426072614) (lf 1966192)) (node (lf 12819112087) (lf 1794253) (lf 140203907735727) (lf 12819112087)) (node (lf 792726454291169416) (lf 1522266157846519826) (lf 16980599003) (lf 792726454291169416)) (node (lf 16174686353) (lf 69825498701915) (lf 3211529) (lf 16174686353))) (node (node (lf 9731956871) (lf 17114325179) (lf 136905372803301) (lf 126455917625396)) (node (lf 29139809902597) (lf 15906480325) (lf 132507192074417) (lf 29139809902597)) (node (lf 4094009381) (lf 120960776175764) (lf 1153060609606779068) (lf 4094009381)) (node (lf 32988906012708) (lf 17114603743) (lf 3211569) (lf 32988906012708))) (node (node (lf 10403111059) (lf 6778626117) (lf 68726792429645) (lf 138552827412566)) (node (lf 1026915284316102788) (lf 16040730831) (lf 2023651) (lf 1026915284316102788)) (node (lf 3154436111) (lf 9076798002144061472918) (lf 9445881521099197104318) (lf 3154436111)) (node (lf 34088551759894) (lf 53332488618016) (lf 3178833) (lf 34088551759894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x82a353c29506d5 0x81a101c2030a06 0x14cc2b8420b839e 0x93c12c81548d53) (w 0x1ab627885708d57 0x1abe28d83e706ed 0x1ac621f84f703f9 0x7e2359c29506e1)) (q (w 0x3a40a682450206 0x16bc2da85c70baa 0x1ad600185ad0b66 0x1ade281850b0891) (w 0xa2a35cc4a30add 0xd5c1ac8489004a 0x1aee1a1853f0ab6 0xd6235ec4f906d9))) (q (q (w 0x7ea35fc55b0a0e 0x14f42ad46c1838a 0xde4280837e8d87 0x190c2c586c286f3) (w 0x1614361437f8c8a 0x1b1e244863a8d8b 0x1b262ce85a90d15 0x552365c4fd0ab5)) (q (w 0x10ea126c24d04ae 0x162c2af46cd8822 0x35c34446cf8a7a 0x16442ce86a48da3) (w 0x18fc363837e8da7 0x187c2fb437f8c86 0x1b5e29e855e8dab 0x191436cc23b0d9d)))) (q (q (q (w 0x161429346db8c86 0x1a842c586a28dbb 0x99410146a18da6 0x147413282068da7) (w 0x1b8629182068dbf 0xdac371c4f10ad9 0x1b9e29e855c8dcb 0x26236bc5890dad)) (q (w 0x170404d40998b82 0x1ba60d881548b83 0x5fe0c1817f03f1 0x78a0c1c1bd04f5) (w 0x12242b146eb838a 0x1bbe284855c8ddb 0xaec2ec86050bf5 0x145429546f1829a))) (q (q (w 0x1bd628b852a8de7 0x1bde04681d303d5 0x1b9237cc08d0015 0x9ca179c2f305ee) (w 0x8ec2af42f7837a 0x5342de85da8dcb 0x1bee28e82068bb7 0x108a37ec25b0195)) (q (w 0x15040aa46ff89ee 0x170e30d85c28e03 0x158a381c16502a9 0x14842274705891e) (w 0x45c1014707823e 0x97612e81548e13 0x14a2385c4730c75 0x158a386c5110b0a))))) (q (q (q (q (w 0x14e42b8470f88e2 0x17662ec814c8e23 0x1b5a389c5110a55 0x128c2b947158766) (w 0x1c660de84ea8e2f 0x1bf606b83df0df9 0x1c6e1d3822f0aa9 0x14b237cc08f0df1)) (q (w 0x155a38ec4430a26 0x7140f0471f88e6 0x1c8e1a0837a8e43 0x77a392c5330aa9) (w 0x151c287472781c2 0x1ca611781de8a8f 0xdaa395c4f30aa9 0xc741fe472d8786))) (q (q (w 0x1cc62ce85268e5f 0x15e2399c1c503f1 0x33c1fe47358a7a 0x14c31047378196) (w 0x175430d85b28e73 0xf0c39b473b8006 0xdc42b880930482 0x1cde299831d0786)) (q (w 0x10b4218816d0939 0x167439b86428e7b 0xaa418383030a52 0x110c289828d008a) (w 0x1c7638e83850c6e 0x4da39bc23f02a9 0x8dc39b473f81c2 0x1c742d3863e8e6f)))) (q (q (q (w 0x1c7622185130a52 0x33c3a0c3a707fd 0x1d16144873c8e87 0x77a3a3c47309b5) (w 0x186c2fc4749838a 0x1d3627784208e97 0x19123a7c2230aa5 0x144c294871d0b22)) (q (w 0x384211471d8886 0x16ee2de85ba8ea3 0x5522dec1d30109 0x5a4271475383aa) (w 0xe1429344e389d6 0x1d5e2a281548eab 0x7f23acc31d056d 0xc8c1fe475b838a))) (q (q (w 0x1d7e28985288ebb 0x16cc00147618886 0x62413945b38b6a 0xb6424f45b58322) (w 0x151a24fc4e509d6 0xb3c2a84547868e 0x48c3a982068ec7 0x1d9e0e781e88ecb)) (q (w 0x5323b4c11b02a9 0xc74159473b8e76 0x17562ea814c8ed7 0xaea3b6c4f703f1) (w 0x8cc0aa45f98bf2 0x1dc624b842e8edf 0x7aa3b9c02303d5 0x20c0ec477582d6)))))) (q (q (q (q (q (w 0x1dde24a842e8107 0xa3bcc4f30ae1 0x9c22d6c5af0b5a 0x88c13845af84a6) (w 0x1df604983708ef7 0xd623bfc53d0af5 0x10c23c0c0870736 0x13e41b747838512)) (q (w 0x1e1e1c2852c8f0b 0x7823c4c27d0ed5 0x8bc0f0478b8e56 0x1e3e1e183f68f1b) (w 0xffa3bec28d0ef9 0x14cc38d47918736 0x1e5604980ca8f27 0x1e5e32583c30cad))) (q (q (w 0x1e661a281d70a1d 0x143a3cdc4730aa1 0x154a10fc21f043a 0x180a3cec47b045a) (w 0xf361e682bb0daa 0x1dba36ac4f106d5 0xe24293476f8472 0x1e8613e835e8f3f)) (q (w 0x1d8438e85a90d19 0x1e961a0835a8f47 0x1d863b085910f45 0x78c3d1c4f70841) (w 0x13ac16c84e48f4f 0x1eae1c4852a8f53 0xdbc3d6c4f50875 0x9d40d6876e8f5f)))) (q (q (q (w 0x10a40f447b184f2 0x14ac27e85030aba 0x6d435544298a5e 0x1bca3d9c27504f6) (w 0x5940f446f3870e 0x5960b4855d0a12 0x1eaa3dac4a30ad9 0x105422647b78b52)) (q (w 0x1bca3dcc51308aa 0xf541bb47bb8b52 0x73c3b987668f7b 0x1efe1a0837c8ee7) (w 0x15f23e0c5170f55 0x104421e47c387be 0x74407f81e88f8b 0x11410447c782a2))) (q (q (w 0x36c0f847c98086 0x1f3618284cc8f97 0x1f3e25684af0de1 0x11223e8c4f5087d) (w 0x42422047d3882a 0x9e23ebc4a30fab 0x13bc21d47d9835e 0x1f76299856c8fb7)) (q (w 0x9d413d81b70499 0x1f861ec840a8fbf 0x1f8e19383d50815 0x11423f2c4730aa5) (w 0x14b23f3c4a1051a 0xae23f4c51308aa 0x9e23f5c0530642 0x6d412647ed8312))))) (q (q (q (q (w 0x5523f7c27504f6 0x9ec1258251036e 0x48c10247f184ea 0x1fd63e8836e8fe7) (w 0x157a3fbc28d087d 0x5523fcc5a30766 0xecc2b147fb8496 0x147412a82048ffb)) (q (w 0x1c8e1c187228fff 0x7600e801f03e1 0x1c0a400c4890ab9 0xe422647038316) (w 0x7c40e887029007 0x1f72402c27b03d6 0x142c0f448078946 0x202e28581ec9013))) (q (q (w 0x1032406c18f0af5 0x16ec001480f85b2 0x9e40cb84e88b77 0x14cc2a84811835e) (w 0x205602982b89027 0x81240bc1af0edd 0x8223f6c2510fda 0x9443b74819824e)) (q (w 0x18ba40dc27b04f2 0x110240ec69f0346 0x98c12e481f852a 0x98e07d81ec84bb) (w 0x208619084a309b1 0x7b2411c5210415 0x90410147758eea 0x135a413c101104b)))) (q (q (q (w 0x88c3e548298946 0x20ae25085828f97 0x10fa416c32109b5 0x20c614a882f8822) (w 0x20ce23885310ac1 0x20d631081a30c7d 0x20de12a851d0415 0x9e241cc7570af5)) (q (w 0x20f606b883b849a 0x188241fc0410409 0xecc1ac48418642 0x21160c787569087) (w 0x211e11e823502a9 0x80a424c415088d 0x14cc2b7484b84a6 0x15f425f8756909b))) (q (q (w 0x1d2c2f5484f8b02 0x205c3f8474b8576 0x6dc13d481b9036 0x141421948518472) (w 0x97c2be48538ab6 0x9d242ac75702aa 0x1602402c23b100a 0x82a2bfc57f09fa)) (q (w 0x14543aa45818a2e 0x20e10e80828eab 0x1e1a10ec5170a51 0x8fc0b247878a2a) (w 0x1d96290876482cb 0xbca3f7c0d30fdd 0x16e400142f38792 0x16c62d880028b73))))))) (q (q (q (q (q (q (w 0x532001c5b70005 0x174c0a645b78ba2 0x5362eb814c8ba3 0xaea2e9c5f50575) (w 0x17ec15d45d78bee 0xaee2fe82ba8beb 0x104a19fc601067d 0x182c20945f78c0e)) (q (w 0x104e30484128bf7 0x16da2f7c61d0bdd 0x18742e945b78c3a 0x16c630f85b08ba7) (w 0x175a2e8c61f0ba1 0x186c2e445d78c3e 0x173630d85cc8b93 0x17c22f5c61b0bd5))) (q (q (w 0x186c2fb45f18c36 0xe30a80028bef 0x17b20a6c6150299 0x18142f945ed8c0a) (w 0x16e630285b88be7 0xcfa2fac6050be9 0x1d94101433f8c0a 0x180615f86ba8bfb)) (q (w 0x1092302c0e10f4d 0x1bfc0ef460781c2 0x71c39d460981c2 0x78406f860b8392) (w 0x1e8c0ef461583ca 0x1876290844c8c37 0x5c42af461f823e 0x1bea3b2c49b0d77)))) (q (q (q (w 0x9f41ad47a784ba 0xa5432f48578672 0xcf414b85b290b3 0x197a42dc36d06e2) (w 0x7b242ec6610946 0x1d942ad485f81e2 0x59e0b388448ecb 0x9d40d681b50ff5)) (q (w 0x94413c47fb84f6 0x1fec42381ad108b 0x218e13e835c90c3 0x21963f284f30e4d) (w 0x744433c02303d1 0x62c0aa87c78f8e 0x201413d827502ca 0x10842778550900b))) (q (q (w 0x21ae18e82b890d3 0x126a436c31b07fd 0x7a4170886f82da 0x13f4281855d0abe) (w 0x157c0b4870090e3 0xe1429547018ac6 0x42c39d48738a2a 0x14f42be473b820a)) (q (w 0x201611d880490eb 0x7ac011816d01fd 0x158c2af850903d2 0x7443e381ea90ef) (w 0x6d40d681548f8f 0x21ee120827090f3 0x104425181090879 0x1c461df871090fb))))) (q (q (q (q (w 0x21fe18a831b0575 0x1f121c8c5390721 0x27c04248818212 0x183c24340858692) (w 0x7340fd44878bea 0x29c12982069107 0x221e29181cf110b 0x21d2444c3bf07f5)) (q (w 0x96c339488b8a36 0xb8424d488d84a6 0x13e40fd488f8aba 0x224e2a0855e9123) (w 0x222a44ac06300d9 0x225e2c583eb04b6 0x10fa444c39f1111 0x96c2bf48998212))) (q (q (w 0x22761d782c29137 0x227e20884a30875 0x7e2419c8330ad9 0x41c0fe48a189e6) (w 0x22962c588749147 0x9da453c47109a9 0x128c26a48a984b6 0x22b6054800a9157)) (q (w 0x1792457c5330fc9 0x83c124c249029a 0x22ce04383589163 0x13ea45ac24104ed) (w 0x14dc2aa48b78396 0x160a45dc2291173 0x41421e48bd8a36 0x5ec2b748bf894e)))) (q (q (q (w 0x5ec2b948c182f2 0x162c37348c382f2 0x174c3068484918b 0x5dc45088c0918f) (w 0x16dc2ee48a182f2 0x17fa0d3c1a70b6f 0x73c0f545dd8ba6 0x99613288748bff)) (q (w 0x23260bc817703fd 0x155a465c17903f1 0x106c27d48cd82b6 0x233e018843e8837) (w 0x23460bd81770f89 0x17fa469c4110841 0xbc46748d58476 0x13ae25b84ea919f))) (q (q (w 0x1d9a46bc3110bf1 0xb4421248d98476 0x14242af48db859a 0x14ec2b848dd83de) (w 0x162c2d0869e91bf 0x1a742ca86a491c3 0x12dc2bf469d91c2 0x23861a0835c8d4b)) (q (w 0xbb42b648e384fa 0x154a472c3c507fa 0x106a473c48102b6 0x9c005441b8a9a) (w 0x12043a688e68a9b 0x23a624880fe91cf 0x82a466c15d1199 0x36c21248eb8a46)))))) (q (q (q (q (q (w 0x23be30984b091db 0x1b9a478c53b0add 0xc3211fc23f0922 0x18c19584b90542) (w 0x183c24148f387d2 0x186425848f58bea 0x12ec091844891ef 0x23ee2c3823e91f3)) (q (w 0x213a47ec3410701 0x20e2427c5950d56 0x16540db81af0d56 0x23fe16585509073) (w 0x24060df80d304ed 0xee2481c24303f5 0x15042ae49058582 0x1cdc248855c920f))) (q (q (w 0xe9c1fd490982aa 0x1fde3fb83809217 0x24361e283bf0be9 0x243e1e283bf0bf1) (w 0xd62488c31107f9 0x1b7a489c341070a 0xeec1fe4915814e 0x6dc0d78154922f)) (q (w 0x8fe11f86aa836f 0x154248cc50903d9 0x219c0f5491b8a6a 0x24760cb84ca90cf) (w 0x135a445c88b0e6a 0x247e21087c50262 0x2a490c3490015 0xedc3614923814a)))) (q (q (q (w 0x1840364925891e 0x98613087f2924f 0x7a21aac35503dd 0x140c2ae886711d2) (w 0x128c48f47f389fa 0xb7c14548e98822 0x24a617782b2923f 0xdda495c10f03f9)) (q (w 0x1d84224492d87c2 0x1d862888565088e 0xb0a497c3050555 0x24ce1d889318756) (w 0xdd4154493586ae 0xd721bac0430606 0x6c02e442b8856 0x80a00dc06d00de))) (q (q (w 0x166c295405d8126 0x163e2c78712926f 0x156a49cc47309ad 0x12242ad493b8b3e) (w 0x211c0db8844927b 0x20623f8c7f1046a 0x12dc41c48198a42 0xdc401493f8a32)) (q (w 0x1c4e2c887129007 0x211c13984dd1189 0x1dfa26ec77f097e 0x16843f849418b16) (w 0x250e2ce852a8fe3 0xffa4a2c32309b5 0xc0c15549478646 0x9d24a4c37d06f6))))) (q (q (q (q (w 0x21c24a5c8510d56 0x1dd407f47f38fe6 0x12542b0487183da 0x12ac29d86f0929b) (w 0xdac2b9857105e2 0x1f463e886a6929f 0x254624680f9085d 0x14a24a9c4731025)) (q (w 0x11224aac51308b2 0x10ba4abc4470e3a 0x117c2944959882a 0x115420a842c92b7) (w 0x257e09387b892bb 0x73c28b883f0b01 0x20fe2cc895a8b03 0x14a24b0c19d09ad))) (q (q (w 0x21ca4b1c51308aa 0x12a42b649658b3a 0xbce17982f892cf 0x20fa17cc4a9051e) (w 0xada365c4890d96 0x144443a4969852a 0x34c43c827092d7 0x25be2c8857c92db)) (q (w 0x21824b8c3890b1d 0x28c104486181b2 0x25d620a850e92e7 0xd624bbc38506f5) (w 0x1532012c357004a 0xd740f881eb03a6 0x15fc0cc80ca8a9b 0x146425b857892f3)))) (q (q (q (w 0xf6e1ed857e92f7 0xf7c2bf497d897a 0x26061f6857e92ff 0x8f42ae4983897a) (w 0xdf24c2c4950a7a 0x25da4c3c37b0606 0x16144b549778a2a 0xd6416e835a92d7)) (q (w 0x2626250843a86b7 0x262e1bb804306f5 0x263605282a306f1 0x14541a083851315) (w 0x49418484cc931f 0xe024c8c44d088e 0x12242174993814a 0x265e00480ac932b))) (q (q (w 0xaca24bc49701f9 0x24742be4999861e 0xa8c1c0491d8af2 0x15041cb80ac9337) (w 0xe6c06783fa872f 0x267e18783f6933b 0x268627e85071315 0x1e32407c80f0ac5)) (q (w 0xf7c204478d838a 0x26960de84ec9347 0x102a483c489120d 0x168c37249a787ba) (w 0xbf417f857e9353 0x26b64c5800a9357 0xd5c4d7c5070ab5 0x12724d8c2d505b2)))))))) (q (q (q (q (q (q (q (w 0xd1c4c549b382e2 0x26de22e852c936b 0x26a4d8c2d71361 0x4bc23549b98b86) (w 0x26ee155837688d7 0x1bb24dec34706f5 0x148c10649bf8b3e 0x270e2cc85289383)) (q (w 0x1b0a4e2c3b306ad 0x8222c4c3b30b12 0x11644e149c7823e 0x212e049884a9387) (w 0xde41bd82a71241 0x63c26649218a3e 0x3cc0e881e8831f 0x1ba60d486e89393))) (q (q (w 0x111a4e5c5210409 0xe3c15d49cd8a32 0x91437849cf85a2 0x9c07e49d18486) (w 0x2756216816b13a7 0x60408849d7885e 0x187a4ecc43b087e 0xb3415949db882a)) (q (w 0x277623c83190aa2 0x16f61a2808d0b79 0x55210cc2190159 0x157c2ad8171042a) (w 0x542dd89ce842b 0x77c2aa81e10aa6 0x182e30581e0939f 0xd1e28d83471259)))) (q (q (q (w 0x3a2496c45713b5 0x16e42e480971146 0x155a4edc5d90baa 0xc2c26549df82c2) (w 0x277c0ef41998332 0xcc1b7430b845a 0x217a4efc09703fa 0x14744b9485f811e)) (q (w 0x25cc02086de92e7 0x148413046df839e 0x217e0e7885e84c3 0xdb23e9c1230fa5) (w 0x126c2ae46e38dc6 0x14643bf4973876a 0x67413949e1896e 0x279616782b293c7))) (q (q (w 0x279e25083bb0afd 0xe024f4c58d0a51 0x27b62c189eb8a0e 0x15b24f7c59110e5) (w 0x14a24f8c5330786 0x14642be49f38b22 0xfac28d872293eb 0x165425b849e93ef)) (q (w 0x272611989c893f3 0x21443b786ab0fb1 0xc1415447d99296 0x128426a494b8892) (w 0x27f60ea820493f7 0x1c3a4ffc5170a59 0x21c3d0470f8446 0x280611181de8f43))))) (q (q (q (q (w 0x1cb2501c2fd0819 0x239647282e909e2 0x1b8a3e9c5210fa5 0x24c28583710fce) (w 0xf0c2908203040a 0xed61da880e8fcf 0x1baa3c4c78911c1 0xd044bb480f810e)) (q (w 0x26162c5898492ef 0x27ca2c3c58713c1 0x144c4ab49e18a22 0x25be288896e92af) (w 0x1802365c5990d95 0x146c4454601875e 0x1f662ca87d89117 0x218211fc595047d))) (q (q (w 0x56447348618b46 0x241615e890491cf 0x137217cc3c905f1 0xaf419a44dd8b16) (w 0x13fc2274335866e 0xc4c17c43378896 0x112e07086ea85f3 0x1d42227c0ed11b1)) (q (w 0x141c21547518822 0x10ae2af856311ba 0x13b24f9c0e703c5 0x7f20dcc4910372) (w 0x12e44ab4a058212 0x282616f8562940f 0x992505c1091061 0x1db421e42658a3a)))) (q (q (q (w 0x5e60bd81790edb 0x104421dc2950875 0x283e19c8862941b 0x27d2508c36b0566) (w 0xf2a4fac53d0b16 0xdba1e5c5d70c06 0x11d420f4603852a 0x7f2509c4f504fe)) (q (w 0x12d250ac095039a 0x3441ff4a178302 0x286e1d3831f1433 0x1f9250ec3a70aad) (w 0x22aa3a6c4730e9a 0x280c20348ab88e6 0x5dc0c084d89407 0x28861c189c4943f))) (q (q (w 0x121a3e1c25b0f85 0x288e26a84d902ba 0x7ec0fc802f0135 0xb3c23b86f0944b) (w 0x15b2211c4230842 0x1bc223bc539078e 0xfea513c3c70792 0x27fa514c3fd0592)) (q (w 0xe1431b4a2b88c6 0x19b2517c641145b 0x28c64ff852d0a26 0x28ce378827f083d) (w 0x28d62dc85cf0225 0x82251bc299087d 0x16e42e54a398d6e 0x144433945cb81d2)))))) (q (q (q (q (q (w 0x44251dc21d0a52 0x24da088c5d50b9a 0xc7426c4937870e 0x28fe2dd82ba947b) (w 0x7a400e81d30015 0x290617b8630803b 0x25041c983090585 0x231436c82e1109e)) (q (w 0x23ee47d823f0476 0x146c31a8a0b0c6d 0x290431e88fb0a3a 0x8ec2c5823f0b0e) (w 0x14f42c588010c76 0x13dc21e423f8476 0x11c44b0458783fa 0x162c25082730c7e))) (q (q (w 0x8fe11f823b118a 0xe4c47dc3ed0585 0xb842c5823f0afe 0x96c11d88c50db2) (w 0x148c050837a847f 0xb7450443498692 0xe4e07081e285bb 0x23160a2801f0281)) (q (w 0x18fa504c5090ab5 0x542e548419082 0x9da2e5c1df03c2 0x1352520c17102d2) (w 0x290e254856d05d6 0x77a04cc5b10131 0xa9c2264a4581ca 0xf041de85f8948f)))) (q (q (q (w 0x1e9c08b87529493 0x14844e347538406 0x1ae629986b8938f 0x1122525c0390551) (w 0xa9c4c94a4d88a6 0x71408481f89327 0x29462518938949f 0x26ea529c1090275)) (q (w 0x295628a898f0682 0x1d6a52bc47b0de1 0x42439f4a598212 0x297619184d894b7) (w 0x15ea52fc2950565 0x88c4574a618a32 0x1df63be820c94c7 0x274e21789d30859))) (q (q (w 0xdb22b4c56909f5 0x14644a04a65812a 0x1ede28987b694cf 0x2882534c77903f1) (w 0xd040124a218682 0x58c2104a6b8766 0x614378415f82be 0x29be35686a694db)) (q (w 0x1f422e0c5b10b81 0x25c3fa47d1852a 0x4243e847f5853a 0x29ce2e485d494e3) (w 0x17253ac50303d1 0x176c30c405d8482 0x29de02282aa8c33 0x234a53cc4a70de1))))) (q (q (q (q (w 0x14cc2a94a7b81c2 0x29fe2dc85ce94fb 0x227a540c0db03c9 0x42440f4a83852a) (w 0x1a9c27a843a950b 0x2a2618e878e950f 0xaaa545c3b906ad 0xe0c1bc403f807e)) (q (w 0x8e01180fc951b 0x15b2547c1c703bd 0xdaa548c3c5095a 0x2a4e14a833b078e) (w 0x20ba192c5dd0649 0x234a14ec10b053a 0x4ea2eec7c50262 0x41c2d9482f82fa))) (q (q (w 0xe3c2a841078baa 0x96c1394a958a6a 0x14dc1138552952f 0x2a6e25585d49533) (w 0x148c05383d90e45 0x2a7e0ad86f0953b 0x2a8626c815d09a9 0x11e42a882c909a9)) (q (w 0x24a617589289547 0x10f2552c25b12fd 0x128c3da8aa789de 0x276e06f89da9553) (w 0x16ca555c18509b1 0x4c43994aad812e 0x1fd608787f4955f 0x2ac60be81850879)))) (q (q (q (w 0xe51280030b89 0xfda2e2c16309b5 0xbac26c4a25863a 0x25c2dd4ab385ea) (w 0x2ade17887dc956b 0x4e409e81770229 0x2aee01981389573 0x2af611d85a310ed)) (q (w 0x15b24fac25b13e9 0x154a55fc5610a62 0x72c2ec4ac18a6e 0x8ec2d1827a9587) (w 0x2b1e11f8644958b 0x1c5a564c6330c86 0x113238bcaa9104e 0x9440aa4827824e))) (q (q (w 0x2b361038acb8496 0x158c46e847111d9 0xba417884d491bb 0x2b3e0ae813c91db) (w 0x2b460e280dd0d69 0x10ca569c1bf04ed 0x3845684ad5892a 0x11e02f804695a3)) (q (w 0x235631988d50c69 0x2b5e29d820f0ae1 0x114c25b84151399 0x2b6e2fa841295b3) (w 0x1dfa56ec41309f5 0x175256fc51d04aa 0x2a3a570c1a1033e 0x211c3674a8f844e))))))) (q (q (q (q (q (q (w 0x13cc2a84ae38c86 0x88c540885295cb 0x2aea429c4890dda 0xa409c4a81805a) (w 0x2a06540836f005e 0x21fc15d82cf09b5 0x147412a88a49577 0x37411581e495cf)) (q (w 0x2bae0e485ba95d3 0x2982576c09506dd 0x12dc5264a61896e 0x15f2526c519082a) (w 0xad2577c51d04aa 0x2b72578c297009a 0x19622b3c5670946 0x10b2132c66504ca))) (q (q (w 0x162c1324add8a0a 0x114c21642658cca 0x220e04a888295e7 0x16ec00c80130271) (w 0x10545794af5942a 0x19944fa865e95e7 0x2bde03a809893eb 0x18e245bc537116d)) (q (w 0x16ac40d4af981ae 0x2bee0ce82709037 0x155a051c0a30405 0x21323e5c8690f96) (w 0x198a57ec18102fa 0x11cc3e5426584ca 0x1f2e0e289de8cc7 0x10ba57fc2390d55)))) (q (q (q (w 0x123623080ef091a 0x1c044e4854112e5 0x60c0d481650dd2 0x1ba20b2c23b158a) (w 0x60e13d82750496 0x8d442386e91089 0x2f411041838306 0x2f63a9815503aa)) (q (w 0x77a110c8cf13b1 0x1d4e2aa824b89e6 0x32a422c29706dd 0x146412f857f0332) (w 0x25e212fc85502aa 0x12842bf485584ce 0x97a4bcc4d512e7 0x25c422425f90aa))) (q (q (w 0x2726573864290ab 0x2b9c32449d98c6a 0x3cc3b346498caa 0x6a40d880bc958b) (w 0x158a05ec25504e6 0x129c26c416b82d6 0x2c0e0be81129603 0x812582c8d50c85)) (q (w 0x168c0b24b078a16 0x168c06b818282cb 0x1da63b484489613 0x20f2585c1b10499) (w 0x2c3611e82350dd2 0x15ba587c09d0015 0x5840ef4b118956 0x167c19384089627))))) (q (q (q (q (w 0x2c5e25584d6962b 0x24f4230848915b9 0xb2616482b295bb 0x113258cc1b704ed) (w 0x11224a5c45d1296 0xeec4154b1b8f9a 0x6cc52581449057 0x65c3e6830502aa)) (q (w 0x80c22e86b70c3e 0x145c10481d50a16 0x2c7622e875e8367 0x112258fc0ef0eed) (w 0xf7458a4b218976 0x2c8e26084e8962b 0x1272592c2cb0565 0x2c5a593c42f05be))) (q (q (w 0x144c4db4b299182 0x2cae0ac84d6936f 0x25ba52bc47914ad 0x287c51a496f84b6) (w 0x2cb62508336946b 0x28fa597c4c30551 0x47c4a54b31852e 0x80c2ba86b69297)) (q (w 0x1174599c11f138e 0x128c14a87ae966b 0x2ce6231852c966f 0x27f243dc22310f5) (w 0x292a134c6e904d2 0xcb420646e9860a 0x252e28b894a93fb 0x292e12080cf04e9)))) (q (q (q (w 0x3a2596c28d1659 0xf0c3444a7394e6 0x1a262a586a10b46 0x2f60c1853d0179) (w 0x23ea59dc31f056d 0x2c2c13a4b3d87ca 0x2c2e06b8b0d04f6 0x1c02568c0df15a1)) (q (w 0x24c38b418b8316 0x145c3364b0d86da 0x1aaa336c5290ebe 0x137c41c4985930a) (w 0x15ec184887489bf 0x223c38048398a7a 0x21e40d681b50a82 0x8d443c487584ee))) (q (q (w 0x94c06987fb04f2 0x167411d87f28ff7 0x223e57486148fe7 0x2cfe0f2870f0c09) (w 0x157413984910499 0x208e04988229683 0x1392533c4c514cd 0x6f442384bb0d8e)) (q (w 0x2c6e58d844c8d8f 0x47c2278acb1395 0x1aac5334b43839e 0x2b2a533c847047a) (w 0x93458c444f889e 0x241e48381b69633 0x15044ab84bb02a9 0x5525a2c4910a0a)))))) (q (q (q (q (q (w 0x148451c4b478922 0x13fc4eb88009473 0x117c2cc848909fa 0x2cb60808b2c93af) (w 0x1dfa4acc45312b1 0x14144e9477f8996 0x2b440ef4b498ab6 0x45653f81149697)) (q (w 0x1dda3bfc8390efd 0x1d620b5c49502d6 0xa5c57b4777809a 0x29e62528a7894ff) (w 0x4ea5a6c0dd03bd 0x145449b4b4f809a 0x29ae1c18a6a926f 0x23e23e1c5970f85))) (q (q (w 0xe1452a48f98a42 0x2d1622c8b4494ab 0x2f20bcc10d02f1 0x9414540bd8b16) (w 0xd5c16f852f084e 0xecc2ad83890a02 0xa2e2cd87ab09fa 0x270a3d5c5a31615)) (q (w 0xbec22349c38a26 0x2d4602885ba9617 0x28fe18c8051147d 0x157c2b18541168d) (w 0x2d4e1208a4e968f 0x2d5627e85090419 0x28fe1598a3f0569 0x1f1a30cc6190969)))) (q (q (q (w 0x130c3b04237846e 0x1b723b0c41508aa 0x2cb42b946dd8a22 0x29a61e1872d14d2) (w 0x2cb61d683d3080d 0x275620a89d512b1 0x128410682410ae5 0x24c22683370a16)) (q (w 0x1484396836d051a 0x224c0aa4b578786 0x14142af47378e6e 0x2cfe0708b3e9127) (w 0xb0a2cdc59b0f3d 0x2d661d7879f876e 0x20e23afc59d0ebd 0xf0c4fa4b5b84aa))) (q (q (w 0x2b9c32249f58776 0x18825aec3bb0786 0x2d863fd8b5f81a2 0x1c025b1ca670d9d) (w 0x1b0a380c277035a 0xff235dc53d0d76 0x70c10648e591ca 0x211c0f08acb0246)) (q (w 0x2d962908223047a 0x12545b3c12302a9 0x1814120863b041a 0x14c42a084710ae2) (w 0x18c42af85630a12 0x134455f4b698a42 0x1cbc31f4abf88e2 0x19145b485a116d7))))) (q (q (q (q (w 0x2d741fd839b16c6 0x2b4a5b6c63316ca 0x33c068862104a6 0x2dbe1cd8a8895a7) (w 0x2b4c31f8b5d16d2 0x2d6c5ac4ad396ca 0x2b4c32286cf16d3 0x18fa569cb650a42)) (q (w 0x162c32285a116de 0x2afc05c83f696e3 0x2afe070860503ca 0x176a540ca810131) (w 0xaec0e38779030a 0xe7c1d281e11446 0xc7454482f90172 0x19145b88ae9157e))) (q (q (w 0x2b4c2d0858b0c7e 0x152c0498b6516da 0x18d45ae86310c66 0x1ab456b8a6c8ef3) (w 0xba45b186450dc6 0xfec51483fd0736 0x1752536c36d0676 0x1ab456b818510b6)) (q (w 0x2d842c586450dc6 0x78406e80df14da 0xdb41b886bd03c6 0x18c431a8b5d0ef2) (w 0xa1c21947798c66 0x62c13d4a6d8926 0x2be4204418b84ea 0x131c228830305f6)))) (q (q (q (w 0x124c0aa82c30246 0x14fc302863b092a 0x224c2af84710a82 0x148431886330ffa) (w 0xc0e31c83b30b46 0x5d427c8845111d 0x2d9442381e10126 0x18c431a83030446)) (q (w 0x6ca181c7790c66 0x187a0d9c11f166a 0x1de622e894b0086 0x1df2422c59d1639) (w 0x90425083370d6e 0x2d5c27886ad0ada 0x7823bec5210786 0xc64169488f8392))) (q (q (w 0xe42169c47504fe 0x17621c8c3c70676 0x1bfa23ac2250456 0x39e07389f30506) (w 0x216c19d8a130bf1 0xf0c17c86ff86da 0x2f653380bc9297 0x2d8c45283b71679)) (q (w 0x284e339888d0a32 0x272a55fc1c703c1 0x128412084510a16 0xdc437186ad051a) (w 0x18e45ae852106da 0x2f4322811f1612 0xc0c31a811f1096 0x2be4111818a817b))))))))) (q (q (q (q (q (q (q (q (w 0x168c1d986330e42 0x1da2181c0bd07de 0x247c21384a1163e 0x150401283570ada) (w 0x224c27e85070a62 0x1c623b4c55f0ac6 0x18fc18784b908b6 0xedc54483f70586)) (q (w 0xe2c3b4839b075e 0x1c6631c83c306c2 0xfdc067839b0315 0x1fbc310831f07fa) (w 0x18e439082230786 0x1da605e86330606 0x96c5b1883916b1 0x1da432285191097))) (q (q (w 0x2a2405c872e8ed3 0x1ab45344ad38786 0xcc1b84a698786 0x1912019c09703fa) (w 0x16842c5863f15a6 0xc0c31c87210ed2 0xb0a05ec0bd0c66 0x2cb4501840d1362)) (q (w 0xc0e1d983ef15f2 0x186a0b5c16b1691 0xa1c161461b81c2 0x116c08f877c8ed3) (w 0xadc13f8b308efb 0x283c15a49b18572 0x216c17888ee941f 0x80a477c3710dc6)))) (q (q (q (w 0x17a41424ad38086 0xdb40c286ac963f 0x20f2477c8ef0dc6 0x2cb611e8235036e) (w 0x6ce22e81b30439 0xa414b8a0f06d5 0xaec2fc85bb10b6 0xf741e982c3058a)) (q (w 0x58424342c58776 0x20b44d8813d059e 0x188441a87390fd6 0x1eac31847eb8c7e) (w 0xc3c2a583290fd6 0xb644d7835c90b7 0xcec1b64a0f85aa 0x21843f54b31878e))) (q (q (w 0x152c1628409061e 0x35c31f82f90766 0x1fae58486310b46 0xcec1b58a7f06d9) (w 0x22c04487eb078e 0xb0a3f5c08703e6 0x157c16c853f10b6 0x29fe2d183b30ffa)) (q (w 0x216c199887904f1 0x8f411a8a0f049a 0xecc162840914fe 0x1752162c5a301ae) (w 0x104c23a885b948a 0x12ac2dc85b30486 0x11dc3e5857109f6 0xb141e3833b0a72))))) (q (q (q (q (w 0x71431f82f9086e 0x1fac044808b0c6a 0x191431980bd010e 0x138441d42c58c72) (w 0x14fc2af855b047a 0x167c204832d0586 0x104e1d980d7162a 0x211c0db84bb09d1)) (q (w 0x123c49d87fd0a82 0x104c1e984010586 0xecc06b8303162a 0xb1631c82c50b3e) (w 0x136c26c847d1535 0xc0e2fc8ae10632 0xf0c39780b51511 0x2f432282c50c7e))) (q (q (w 0x104e19e8a648803 0xc457888570e59 0x22c04488ef0132 0x7cc1e18087086e) (w 0xff444488d68133 0xe2c04c447d9452 0x1df431883ef06c2 0x2662678633017a)) (q (w 0x1b1c122824310b5 0x116c38c8a690446 0x123e2d081c507de 0x11c424486070c75) (w 0x12ee1af86bf04fa 0xc5c18883910bf1 0xe6c1fd83f7015e 0x168424786310976)))) (q (q (q (w 0xd841c5808b0b66 0xcc20983ef010e 0x26431a81c50786 0x191405e82c50802) (w 0x2cc39340998c66 0x9140818732817b 0x2644e18400858b 0x162c5b48b628133)) (q (w 0x162c42544018a32 0x12ee04c848f8a32 0x159a04bc0971145 0x23c40fd857106ca) (w 0x2b442dc82430a76 0x1c9a270c1c5012e 0x11c430d45678f46 0x167e49e855b0d06))) (q (q (w 0x182435fc08710c5 0x1e840f246c7967e 0x23da38cc0e10c12 0x124458c477d8bb6) (w 0x1e862af85630a82 0x1e8e044808b0b71 0x11d23e5c48912b1 0x71439347a38f46)) (q (w 0x212e28e8b5a8fd7 0x1f4242bc08b13e5 0x8ac458485b93ce 0x1dfc06087089147) (w 0x96c28e818315ce 0xb0c1d786ce8183 0x12fe25f84bd108e 0x96c25f8b3d0afd)))))) (q (q (q (q (q (w 0x114c4ea44bf924a 0x143410247098912 0x1afc303477f8a02 0x12fc11f86608d7f) (w 0x23be07681e891af 0x23ba1aac3550865 0xbdc5a0824d0a12 0x191217bc23b037a)) (q (w 0xc8c31548ef91ae 0x1c345b184688c57 0x23de24982c28e1b 0x143c1ae807d03b1) (w 0xce4353863c80fb 0x211420b80c100fa 0x23dc3b2870d05be 0x20e436186cf046a))) (q (q (w 0x25ac1f283bb0a22 0x20e43cf853d04b6 0x96c4b583e50a22 0xce648f835680fb) (w 0x1c3610281011061 0x20023cfc9c30c79 0x13c2d949258a0a 0x57412185d5034e)) (q (w 0x4e450a8097058a 0x42452d8a7b0e66 0xfe2027c0e1038a 0x240431080d1063e) (w 0x12442af824d0736 0x281c16143f9968a 0x15741d783b70a0a 0x116450083f90ac6)))) (q (q (q (w 0xf0c070804f0c7a 0x71426786450c76 0xc7c4b4404f8c62 0x18d43fd86210e72) (w 0x13e3cf804f0c62 0x13e02789d7107d 0x1224365834f0859 0x2b7429f876887f3)) (q (w 0x10a43f9479f927a 0x1572214c23b0a56 0x14245a047f390de 0x21dc0db835103d6) (w 0x8de11d8429046e 0x117c41f84ff07f1 0x1fca11bc429046e 0xd440f581f10a12))) (q (q (w 0x10a411d8877076e 0x1a0c53d868487f3 0x167a214c65b0c9a 0x181a27fc6c70a0e) (w 0x11c41ae859f84fa 0x88c2af85630a0e 0x13fe59f808709fe 0xb1437580970f45)) (q (w 0x35c0c54607838a 0x2be413c418b965a 0x8d40db823d049a 0x241c57c827a8cb7) (w 0x21c429465b8cb6 0x8c1ae47f386ba 0x6dc59140238866 0x25ea3fdc235108e))))) (q (q (q (q (w 0x219c07f483f87a2 0x21be11d81cf11b2 0x141c11d886311b9 0x211c5a348dd8dca) (w 0x25a612d89829277 0x28fa4b5c25907b5 0x285404384a510c6 0x42404b87210faa)) (q (w 0x2a1a431c295038a 0x26024c1c3bb0942 0x279c3d749c38942 0x275e53d863a93ab) (w 0x123c31e49e78c62 0x162423889e7091f 0x279e2b2854b1592 0x27ce329861b0d21))) (q (q (w 0x10642b2854b06fd 0x218c247437f8766 0x88c2a5863113b2 0xdfc56483b30dae) (w 0xf441c685650a96 0xdfe2c488f70686 0x2b8c1c6c4c912d5 0x2b2247c3b30a96)) (q (w 0x1fe06580c900fe 0x131c09282a508a1 0x28342508940854b 0x1c84043835d0a02) (w 0x1ebc12089728b13 0x1406280835c8daf 0x2712431c0790121 0x13f42cd496b8a0e)))) (q (q (q (w 0x157c213896a8b37 0x2712213c3b30ffa 0xecc3b488f7135e 0x157c213859a92d7) (w 0x231a213c3890766 0x1c9c469827f02be 0x166e20880e10ea2 0xdc24d3c327134d)) (q (w 0x6bc42349af8776 0x16e412185d8938b 0x1a9c0fb86ac93b3 0xaea500c7d10d66) (w 0xe441fb83170622 0x16cc23e80af016a 0x1c840ef80150b76 0x11f60e280330826))) (q (q (w 0x13e419d84ad0b35 0xf0c503c6a7141a 0x18c4267854b0c8a 0x291604c8650941f) (w 0x283c0ed80990c79 0xaec575859a941f 0x281c1678283078e 0x1a142148751053a)) (q (w 0x2d6434684bb05ce 0x152c507864d09fe 0xa760ed84bf099e 0x181c56b822b13b5) (w 0x714162841308fa 0x209435642e78786 0x1acc35381010126 0x19ac214c3c30fa2))))))) (q (q (q (q (q (q (w 0x26434742e785ce 0x193c34a82e708fb 0x76c25f829d0d06 0xb9e26788ee853b) (w 0x9e227fc99d1009 0x23c19c425784ae 0x1b9446e85630a0e 0x33c40243398476)) (q (w 0x13fc19c459b87f6 0x14941b086330716 0x18e414e82e70786 0xb9e1d283fe853b) (w 0xa7431d4339862e 0x88c2388566853b 0x14f4070855f0d86 0x159e11d887689ff))) (q (q (w 0x2d2a303c4bf0c89 0x71404b84130486 0xff4067807e904b 0x1fec187830105fa) (w 0x141c24487f30ed2 0x904376853f0a82 0xf0c49e85310ae2 0x21644cc42fd8c0e)) (q (w 0x8c0db827d09d2 0x122411d823d0e12 0x150428385050dda 0x15b425082fd127a) (w 0x181c1e1893d0a62 0x25c46f8ad08047 0x714209882503be 0x33c408884685fb)))) (q (q (q (w 0x128448384e88e13 0x1c2440085310ada 0x6a384c3c30912 0x1c220b7c06d02de) (w 0xe6c1fd83f7061e 0xa7430383c30046 0x8c32d829c8047 0x19241dd872e8047)) (q (w 0x1aac5b186510b12 0x193c32986570c8e 0x126c16f82230a96 0x21c280429d82e2) (w 0x19ac35587211282 0x135227fc4ff15be 0x13fc2508501863a 0x88c4f9861b0d2a))) (q (q (w 0x5c424d82df08e2 0x2b7c505865889ff 0x16263328b630cbe 0x162425085dd09ad) (w 0x19743328b630cbe 0x11c414e84ff0cc2 0x162643c8926853b 0x8d442380d10c46)) (q (w 0x162431245dd819e 0x162611a884701a2 0xa7406785dd09fe 0x5c424d82e505b2) (w 0x184069806c853b 0x1cbc4f9406d90f2 0x189227fc3c30446 0x1d7411a884700da))))) (q (q (q (q (w 0xb6423884ff0cc2 0xf0c0b8849b05ca 0x186c31d406d853a 0x33c2ee85890446) (w 0x126c16c82e500da 0x1992036c47102e2 0xa7634a86570d8e 0x112422381250551)) (q (w 0x211c328812588de 0xb661b086530f6a 0x13fc36384d10d21 0xb961e183fd0446) (w 0xb64172872f0cc1 0xa741e1856d0942 0x141428385310446 0x1b4361855b09fa))) (q (q (w 0x1fb442344ff8a4a 0xbf4363866b0b13 0x49442345dd8446 0x13fc06785dd10ba) (w 0xf0c2b684a105b2 0x14142838531053a 0x1b0c2ad8a0909fa 0x88c292836100da)) (q (w 0x111a036c0230476 0x19400d82fb08de 0x1ed4522412590f2 0x217216cc3c30ca6) (w 0xb6417284ff8132 0x141c14e83c30ada 0x1d94298853d0446 0x49431242e5857a)))) (q (q (q (w 0x217411e884701a2 0xb6417280cf0bba 0xa741e1856d0942 0x141427e82230a4a) (w 0x150429885090a0e 0x8ec15e87650a7a 0x2602036c02300da 0x6a092c2590992)) (q (w 0x188c032c87900ca 0xfdc06780d1061e 0x211c092879707f6 0xd845ac8235047a) (w 0x15fa12cc3b70736 0x8f442386ab0992 0x71c0ba8422853b 0x384393884709ee))) (q (q (w 0xa7434a86650d3e 0xf041de82230586 0xa7216cc3bb0786 0x22c54042e587da) (w 0x13e40e281c90d7a 0x1994070872703ca 0x88c16182e50d2a 0x1af400b8a8085cb)) (q (w 0x1c9c0f284f90392 0x132617e860901c2 0x8f411a8065108d 0x1984191862500cb) (w 0x19431545dd861e 0xb0c2ee84c90d22 0xfdc067830f05ca 0x8ec11182d907f6)))))) (q (q (q (q (q (w 0xe6c1d783b704b2 0x22a2032c02300da 0x34c44a406d819e 0xffc18783230c46) (w 0x126c0b4817300da 0x1b3c170839b16b2 0x2620b9c6530dce 0x14c43da865110ee)) (q (w 0x1e5c32b86530abe 0x195c5b7836102e6 0x2cfa0b9c65302e6 0x21dc33242d98d7e) (w 0x1a54238850705b2 0xb9636785630abe 0x1b9c24d825b1481 0x5a454b44c9819e))) (q (q (w 0x18ba0b4c6e70936 0x1a7c19185dd8fde 0x2f4225416982d2 0x18bc43a888d038a) (w 0x132434a866501a2 0xe6c0b483ff019e 0x2b1c0b982e5076e 0x1a443da847c817b)) (q (w 0x157c29883c30aca 0x5a416c84fe82d3 0x141c2b184710aca 0x157c29883c30ada) (w 0x18fc3ae862082d3 0x5cc43b816885b3 0x5a60118065017a 0x384163894f0cc1)))) (q (q (q (w 0xb1e3568421083e 0xb1c348831b129d 0x1574238849b02ae 0x1c44356853109de) (w 0x18fa163c3c30ae2 0xb9625d863d0946 0xfec1fb8a4b058d 0xe6c1db859b0786)) (q (w 0x2f41e1817302d2 0x1cba032c02300ca 0x2cac2e540bd8786 0x1fd425081df0112) (w 0x19242bf81c50e42 0x1b0c238872f0776 0x299c323865104b2 0x194c32b823b130a))) (q (q (w 0x5a611184190a96 0x5ba0b9c0230c7d 0x128444d42c781a6 0x16ec43f441f89aa) (w 0x1c8404b808b0112 0x21e4163447d838a 0x8d42bf8199058f 0x11f44468a130c4e)) (q (w 0x88c20f830f0646 0xeec29e8aef077a 0x1f541b48586883f 0x2614084857f0942) (w 0x152c20f89f504ca 0x11c4249823b0776 0x5cc39786450d86 0x5a6011806502d2))))) (q (q (q (q (w 0xeec132c29d0585 0x18c163429d87f6 0xa74161862f046a 0xedc1ff830f0646) (w 0x5cc0b4839b075e 0x494198816e82d3 0x18412c86c30926 0x211c068862310f2)) (q (w 0x1940118657046a 0x2892092c169019e 0x15fa0b7c721016a 0x12840bd84b516a6) (w 0xfcc30b84d509b6 0x5bc2dc83bb0782 0x37c04b87210112 0x11c411181c503be))) (q (q (w 0xc41b5416f8d86 0x5ec27c86bd0c2a 0x135426d81e115d2 0x2894018c3f5016a) (w 0x96611186c308e2 0xeec1f9888d12f1 0x5bc361847104b2 0x6c4d5833082df)) (q (w 0x2614423887900c2 0x1aec11a823b0c4a 0x5bc06886c30926 0x21e441d401b819e) (w 0x8d411e80d10c5e 0x289200dc0cf0036 0x23ec132416f8776 0x6c32283b7075e)))) (q (q (q (w 0x5cc0b480650046 0x258413b401b824a 0x188c2bf80d30942 0xffc1fd83230776) (w 0x6744e184d6824b 0xe6c5ac812500da 0x261437386cf08e2 0x135a036c6530cae)) (q (w 0x96c2bf84a113c6 0x18fc1fd83bb024b 0x1a5c0498a0482d3 0x14641f6825f038a) (w 0x261442588390cde 0x5ba12cc0cf0586 0x1b9c23881250736 0x964092c53d0abe))) (q (q (w 0x11c4011806d02d2 0x1943738493092a 0x14f42af83af0736 0x6c09288d70036) (w 0x20744a2862e824b 0x34c38041698d3e 0x11c424a824d02d2 0xc741ff41698ac6)) (q (w 0x1b434f81690736 0x1b406885dc80db 0x194011801b024a 0x1960d682568037) (w 0x2f406780d10c46 0x2daa036c653108e 0x13cc4b341258786 0xe7c57481e1090e)))))))) (q (q (q (q (q (q (q (w 0xf0c1d280b50062 0x77c06f8af68063 0x13cc27788cf03c2 0x26431e856d0dc6) (w 0x88c1e1856505ca 0x88c1e182fd0476 0x211c032862482d3 0x8ec036816901a2)) (q (w 0x8c00d8125019e 0x1ed42788b0c80cb 0x1ed427886a680db 0xf0c3978172824b) (w 0x49c4e541698036 0x15c40ce88b482df 0x157c238853109b6 0xc74544839b0ac6))) (q (q (w 0x42455441738786 0x8c0b9863e835b 0x5a406780650036 0x19608485868037) (w 0x9e200dc01b0c71 0x128c032416981a6 0x21bc0da85ae80cb 0x95e18d82e682e7)) (q (w 0x6a12cc4a11419 0x79212fc3ef0b42 0x2894132c0b9016a 0xa0c435429d81c2) (w 0xa7439742c780a2 0x152c564429d8c7e 0xb9e2098ab485cb 0x16ec17386bd0065)))) (q (q (q (w 0x8ec0b940338826 0xaec173894a82e7 0xbe416383a5073e 0xe941fb42c79512) (w 0xb1c31a42e78636 0x2f40678b5f02e6 0x18fc14e82e50c66 0x162c32240bd8c76)) (q (w 0x18c405e81738786 0x2f612f83ef0036 0xa762b681850961 0x1d6415980510509) (w 0x5cc5b542c7863a 0x5ce1f7801b04be 0x4f455c81a113a1 0x16ec028886b0032))) (q (q (w 0xaec092833d0d5a 0x253a12fc5f50b9e 0x2bd409e81f70342 0xcc028886b0032) (w 0xbe412f836d0576 0xc605c803085cb 0x10cc21a841508d9 0x4f413e847101b6)) (q (w 0x68c029881509b6 0x6c2d0863e827b 0x94c41142fd87de 0xb9412f863506da) (w 0x174c2f482c7052e 0xc41cf863d0c66 0x2a2417c812505ce 0xbf431886450786))))) (q (q (q (q (w 0x106400d854b0b16 0x6e1f78173017a 0xa5427a822106e1 0x1ab44a740318d4e) (w 0x33c13c40bd8e22 0x8862d084be82e7 0x97e05c80b50e41 0xff41fd839f10fd)) (q (w 0xb1e04580e6852f 0x11d424388a1162d 0x215c375872101c6 0xa5c2fa80330116) (w 0x28a447281c51112 0x173454885f8852f 0x1a9c01884f10676 0xa3e14786fe8063))) (q (q (w 0x2f2172c5a11349 0x55c4a740bd82ae 0xbf6120824d0d5a 0xc3c17f87910f3d) (w 0x16840de82e509ca 0x2ab2172c48908c2 0xac2d9431b812a 0x228c39080891362)) (q (w 0xc6c0fe81fb02fa 0xf041e183391492 0xae16381c5077a 0xadc15980130509) (w 0xa5450b81fc858f 0x184451182c706d2 0xf0c52485d70bd6 0xe9618e83bd0782)))) (q (q (q (w 0xfce16385eb1491 0x16fc2d8833d15d9 0xacc15b801300aa 0x1c8202ac2950fea) (w 0x141422843f58112 0x1a7425f863e883f 0xe9223ec5650a96 0xc740e2802b0672)) (q (w 0xae23e854b0e5e 0xac06880550c79 0x6c097847d063a 0x152c56481db0976) (w 0x215c31d402b8aca 0xaec31f803305ca 0x6c2a58889052e 0x19141e18a2911ca))) (q (q (w 0xbda019c1c50056 0xbf413842978b42 0x18fc16c80d30376 0x18cc11d8889052e) (w 0xf0c00d8a290066 0x18f2019c02b0c8a 0xf0c0ed80991402 0x93216cc02b0c8a)) (q (w 0x6ec1388241017a 0xa5c31f8b5f05ce 0x6c16c86330476 0x19141e18033019e) (w 0x884060402b8056 0xce00d84010b16 0xc2036c06d0c7d 0x76c04c863d1452)))))) (q (q (q (q (q (w 0x4bc019864516ba 0xc601586350036 0x47410180930d65 0x217c046863d0016) (w 0x18cc46a8b43089e 0xac31a801b16ba 0x18f43f8806c8037 0x76c0188099019e)) (q (w 0x2d7401986450036 0x110200dc02b0c6a 0x12ec31e402b851a 0x8c1d9818a8063) (w 0x282c31d40238b42 0x18c431a80338c7a 0x26600d863880db 0x103c18788a702d5))) (q (q (w 0x2a0c31d40bd8812 0xc44f386450c7e 0xdfa060c0990046 0x2be405e416b891e) (w 0x49425183bb0876 0xecc00d863f0c8a 0x11b4060803102d6 0x168c04c85250046)) (q (w 0xecc2b340bd8132 0x90406440c18132 0x19c2b783bb01ae 0x1be439b84a3024a) (w 0x19e1d986570586 0x20d412080d904ed 0x128c414856f033a 0x23405680670db6)))) (q (q (q (w 0x10ac24984950c7e 0x14c436c854b0182 0x1ff4238853f0a82 0x2f41d989a90476) (w 0x168c31e80230132 0x8e04c87ab0132 0x1102033c8910c05 0xdc205ec7af03ee)) (q (w 0x12ec01140c1851e 0x62e15282c282d7 0x5ac110c3b31579 0x2be40b2428f8132) (w 0xa3c0b580990036 0xecc11d842a8037 0x168c00d809902d6 0x62c005428f8132))) (q (q (w 0x14fc249849502aa 0x26a42b184fd0a82 0x23404785a30476 0x5ac1d98415051e) (w 0x6e011801b0132 0x1a6434d86890249 0x16742d0854b0d42 0xce01986308047)) (q (w 0x137204cc01b0c81 0x1f42888565111a 0xcc00d80230132 0x5ae1e1812480fb) (w 0x11a410e866f0ce6 0x6c0118099009e 0x62e31c807d0066 0x1a1402784690cd9))))) (q (q (q (q (w 0x8c03e818b0d32 0xce31980330036 0x1902027c16b0c7d 0xcc03ec01b0516) (w 0xcc11b80988067 0x11a410e806c8067 0x6c01180330132 0xc7c06883fc8047)) (q (w 0x1b625d80228067 0x62e2cc82370975 0x62c2ce83f90975 0x15c2011c0230132) (w 0x28ea04cc53b0486 0x98a0c5c45d166a 0x29dc1014237811e 0xd041c18376851f))) (q (q (w 0xa9625c8848852f 0x17e2083c103020d 0xaa216cc5b30742 0x82425c83730f92) (w 0x1f12172c449089a 0x205c41e42f7821a 0xcca17ec8510fbe 0x101415f82c10c02)) (q (w 0x3561d6840701aa 0x124415fc23d0ac5 0xf3c1c180d48667 0xf4457743718b46) (w 0xdc61b8863686ff 0x2cda1d2c19d1041 0x1f41b843ad8f2a 0x1b40c1880480fb)))) (q (q (q (w 0xdc62d1818300db 0x8ec07c8acb04e9 0xc041d643f991b2 0x1a8c09283bb0812) (w 0x280c1c486990d36 0x8f447b8acb1096 0xecc49e855f0ab6 0xdc41fc84bb0036)) (q (w 0x1622092c5a300fa 0xc062d1850909fa 0x1c0413b83a50c59 0x1a64351869b1596) (w 0x158c21389bf092a 0x14f400d83b30602 0x4942d183f90976 0x1b62d1818300da))) (q (q (w 0xfbc00d828b0da1 0x13f43fc406d80da 0x241c0e085b5040a 0x168c07c8acb04e6) (w 0x218446c81cf0476 0x247c3fe41258442 0x284566823d1442 0x75c00385a30a46)) (q (w 0x210a003c06d0c6e 0xd041c18a6b0122 0x49403680070c6e 0xf541a489ac800f) (w 0xd041c18a6b12d6 0x168c03e86370a46 0x1e584806d000e 0x1142036c30509d1))))))) (q (q (q (q (q (q (w 0xb0a03ec41516ce 0xf3c06a412585f6 0x60e11888b081ab 0x8861e284a90ae5) (w 0x2732156c3730559 0x932180c4c30542 0x94c3704349847a 0x5440a981c086e3)) (q (w 0x2b640228a4c82a7 0xe961168b4c808b 0xeb607d880b0f05 0x4f21fcc39d0575) (w 0x115421843218642 0x17f40cb8a388803 0x295a213c14f0246 0xe9c45d85550a6a))) (q (q (w 0x113e53c84d48857 0x110223ec5a70de9 0xdaa243c29510b6 0xb221c7c33b071e) (w 0x134c16342c9859a 0xbbc378448f88e6 0x43c14c84408937 0x1ae402e87ae821f)) (q (w 0x16dc0d2405d8946 0x12d612188f08963 0x101a25fc39d1235 0xeac20344c985ae) (w 0x165c06b89a289a7 0x29c129820c89bb 0x65426644ff8a46 0x7aa0cac44d088e)))) (q (q (q (w 0xd5a2adc1cf0ede 0x59c13a45638706 0x92a0b3c57f04f2 0x92e3ce822d01ca) (w 0x8a41188b290de1 0x11ba2b3c3a90742 0x15ce2288447023e 0x161e18e83bd07ed)) (q (w 0x98a2c4c4f106dd 0xd1410f4263839e 0x8c42a9459b8b7a 0x1f922d7c5db14ae) (w 0x14cc4098a430ace 0x1cac393456788e6 0xa9615082a48b63 0x16d628b85a712b5))) (q (q (w 0x117c2dbc48b0859 0x16fe1f189bc8b7b 0x4922eec09f1245 0x101c20583ab0762) (w 0x111c1848376824b 0x28445643098a3e 0x147c15087bc8817 0x185e1d889fc8c0f)) (q (w 0x1b0230dc39b11c1 0x105430e46238482 0x169422f852e8c4b 0x100620a84008c4f) (w 0x1d52315c3e30ed1 0x2341ac462d8b4e 0x8ec4d9462f868a 0x19262c984ea8c8f))))) (q (q (q (q (w 0x29440ce874f04f5 0xb0a13dc53308e6 0xb0a194c32f0652 0x261441c432f8762) (w 0x109c3e68a388ca3 0x27c005442786e6 0x17762ee89208ca7 0xb0a048c0050121)) (q (w 0xf3c1938657865a 0xcba203c407081a 0x101c1d584070fc6 0xe1e1c3858e880f) (w 0x2a22206c383080d 0x72c0834659874e 0x169c22f85268cb7 0x19762d389548a4f))) (q (q (w 0x22120d0c1a109b5 0x211c483465f8a2e 0x147c15241af835e 0xd1c4da82aa854b) (w 0x29c2918380868f 0x19961a785608cc3 0x19ae56c80450551 0xb1a336c59512f5)) (q (w 0xf3c52a46858bd6 0x233c49546898582 0x6be2d081ae8d23 0x19462c5851b0ca1) (w 0x80628682010701 0x15c2152c4530549 0xbc4159429d853a 0xbc61e283110ada)))) (q (q (q (w 0xacc15c802d053d 0xf1418883f6853f 0x75c05082088623 0x168449d46978a46) (w 0x1a6e1dd88068d33 0x263c4bb80790015 0x1a7e558856e8d3b 0x24230bc5ab0c2d)) (q (w 0x2ac04240918012 0x96c4fd8582810b 0x1a8614488e08157 0x1cd2351c5950d49) (w 0x14f42be8215032e 0x9434e8912842b 0x266a34ec341070a 0x142410246a5814a))) (q (q (w 0x28fa356c51d0b06 0x83235dc33b067a 0x48c3e986bd832e 0x28415446bf8a42) (w 0x85c04685fe8d87 0x105429083450a1e 0x2340f74345839e 0x3e421781710bff)) (q (w 0x73c20a812302aa 0x1e410446c7868a 0x1e629086c7039e 0x3e4217817103dd) (w 0x55436186be82e3 0x1124182807902e2 0x241a286c70c3a 0x260e784150a42)))))) (q (q (q (q (q (w 0xd0c3b485b70585 0x10c106821b0a1e 0x5540e784450552 0x148420a88f912a2) (w 0x3ec00540798972 0x1e0c005421b824e 0x86e093821b068b 0x10540048079089a)) (q (w 0x3ec1a240798a42 0x86c22440fb8016 0x86e2908009082a 0x3e40b8834d0861) (w 0x1f342bb825d0a1e 0x187402186bf041a 0x73c20a80fb024e 0x1e410d85210012))) (q (q (w 0x2407d40798436 0xa9c4134009882a 0x1e400480fb8a42 0x94c4e54009882a) (w 0x260048443039e 0x55403e81230d79 0x1dd400481cf0a42 0x148404681cf0b36)) (q (w 0x133203cc09d082a 0x1d9a03ec5490582 0x5c6565876f01f2 0x14840938451032e) (w 0x73c0b78009082a 0x2c04782628013 0x2062004c0790012 0x3e456a40798152)))) (q (q (q (w 0x8363b4842c82df 0x1da410684970801 0x1c0a10dc455082a 0x63403f426383aa) (w 0xafa03fc1530382 0x13e442a41538932 0x7ec58181fc831b 0x13bc4c485828383)) (q (w 0xa0459242bf8a62 0x176416485b91026 0x7e2140c4af0f9e 0xd940e588b70872) (w 0x220c03383c70502 0x19e3fa82950d52 0x104c353833b0501 0x1fd403382430ad6))) (q (q (w 0xb2c4f24067852a 0x1f72140c2c91026 0x25a2165c6a9030a 0x165c1c643458b2a) (w 0xe3628b8942869b 0xeb2156c0430559 0x150c1bf43ad811e 0xdc6053837086ff)) (q (w 0xc220b8c25102e1 0x16ac17e42518542 0xc26290857285fb 0xc82172c52105c9) (w 0x150c41f4321825e 0x11c453e44138b26 0x1d5c0c484488873 0x13ea0c4c5190a0a))))) (q (q (q (q (w 0x5843a4444395b6 0x16ba228c22d14fa 0x81224bc2bb0a66 0x232c09b44999596) (w 0x1344176877c8ae7 0x1f741fb87cf030a 0x83c0fd45778d52 0xf5c4c542118422)) (q (w 0x13243f0459b8a36 0xbbc55b44c987b2 0xbb417587dc85df 0x754246815485d7) (w 0x61422042ed8a16 0xf4c269417d82fa 0x1106262875687a7 0x1ac20cac2a90329))) (q (q (w 0x47c172448d8212 0x150c1f2857c85cb 0x16be06f85ba89a7 0x16de3a487a30dd5) (w 0x1c92275c59509d5 0xe741c883fb0162 0xf0c16540b18786 0xfdc41584d88723)) (q (w 0x16ee29887c287f7 0x226230ec78503f5 0x12844f846b189ee 0xdcc49646bd92ae) (w 0x62e2b281f30316 0x132e26587570b05 0xdfa35fc035161d 0x11142c1437f8b2e)))) (q (q (q (w 0x23fc1fb44458702 0x11ec0d046c38746 0x1b1e1a2866a8343 0x295a367c0690349) (w 0xf041fb46d1877e 0xdc0964315862a 0x13640ae84b0825b 0xc1c01f44b189aa)) (q (w 0x6bc3e381b6807f 0x21da183c1bd0476 0x40c2b946d98dda 0x1b6e3ec86328ae7) (w 0x18ca370c76f0c65 0xb343b1423b8476 0x72c1218212859b 0x114c4a842138a76))) (q (q (w 0x6d413b453b882a 0x150c2be46e38472 0x63404b46e78a32 0x63610b8154812f) (w 0x5a210bc1cd0cb5 0x16a43e0416990f2 0x1bd606d880e8cb7 0x12bc0868179030d)) (q (w 0x61a37fc24502fe 0x89c45c41879142 0x16c61cd85b08e07 0xe6c2a7859f06bd) (w 0x107e20f858286bf 0x29f22cfc3e90cc1 0x24243194709845e 0x178e2f182468e57)))))))))) (q (q (q (q (q (w 0x8b453e816103c9 0x204c361857682c3 0x1c9411882290162 0x1c92058c3a70a66) (w 0x19e22bbc6a910f6 0x17442f146798036 0x1332361c6a90bc7 0x1002266c5a70b22)) (q (w 0x3f422a8415164e 0x1d3e4f886728e6f 0x19a23aec4550ebd 0x1af23b1c7e90712) (w 0x199a35ec455082a 0x11544f04765870a 0x1fa41c286670e9e 0x255c250875d0ce2))) (q (q (w 0x1d3e22a84150ec6 0x115447c82ed05c9 0x2b4c4af42e5882a 0x1de40d942ed824e) (w 0x1d8410d82c28367 0x144c3cc807d0a86 0x1cdc0a8814f082a 0x12744e9407d8012)) (q (w 0xcc617f83308437 0x24b40d9818b084d 0x115420a811f1456 0xb961728a2a8317) (w 0x257c3a2807d0015 0x105426687cd057a 0x258c2c8859d08aa 0x1ee417682a880fb)))) (q (q (q (w 0x1f409184c7032e 0x65203ec7e9070a 0x5b407e82bd000a 0x144c4ae84010e7a) (w 0x1e6207ec455082a 0x2c16081510a92 0xa2409382a90436 0x3f42248447050e)) (q (w 0x115420a851300fa 0x16442ce85b50012 0x1d3c22a878712c6 0x3f61e886e680fb) (w 0x1d3c03e82e50315 0x187c1b981b280fb 0x15d410281238a16 0x27fc08f85131666))) (q (q (w 0x80a0b6c45d043a 0x47c28982050246 0x9a2091c45d13fe 0x117410e811f0a26) (w 0x231435f81448317 0x142c4e3811f0316 0x48c0cb87cd0c3e 0x2c3a091c45d02da)) (q (w 0x117408f818b118a 0x48c3838a390086 0xfda091c45d023e 0x164458e416d874e) (w 0x19cc1e1816c8317 0x117433885290b22 0x19a4337831d0a26 0x211409187650246))))) (q (q (q (q (w 0x10dc51841238712 0xd7a091c12308ba 0x3844348605010e 0x65616d833082db) (w 0xe020cbc5b10e31 0xdf20d9c2a107d2 0x94c101850d0e3a 0xe1405385130cbe)) (q (w 0x9843b7421b8c6a 0x219210ec1cf0ee6 0x8c3218269845e 0x94c05142db8c6e) (w 0x48c10d82da8147 0x1f431d863f00fa 0xb96011864a85b7 0x195411784731439))) (q (q (w 0x193c31f821b05ca 0x86e091807d05b6 0x23400581270145 0x73c10e88710147) (w 0x48c03e821b0c66 0x87405141278c6a 0x28e0e782610ab6 0x28c31982690c99)) (q (w 0x1a0c31f81230c6a 0x1f63db807d024e 0x12ec33a86c910e5 0x18d4051807d0d16) (w 0x1f632e87b7024e 0x28e25c82a1066d 0xd5a091c1d30bfd 0x18fa093c341070a)))) (q (q (q (w 0x169c32286430cb2 0x18dc58e818b108a 0xe2431c845d0f0e 0x36c211418b936e) (w 0x8763db86388437 0x85e0fd821703fd 0x28ca130c4c307b5 0x2bfc3d8415f82be)) (q (w 0x1af410e42698f66 0xb964f0864485b7 0x1d7c321845505b6 0x1ca432142db88aa) (w 0x38403e81c50046 0x18c416d863b0c66 0x59c4b7407d8316 0x9a441a84da82cf))) (q (q (w 0xbb631f8473063a 0xcc631f831d0e85 0xbb6198859105d9 0xe9c176878f0c89) (w 0x1f432e863f063a 0xb6c31d80230c86 0x1f610e818b0c62 0xe9c38988130c89)) (q (w 0x87431f8a2d08e6 0x24c4c3418b80fa 0x1494517852a843b 0x190c2ce807d0a26) (w 0x18b8316 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25994192765705135744663556),(3,16980385975),(4,127008962437301),(13,16979533911),(14,846776246754943110),(17,139103523110999),(18,120960776290437),(21,109408789782566),(24,139100301344855),(25,6510329873),(31,15436669071),(34,1148550411634647175),(35,7305658333200229924999),(39,1080933736470290519),(42,3800421136335905292304),(46,453136229485999194528797089862),(50,4685981958108659130390),(51,38388006958739093010702380),(54,77380144848943670346965168),(60,1040449723704950919),(62,16711999575),(63,4868328016147311339566398491066512),(65,100067639189659),(66,986406527840714899),(72,12080816263),(75,47832447131655),(76,69825297080375),(81,8892375605649576943782),(85,77078245480477026371338320),(88,572025878663118935),(94,4058747614811174461495),(96,4169419075903608242180),(106,9445872500154771898583),(115,55528894136325),(125,8560329705974398378119),(126,9445881510652964200638),(131,17531453724441157293981700),(135,60480052191239),(136,17531416839961858464342022),(138,30829600855720029130375172),(145,103366241058963),(146,9445746397715736617120),(147,136903963369668),(150,1035927981531652233),(158,614090803484090946724596883473),(166,220455974060076),(169,1153060607593390253),(175,267425577478554614063455223854),(176,572025875709927444),(178,1139534412930949280),(179,9445881520548367286432),(180,140750240563345),(181,572019281996030039),(182,65286606431652692009328681),(183,9335083949869669720237),(184,125906900672693),(185,140750240481313),(188,56628540219439),(190,56629546967087),(191,30239925592079),(193,567522276753776686),(195,38387453335714109019439118),(196,77078282337941882249027756),(197,136905305677925),(198,138001394286764),(199,1144046262788145329),(202,1080995317242536077),(203,7969556445325311778857),(204,131957436235919),(208,563012081197359145),(211,4132331908230449299472),(214,4685981958111276490793),(215,139104396026033),(217,9076838533990616522902),(219,16174760113),(220,77380587593332631719485585),(224,88859811125191751070040070),(256,74357129229051205103542439),(257,104465886920854),(261,1107989974220185750),(262,8707908163813708087502),(264,33539064520726),(265,571990141984759834),(266,9445881522749001416924),(267,2287643987311497232388),(268,119859586490514),(269,408554368845263309126966394926),(270,9076770979996205965335),(271,1108009767241474203),(272,572019281593229374),(283,125906229543045),(285,16980090932),(287,17114833077),(292,567488191557648428),(293,563012082606710829),(294,1564844),(296,70126220951342823417462991),(299,62128917159968),(300,131398552559703),(302,140200551833772),(303,51130982113313),(304,9445881510652964102334),(305,860288146155643045),(306,51130847756321),(308,1153061704487403665),(317,77377155985465733974646885),(320,69827377602630),(325,16980582625),(327,8486430124843791212694),(331,1108009218291196102),(334,110621398517234025747955790),(335,12027736550504988786756),(338,1085494519158989007),(342,126458401448087),(349,224306412503116),(351,77078097798420454123036742),(354,571987392802971689),(355,1459221260218761286),(356,6241755206),(357,69827377741871),(358,68727664648261),(361,508962289404715020),(364,37782363308677425270931460),(366,1153060606586691772),(370,16712007806),(371,62128917299277),(373,69827377635407),(375,69827377619015),(376,572024229395554372),(377,38387453479846891496267846),(379,495452590638030895),(380,69826572378191),(382,132506252124320),(384,9408884439714182652111),(385,119688342123799251673104425),(387,139104395632817),(388,614090803816416130059610931383),(389,563000534513369133),(392,69825498677327),(394,508960090381541455),(397,1787976884513071108),(400,9150666050372171538449),(402,33853465129440271045066768),(404,123709689569425),(407,123709890969806),(409,1153060609002799277),(410,131956429430928),(412,6510190624),(415,1824007332880343058),(418,17114734799),(419,631423777459952433327488295118),(420,16980107453),(422,140202833731759),(426,584376917884796147473245946020),(429,118761350340756),(440,14429905074),(442,14966907031),(444,999917878962077846),(447,140202833830071),(451,140204444491991),(454,139104932790455),(455,51133398310982),(456,572025878663061551),(457,454892702778335252),(459,139105066508434),(466,562979093835259945),(470,127558718234757),(474,77380587521266241387331744),(485,4649011904371877331020),(486,4649007398023202455628),(489,1153045214363582624),(505,30226724586605827746005062),(506,32989040254995),(508,15053106167432971141196),(509,5172633493306766826251792895574064),(515,9445818456959042117792),(517,118209782145156),(518,1153054010859249824),(521,1148550411634614491),(525,37782953708079925550268453),(527,631423777755140872551546732710),(532,824228557710172247),(533,37783101318063511000547374),(540,130300651741244),(541,60480052543575),(544,1148555909729673388),(545,302088200883787143912926838834),(546,42374213577181429352227435052864430230),(549,454893802491289620),(551,279807093676060184251115978796),(552,572025875844210733),(565,1117020816129425449),(570,222105442885678),(571,69826371084375),(574,136905372663991),(579,9445881488104787468326),(582,463909248217456662),(583,97927603583770076916531249),(587,314474553079719074496963362862),(588,1107986125593870502),(589,28715308972093318854197292),(591,633901471333153050184327233708),(600,34156213048129349400985616),(602,69826370822199),(607,68726725288027),(612,9445746394417134674080),(613,5172623587974540044265836049186988),(617,1153061708849963198),(622,140202833838288),(623,1148553161084838065),(624,21103786592985056144139077716493352964),(625,9445818464106941382829),(629,9408924972660920287408),(639,118209782366374),(640,62129789829217),(659,1121531563320582360),(669,1085494519158710445),(675,9076816018191838306482),(678,8117513251720191443078),(689,1013430876867543236),(691,69827377897573),(692,4685914399718014181426),(697,247725470450524196),(699,6493974559713519190108),(703,1153061708313116862),(704,1121500773102297223),(707,508960090381574231),(708,67625804152854),(711,140204444491992),(717,9408852906269715611783),(719,968389382498730167),(726,213856219611140),(727,15089675365617135403014),(729,218254266122244),(730,136905372770487),(731,247727119650816006),(732,222652312633348),(733,140204243165307),(734,9187564042126802657476),(735,1108005919353659542),(736,387322213545590788),(737,3252503),(738,508950742452011053),(740,3252517),(741,247606143699950350403966746630),(742,3252519),(744,216057927548972),(745,213861052039244),(746,217707194990636),(747,216060075294796),(748,222105241501740),(749,224854020571180),(750,1040453574210543748),(753,283758665985802284),(757,3252549),(758,3318085),(759,3187015),(760,3252551),(761,3318087),(762,222657145061452),(763,218259904036963),(764,217709342736460),(765,224307217989731),(766,1040435979809554582),(768,1153060609002791128),(769,56630687973398),(771,8523409190731657134287),(772,454900949786730537),(773,18135842856281024290144260),(778,18135842856281025699545094),(779,1085491219751608480),(780,38085258954455229361668140),(781,118210654535773),(782,391851654649405462),(785,105007051874326),(786,8560329707622524969126),(787,1121528813736173784),(789,1031446924644434117),(790,136905372795095),(791,120960776052883),(803,1080994216388567221),(804,77077913376038260135559344),(808,1148557008570081487),(809,118207634522244),(811,1085491219885859022),(813,16711950519),(816,999917328870719671),(817,6678387956154769383516),(818,9335178530960812056764),(821,9408924972111030304974),(822,1148555360108077278),(828,1139537163924217958),(834,1787984033016807494),(836,1121522766153736407),(840,463924641380319239),(843,118209782268051),(844,139104395952302),(845,1004372544281518183),(846,136904097628375),(847,4686022494356817854511),(848,1031445275376517253),(849,1148550411634589886),(850,9076798001593970188423),(851,56631157776466),(852,69827377741886),(853,17114325164),(854,9408911456361728368806),(855,9408812373322977894598),(856,463909248217538601),(857,56631157776406),(858,21103522817663573781386730943262277636),(859,1071984270166614182),(860,572025879736934462),(861,279800746077583395805943111686),(864,34088551882774),(865,38388006882153158119112748),(866,1148557009912430812),(867,1148550411634647254),(869,1139547611097506012),(870,60480052568134),(871,91880170278820815613206537),(872,2576175538829759720132764454305838),(873,140200014823574),(874,67626274054214),(875,633902377325933420680353144854),(876,77380587593326033307607208),(877,140203907088436),(878,1148557009912398040),(879,140200014946439),(880,12685000756),(881,9445588749185904279697),(882,1153060609606779061),(883,9445881510652762874046),(884,131406002446473),(885,30240126828564),(886,9445872508951536042172),(887,1153060608666992819),(888,3320765255823988736044),(889,140754200305879),(890,90719708962869),(891,12617949331),(892,12147925126),(893,1148522370866495638),(894,140202833264782),(895,572013781216280623),(896,77380587498733948458238097),(897,68725651234869),(898,9445872508950931939516),(900,69827377856565),(901,125352715100269),(902,74355948493304299130757207),(903,1153060607592603709),(904,69825498669118),(905,17114800344),(906,140204712927420),(907,6752183940748373975134),(909,68727664812085),(911,563012082607030332),(912,32989040254996),(913,1108009218291196054),(914,69827377725500),(915,454896551270432809),(917,77380587633869974691758132),(918,572010484829143110),(919,62128917299232),(920,1139547611433074904),(921,34088551882790),(922,9445881522749001547998),(924,9664012297),(925,31131979875570177766735876),(927,454892702644117542),(928,68725986951200),(929,88519075438672),(931,563012082606932016),(932,32989040255012),(933,178676679950412),(934,563012082606768164),(936,463926291520200745),(937,563000534983155748),(938,140754200363223),(939,140204578291884),(940,62128917102600),(941,30240126844950),(948,125908712800453),(949,62128917102660),(950,495452588020785190),(952,8560320698774472466596),(954,99517749108884),(955,508960088904769543),(957,104465417109565),(958,33854018585804027250196524),(959,116011228913830),(960,118761349423125),(961,1044961022799282309),(963,16712007895),(964,8117535747723531919430),(965,563000534983155732),(966,68723168157716),(968,121502545084448),(969,69827377766453),(973,563017031214735452),(974,563017031214342189),(976,9445872508950931800224),(977,274748717414916102),(978,118761685811348),(979,1148518522240204950),(980,9445818464106941358256),(982,60480052420678),(983,495452589698629654),(989,16711950551),(991,1108004270018969750),(993,140204511772897),(997,1139543212379906212),(999,38387490413869084560539692),(1000,56631157776422),(1002,495452588557656105),(1003,4685981958109665878057),(1005,67627347927110),(1006,69827377872990),(1007,140753663131808),(1011,69822476669742844266422359),(1013,454896551404675113),(1015,17181409425),(1018,56630687752199),(1019,609133602644441497256705409062),(1022,1153060608667295932),(1023,140200014921894),(1024,9445872513900143747260),(1025,9076843046387410083975),(1027,572025879736934494),(1028,124807187701924),(1030,77380661420849018577494191),(1033,69827377856604),(1037,1085491217536819360),(1039,60480052453414),(1046,62129655119889),(1047,283753167957860360),(1048,56631627538470),(1049,76472675504764283819761758),(1050,131951059410985),(1051,140200014946454),(1056,16107307089),(1057,1139534415280095380),(1059,16980091054),(1062,69827377872958),(1063,1148553161084747948),(1065,633901773564567414845756317716),(1067,55528894382085),(1073,98966181159044),(1074,4612194980714644938793),(1075,103366241173637),(1077,62128917086216),(1078,508960090381459488),(1081,17181909207),(1084,12483698833),(1086,4685981958111746252841),(1088,495452590638030889),(1091,14429905077),(1092,69825498669088),(1093,633902378470248625024578281678),(1095,32988905766931),(1097,1153060608063275196),(1099,17114833111),(1100,463924642386993193),(1102,139103053660364),(1103,572019281996062790),(1106,1148557009710989502),(1109,4686036006804967432272),(1111,572025879736918076),(1112,567488191758975020),(1113,120960776290325),(1117,8389361723),(1118,9408965508355497582782),(1119,508963389318750249),(1120,69827176046639),(1121,69825296998447),(1123,37480832969667857997201452),(1124,30239858483222),(1126,68725651152941),(1128,56631627227183),(1129,59380540940324),(1133,55531578957860),(1136,120960709066900),(1137,120960708673605),(1139,68726255132717),(1140,4685981960860659916841),(1141,968378385771700374),(1142,62129655373895),(1145,1085494518219399313),(1146,33853944789827131569438764),(1147,1139541013222342862),(1148,8892375605650314944687),(1150,1108007568553853078),(1152,1153054008510218385),(1153,571989591960469526),(1154,138553499295951),(1157,68725987065888),(1158,1824027674583752780),(1159,1783495277937418316),(1160,53332622827552),(1161,136903963369620),(1162,140202162446514),(1163,122602056712224),(1164,138000857333908),(1166,633902378359595187678180262094),(1170,9445872508951536099516),(1172,6375989316),(1175,131407076188294),(1176,123709890871500),(1177,15101305038),(1178,1013428677508710596),(1179,139104932864215),(1180,563012083211083824),(1182,9445872513900143747292),(1183,140203907670193),(1185,139104933036248),(1187,508960090381090833),(1188,74357424381469331744276614),(1190,9335178527112722612397),(1193,572025879736918108),(1196,1085497268072390820),(1202,16980582615),(1206,104466222629009),(1207,140204511797470),(1208,17114800353),(1209,1153061707239112815),(1210,9224480049372071608498),(1213,9445881521099398504670),(1214,9445881516150522241214),(1215,1153061708313141438),(1217,131406605639767),(1219,9076770979996205965462),(1221,9076798002144061571207),(1222,999917878962151559),(1223,136904097587335),(1224,5152341178370962201361577613508743),(1225,9076838537839242788999),(1226,9335137996365948010660),(1227,119859250946183),(1231,114905475432540),(1232,1130525566757953671),(1235,9445818456959042052256),(1239,122601385541654),(1241,1135039063399170237),(1244,1787976332609732614),(1245,609136020754362200886062203014),(1248,7932955736241568268438),(1250,139104395698353),(1252,140202632208508),(1253,1040435979809603750),(1255,2535603286540910613948541442342918),(1256,38386715538020300621275180),(1258,633902376145341804362129260566),(1259,1026880095581020201),(1260,314455812589494558115252715524),(1262,563017031214538822),(1263,391858251249369095),(1264,17114800360),(1268,1148554810687889640),(1269,9261373532570748764310),(1270,631423777755100336306609701014),(1271,17114800343),(1272,572025879535558743),(1275,140202833797270),(1276,631425591254555267487008948396),(1281,9445746396616225054880),(1282,463901001544704022),(1285,463926292795285545),(1288,8117233976859939176518),(1290,47832447107091),(1292,53332488618001),(1293,8389402641),(1294,68726725287996),(1295,62127776063527),(1296,139103322169540),(1298,62128917299292),(1299,38386900045993434027507756),(1302,16711884886),(1306,279805279438555332391464910852),(1307,56631425810439),(1310,62129789739056),(1312,1153051809486839968),(1313,572024230469533775),(1315,74357498236005668642668679),(1318,1148550411634647206),(1319,463904850171043881),(1321,463901001410486280),(1322,1121522765952377038),(1323,37783101318059662709833774),(1324,463901001746030614),(1325,3800484172986658979881),(1326,508967237542346769),(1327,56630687957060),(1328,9445881521099398504638),(1329,851250156950921317),(1333,139103322169477),(1334,1139536614974398628),(1335,572013783833829438),(1336,463922444504588329),(1337,30225285519868054475153412),(1338,135802303979684),(1339,126457663250599),(1341,486445391383273513),(1342,69827377856572),(1346,495452589698506793),(1347,60480052510807),(1349,76170591758970140002713796),(1350,1013431976379072662),(1351,68723436593188),(1352,572024229798355023),(1353,69825901322327),(1354,68726725271643),(1355,140754602655920),(1356,68726724976693),(1358,15101255863),(1359,27203708975711765798461486),(1360,62129789599789),(1361,563017031214809165),(1362,140754603065569),(1363,67627347927078),(1364,572019281996005414),(1365,508950742586228783),(1367,2287643992259836583973),(1368,56631426015279),(1369,62128782958640),(1373,123314603001751481291939888),(1375,32989308690452),(1376,68726724984891),(1377,1819484489450373164),(1378,1031427681043259561),(1380,8456732724),(1381,12819292332),(1382,1107986125593870486),(1383,490917101146767368),(1384,314454301432251563378183651334),(1392,1783487578738401321),(1394,68726725247027),(1395,140204712902839),(1396,29140078370836),(1399,1153061709118423223),(1400,47833319546887),(1401,1085497268072390852),(1403,243207025671061508),(1404,1319008),(1405,104466222415921),(1406,69827377356839),(1408,508963388110798895),(1410,81372182396980),(1411,1108010315655078054),(1413,74357719601440902302277839),(1415,100615448477828),(1416,572024230469156911),(1417,490925348289396781),(1421,628947897750361596845895303334),(1423,1747451636101980164),(1424,74357830281905344559308966),(1431,9408915964910768808070),(1432,69825095983126),(1436,1121531562515169449),(1437,53331011706888),(1439,77380587498685011130130452),(1447,26391030841351),(1448,1841994788790935558),(1450,1130507972356915350),(1452,16980353230),(1455,9664471073),(1457,140204712976604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115403e87870c6d 0x18b20c5c18b0c76 0x1f431b818b08b2 0x25d40f3856080fb) (w 0x62e29f83af0686 0x1a0a0f3c5850429 0x254c321421592a6 0x130c1f3873485b7)) (q (w 0x85c23d8ae485db 0x12a452b421783f6 0xcde5ac8b628663 0x2c7a1a1c0d70991) (w 0x2c4c2a9435f8ba6 0xbfc5ac4373845a 0x12240d784ed09ca 0xb0a1bec45f0d96))) (q (q (w 0x35c1e98617134e 0xd5a1e8c5a70712 0x11e416343d38ed2 0x1da409343db88e6) (w 0xc1439a412796b2 0xf9e28d83e70d5e 0x16cc2e5847f0bf1 0x14d4044808b13be)) (q (w 0x1554390855709e2 0x10060e2822f0616 0x10042aa82e90da9 0x232455542e9845e) (w 0x109e43386328847 0x111e13c89c504e9 0x2a8c1e48245092d 0x11dc3ee884d096a)))) (q (q (q (w 0x230c26c44558a66 0x21c47044598956 0xb041f0834688bb 0x74e0e98632868f) (w 0x13621f0c4f906e5 0xcca23bc4ab1182 0xc6415c43338b42 0x1dc1b742b9859a)) (q (w 0x16cc0be86bb0886 0x2a8c49c82af0562 0x230458884770606 0x13417c85330956) (w 0xea424b42b180a2 0xbe41588a571026 0xc6c2f282468563 0xabc0d085d5029a))) (q (q (w 0xdac35482cb06da 0x144158833b078e 0x3de07b8632829b 0x762076c0ed0c65) (w 0x7a431941d983b6 0x7b60f6863283d3 0x18ca105c20b0c65 0x8cc31941eb83d6)) (q (w 0x8e611c86328467 0x18ca0f7c1ef0c65 0x23431941f183e2 0x23e0478632811b) (w 0x18ca078c0f10c65 0x74431941cf839e 0x3ce079863283a3 0x20a07cc0f90c65))))) (q (q (q (q (w 0x20dc319408383b6 0xac63ba8632855f 0x18ca165c8090c65 0x221c319431991d6) (w 0xdbe2c0863286db 0x18ca1d4c54d0c65 0x1be431944bb8dca 0x7600e86328993)) (q (w 0x18ca11fc23f0c65 0x198c31944cd94ea 0x144e562863289f3 0x18ca0b2c1650c65) (w 0xd54319452b9036 0xc60ed803086ab 0x18ca1d6c3ad0c65 0x76c43142fd85fa))) (q (q (w 0x153631786328a93 0x18ca2adc6470c65 0x1b7c31945618dee 0x2600486328aeb) (w 0x2420b8c1710c65 0x8dc319409183b6 0x5be0b7863283b7 0x18ca11bc9190c65)) (q (w 0x48c31945818dc6 0xc1e18386328247 0x18ca2cec6d90c65 0x9a4319453b8a76) (w 0x62e0c5863284d3 0x16c626785250641 0x2a7a2f2c2230e41 0x135c54a820f1182)))) (q (q (q (w 0x1f744268a7d1486 0xb0a107c5331546 0xed62d183b51406 0xfda200c3a70801) (w 0xe9c20083c105d2 0x15140e8850e85d3 0xe0c1a083d28803 0x17fe28d88fc89af)) (q (w 0x1e2a302c0250a91 0x1ac40fc4617845e 0x15e413585828c3f 0x15e64e8884c84d7) (w 0x8b409b815d14f9 0x42430f415d81ba 0x9044b987d48c3f 0x374567462d8c3e))) (q (q (w 0x18ce23889588c5f 0xffa241c2d10905 0xd243ef4647819e 0x2962223c5a1088e) (w 0x614399464b8126 0x11cc53941818302 0x155418585570a6e 0x67c0c084d8830b)) (q (w 0x26e0e6809a8a6f 0x2a3c54c80e10905 0x8e454b44838296 0xbf606b82fc8c9b) (w 0xee230bc3a70c2d 0x22fc30542d785ae 0x78406e80df09ee 0x67c580460b83ca)))))) (q (q (q (q (q (w 0xc8e1918a188c9f 0xdaa18cc40b0631 0xf04252829b0f5a 0x2c61e180b086d7) (w 0x15ba32ac59312f9 0xf9c09346598302 0x79e28881e6824f 0x128c23b8a1f154d)) (q (w 0x23040bb8aa687cf 0x197603e868882ef 0x197e399802f0d81 0xd6417d854906f1) (w 0x29ac1a08383080a 0x190400d863707aa 0x198e2d183b30516 0x21c16185e505b9))) (q (q (w 0xd041c1884301aa 0x18dc33185a31442 0x35614586410036 0x102433c82ff1615) (w 0x19ec34083dd11d2 0x19dc23782c30cfa 0x1c5424a81530046 0x13f43fe84711126)) (q (w 0xe241c181650c62 0x14fc11d80d7076a 0x168c06a83b30976 0x19ec416862882a7) (w 0xf7416184930046 0x9dc380819d00fe 0xed41c18153049a 0x14fc11d87fd08e2)))) (q (q (q (w 0x5942d183b30976 0x5942ce80d501ae 0x35411d85a301ae 0x128418640238766) (w 0x356122865880ff 0x4f609785250279 0x54e2fc83250d09 0xbac25683c905e5)) (q (w 0xb763c0855482cb 0x28da179c5130c61 0x72406f860b0e76 0x7840f284f7038e) (w 0x6d43ab83fa85ff 0x188441a8a5c836b 0x2a642ec430d8c7e 0x1124597844c864b))) (q (q (w 0x8c0038666876b 0x51e0a386308793 0x18c218cc1710631 0x74c0f640f381e6) (w 0x102628481ea87bb 0x1aac0aa880d04e5 0x125659c86308927 0xe9c2ab83150855)) (q (w 0x59e2c881668a27 0x167608483c30fa1 0x287216ec2dd0e41 0x168430045a3845e) (w 0x50e0a186308bcb 0x22aa300c2f50ef9 0xfa44c6460b863a 0x196603e8a548c53))))) (q (q (q (q (w 0xbb2100c5030401 0x146c1a342ed8a32 0x12660e78498868f 0xc2217bc4af05ed) (w 0x5ec0bb430980fa 0x5ee255833082ef 0x1112198c5190769 0xa6c0b243b58a32)) (q (w 0xa6e23c848e82cb 0x10220b6c16d032d 0x63628482b1031a 0x18c2158c4650c61) (w 0x3b431841b18362 0x6a60d4863081db 0x18c20ddc1bb0c61 0x118c31841bd837a))) (q (q (w 0x11862308630888b 0x18c222bc4570c61 0x6ac318445b88b6 0x16602c86308357) (w 0x18c202bc0570c61 0x45c31840f181e2 0x46608c8630822f 0x18c208dc11b0c61)) (q (w 0x47c31841218242 0x3be0778630823f 0x18c207ac0f50c61 0x504318411d823a) (w 0x4fe09f86308283 0x4a20a2c1450c61 0x4bc0954129825e 0x3fe09780fe8257)))) (q (q (q (w 0x11b2231c12f08dd 0x4bc2344465825e 0xc862678320825f 0x82a09ec4cf0279) (w 0x18bc53e446982e2 0xfac2ff446d845a 0x123e079843088df 0x11322ffc1bd0289)) (q (w 0x12bc34f444d823e 0x4a60c881288c5f 0x11320c8c461091d 0x47c101444d8a42) (w 0x198e0de82788c63 0x199e2d382b10a51 0x1e1a334c51113d1 0x1694379466f8562))) (q (q (w 0x7c34b800a8b4b 0xfc423b86f0803f 0xfc629983a3078a 0x1ffa23bc07d0c79) (w 0xa1c21a4671823e 0xd042b1448b8916 0xaa402185fc8ac7 0x13b2154c44d1596)) (q (w 0x17f60de85ab08c2 0x11062bf84410af9 0x502339c01b0c85 0x2a4101467981ea) (w 0x261c14740a9823a 0x47629183410f7e 0x49a003c0070c69 0x3d43c141278682))))))) (q (q (q (q (q (q (w 0x263a147c457082a 0xa243d2467b8d36 0x11f409787868cfb 0x14c0d3447d80fa) (w 0x296c53d813902c6 0x1a0608480e10fd6 0x1a0e1bc803f0195 0x1efa342c3411291)) (q (w 0x512344c0350072 0x826101820904c6 0x754101811702a9 0x512131c7a704ba) (w 0x1baa345c11f08b6 0x92200cc019002e 0x92e239824b1532 0xaea34dc227157d))) (q (q (w 0x295c23c8a8f0b5e 0x68430c84d48b5f 0x2bc42f582848d3f 0x11e42d785f90002) (w 0xc6c06045af88e6 0x50e10481428d57 0x126a104c2b10cd1 0x15bc36687dd1562)) (q (w 0x126e29984110f9e 0x108624080e50841 0x114c152818b0419 0x147c24487cb082a) (w 0x1b617d806c8317 0x1cfc09c804b034d 0x8942db8089020e 0x3841c985730456)))) (q (q (q (w 0x12e0e288570fd6 0x8e437081170931 0xbee12a80a8820f 0xdc0aa80ed028d) (w 0xeec53843938232 0x1a1224cc2950c5a 0x1a2409f456f8c96 0x157c395811906a2)) (q (w 0x23c28481d10016 0x48c26681f103d2 0x2c82091c1bd0476 0x15720f4c45b0236) (w 0xbb419b455d8476 0xcde084876c85db 0x26ea325c9251329 0x1a2628d83d70b36))) (q (q (w 0x12dc32484e30311 0x9a606c82688313 0x13140aa80ef0ee1 0x1b9c2bf85450586) (w 0x1602077c4150afa 0x634135458181b2 0xc142648125069a 0xe0c14b86890b36)) (q (w 0x4961eb851b0682 0xa5c2bf83050d11 0x6361eb83410706 0xd64135c35b1261) (w 0x3f4161434d8992 0x14243e1464984c2 0x16a344c5190ce2 0xe4c0a0405b8232))))) (q (q (q (q (w 0xe4e542863c8233 0x13ac3d483270585 0x12dc209845b037a 0xd5c20182788d5f) (w 0xec419684e905be 0x141c2a282c3036e 0x104c3518a6104c2 0x35c203432d896e)) (q (w 0x296431e43578706 0x1bc0ca806a8807 0x12840cc84d9033a 0x1be0ad85c480d7) (w 0x4fc0a280f308cd 0x26844978376827f 0x146c2be857f0a0e 0x56e080881e828b))) (q (q (w 0x5120cac8970c85 0x190a1bbc25b07d6 0x128445e4407800e 0x6c40d48a3d0eae) (w 0x1baa233c271033a 0x644358011001e 0xe8c2a7844e801f 0x251c310444f873a)) (q (w 0x8b4539450796be 0x171639086eb0d36 0x17e411283f50b65 0xc0432b46b18de2) (w 0xf5c4bd85050312 0x28d20c4c4130b26 0xb0a180c00f063a 0x29402343d78542)))) (q (q (q (w 0x11e153812100ae 0xcc401c80430285 0x146420a84570c4a 0x115c0774057823e) (w 0x1840d5819a81df 0x46e262811b04ce 0x24c14689eb0af9 0x293c52c862d0482)) (q (w 0xa643bb41438a36 0x66c00785c08337 0x64c09541ab94b2 0x13414982b68257) (w 0x1bc45841938626 0x1b4c28683b484cf 0xa4e48a80a70a12 0x151a198c25b0881))) (q (q (w 0x16c438543b583a2 0x21b20d1c1a3105a 0x15cc2db44138746 0xf40954441838a) (w 0x73403a81fc807b 0x73601485c08257 0x1284146809313d9 0x42419b861f03fe)) (q (w 0x11409443378a36 0x7141d24045949a 0x15540b185508253 0xdec049862282c7) (w 0xdee1a0851b028a 0xe02262c31d0e81 0x222a2a3ca770082 0x1a6c22745738b16)))))) (q (q (q (q (q (w 0x9f43ce845d0e42 0xc7428d876b057e 0x191c065444f8736 0xfc1558043089e) (w 0x10e18e863d051a 0xa24043861b0309 0x99c31d85c50e92 0x1b04005810d0496)) (q (w 0x294086c09f0eb6 0x96c021846f0126 0x18f40e2800f063a 0x159431a863f0c72) (w 0x88c2334043832a 0x113c1ff8555019e 0xc7428d828d057e 0x24c086418584b6))) (q (q (w 0xc74352818508de 0x18fc31c863d001e 0x6540218635038a 0x10e1a0851b0aca) (w 0xe0c2cb837b0c69 0xaac33040438086 0x43602182fb0682 0x142410382ad1515)) (q (w 0xc143b588bd04fa 0xaf41a0851b051a 0x18e408686610582 0x2b9c31f82550682) (w 0x165c0c6410d8086 0x146c0218255021a 0x6a412d84ca8087 0xe409f410d8362)))) (q (q (q (w 0x4fa01cc2ab14ee 0xe41c08547006a 0x3cc3a6863a8073 0x15840f6822301b6) (w 0x1ac2c1418583a6 0x9bc310805904b6 0x8dc0f8891d1436 0x13240c2800b01e2)) (q (w 0x146c292810d0072 0xc742b28ac90682 0x1fa01cc63f0c72 0x6740dd8a3d066a) (w 0x10401d8035027e 0x146c29282a30702 0x13e431d40358682 0x2c48286a1074e))) (q (q (w 0xe401a84c9030a 0x2b2431f823f0c72 0x49201ac5650086 0xd602180350b2e) (w 0x143c1c0808103b1 0x1cd420b824f060a 0x14f4328858b114a 0x1e2201cc3410a36)) (q (w 0xbb201dc28d0992 0x20c1cc40418b16 0x115c20a8975041a 0x10e23884730c76) (w 0x1054216834f0bb9 0x10c31d8457051e 0x146c055847108e6 0x10c2021c31d0682))))) (q (q (q (q (w 0x115c3b488e10dea 0x1cbc36782b680b3 0x174417a88ed0bbe 0x2a6426a81810c32) (w 0x1ae18e84730e8e 0x115c10682e100b1 0x1e74161806b0c76 0x10c28285310a86)) (q (w 0x10432184370aca 0x107a021c63f006a 0x1b043ad82410202 0x130c15083810126) (w 0x18d402183410a36 0x1012021c639006a 0x19241d8893505aa 0x18d436082410b2e))) (q (q (w 0xd41a083830c0e 0x10e02189f70126 0x18fc321871f0c75 0xd412a829280b3) (w 0x1b8423340438086 0xffc067825b0236 0x18fc18e83a70a0e 0xd402185651592)) (q (w 0x181c1a6406b8c72 0x1fe1a083830b36 0x1aa040c121148d 0xd601a804300fe) (w 0xab415589970199 0x1c6c0ca4043807e 0x165412d857d0a62 0x1ae31c80350a36)))) (q (q (q (w 0x6f42ca864d109d 0x1ae03580350a36 0x1fe0a588f51531 0x622041c0bf0319) (w 0x27dc206808308b6 0x146c01a806b0b26 0x190c01c8572806b 0x14dc13386148073)) (q (w 0x293c0cd831d0256 0x18fc31e81ab0212 0x15941b086350252 0xe601c8639006a) (w 0xe601c80410c85 0x2242ec81930b71 0x185c2d188bb0856 0xc7429b822f074e))) (q (q (w 0xe401a8129001e 0xe631c863f0c6a 0x2acc1e640419392 0xfdc23c8535026a) (w 0xe9c2d185550ea6 0x19841468759045e 0xd841a08565063a 0x18fc01c8041006a)) (q (w 0x14c438d40398c72 0x16540a1863d0cda 0x65401c80350c6a 0x54402186608083) (w 0x2bbc2a1851b109e 0x15fc25e86a3028a 0xe41a0859504aa 0x2b2201cc6390082)))))))) (q (q (q (q (q (q (q (w 0xcda020c0390aca 0xe9c45d824904b6 0xd40d085650c9e 0x6740da4043863a) (w 0xb5c02482e300e2 0x1841ca87590772 0xe0406580c7051a 0x12612d831d0a36)) (q (w 0x3410b84230491 0x36049809f0016 0x341c080490075 0x33c1d388bb1326) (w 0x684021863d098a 0x18fc18e81a30c42 0xd0428d85650c6a 0xe401a80410a96))) (q (q (w 0x240450d8620801b 0x1654427823904b6 0x3402080390a36 0x3631c803906da) (w 0x3f413083430585 0x1b041208597031a 0x24c1c1851b0c6a 0x18f201cc00d13ee)) (q (w 0x27dc0498635091a 0xd6c1618607051a 0xe426483590756 0xe0c28d82970b36) (w 0x2a7401a800d0682 0x1da4470400d801a 0x361f5800c806b 0x2a201cc90d0e5d)))) (q (q (q (w 0xcac161403b84a6 0x15ac57d84d88083 0x45c42340438482 0x1ae41985008093) (w 0x2a4425682910fb5 0x134085813880e3 0x12ac0cf8a3c8107 0x17b414282f08157)) (q (w 0x1c9c30780df11ea 0x2a641138483151e 0xe8c299814b038e 0x24434240bf873a) (w 0x115c21740918a92 0x3f62228528819b 0x242085c3e90c55 0xd041c28913004a))) (q (q (w 0xe6c048c51500fa 0x45e3028358821b 0x46e53d870f0fd5 0x15fa090c60b0c75) (w 0x43432041258332 0x264c147800a821b 0x264a09ac3410a3e 0xf5426b413f8a3e)) (q (w 0x63c33c4143879e 0x1a5c22482a10016 0x105408f844d01f6 0xd5a0a2c4570a46) (w 0x287c0c341518b56 0xe020bfc24502fe 0x1241394185813e 0x12605382530406))))) (q (q (q (q (w 0x61e113822d0ba9 0x1984286803d1381 0x2d641e9403d807e 0xfe1a089870b7e) (w 0xa01ec03d0195 0xe0e280890116 0x4ea01ec0a70079 0x3f2082c10502ee)) (q (w 0xe1432040fd8b22 0x94c053811c82ef 0x19140908642823b 0x250c24a863d0c7e) (w 0x5dc320851500fa 0x4844f786408243 0x1a7448286588243 0x63633e800a8313))) (q (q (w 0x1cc2093c585024d 0x24c01f418f825e 0xfe0e2810903fa 0x64e03e859106ed) (w 0x14541c6803f0c69 0x14540c7807d0c7a 0x19ec2b7403f80fa 0x63e03e863d0a2a)) (q (w 0x63c31a807d0239 0xfc321863f0c8a 0x5dc32081210326 0x4764b28640807f) (w 0xd1c36e8127025d 0x49e28a84948243 0x49c3dd82150d19 0x2a7431a41278c86)))) (q (q (q (w 0x49c3dd8686831f 0x24141f58658824f 0x49a0c9c6410122 0x5dc01f811d13de) (w 0x50a08ec641021a 0x1c92093c3d5065e 0x1a741d98643045e 0xb6a093c639024e)) (q (w 0x1974093863b126e 0x43431f86390c8a 0x48201fc641007e 0x47401f819300fa) (w 0xfc1c3864102ee 0x1904337803f8c82 0x5040968146821b 0xb0c10e81fc823b))) (q (q (w 0x1a4c04885e5076e 0xd040e2803f0a2a 0xb0a048c641070a 0x17941db8403043a) (w 0x1f404886430236 0xd0401f85a70a2a 0x4340848641070a 0x46e3c986948123)) (q (w 0x1fac11382f70d01 0x11dc048811b0c8a 0xfc320845f099e 0x11f431a4091821a) (w 0x117c0868641070a 0x1d54048803f0c82 0x246320803f0b4e 0x190404885a50c71)))))) (q (q (q (q (q (w 0xfe32089ef007e 0xa54251815b00b9 0x53c26382a880bb 0x148408f8b1b0892) (w 0x332048c41508ae 0x43623880cd882a 0x47c22d8b070899 0x6c40aa411b8a42)) (q (w 0xf6c252874a8243 0x211a093c4db09b2 0x4b613a82790352 0x12720adc36907e5) (w 0x5de0a3842f0362 0x64e0ef87a303c5 0xfc31b804f0c79 0x656322864100fa))) (q (q (w 0x4b609683490fdd 0x79a0cac1950c71 0xc7448b831d0f22 0x6660ca86410c7e) (w 0x1b1447b847113ad 0xf941f6812d16b2 0x33c31e8b5f12de 0x19042c2807d0332)) (q (w 0x66631c81950a7a 0x56a0cdc03f0c6d 0x28142ab8a2508f2 0xe9c38f805901fa) (w 0x7142888643045e 0x190403e863d063a 0x18fc0cc819b032a 0x1d0432140598c6a)))) (q (q (q (w 0xeec0b3415b863a 0x190c1d38255144a 0x65431f815b019e 0x18e40cc80590c82) (w 0x111444f863a80b3 0xa542c7852f0c8a 0xe2423b803f0c6e 0x96c092415b8c82)) (q (w 0x49604986fd07be 0x56c3eb864514b2 0x18dc14a807d0b52 0x18d43208477007e) (w 0x2f435c415b80b2 0x196c0ad40bd8946 0x16602c86410c7e 0x4b207ec51101f9))) (q (q (w 0x9040b9412d81a6 0x24f4282899482b7 0xb0c3b485bc82cf 0x12f4271825c82e7) (w 0x56c35441958caa 0x169c320415b9216 0xcc310419980b2 0x190c1e1812d0337)) (q (w 0xf0c0cc81bd02b6 0xfc31b80590c8a 0x19045388476825b 0x56e01f86370786) (w 0x1c340ea81690335 0x56c31a851704a6 0xfc31b83c308ee 0x56e32080590b4e))))) (q (q (q (q (w 0x18ec2da8a710c69 0xf0c23b805902b6 0xfc31b86410c8a 0x1b5c30e412d825a) (w 0x1904104805882b7 0x20c431d4199825a 0xeec4b7850502e6 0x11dc084803f0c6e)) (q (w 0x1634288825b09a6 0x29c402c83450c82 0xfc31b864108ee 0x1ce459d862082e7) (w 0x9e40cdc29501a6 0x18d4129866909be 0x163401f863702e6 0x190423b851100b2))) (q (q (w 0x190201fc199025a 0xfc31c805907a2 0x16612c897e807f 0xb40ac80730b95) (w 0x21ac3b584db026a 0x10bc13e84710216 0xc7422b84150862 0x18fc31e86390c76)) (q (w 0x36c0e285250716 0xd62096c03f0e92 0x115c20a825116b2 0xd0431e863b0c86) (w 0x784043812d0c6e 0x43453e412d838a 0x43631e86450c76 0x4b63a480db025a)))) (q (q (q (w 0x36c096810d0ce5 0x1d6a096c03f0e92 0x1dac0168301039a 0x1782016c08910d6) (w 0xc8c51281a5121a 0x140426d839b0956 0x9f413f841d06ba 0xc740438015005a)) (q (w 0x19cc31b834101ca 0x18e4322812d115e 0x7143a481e10c7e 0x19cc14f4015807e) (w 0x140425584a9030e 0x1724238827d0bde 0x3a421784310b8e 0xfc18e806f01b6))) (q (q (w 0x18f431d841508ae 0x2ec05983fe805b 0x191401686eb0177 0x18e431f800f063a) (w 0xe619c8038805b 0x2dc51282d31219 0x5fa01cc0390172 0x11d205bc1c50302)) (q (w 0xb405b80398072 0x18fc31c8645063a 0x5e451e4015802a 0xe4074402d8302) (w 0x172400781c503c6 0x2a841fa80bb0baa 0x17542d984b5063a 0xb4550810f096a))))))) (q (q (q (q (q (q (w 0x191418e800f0946 0x5600a863f0c72 0xb625483c50ad9 0x802048c1450121) (w 0x80c1dd81010056 0x94c1b880a70e2e 0x29c31b402b8946 0x18e412986310fce)) (q (w 0x5431a811f0c8a 0xac31a40b78c7a 0x191405b816b0c6e 0x5600a863f0c72) (w 0x8d411e824d02d1 0x1ec1cb402b8fde 0x55413e894d11c2 0x20bc588407b908e))) (q (q (w 0x95c35840b7833e 0x188406980430cbe 0x18ec111806f027a 0xefc055844b0e42) (w 0x3c397831d078a 0x240a007c03f0c6a 0x17c41c083030126 0x9f43b5829f051a)) (q (w 0xd04007808711c2 0x18f401886370a3e 0xe6c1e283bf0776 0x714397831d07fe) (w 0x21c447400f8c6a 0x243447085b308ea 0x9f40268051121e 0xa343b582b70592)))) (q (q (q (w 0xeec1cd800f0cc2 0x2ac18e872f07fe 0x190c01886370682 0xa7c5578aba801f) (w 0x17cc2ed83bf0086 0x11d41128a250622 0x190c01880ab04be 0x88c375800f019e)) (q (w 0xc7431a872100de 0x1be1f486a48087 0xcfc2fd85690cbd 0xefc2ec85db15a2) (w 0x1d24512821301ba 0x2d404480af0fd6 0x10c0e280ab0166 0x18d400786430062))) (q (q (w 0x1dac5ac807a8087 0xa341508061043e 0x147c1c080cb018e 0x29b2030c4150682) (w 0x2894161826501b6 0x1841dd83e307d2 0x792030c0cf082a 0x18431d80e10072)) (q (w 0x18fc0558b5f04a6 0x18e43218645014e 0x2d644714039802a 0xe0431d82a10c12) (w 0x289412983bb00c2 0x18fc05980b516be 0x21c05383410a3e 0x5431c86430072))))) (q (q (q (q (w 0xc431b800f0086 0x5431c86450c86 0x19143c9863d0c7e 0x1dec390400f8c72) (w 0x6ac120812b01a6 0x5ac31a8a4f0212 0xe62518a3d033a 0x28941fe813104c9)) (q (w 0x34c01e83bb1552 0x18dc51e8437063a 0xc3401c825302d6 0x18e4322800f0946) (w 0x1aca007c63f002a 0x1ab200ac29513aa 0x1354250830906ea 0x18c431d850b08e6))) (q (q (w 0x18d408f80570ce2 0x18fc18e825b05d2 0x3431b86730c72 0xe631e803f001e) (w 0x144c298819f07f5 0xf6117871b074e 0xf2021c39d0b0d 0x19cc31e851904b6)) (q (w 0xfc0068637063a 0x3c31c863f0072 0xa6c47383248073 0x49c1af85eb11a2) (w 0xadc00985f90bea 0x4cc02a81108027 0x2334034843f005e 0x136c2778589094e)))) (q (q (q (w 0x104c4ee870309aa 0xadc00983a308f2 0xe41b5829514be 0x18dc18e86730086) (w 0x3c006863f0c72 0xf2433f400f807e 0xbe0d481208027 0x94c102827103aa)) (q (w 0xf62cb8aa48073 0x4fc00540578942 0x1aa4300884c80c3 0x5f442640698bc6) (w 0xa040b087cf0de2 0x1a6c14a81651526 0x8e011864280f7 0x2d63c680af880e))) (q (q (w 0xe0c01240b9801e 0x18ec20589530736 0x47c04886310efe 0x2bc31f863504a6) (w 0x18dc05c80bb8aca 0xad205cc00f0c7a 0x4427d81c106ce 0x17142fb80010032)) (q (w 0x61c2e686eb038a 0x15ac0fd40018e42 0x4073831b0182 0x115439080d5030e) (w 0x18ea000c533038a 0x47c048803914c6 0x4008c6350a42 0x18fc2b280b901ae)))))) (q (q (q (q (q (w 0x600780af0c7a 0x1914344878d0c69 0x3c057863d0002 0xe0c1a082dc8003) (w 0x343228533045e 0x36c0864039807e 0xe405d40918e92 0x18dc00686450c7a)) (q (w 0x2e600780af007e 0x2bc2b2822f0121 0x289c3554091801e 0x61c21288db0032) (w 0x11cc4a9822703ba 0x406a8091115e 0x3c05785330f3a 0x35c008863f0172))) (q (q (w 0x2bc31e863f0aca 0xf7c0774001801e 0x154a008c2610a32 0x18ec23985bb045e) (w 0x14642cb825b0022 0x3c05780010c8a 0x3a000c63d0c7e 0xe40074011815e)) (q (w 0x3c008818f0c6e 0x17431a40198c6e 0x18fc3398295017a 0xe600c803f0002) (w 0x165c12d81250029 0x640008437001e 0x2bda000c0390c8a 0xadc3d780170052)))) (q (q (q (w 0xf2c18984a51252 0x13445084017852a 0x2d200bc017150e 0xd0430389331166) (w 0x63c00783830c7a 0x110a014c637001e 0xcf404a80399662 0x1d2423c80df09c2)) (q (w 0x219429981c514fa 0x1882048c2f9045e 0x68c2a2827910f2 0x146412d87c30b2e) (w 0x18fc31a80910c8a 0xfc007863d0002 0x24601480310c86 0xae405b8a270d85))) (q (q (w 0x2d6299879d029a 0xb6457b833d0071 0x1054219827d15e2 0x37c23884790c76) (w 0x2a64381886501b6 0x89c0e3869b151e 0x18fc17c8533016a 0xc4321863d0002)) (q (w 0x2be404881f30052 0x137201cc00f07de 0xdfc26183291266 0x188401c8645007a) (w 0xfbc57c80910346 0x190c31e80010c7e 0xfc00780290062 0x1a9c11789ce8053))))) (q (q (q (q (w 0x285425284ef09ea 0x25c08483931132 0x4421b8001038a 0xa400c82950c7e) (w 0x5f403a85ae8073 0x128c35c820f0f5e 0xa5417c8a9300f6 0xe6c1c78016807b)) (q (w 0xbfc2aa8553010e 0xafc3ce89dd045e 0xa5400783ef07be 0xf4322851d04a6) (w 0x401480110032 0x601c86350c7e 0x9341d780410371 0x168406989010f42))) (q (q (w 0x462d0802a801f 0x7c07d850b00f1 0x116c0de85ff0282 0x120453e4017823e) (w 0x243c14e4019845a 0x2a3c034401f8c26 0xe605f87028053 0x201ec0db0c65)) (q (w 0x1184325404182a2 0x243448885f480d3 0xb0a03ac3391112 0xedc1d781010146) (w 0x5d4122869903f2 0x8341d7869880f3 0x105424481e900f7 0x24628f845b054a)))) (q (q (q (w 0x44051cb5f00e9 0x2d600085d90023 0x197c08980110b9d 0x1e405a824303f2) (w 0x116c32180af0c72 0x343228635038a 0xfc000863d002e 0xfc00686450f26)) (q (w 0x2be420640118c6e 0x4403cc6390b56 0x1d22008c0010c6e 0x18ec07280b58456) (w 0x191422886430122 0x400b8635001a 0x18dc31e8011007e 0x1f741b182b28023))) (q (q (w 0x1284187841b083a 0x33427284ed0c76 0x1d2453e80db08e2 0x431e845b0e4a) (w 0x71400880310c86 0xba431c85ab045e 0x40de80310c86 0x1ba435b40178022)) (q (w 0x94c34589cb0236 0x6f422d8635023e 0x431e8361002e 0x1d0c31c40178022) (w 0x27e4357830f1482 0x1654275825b09ca 0x190c22d84b70d8e 0x18f41b081bd0062))))))))) (q (q (q (q (q (q (q (q (w 0x1912008c0110002 0x312008c011002e 0x7ec1f480630126 0xebc12082c30432) (w 0x1cc3d08277076e 0x1d42dc80cf16be 0x1684006864508ea 0x88c01f81c50002)) (q (w 0x18ec20880e70d22 0x1c8406d822300d2 0x190c2d081bd0dd6 0x4437f86390002) (w 0xfc0068645015e 0x1ad42db4017838a 0x1394250810f096a 0x118424480890116))) (q (q (w 0x191400880010c76 0x27640014031838a 0x3432280890116 0x1044348803f0c6e) (w 0x71437f80170062 0x432185a1037a 0x18dc00686450022 0x12431a4003807e)) (q (w 0x190c2d08003002f 0xe00081bd0c6e 0x18dc00687930c89 0x10431c4031807e) (w 0xe00186370062 0x139442384c11139 0x1224034848b02ce 0x36c072863b08c2)))) (q (q (q (w 0xc600085a1037a 0xc400b80b50005 0xc31b86430b42 0x2b3200bc001037a) (w 0xc629180a103ae 0x10d2020c4110841 0x3d40a380210872 0x2c020863b08c2)) (q (w 0x18d412980a90062 0x6f400b822d08a2 0x3432280110002 0xc0ab803f0c6e) (w 0x59403385788007 0x5e54982950502 0x18e457c85ab0cc5 0x5c31a82530852))) (q (q (w 0x4400186730002 0x16431c4017807e 0x25411782e90b96 0x7143fa825b002a) (w 0xfc00880030ce6 0x207a010c0010b2a 0x1424080857b0942 0x5404986fb0406)) (q (w 0x8431a82530a3a 0x400b86450b2a 0x17f200bc0110006 0x10a41638639061e) (w 0x18d431d84710bd2 0xa045498a7d0ba6 0x40b284510032 0x19cc00b822d052a))))) (q (q (q (q (w 0x66001803f0022 0xb6421d82f50d4d 0x38c16484ef09e2 0x1d2404a830b06e6) (w 0x8b414a81c50fea 0x8413186348043 0x165412d80150126 0x5c0ab80190c8a)) (q (w 0xfc00886730002 0xb3c2ab40038006 0x4618b83a30566 0x5e29983e10e59) (w 0x1fac06d87cb0c75 0x6600180010e92 0x114c24488f900f5 0x167a010c2a5082a))) (q (q (w 0xedc1d782c30542 0x79413e808711c2 0x8431d80e10c12 0xd0400080190c6a) (w 0xa1c44e40198006 0xa942448af30dda 0x4267804a8043 0x167c16140318006)) (q (w 0x1261a083b7075e 0x2cc0ba807508e9 0x1662d08b3f0d32 0xedc1d783d70091) (w 0x18ec006864500b2 0xc00c82230042 0x18d400085a1007e 0x88c010863b0062)))) (q (q (q (w 0x2bc2d086390032 0x1e4c010c6430002 0xfc00686450c7a 0x230457e873e8063) (w 0x50c39140498a66 0xd041c18933022e 0x18f428f863b054a 0x16601886390002)) (q (w 0xc1c1822f032d 0x18e431e802100b2 0x28c2ec40218062 0x293c16282430056) (w 0xfc001800d0c8a 0x42d086370042 0xd04036859e8057 0x14fc01a40318b42))) (q (q (w 0x1da44294035927a 0x24f401a853f010e 0xac31a803116b2 0x42d08489035e) (w 0x7240c9402b8c6e 0x183429c85ad0c5e 0x9fc1418485118e 0x1d44208808311a6)) (q (w 0x1c4015863b01c2 0x426780af0c72 0xfc001800d0c8a 0x1e4c32186370042) (w 0xfc31b800d0c8a 0x8631b800100f2 0x8431b822b0031 0xeec3fb40198c86)))))) (q (q (q (q (q (w 0x91c27f85710202 0x179c31a8523014e 0x70c27984f70b72 0x11040c9808b0112) (w 0x20c0a4814b15d2 0x34322802101ba 0x18dc01f80030682 0x13fa00cc0190c7a)) (q (w 0x57431a81c30202 0x8400c8129074a 0xc31b800d0c8a 0xf431d4019807e) (w 0x25c02587090882 0x643398001099e 0xaca010c03f0006 0x23d413e82ef05d6))) (q (q (w 0x11c416883a115e6 0x133c11787090e4a 0xfc00c86730c76 0x124014402b8002) (w 0x18f4010802b01c2 0xc00c803f0ce6 0x13a2010c001099e 0x65c238854f133e)) (q (w 0x14941f7838b02da 0x6433983610002 0x18e2014c03f0006 0x18ec1dd8029065a) (w 0x165412d893f0afe 0xd8400084b70d8e 0x14408a40298032 0x4a40ae81c9009a)))) (q (q (q (w 0x841b9814908da 0x19cc01486450a66 0x18f401f80030032 0x9840ca80448043) (w 0x164c3358453064e 0xe4401c85d88053 0x14c08286f08057 0xc6140815300fe)) (q (w 0xc40708a8f0935 0x59414085f50056 0x15ea015c2951526 0x14745aa8aef1306) (w 0x121c08081090c6a 0x165412d80150126 0x8400180190002 0x5c0298152802b))) (q (q (w 0xa04015804108da 0x5e14a8a9302ca 0x8400b80150c89 0x133c00180190ce6) (w 0x19d2000c03f0002 0x204a001c01b0026 0x1aa4388817b07e2 0xe8c1fc4013909a)) (q (w 0x5e0688074802b 0x1da40aa80010769 0x14ec15281e90322 0x66000851f082a) (w 0x2a010c3dd0015 0x26cc0bb85611006 0x334147848f05be 0x3cc28f841508ae))))) (q (q (q (q (w 0x41c179402b8002 0x168409140318a46 0x6c31b80f3006b 0x5c25840398002) (w 0xf9c25a8aa10bb2 0x20200bc31d0946 0x132400b863d08ae 0x18e40f882cb099a)) (q (w 0xe431f80af0476 0x18dc006864501e6 0xe600086430036 0x18dc01c80310c69) (w 0xc600086430036 0x18201cc0010315 0xf61a082890216 0xd041a9810b1315))) (q (q (w 0x4046808f0016 0x2d641a88628807f 0x4046808f0016 0x11604783188083) (w 0x4e412689010e71 0x14141aa80db01f2 0x8ec37688010dde 0xe431e81090b42)) (q (w 0x199201cc0010912 0xde41c0842d09fa 0xeec1468471081e 0x1f54280843d0126) (w 0x4242518065035a 0xd04292863d08ca 0x8ec31f800d0c8a 0x612024c0010072)))) (q (q (q (w 0x1dac146803d0216 0x12e28f834104fa 0x27c026c21f0159 0xe0412680630192) (w 0xffc15083bb019e 0xe6c1d78b59144a 0x14e28f831d0682 0x4fc06183e30099)) (q (w 0x34c126805f014a 0x14c470808d0992 0x147c20a804b02de 0x18fc19086210092) (w 0x41a085250072 0x18d40228b048073 0x401886430072 0xc405786388063))) (q (q (w 0x190c00d86368063 0x401a40318062 0x7bc020855e806b 0xe6000850309fa) (w 0x6ca020c08f0cf9 0xc432040458a3e 0x12632189650063 0x18f4027859906f9)) (q (w 0xa2c31c863700fa 0x2b2402486430062 0xfc21940318002 0x88c26681f10596) (w 0xe9c409872508e2 0x16a024c0010062 0x50408e814701b2 0x6f42d5840d075a))))))) (q (q (q (q (q (q (w 0x4079801908c2 0x27c264818c8033 0x2be41ec8683014a 0xac31e86b90482) (w 0x18e41c180190c7e 0xc42a586370092 0x6600080f303e6 0x72015c00105f9)) (q (w 0x156c0bb84cd1006 0x115c066848f05be 0x128c31e801d882a 0x18e4015863f08aa) (w 0x152c07980190162 0x175200cc0010062 0x12bc14c80771372 0x213430f81ff03f2))) (q (q (w 0x14407540498212 0x175452981370b92 0x4240248245034e 0x74c042404b8002) (w 0x2bcc106803d007e 0x105428f82a508a6 0x22ec238804b0c7a 0xe9c50d881302c6)) (q (w 0x133c31b85330c72 0x54400080310832 0x2a3431c403f8c6e 0x27440fe83bf0126) (w 0x11ec14682ef09ee 0x1f54551843d0776 0x1ae425181ad041e 0x22ea025c5330212)))) (q (q (q (w 0x2892009c013074e 0x176c00a88130da2 0xb40d080130486 0xc4299831d0156) (w 0x158c2a6803c8027 0x18e41c186071266 0x18fc025863d0026 0xc431b8341007e)) (q (w 0xac31c40138002 0x4c01880b1002b 0xf62518454805b 0x72c0fd83650885) (w 0xfe1e38533092e 0x29f41b482110299 0xfc23c89dd0572 0xbe401e85330d52))) (q (q (w 0x2b8201fc4550956 0x7d409d84fb0bee 0x125c19d8b3103ee 0xfc121814d0572) (w 0xf417c84550956 0x64009802d0c7e 0x4e01885330832 0x51c01b84c90041)) (q (w 0x11840de83ad0282 0x7200cc00101e6 0x6407980310a96 0x60c008401d8002) (w 0x5f425986110bae 0x207c1e083bd0c3e 0x460848a71052a 0x8626d819f0d3d))))) (q (q (q (q (w 0x18f418e8a1b00a9 0x18e400c801d0c7e 0x191400686370062 0x56a016c6410026) (w 0x18f40928295135e 0xb400c801d0b2e 0x4c322800d0c6e 0x1b1c31e401d8c82)) (q (w 0x3431b84cf0022 0x13bc16640118c8a 0x29c452f889907e6 0x4ea016c31d052a) (w 0x40c15d8a1516a2 0x8452b8479033e 0xb41d383151176 0x4431f831d0086))) (q (q (w 0xc420c8639012e 0x4c322800d0c6e 0x18f2008c01d0c82 0x18dc01485930932) (w 0x10dc02b83928043 0x2b0a014c00d0c6e 0xb60ff81fb0206 0xf7c12d85810661)) (q (w 0xa431e85190b2e 0x8431f83210c42 0x1914006801d0022 0x4600080130c82) (w 0x88c37081750a25 0x6ec12d80d304e2 0x3431b83a70a0e 0x2340f640138002)))) (q (q (q (w 0x4020401d83a6 0xa62cb82688043 0xa200ec0010039 0x102c10540298002) (w 0x73c29181db04a6 0x4400086370c6a 0x460088634806f 0xf6000851d08d1)) (q (w 0xf42ba81db161d 0x73c31c80b10c8a 0x401880370022 0x18fc57c852a807b) (w 0xabc01fc64500ba 0x4004863d07de 0x4043ff803e8083 0x24c30184f5087e))) (q (q (w 0xfbc31e82950082 0x4400481cf007a 0x2600080370062 0x2522008c5150a4d) (w 0xd0403e867b0ca6 0x1c4c32284770a2a 0x8401880110c7e 0x2451686370012)) (q (w 0x9b411981188023 0x4296852f099a 0x642ce82e48043 0x2423b801108be) (w 0x3f40b586448033 0x121a018c00908ee 0x5ac322859104b6 0x6431f80310212)))))) (q (q (q (q (q (w 0x66004801108ee 0x3cc00e80210015 0x40048445075a 0x18e41c48626803b) (w 0x1f5c32240218012 0xa541c4801d0e26 0x2423b86390c7e 0x18d400880190042)) (q (w 0x2741b7800a8023 0x76c28b817108d2 0x40088009039e 0x4600080f68013) (w 0x7ba00cc00103d5 0x40f8401d8002 0xc600081ce8043 0x8ea01bc00103a1))) (q (q (w 0x4165403d8002 0x10600086da807f 0xea2021c001084d 0x425d404b8002) (w 0x13e0008ac8809b 0x1322028c0010ac1 0x418340538002 0x166000836c80ab)) (q (w 0x102202dc0010801 0x4078405d8002 0x18600080ec80bf 0x2a000c0010ab9) (w 0x1bc2021c0510086 0x884388815708b2 0x904126831d05ce 0x6ec22382710c7e)))) (q (q (q (w 0x264019862101a6 0x16841394033807a 0x932031c03d037a 0xd601a806300c2) (w 0x14c005805f0041 0x4fc31e405f80a2 0x18fc01980170776 0x17c01d8635006a)) (q (w 0x5e1a08643007a 0x18f423f83bf0935 0x6ec02385510aee 0x8a4310805f01a6) (w 0x1c9450d82230462 0x18ec00b8533074e 0x18408e40178012 0x5e00b86388067))) (q (q (w 0x3fc1f480390d49 0x4026849116b2 0x1684002803d0682 0x1c1416140058012) (w 0x13f429f806f16b2 0xf41a085a1000a 0x240418f8620800b 0x12441cd824d07fe)) (q (w 0x168401e8001009a 0xd7401380fe8003 0x11aa013c0090666 0xc3c27684e90972) (w 0xe6c5ac855907fe 0x150400e81b7004e 0x168401e80010a12 0x11ac00740018012))))) (q (q (q (q (w 0x1e845ac83b711e6 0x168400080cf16be 0x6004803d0682 0xfc254839f0435) (w 0x26403583f7081e 0x1141dd899116b2 0x18f428f813f054e 0x118c43e80ab063a)) (q (w 0x159405280050c7e 0x2431d803d0682 0x141c126896c800b 0xe6c01b863f0022) (w 0x10c00580010042 0x14400280530096 0x139a000c341007a 0x124250856b133e))) (q (q (w 0x11c431e846b1102 0x2429985510902 0x1f74122877c800b 0x2d3c04d400b8d52) (w 0xb408188c103f2 0xefc48686f113a2 0x10dc00f85c30016 0xc4431081bf000a)) (q (w 0x18fc240847f1436 0xe9c2b385511176 0x18ec00086430a66 0x16431a40018012) (w 0x18dc31c80170002 0x1454333863e8003 0xeec4038642800b 0x1403e863d0312)))) (q (q (q (w 0x18dc00089650002 0x1e1c2d3812e800b 0x14000807d10e6 0x29ba000c6370012) (w 0x19cc32040058482 0x4058800b8002 0x1540028272801f 0x169c23b83c3007a)) (q (w 0x127c0a78032800b 0x128450581bd0562 0x7cc002864313e2 0x169c31d847700fa) (w 0x94c38640058012 0x1431a80310a2e 0x2423b863f0c76 0x11da002c00f0002))) (q (q (w 0x14000800b02d6 0x631c80010162 0x9ac01240058056 0x4fc2ee860700a6) (w 0x2e1c1834107b2 0x190a007c0230001 0x461f780038006 0x2002c0050c7d)) (q (w 0x3c003400b8016 0x18ea003c0010c86 0x11cc107400f8012 0x1c00284a3001e) (w 0x24005868e802f 0x159c002400b802e 0x19da005c0070016 0x1c002800b0ace)))))))) (q (q (q (q (w 0x44000400b8012 0x142b3800b06c2 0x9ea005c641001e 0x18ec23b85a915f2) (w 0x1c002800107de 0x1912000c00b0012 0x160008637001a 0x190a003c0010c89)) (q (w 0x1882005c01b0026 0x18fc0208a1b01a6 0x4631b801b0c86 0x124a009c007001a) (w 0x4c320401780c2 0x1c00580048027 0x18fa002c6410026 0x1352005c005002a))) (q (q (w 0x8a4560401380ae 0xa44208012802b 0x3c23984cf0c72 0x14003800d0006) (w 0x5a001c6410016 0x64010805d006e 0x1600185910a22 0xc00382090c7d)) (q (w 0x16c0178a968017 0x1f420b80050696 0xc38985910a22 0x88c38f40058012) (w 0x402783a7000a 0x2c31c800f000e 0x44b880068003 0x4431c40018006)))) (q (q (w 0x66c5164003801a 0x11dc31c80410e26 0x400380030c82 0xe31f802b0c7e) (w 0x1e6c18a84ef02bd 0x67c1d380150a26 0x18e425f831d0e8e 0x18dc00d864308e6)) (q (w 0xc3208007001a 0x1600480010c76 0x140d180290c41 0x3431b801b0c86) (w 0x400180070c82 0x133c09789e0800b 0x24002807d0006 0x70002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h52 h58 h59 h64 h76 h78 h79 h92 h96 h100 h106 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3918 u12 12) u76 76) u78 78)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u36 := (R (R (R Z3928 u12 12) u76 76) u100 100)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1381,Z2466,Z3704⟩,⟨(R u65 Z446 65),(R u36 Z1725 36),Z2771,Z4132⟩,⟨Z936,(R u101 Z1988 101),(R u121 Z2937 121),Z936⟩,⟨(R u21 Z1142 21),Z2222,Z3262,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1496,(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z3895 u12 12) u76 76)⟩,⟨Z554,Z1808,Z2806,Z4165⟩,⟨Z972,(R u36 Z2030 36),(R u121 Z3040 121),Z972⟩,⟨Z1195,(R u14 Z2339 14),(R u96 Z3305 96),Z1195⟩⟩,⟨⟨(R u65 Z128 65),Z1553,(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3937 u12 12) u76 76)⟩,⟨(R u79 Z757 79),(R u101 Z1895 101),Z2842,(R u79 Z757 79)⟩,⟨(R Z1037 u92 92),(R u121 (R u106 Z2093 106) 121),(R u121 Z3138 121),(R Z1037 u92 92)⟩,⟨Z1231,Z2387,Z3424,Z1231⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1596 79),Z2686,Z4046⟩,⟨Z898,(R u101 Z1939 101),Z2901,Z898⟩,⟨(R u21 Z1083 21),Z2170,(R Z3209 u122 122),(R u21 Z1083 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2420,Z3550,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1391 u92 92),Z2485,Z3773⟩,⟨(R u14 Z465 14),(R u106 Z1758 106),Z2790,Z4138⟩,⟨Z945,(R u101 Z1998 101),(R u121 Z2941 121),Z945⟩,⟨(R u85 Z1156 85),(R u106 Z2261 106),Z3293,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u14 Z1510 14),Z2580,Z3908⟩,⟨Z558,(R (R Z1813 u97 97) u100 100),Z2814,Z558⟩,⟨(R Z983 u81 81),Z2046,(R (R Z3100 u92 92) u122 122),(R Z983 u81 81)⟩,⟨(R u96 Z1213 96),(R u14 Z2349 14),(R u96 Z3309 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z141,(R (R Z1577 u15 15) u32 32),Z2642,Z4018⟩,⟨(R u79 Z774 79),(R u37 Z1907 37),Z2852,(R u79 Z774 79)⟩,⟨(R u21 Z1044 21),(R u121 Z2106 121),(R Z3155 u117 117),(R u21 Z1044 21)⟩,⟨(R u57 Z1245 57),Z2399,Z3491,(R u57 Z1245 57)⟩⟩,⟨⟨Z370,(R u96 Z1641 96),(R Z2696 u100 100),Z4056⟩,⟨(R Z906 u17 17),(R u37 Z1959 37),Z2909,(R Z906 u17 17)⟩,⟨(R u85 Z1106 85),Z2188,Z3227,(R u85 Z1106 85)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u79 Z2426 79),Z3632,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1452 21),(R u57 Z2490 57),Z3820⟩,⟨(R (R Z506 u76 76) u78 78),(R u36 Z1771 36),Z2794,Z4144⟩,⟨(R Z957 u17 17),(R u36 Z2016 36),(R u121 Z3026 121),(R Z957 u17 17)⟩,⟨(R u85 Z1166 85),(R Z2299 u173 173),(R u96 Z3297 96),(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u14 Z1520 14),(R Z2591 u122 122),(R (R Z3922 u12 12) u76 76)⟩,⟨(R u14 Z674 14),(R u36 Z1831 36),(R Z2829 u53 53),(R u14 Z674 14)⟩,⟨Z990,(R Z2058 u100 100),Z3105,Z990⟩,⟨(R u96 Z1219 96),(R u106 Z2366 106),Z3319,(R u96 Z1219 96)⟩⟩,⟨⟨(R u36 Z157 36),(R u96 Z1584 96),Z2646,Z4027⟩,⟨(R u14 Z792 14),(R u37 Z1913 37),Z2862,(R u14 Z792 14)⟩,⟨(R u85 Z1062 85),(R u106 Z2156 106),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1062 85)⟩,⟨(R u121 Z1268 121),Z2411,Z3517,(R u121 Z1268 121)⟩⟩,⟨⟨Z405,(R u96 (R Z1653 u92 92) 96),Z2753,Z4063⟩,⟨Z923,(R u37 Z1970 37),(R u57 Z2924 57),Z923⟩,⟨(R u85 Z1111 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1111 85)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2437,Z3645,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1487 85),Z2541,Z3825⟩,⟨(R (R Z533 u12 12) u15 15),(R u36 Z1775 36),Z2799,Z4151⟩,⟨Z968,(R u36 Z2023 36),(R u121 Z3036 121),Z968⟩,⟨(R u85 Z1171 85),Z2325,Z3301,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1537 96),Z2607,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u14 Z687 14),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2838,(R u14 Z687 14)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2064,(R u57 Z3117 57),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1224,(R Z2379 u78 78),Z3325,Z1224⟩⟩,⟨⟨Z179,(R u96 Z1588 96),Z2678,Z4034⟩,⟨(R u96 Z823 96),(R u101 Z1934 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u96 Z823 96)⟩,⟨(R u21 Z1077 21),(R (R u106 Z2166 106) u122 122),Z3192,(R u21 Z1077 21)⟩,⟨(R Z1282 u81 81),(R u79 Z2415 79),Z3524,(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z434 65),(R u96 (R Z1657 u92 92) 96),Z2767,Z4126⟩,⟨Z927,(R Z1983 u167 167),(R u57 Z2928 57),Z927⟩,⟨(R u21 Z1131 21),Z2218,Z3258,(R u21 Z1131 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2457 u44 44) u176 176),Z3665,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1388 u92 92),Z2468,Z3752⟩,⟨(R u65 Z449 65),(R u36 Z1728 36),(R Z2776 u53 53),Z4133⟩,⟨Z941,(R u101 Z1995 101),(R u121 Z2938 121),Z941⟩,⟨(R u21 Z1143 21),(R u106 Z2250 106),Z3263,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1500,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3900⟩,⟨(R u79 Z555 79),Z1809,Z2811,Z4166⟩,⟨Z980,Z2031,(R u121 Z3041 121),Z980⟩,⟨Z1201,Z2343,(R u96 Z3306 96),Z1201⟩⟩,⟨⟨(R u65 Z129 65),Z1566,Z2630,(R (R Z3938 u12 12) u76 76)⟩,⟨(R u79 Z771 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2849,(R u79 Z771 79)⟩,⟨(R Z1039 u92 92),(R u121 (R u106 Z2096 106) 121),(R u121 Z3143 121),(R Z1039 u92 92)⟩,⟨Z1235,Z2388,Z3425,Z1235⟩⟩,⟨⟨(R u79 Z335 79),Z1597,Z2688,Z4048⟩,⟨Z900,(R u101 Z1940 101),Z2906,Z900⟩,⟨(R u21 Z1085 21),Z2181,(R Z3210 u122 122),(R u21 Z1085 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2421 79),Z3608,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1392 u92 92),Z2486,Z3774⟩,⟨(R u14 Z476 14),(R (R Z1761 u97 97) u100 100),Z2791,Z4139⟩,⟨Z946,(R u101 Z2000 101),(R u121 Z2943 121),Z946⟩,⟨(R u85 Z1157 85),(R (R Z2274 u76 76) u100 100),(R u96 Z3294 96),(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u14 Z1517 14),Z2586,Z3910⟩,⟨(R u79 Z657 79),(R (R Z1814 u97 97) u100 100),Z2815,(R u79 Z657 79)⟩,⟨(R Z985 u81 81),Z2047,(R (R Z3101 u92 92) u122 122),(R Z985 u81 81)⟩,⟨Z1214,(R u106 Z2356 106),(R u96 Z3310 96),Z1214⟩⟩,⟨⟨Z147,(R u96 Z1580 96),Z2643,Z4024⟩,⟨(R u79 Z775 79),(R u37 Z1908 37),(R Z2855 u117 117),(R u79 Z775 79)⟩,⟨(R u21 Z1046 21),(R u106 Z2147 106),Z3158,(R u21 Z1046 21)⟩,⟨(R u57 Z1248 57),(R Z2406 u15 15),Z3495,(R u57 Z1248 57)⟩⟩,⟨⟨Z400,(R u96 Z1642 96),(R Z2697 u100 100),Z4057⟩,⟨(R Z908 u17 17),(R u37 Z1960 37),Z2910,(R Z908 u17 17)⟩,⟨(R u85 Z1107 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3231,(R u85 Z1107 85)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u79 Z2427 79),Z3635,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1470 u157 157),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3821⟩,⟨Z512,(R u36 Z1772 36),Z2796,Z4146⟩,⟨(R Z959 u17 17),(R u36 Z2017 36),(R u121 Z3027 121),(R Z959 u17 17)⟩,⟨(R u85 Z1167 85),(R u101 Z2304 101),Z3298,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1527 96),(R Z2592 u122 122),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u14 Z683 14),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2830 u53 53),(R u14 Z683 14)⟩,⟨Z995,(R Z2060 u100 100),(R u57 Z3106 57),Z995⟩,⟨Z1221,(R u106 Z2367 106),Z3321,Z1221⟩⟩,⟨⟨(R u36 Z160 36),(R u96 (R u79 Z1585 79) 96),Z2674,Z4030⟩,⟨(R u96 (R u79 Z811 79) 96),(R Z1931 u166 166),Z2875,(R u96 (R u79 Z811 79) 96)⟩,⟨(R u85 Z1066 85),(R u106 Z2158 106),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1066 85)⟩,⟨(R u121 Z1271 121),(R u79 Z2412 79),Z3519,(R u121 Z1271 121)⟩⟩,⟨⟨Z406,(R u96 (R Z1654 u92 92) 96),Z2764,Z4064⟩,⟨Z924,(R u37 Z1971 37),(R u57 Z2925 57),Z924⟩,⟨(R u85 Z1112 85),Z2205,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1112 85)⟩,⟨Z1341,Z2444,Z3649,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1488 85),Z2548,Z3854⟩,⟨(R (R Z534 u12 12) u15 15),Z1782,(R Z2802 u117 117),Z4162⟩,⟨Z969,Z2025,(R u121 Z3037 121),Z969⟩,⟨Z1180,Z2329,Z3302,Z1180⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1539 96),(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z3932 u12 12) u76 76)⟩,⟨(R u14 Z690 14),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2839,(R u14 Z690 14)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u57 Z2076 57),(R u57 Z3118 57),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1225 96),Z2382,Z3327,(R u96 Z1225 96)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u96 (R u79 Z1589 79) 96),Z2680,Z4041⟩,⟨Z883,(R u101 Z1935 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z883⟩,⟨(R u21 Z1078 21),(R (R u106 Z2167 106) u122 122),(R Z3205 u122 122),(R u21 Z1078 21)⟩,⟨Z1288,Z2416,Z3525,Z1288⟩⟩,⟨⟨(R u65 Z437 65),(R u96 (R Z1658 u92 92) 96),Z2768,Z4129⟩,⟨Z929,(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z929⟩,⟨(R u21 Z1133 21),Z2219,Z3259,(R u21 Z1133 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3668,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1389 u92 92),Z2482,Z3756⟩,⟨Z455,(R (R Z1737 u33 33) u42 42),(R Z2777 u53 53),Z4134⟩,⟨Z943,(R u101 Z1996 101),(R u121 Z2939 121),Z943⟩,⟨(R u21 Z1144 21),(R u106 Z2252 106),Z3291,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u14 Z1506 14),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3901⟩,⟨(R u79 Z556 79),Z1810,Z2812,Z4167⟩,⟨Z981,Z2035,Z3052,Z981⟩,⟨(R Z1203 u32 32),(R u14 Z2344 14),Z3307,(R Z1203 u32 32)⟩⟩,⟨⟨(R u65 Z130 65),Z1571,Z2639,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u79 Z772 79),Z1905,Z2850,(R u79 Z772 79)⟩,⟨(R Z1040 u92 92),(R u121 (R u106 Z2100 106) 121),(R u121 Z3144 121),(R Z1040 u92 92)⟩,⟨(R u57 Z1239 57),Z2390,Z3427,(R u57 Z1239 57)⟩⟩,⟨⟨Z336,(R u79 Z1598 79),Z2691,Z4049⟩,⟨Z901,(R u101 Z1941 101),Z2907,Z901⟩,⟨(R u85 Z1103 85),Z2183,Z3211,(R u85 Z1103 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2424 79),Z3610,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z35,Z1393,Z2487,Z3810⟩,⟨(R u106 Z495 106),Z1765,Z2792,Z4140⟩,⟨Z954,Z2009,(R u121 Z2944 121),Z954⟩,⟨(R u85 Z1158 85),Z2276,Z3295,(R u85 Z1158 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1518,(R Z2588 u122 122),Z3915⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1815 u97 97) u100 100),Z2823,(R (R Z669 u69 69) u78 78)⟩,⟨(R Z988 u81 81),Z2051,(R (R Z3102 u92 92) u122 122),(R Z988 u81 81)⟩,⟨(R u96 Z1216 96),Z2358,Z3317,(R u96 Z1216 96)⟩⟩,⟨⟨(R u36 Z151 36),(R u96 (R u79 Z1582 79) 96),Z2644,Z4025⟩,⟨(R u79 Z776 79),(R u37 Z1910 37),(R Z2856 u117 117),(R u79 Z776 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u106 Z2152 106),Z3166,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 Z1251 57),(R Z2408 u15 15),Z3501,(R u57 Z1251 57)⟩⟩,⟨⟨Z403,(R u96 Z1647 96),(R Z2698 u100 100),Z4058⟩,⟨Z920,(R u37 Z1961 37),Z2911,Z920⟩,⟨(R u85 Z1109 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1109 85)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u79 Z2428 79),Z3639,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1475 85),(R u121 Z2516 121),Z3823⟩,⟨Z528,(R u36 Z1773 36),Z2797,Z4147⟩,⟨(R Z962 u17 17),Z2019,(R u121 Z3028 121),(R Z962 u17 17)⟩,⟨(R u85 Z1168 85),(R u101 Z2311 101),(R u96 Z3299 96),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1530 96),(R Z2593 u122 122),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u14 Z684 14),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2832 u53 53),(R u14 Z684 14)⟩,⟨Z1001,(R Z2062 u100 100),(R u57 Z3111 57),Z1001⟩,⟨(R u96 Z1222 96),Z2369,Z3322,(R u96 Z1222 96)⟩⟩,⟨⟨(R Z162 u12 12),(R u96 Z1586 96),Z2675,Z4032⟩,⟨(R u79 Z812 79),(R u101 Z1932 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u79 Z812 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u106 Z2161 106),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u121 Z1274 121),Z2413,Z3521,(R u121 Z1274 121)⟩⟩,⟨⟨(R u1 Z408 1),(R u96 (R Z1655 u92 92) 96),Z2765,Z4124⟩,⟨Z925,(R u37 Z1972 37),(R u57 Z2926 57),Z925⟩,⟨Z1129,Z2214,Z3246,Z1129⟩,⟨Z1353,Z2450,Z3661,Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1490 85),Z2560,Z3866⟩,⟨(R u79 Z550 79),Z1785,(R Z2803 u117 117),Z4163⟩,⟨Z970,(R u36 Z2028 36),(R u121 Z3038 121),Z970⟩,⟨Z1182,Z2332,(R u96 Z3303 96),Z1182⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1541 96),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3933 u12 12) u76 76)⟩,⟨(R u79 Z751 79),(R u101 Z1889 101),Z2840,(R u79 Z751 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u57 Z2080 57),(R u121 Z3132 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1226 96),Z2383,Z3328,(R u96 Z1226 96)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1592,Z2682,Z4042⟩,⟨Z894,(R u101 Z1936 101),Z2889,Z894⟩,⟨(R u21 Z1080 21),(R (R u106 Z2168 106) u122 122),(R Z3206 u122 122),(R u21 Z1080 21)⟩,⟨Z1305,(R u79 Z2417 79),Z3545,Z1305⟩⟩,⟨⟨(R u65 Z440 65),Z1712,Z2769,Z4130⟩,⟨(R Z930 u81 81),(R u101 Z1986 101),(R u121 Z2935 121),(R Z930 u81 81)⟩,⟨(R u21 Z1140 21),Z2220,Z3260,(R u21 Z1140 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1390 u92 92),Z2484,Z3769⟩,⟨Z459,(R u106 Z1755 106),(R Z2778 u53 53),Z4137⟩,⟨Z944,(R u101 Z1997 101),(R u121 Z2940 121),Z944⟩,⟨(R Z1154 u151 151),Z2255,Z3292,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z71 65),Z1507,Z2579,Z3902⟩,⟨(R u79 Z557 79),Z1811,Z2813,(R u79 Z557 79)⟩,⟨Z982,Z2045,(R Z3099 u122 122),Z982⟩,⟨(R Z1206 u32 32),(R u14 Z2345 14),(R u96 Z3308 96),(R Z1206 u32 32)⟩⟩,⟨⟨Z139,(R (R Z1574 u15 15) u32 32),Z2641,Z4017⟩,⟨(R u79 Z773 79),(R u37 Z1906 37),Z2851,(R u79 Z773 79)⟩,⟨(R Z1041 u92 92),(R u121 Z2102 121),(R u121 Z3150 121),(R Z1041 u92 92)⟩,⟨(R u57 Z1242 57),Z2394,Z3488,(R u57 Z1242 57)⟩⟩,⟨⟨Z345,(R u79 Z1599 79),(R Z2694 u100 100),Z4055⟩,⟨Z903,Z1958,Z2908,Z903⟩,⟨(R u85 Z1104 85),Z2185,Z3225,(R u85 Z1104 85)⟩,⟨Z1319,Z2425,Z3611,Z1319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1449 21),Z2488,Z3816⟩,⟨(R u106 Z505 106),(R u36 Z1770 36),Z2793,Z4141⟩,⟨Z956,Z2011,(R (R u121 Z2945 121) u122 122),Z956⟩,⟨(R u85 Z1159 85),(R u37 Z2278 37),Z3296,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u14 Z1519 14),(R Z2589 u122 122),Z3917⟩,⟨(R u14 Z672 14),(R u36 Z1825 36),Z2824,(R u14 Z672 14)⟩,⟨Z989,Z2052,(R (R Z3104 u92 92) u122 122),Z989⟩,⟨(R u96 Z1217 96),(R u106 Z2361 106),Z3318,(R u96 Z1217 96)⟩⟩,⟨⟨Z153,(R u96 Z1583 96),Z2645,Z4026⟩,⟨Z777,(R u37 Z1911 37),Z2859,Z777⟩,⟨(R u85 Z1060 85),(R u106 Z2154 106),Z3178,(R u85 Z1060 85)⟩,⟨(R u121 Z1265 121),Z2409,Z3505,(R u121 Z1265 121)⟩⟩,⟨⟨Z404,(R u96 Z1648 96),(R Z2699 u100 100),Z4061⟩,⟨Z922,(R u37 Z1969 37),(R u57 Z2923 57),Z922⟩,⟨(R u85 Z1110 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1110 85)⟩,⟨(R Z1339 u122 122),Z2435,Z3642,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1482 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3824⟩,⟨Z532,(R u36 Z1774 36),Z2798,Z4150⟩,⟨Z967,(R u36 Z2022 36),(R u121 Z3029 121),Z967⟩,⟨(R u85 Z1170 85),(R u101 Z2322 101),(R u96 Z3300 96),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1533,Z2594,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u14 Z685 14),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2837,(R u14 Z685 14)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2063 u100 100),(R u57 Z3112 57),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1223 96),(R u106 Z2372 106),Z3323,(R u96 Z1223 96)⟩⟩,⟨⟨Z173,(R u96 (R u79 Z1587 79) 96),Z2677,Z4033⟩,⟨(R u96 (R u79 Z813 79) 96),(R u101 Z1933 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u96 (R u79 Z813 79) 96)⟩,⟨Z1076,(R (R u106 Z2164 106) u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1076⟩,⟨(R u121 Z1277 121),Z2414,Z3522,(R u121 Z1277 121)⟩⟩,⟨⟨(R u1 Z420 1),(R u96 Z1656 96),Z2766,Z4125⟩,⟨Z926,(R u37 Z1974 37),(R u57 Z2927 57),Z926⟩,⟨(R u21 Z1130 21),Z2217,Z3252,(R u21 Z1130 21)⟩,⟨Z1358,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1493 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3868⟩,⟨(R u79 Z551 79),(R Z1791 u33 33),(R Z2804 u117 117),Z4164⟩,⟨Z971,(R u36 Z2029 36),(R u121 Z3039 121),Z971⟩,⟨Z1189,(R u14 Z2333 14),Z3304,Z1189⟩⟩,⟨⟨(R u65 Z127 65),Z1544,(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3936 u12 12) u76 76)⟩,⟨(R u79 Z756 79),(R u101 Z1891 101),Z2841,(R u79 Z756 79)⟩,⟨(R Z1036 u92 92),(R (R Z2086 u33 33) u42 42),(R u121 Z3137 121),(R Z1036 u92 92)⟩,⟨(R u96 Z1228 96),Z2385,Z3352,(R u96 Z1228 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1595 79),Z2684,Z4043⟩,⟨Z897,(R u101 Z1937 101),Z2892,Z897⟩,⟨(R u21 Z1081 21),(R (R u106 Z2169 106) u122 122),(R Z3207 u122 122),(R u21 Z1081 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2418 79),Z3546,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z443 65),(R u36 Z1724 36),Z2770,Z4131⟩,⟨(R Z932 u81 81),(R u101 Z1987 101),(R u121 Z2936 121),(R Z932 u81 81)⟩,⟨(R u21 Z1141 21),Z2221,Z3261,(R u21 Z1141 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
