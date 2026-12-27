import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2755665 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 109960827043856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 56630687899719) (lf 909419)) (node (node (lf 92919001325701) (lf 100066832859176) (lf 92919001325701) (lf 92919001325701)) (lf 4228259887) (lf 8707854109071898083468) (lf 2089087)) (node (node (lf 12282175639) (lf 123158724870216) (lf 12282175639) (lf 12282175639)) (lf 1396149973036613654) (lf 999917878962077846) (lf 3424553)) (node (lf 855771900466610318) (lf 851282596235411612) (lf 141302345490653) (lf 3490133))) (node (node (node (lf 10000343173) (lf 109961363914776) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 7896134315035445444742) (lf 13503516619794991923246)) (node (node (lf 918828891648401540) (lf 13087703092) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 16040714383) (lf 17249067201)) (node (node (lf 153933305790472) (lf 16644833376) (lf 153933305790472) (lf 153933305790472)) (lf 12953493657) (lf 1117015867454455960) (lf 3424565)) (node (lf 10625612834976674545680) (lf 12953575599) (lf 59930430971973) (lf 3539297))) (node (node (node (lf 11208302727) (lf 117658213859356) (lf 11208302727) (lf 11208302727)) (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 1153052362330144976)) (node (node (lf 6493974569610265067656) (lf 125356540198966) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460911) (lf 123709085556937) (lf 3350935)) (node (lf 120407060603027) (lf 8254890043) (lf 69825498701915) (lf 3350935)) (node (lf 123708011454621) (lf 1441187619047702560) (lf 13208337187768711561254) (lf 3309933))) (node (node (node (lf 40133852209157) (lf 13423108168) (lf 40133852209157) (lf 40133852209157)) (lf 4094009381) (lf 1679437) (lf 17249018073)) (node (node (lf 99516339658901) (lf 139650862661696) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 22817685572) (lf 3522841)) (node (lf 8117414157133615939732) (lf 4362575925) (lf 140202699612375) (lf 3457353)) (node (lf 55528894308389) (lf 5167980613) (lf 15638257893) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 126453501706256) (lf 1204359) (lf 1204359)) (lf 30239724199943) (lf 56630687883271) (lf 1958123)) (node (node (lf 110512261177481) (lf 109962437656616) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 7449747535) (lf 1720444884831944766)) (node (node (lf 12282159251) (lf 16644636744) (lf 12282159251) (lf 12282159251)) (lf 104465886920854) (lf 122060220711062) (lf 3162411)) (node (lf 999903581619536014) (lf 35738356211759) (lf 9445746397716005191888) (lf 3424599))) (node (node (node (lf 11074117765) (lf 126454038577176) (lf 11074117765) (lf 11074117765)) (lf 57727649128487) (lf 1646665) (lf 16040911023)) (node (node (lf 13892722831) (lf 125356405981236) (lf 13892722831) (lf 13892722831)) (lf 35737416622121) (lf 53331750412305) (lf 141303956119745)) (node (node (lf 10268893321) (lf 15772450916) (lf 10268893321) (lf 10268893321)) (lf 16711590041) (lf 6376087579) (lf 3359031)) (node (lf 12953329821) (lf 140200551866551) (lf 13134568226422340206628) (lf 3457381))) (node (node (node (lf 11208417415) (lf 139648446742556) (lf 11208417415) (lf 11208417415)) (lf 876591) (lf 8560262142083443753096) (lf 1153052362061512880)) (node (node (lf 7674638256168252833928) (lf 16644489270) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 123709085556881) (lf 3547567)) (node (lf 1279055281669775386) (lf 12819341499) (lf 69825364451415) (lf 3473729)) (node (lf 123708011454609) (lf 12953575585) (lf 131407143297191) (lf 3482023))) (node (node (node (lf 40134926016521) (lf 15033720928) (lf 40134926016521) (lf 40134926016521)) (lf 11879686309) (lf 7315497029) (lf 17249018073)) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (lf 169328817643570) (lf 2785348) (lf 3440925)) (node (lf 12819112091) (lf 33538661785629) (lf 14967038159) (lf 3195211)) (node (lf 88253503491431971867082756) (lf 55530236715013) (lf 15638257833) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 10200834072) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 118211393167559) (lf 13429720636300764741676)) (node (node (lf 42333143965709) (lf 126455112319016) (lf 42333143965709) (lf 42333143965709)) (lf 11879702695) (lf 14027448519) (lf 140754603065534)) (node (node (lf 14429642887) (lf 126458199326806) (lf 14429642887) (lf 14429642887)) (lf 16711606453) (lf 136903762043081) (lf 3309867)) (node (lf 35736342732825) (lf 69823216672815) (lf 9445746397715736690848) (lf 3211615))) (node (node (node (lf 7231862348606289805445) (lf 139648178307096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929608) (lf 12101532530700077023300) (lf 140203773452495)) (node (node (lf 927837190414786694) (lf 16644472884) (lf 927837190414786694) (lf 927837190414786694)) (lf 26941055115281) (lf 12396576851988690042896) (lf 3187075)) (node (node (lf 14563877001) (lf 15772467302) (lf 14563877001) (lf 14563877001)) (lf 16711491737) (lf 14967070875) (lf 3506487)) (node (lf 12953329809) (lf 17114325175) (lf 1892455) (lf 3408231))) (node (node (node (lf 1122313) (lf 12080930868) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 1695949) (lf 1007667)) (node (node (lf 10134659219) (lf 109964048269376) (lf 10134659219) (lf 10134659219)) (lf 12953460905) (lf 14027399313) (lf 3244301)) (node (lf 121506840682651) (lf 1548349) (lf 140202833862875) (lf 3178821)) (node (lf 417827) (lf 1597507) (lf 127558852591782) (lf 3539315))) (node (node (node (lf 92918464454791) (lf 15436374118) (lf 92918464454791) (lf 92918464454791)) (lf 11611185293) (lf 14832771277) (lf 1007675)) (node (node (lf 47830433718279) (lf 15302418532) (lf 47830433718279) (lf 47830433718279)) (lf 1482917) (lf 1540282755446358038) (lf 3293473)) (node (lf 14966546583) (lf 106115557187765) (lf 1843297) (lf 3178833)) (node (lf 125905692598437) (lf 125907840344261) (lf 16712016101) (lf 3506559)))) (node (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (lf 127005875298439) (lf 127007083520135) (lf 1067481769849749676)) (node (node (lf 112710479126669) (lf 139649252048936) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 14966972615) (lf 17249067257)) (node (node (lf 18143619768329) (lf 139652339056726) (lf 18143619768329) (lf 18143619768329)) (lf 12282306713) (lf 123709622395033) (lf 3309873)) (node (lf 35736342700049) (lf 12953575611) (lf 1876069) (lf 3408225))) (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 11342749833) (lf 119310502125765) (lf 17248936145)) (node (node (lf 44533509398537) (lf 13087719478) (lf 44533509398537) (lf 44533509398537)) (lf 11215908654132681342992) (lf 114912858284177) (lf 3252619)) (node (node (lf 1270064576834265106) (lf 2031851) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1116998272919339160) (lf 123160135155916) (lf 3178813)) (node (lf 106113677893785) (lf 35738356260913) (lf 57731273252903) (lf 3539303))) (node (node (node (lf 40134925950983) (lf 12886237248) (lf 40134925950983) (lf 40134925950983)) (lf 3288703013) (lf 1794255) (lf 1666398938913718322)) (node (node (lf 86321931657363) (lf 126456722931776) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 745555) (lf 3408153)) (node (lf 121508719730837) (lf 4094124085) (lf 15101321431) (lf 3342663)) (node (lf 1351717) (lf 811075) (lf 57731273498665) (lf 3219847))) (node (node (node (lf 110512261111943) (lf 2031779) (lf 110512261111943) (lf 110512261111943)) (lf 15906218125) (lf 13758931085) (lf 208915397443644)) (node (node (lf 10256777044238822162438) (lf 2031811) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 34638307581975) (lf 122610110881943) (lf 3211559)) (node (lf 12819030159) (lf 106115557138589) (lf 1585320401457250336) (lf 3375445)) (node (lf 8412490009117514285188) (lf 1026930679425286276) (lf 16712016041) (lf 92368640737296))))) (node (node (node (node (node (lf 1106053) (lf 117657408552976) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 47833655336967) (lf 876643)) (node (node (lf 110511187370117) (lf 105564391079976) (lf 110511187370117) (lf 110511187370117)) (lf 7449485359) (lf 1695823) (lf 69826438225983)) (node (node (lf 14429659287) (lf 125357748158536) (lf 14429659287) (lf 14429659287)) (lf 12819292327) (lf 122060287959190) (lf 3457321)) (node (lf 999887088542466190) (lf 1564735) (lf 123709890961617) (lf 3539285))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 8486430125394151096454) (lf 13503584176538449985582)) (node (node (lf 918828892453707908) (lf 109963242962996) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452239) (lf 8781650092566125265038) (lf 141304358772929)) (node (node (lf 1261025489527685128) (lf 139653010145376) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711688373) (lf 1794139) (lf 3473717)) (node (lf 10625756967207516209168) (lf 140200686117039) (lf 59930430971941) (lf 3342691))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (lf 385069) (lf 8560226109437932765320) (lf 1153052362330144944)) (node (node (lf 7674566190327676371080) (lf 126456051843126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702673) (lf 14027432137) (lf 3416479)) (node (lf 120409073885339) (lf 4228341787) (lf 53332690001999) (lf 3375425)) (node (lf 106113677861009) (lf 1441187619047604256) (lf 13208364209916567142438) (lf 3211631))) (node (node (node (lf 40134925950981) (lf 14362001443) (lf 40134925950981) (lf 40134925950981)) (lf 7315234853) (lf 5436448837) (lf 2105593)) (node (node (lf 99516071190661) (lf 13422362691) (lf 99516071190661) (lf 99516071190661)) (lf 33538661834789) (lf 2785362) (lf 3244315)) (node (lf 8117414157133615939724) (lf 35738221912093) (lf 14967070935) (lf 3490121)) (node (lf 55528088969221) (lf 55530505183301) (lf 136904835916005) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 16644177936) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 98530627489893313900199942) (lf 1941613)) (node (node (lf 110512261243017) (lf 117659019165736) (lf 110512261243017) (lf 110512261243017)) (lf 4228243471) (lf 6375989319) (lf 1720444884026638398)) (node (node (lf 14429642899) (lf 139651399532616) (lf 14429642899) (lf 14429642899)) (lf 12953510069) (lf 123709622509769) (lf 3195179)) (node (lf 999903581216882830) (lf 69823350956087) (lf 8302034753247350751392) (lf 3473751))) (node (node (node (lf 13221601413) (lf 10201423896) (lf 13221601413) (lf 13221601413)) (lf 10920688686960707141640) (lf 44535120453701) (lf 17114718415)) (node (node (lf 11745222791) (lf 126455917625396) (lf 11745222791) (lf 11745222791)) (lf 26941189333009) (lf 53331750395977) (lf 17248821441)) (node (node (lf 14563877015) (lf 16644866148) (lf 14563877015) (lf 14563877015)) (lf 12953395353) (lf 8255135771) (lf 3408183)) (node (lf 15100813469) (lf 17114325179) (lf 13134550210374361710628) (lf 3506533))) (node (node (node (lf 13355901063) (lf 11274616867) (lf 13355901063) (lf 13355901063)) (lf 10994736881380318609442) (lf 745549) (lf 1153051262549885104)) (node (node (lf 1204243) (lf 139650191573046) (lf 1204243) (lf 1204243)) (lf 12953460909) (lf 14027432081) (lf 3383707)) (node (lf 10478020867438799962124) (lf 12685107355) (lf 69825364418639) (lf 3506497)) (node (lf 1335331) (lf 12953559217) (lf 130857454854342) (lf 3359091))) (node (node (node (lf 40134926082057) (lf 15301640227) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 5167947789) (lf 16712016089)) (node (node (lf 30238247673875) (lf 15033172035) (lf 30238247673875) (lf 30238247673875)) (lf 169328347856932) (lf 1761367) (lf 3490077)) (node (lf 12819112087) (lf 4094074925) (lf 17114587351) (lf 3244363)) (node (lf 88255274378863047984037892) (lf 6778626117) (lf 136904835915977) (lf 3408255)))) (node (node (node (node (lf 873787397950718084) (lf 10939990040) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875314855) (lf 127007486189767) (lf 15906676941)) (node (node (lf 9887797121270329483268) (lf 11275165736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819243183) (lf 14966989007) (lf 140754602934462)) (node (node (lf 14429905047) (lf 14362173526) (lf 14429905047) (lf 14429905047)) (lf 12953510057) (lf 119311441666201) (lf 3326251)) (node (lf 53328528777241) (lf 11732417495893935570990) (lf 9445746396616225063072) (lf 3293535))) (node (node (node (lf 1543577607) (lf 10469269532) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331913224) (lf 12101532526851584983048) (lf 140203773255855)) (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 12396644407632502292496) (lf 3195139)) (node (node (lf 7969714099905612644488) (lf 16644882534) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 864791196094234776) (lf 122060556427418) (lf 3522871)) (node (lf 15100813457) (lf 17114325167) (lf 57731273482279) (lf 3424615))) (node (node (node (lf 13745036271623) (lf 12214255651) (lf 13745036271623) (lf 13745036271623)) (lf 1925295) (lf 1679555) (lf 811091)) (node (node (lf 10403094675) (lf 117660629778496) (lf 10403094675) (lf 10403094675)) (lf 11879653521) (lf 15101206673) (lf 3326221)) (node (lf 121506572230805) (lf 35738222026805) (lf 15101321435) (lf 3293509)) (node (lf 811043) (lf 565315) (lf 1071984270166769830) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 1925155) (lf 110510650499207) (lf 110510650499207)) (lf 15906218149) (lf 15906513101) (lf 8523833435)) (node (node (lf 47832447000599) (lf 15435874371) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 1540278906820018198) (lf 3178789)) (node (lf 12819062927) (lf 106115557187741) (lf 193520556818512) (lf 3211601)) (node (lf 99517145063557) (lf 112713432342661) (lf 15638241481) (lf 3539327)))) (node (node (node (node (lf 4630585349) (lf 105563317338136) (lf 4630585349) (lf 4630585349)) (lf 6715398561535624495238) (lf 127008023109831) (lf 1957999)) (node (node (lf 95118293049477) (lf 100067638165556) (lf 95118293049477) (lf 95118293049477)) (lf 11745419407) (lf 16040714439) (lf 141304358969569)) (node (node (lf 1261025489527685128) (lf 125359358771296) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711606441) (lf 136904298930329) (lf 3326257)) (node (lf 53328528744465) (lf 140200686117051) (lf 59930430972003) (lf 3440993))) (node (node (node (lf 4764917767) (lf 105563585773596) (lf 4764917767) (lf 4764917767)) (lf 128104447385737) (lf 119311039013063) (lf 17248919761)) (node (node (lf 114909770817679) (lf 109963377180726) (lf 114909770817679) (lf 114909770817679)) (lf 97318524493969) (lf 15101206735) (lf 3260675)) (node (node (lf 10537361555) (lf 17047576702) (lf 10537361555) (lf 10537361555)) (lf 1531963) (lf 121510666272924) (lf 3211583)) (node (lf 123705863938201) (lf 35738356260897) (lf 61029808136231) (lf 3228009))) (node (node (node (lf 13745036271621) (lf 1335363) (lf 13745036271621) (lf 13745036271621)) (lf 4094042157) (lf 1925327) (lf 2040037)) (node (node (lf 99516071190675) (lf 12885778496) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 679955) (lf 3424537)) (node (lf 121508719730829) (lf 4094124061) (lf 140202833862863) (lf 3375433)) (node (lf 29140078370853) (lf 1614019) (lf 57731273269289) (lf 3375485))) (node (node (node (lf 84122371432581) (lf 17046683683) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488437388) (lf 15906611405) (lf 25502367804)) (node (node (lf 10268893331) (lf 17046683715) (lf 10268893331) (lf 10268893331)) (lf 1396149973036711974) (lf 119311441649815) (lf 3309863)) (node (lf 14966513807) (lf 106115557073053) (lf 1585320401457250336) (lf 3391829)) (node (lf 8412526037914533249156) (lf 1026932878448541828) (lf 15638012073) (lf 98965710602256))))) (node (node (node (node (node (lf 1335429) (lf 123154966773776) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 56630687948871) (lf 1007723)) (node (node (lf 110512261111941) (lf 11274838056) (lf 110512261111941) (lf 110512261111941)) (lf 4228243495) (lf 5436465223) (lf 1720444884832075870)) (node (node (lf 118207768879239) (lf 126457259802696) (lf 118207768879239) (lf 118207768879239)) (lf 12819292311) (lf 118761685827734) (lf 3506473)) (node (lf 999903581619568790) (lf 35738356244535) (lf 141302345474257) (lf 3359063))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 8486466154191170060422) (lf 17114718439)) (node (node (lf 9731956871) (lf 117659824472116) (lf 9731956871) (lf 9731956871)) (lf 8781505959783715618958) (lf 1712209) (lf 17249018081)) (node (node (lf 153933775577096) (lf 126459138850916) (lf 153933775577096) (lf 153933775577096)) (lf 12148088985) (lf 6376087635) (lf 3506485)) (node (lf 10805813401) (lf 17114341567) (lf 59930162274341) (lf 3391845))) (node (node (node (lf 11208351879) (lf 125354795368476) (lf 11208351879) (lf 11208351879)) (lf 483373) (lf 8560262138234951729288) (lf 1071986469257216176)) (node (node (lf 7674638256168252850316) (lf 12214689846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318390276241) (lf 114912724066449) (lf 3449251)) (node (lf 981886983818403986) (lf 8254873627) (lf 69825498701911) (lf 3408193)) (node (lf 123705863905425) (lf 1441187618913386528) (lf 13208364209366475784230) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 14362632278) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 7315529805) (lf 2040041)) (node (node (lf 99516339626117) (lf 13423370312) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136125476) (lf 22817685572) (lf 3277083)) (node (lf 8117414157133615890572) (lf 4362575917) (lf 17114587355) (lf 3539273)) (node (lf 55528894341157) (lf 6778593349) (lf 16712016103) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 139647641436176) (lf 1597575) (lf 1597575)) (lf 56628540137479) (lf 98531217785703672605851654) (lf 7315693645)) (node (node (lf 7379454317793297612932) (lf 123156577386536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449600047) (lf 7449731143) (lf 14093884496544365527102)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 12282405033) (lf 136904298930391) (lf 3244331)) (node (lf 1318945) (lf 69823350956079) (lf 9445746397716005191840) (lf 3490135))) (node (node (node (lf 11074183301) (lf 15771828248) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929636) (lf 40136939708425) (lf 17114718383)) (node (node (lf 13892706439) (lf 12080472116) (lf 13892706439) (lf 13892706439)) (lf 35737416622097) (lf 53331750395921) (lf 1157564758855778496)) (node (node (lf 10268876937) (lf 139653278580836) (lf 10268876937) (lf 10268876937)) (lf 16711688361) (lf 14967087323) (lf 3424567)) (node (lf 10805780625) (lf 12819292335) (lf 13134568226422339960868) (lf 3539301))) (node (node (node (lf 13356032135) (lf 11275624488) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 745551) (lf 1007715)) (node (node (lf 1812127763) (lf 12885450816) (lf 1812127763) (lf 1812127763)) (lf 11879686289) (lf 15101206729) (lf 3178761)) (node (lf 1279055281468424204) (lf 12819325083) (lf 12913288357382577635406) (lf 3522881)) (node (lf 303139) (lf 12953460897) (lf 130857454854310) (lf 3391859))) (node (node (node (lf 79791760533807327459983364) (lf 15302156388) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906250925) (lf 7315496973) (lf 1040507)) (node (node (lf 47830433718291) (lf 15033983072) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136125476) (lf 52232641372183) (lf 3522845)) (node (lf 10403111055) (lf 4094074909) (lf 17114587343) (lf 3293515)) (node (lf 88255274414894044026257412) (lf 6778560517) (lf 136904835915945) (lf 3441023)))) (node (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 127008023060679) (lf 15906676909)) (node (node (lf 86321394720901) (lf 15771959336) (lf 86321394720901) (lf 86321394720901)) (lf 11879702671) (lf 16040730831) (lf 1153061708313116862)) (node (node (lf 118209782145159) (lf 15772336214) (lf 118209782145159) (lf 118209782145159)) (lf 12953510041) (lf 136903762043033) (lf 3457327)) (node (lf 35736342732817) (lf 11732696719620923932718) (lf 6913040483) (lf 3318163))) (node (node (node (lf 2617319431) (lf 92369446043676) (lf 2617319431) (lf 2617319431)) (lf 11879653543) (lf 12101532530700077023240) (lf 9372022478413690945710)) (node (node (lf 26939175837705) (lf 105565330604086) (lf 26939175837705) (lf 26939175837705)) (lf 35737416572945) (lf 123709085573321) (lf 3219847)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (lf 1116998272919437480) (lf 123709890977949) (lf 3359035)) (node (lf 15101075617) (lf 9371810785588751548590) (lf 61029942616135) (lf 3457383))) (node (node (node (lf 22541666164743) (lf 12215148598) (lf 22541666164743) (lf 22541666164743)) (lf 1053944579064430754) (lf 1794253) (lf 811059)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 12953460881) (lf 8265082710607389065360) (lf 3277079)) (node (lf 103914386186381) (lf 35738222026781) (lf 123710025162959) (lf 3211591)) (node (lf 1351843) (lf 581699) (lf 1908841) (lf 3449251))) (node (node (node (lf 92919001325703) (lf 1925283) (lf 92919001325703) (lf 92919001325703)) (lf 12684992653) (lf 14832738501) (lf 8523833403)) (node (node (lf 47832446984211) (lf 1925187) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680295) (lf 1540282755446259734) (lf 3227941)) (node (lf 14966546575) (lf 103916399665309) (lf 1585320401457250336) (lf 3293521)) (node (lf 99517413499013) (lf 125907571875973) (lf 15638241449) (lf 83572547584016)))) (node (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 118211393151111) (lf 69826438291535)) (node (node (lf 112710479093893) (lf 105565196386356) (lf 112710479093893) (lf 112710479093893)) (lf 16040452263) (lf 13893165199) (lf 141304358969537)) (node (node (lf 1261025489527685128) (lf 126458870415456) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711606425) (lf 136903761928345) (lf 3375413)) (node (lf 53330676293657) (lf 12953575607) (lf 59930162520133) (lf 3490145))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (lf 11879653513) (lf 119310502109321) (lf 17248886993)) (node (node (lf 114908697043081) (lf 117659958689846) (lf 114908697043081) (lf 114908697043081)) (lf 11879702697) (lf 123709085573265) (lf 3293443)) (node (node (lf 12550643867) (lf 17047683198) (lf 12550643867) (lf 12550643867)) (lf 4228358203) (lf 1826911) (lf 3277119)) (node (lf 106113677893777) (lf 11806208975238779502624) (lf 13208364209916567371846) (lf 3178861))) (node (node (node (lf 22541129293829) (lf 1597603) (lf 22541129293829) (lf 22541129293829)) (lf 3288702989) (lf 1794243) (lf 2039989)) (node (node (lf 99516339626131) (lf 15772155968) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 6107619411) (lf 3473689)) (node (lf 6936696433977169445004) (lf 35738221977645) (lf 15101321423) (lf 3408201)) (node (lf 55528357437477) (lf 1630403) (lf 57731139051561) (lf 3391869))) (node (node (node (lf 92918464454789) (lf 17046986878) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 14832738445) (lf 208915397443644)) (node (node (lf 118207768879251) (lf 17047249022) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973036711958) (lf 122609976533143) (lf 3375401)) (node (lf 14966841495) (lf 103915996946589) (lf 193520556703776) (lf 3424597)) (node (lf 1368103) (lf 1630279) (lf 136904835670185) (lf 100065222246416))))) (node (node (node (node (node (lf 1597573) (lf 125353990062096) (lf 1597573) (lf 1597573)) (lf 56627600613383) (lf 56630151012359) (lf 1941739)) (node (node (lf 110511187435657) (lf 13087604776) (lf 110511187435657) (lf 110511187435657)) (lf 3154436111) (lf 6376005711) (lf 1720444884832075838)) (node (node (lf 118209782161559) (lf 13422649416) (lf 118209782161559) (lf 118209782161559)) (lf 12282290327) (lf 999917878962077846) (lf 3522857)) (node (lf 999903581619568782) (lf 69823350956091) (lf 123709890896033) (lf 3408215))) (node (node (node (lf 10000375941) (lf 125354526933016) (lf 10000375941) (lf 10000375941)) (lf 22542605918217) (lf 8486466157489704943750) (lf 16040911055)) (node (node (lf 11745239183) (lf 123157382692916) (lf 11745239183) (lf 11745239183)) (lf 1450033) (lf 53331750412361) (lf 17249018049)) (node (node (lf 10805780631) (lf 15301697636) (lf 10805780631) (lf 10805780631)) (lf 16711590057) (lf 8255168603) (lf 3522869)) (node (lf 10805813393) (lf 12819325111) (lf 13134568226422340206660) (lf 3424613))) (node (node (node (lf 13355835527) (lf 16644276252) (lf 13355835527) (lf 13355835527)) (lf 483375) (lf 8560262142083443769480) (lf 1153052362329948336)) (node (node (lf 7674638256168252850312) (lf 15772074038) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686313) (lf 15101206733) (lf 3514795)) (node (lf 1286173) (lf 94905178124558541550665754) (lf 69825498701903) (lf 3440961)) (node (lf 123708011454617) (lf 12953575601) (lf 128108608413863) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 15033172003) (lf 40133852274697) (lf 40133852274697)) (lf 7315234829) (lf 5436448781) (lf 2040025)) (node (node (lf 810731505810817156) (lf 14362001475) (lf 810731505810817156) (lf 810731505810817156)) (lf 1387141674136125476) (lf 22817685572) (lf 3326235)) (node (lf 10805797015) (lf 4362575901) (lf 140202699579599) (lf 3162443)) (node (lf 55528894275589) (lf 4899512325) (lf 15638257865) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 98531217821735768159698950) (lf 7315693613)) (node (node (lf 15944059559941) (lf 125355600674856) (lf 15944059559941) (lf 15944059559941)) (lf 91277957943850287122137102) (lf 7449862223) (lf 140754603065566)) (node (node (lf 12282159239) (lf 125358687682646) (lf 12282159239) (lf 12282159239)) (lf 12282405017) (lf 123709622509721) (lf 3260715)) (node (lf 18143888220177) (lf 69823216705591) (lf 9445746397716005126304) (lf 3539287))) (node (node (node (lf 13221666949) (lf 16644243480) (lf 13221666949) (lf 13221666949)) (lf 10920940888539839889416) (lf 44535120437257) (lf 16040714415)) (node (node (lf 13892968591) (lf 15772057652) (lf 13892968591) (lf 13892968591)) (lf 35737416605737) (lf 53331750363153) (lf 3162371)) (node (node (lf 14563877013) (lf 15435915366) (lf 14563877013) (lf 14563877013)) (lf 16711688345) (lf 14832853147) (lf 3473719)) (node (lf 15100813465) (lf 140200551833775) (lf 1062977070777794724) (lf 3359079))) (node (node (node (lf 7305658333200028598407) (lf 12080021539) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532077) (lf 12175328519692063703106) (lf 1007699)) (node (node (lf 5570224147) (lf 13087801408) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 123709085524113) (lf 3178765)) (node (lf 1279055281669775372) (lf 104466222637210) (lf 123710025195735) (lf 3547567)) (node (lf 319523) (lf 9445602264933595480224) (lf 1071984270166769830) (lf 3506547))) (node (node (node (lf 84122371432583) (lf 15435874339) (lf 84122371432583) (lf 84122371432583)) (lf 12684992677) (lf 14027432133) (lf 1007707)) (node (node (lf 30238247673863) (lf 15301640259) (lf 30238247673863) (lf 30238247673863)) (lf 169328817643556) (lf 1540282755446358086) (lf 3211553)) (node (lf 12819062935) (lf 95507501207548606221221916) (lf 9371954918371161194702) (lf 3342667)) (node (lf 95119098552453) (lf 97926681079912863791333380) (lf 128108608430249) (lf 3473791)))) (node (node (node (node (lf 872488965) (lf 98966247473176) (lf 872488965) (lf 872488965)) (lf 127005875364007) (lf 118210990497927) (lf 15906480301)) (node (node (lf 95118293082253) (lf 16644374568) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 14027448463) (lf 140203706269886)) (node (node (lf 1253401) (lf 16644751446) (lf 1253401) (lf 1253401)) (lf 16711688375) (lf 136904298930377) (lf 3178801)) (node (lf 53330676293661) (lf 11732696719070832541742) (lf 106993846205060452603936802) (lf 3375457))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (lf 11342766217) (lf 12101532530700077006856) (lf 16040960177)) (node (node (lf 26940249612297) (lf 12214362166) (lf 26940249612297) (lf 26940249612297)) (lf 11215841098488869093392) (lf 14027448521) (lf 3227907)) (node (node (lf 1270064574820999186) (lf 2031723) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 1116992775226982552) (lf 123709890863261) (lf 3391803)) (node (lf 88521223381137) (lf 1581121) (lf 61029942616103) (lf 3506535))) (node (node (node (lf 40133852209159) (lf 12885426211) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 1925325) (lf 679987)) (node (node (lf 84672462880915) (lf 125357211287616) (lf 84672462880915) (lf 84672462880915)) (lf 3691421747) (lf 712787) (lf 3375385)) (node (lf 121506572181645) (lf 4362575931) (lf 140202833862871) (lf 3227975)) (node (lf 1368227) (lf 680003) (lf 57731273498697) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 2031651) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 15906480325) (lf 25502367852)) (node (node (lf 47832446984199) (lf 2031683) (lf 47832446984199) (lf 47832446984199)) (lf 34638307680279) (lf 12617996332616565440534) (lf 3309861)) (node (lf 14966841499) (lf 106115557138605) (lf 193520556818464) (lf 3342673)) (node (lf 6641602578041397330052) (lf 918844288368394372) (lf 16712016073) (lf 85771570872336)))) (node (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (lf 8486322021408760414342) (lf 127008023044231) (lf 69826438291503)) (node (node (lf 112711552966797) (lf 12080144436) (lf 112711552966797) (lf 112711552966797)) (lf 12819226767) (lf 14966972559) (lf 17249067233)) (node (node (lf 153933775577110) (lf 15033262176) (lf 153933775577110) (lf 153933775577110)) (lf 12953493673) (lf 1117012018962432152) (lf 3391797)) (node (lf 53330676293649) (lf 140200686117047) (lf 59930162520101) (lf 3514795))) (node (node (node (lf 10134560903) (lf 109961632350236) (lf 10134560903) (lf 10134560903)) (lf 15637749897) (lf 8560262142083443769540) (lf 17248886961)) (node (node (lf 114910844559501) (lf 123157516910646) (lf 114910844559501) (lf 114910844559501)) (lf 106114751783057) (lf 14027448465) (lf 3326211)) (node (lf 14698127515) (lf 4094124083) (lf 53332690034775) (lf 3309887)) (node (lf 123705863938193) (lf 1441187619047702576) (lf 13208364209916567371814) (lf 3244397))) (node (node (node (lf 22541666164741) (lf 13422362659) (lf 22541666164741) (lf 22541666164741)) (lf 7315267629) (lf 1053962173398220994) (lf 1876149)) (node (node (lf 86321931657349) (lf 16644571200) (lf 86321931657349) (lf 86321931657349)) (lf 3691405331) (lf 5839151123) (lf 3490073)) (node (lf 8117288054694580748428) (lf 35738221977629) (lf 17114603743) (lf 3424585)) (node (lf 29139809902597) (lf 1613893) (lf 1621353597059530792) (lf 3416479))) (node (node (node (lf 110510650499205) (lf 98967321215016) (lf 110510650499205) (lf 110510650499205)) (lf 3288719399) (lf 15906480269) (lf 25502253116)) (node (node (lf 10268893319) (lf 117661166649416) (lf 10268893319) (lf 10268893319)) (lf 1396146124410372118) (lf 122060287959238) (lf 3408169)) (node (lf 14966841487) (lf 864795044787683500) (lf 123710025212121) (lf 3473749)) (node (lf 30239724216359) (lf 47834058006599) (lf 893035) (lf 105562780467216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ba49fc40109dd 0x1e6a4a0c4050a86 0x15dc4a1c6db0faa 0x1a224a3c11f128b) (w 0x135c27849498cda 0x19dc32784e09297 0xe6c1d18254929b 0xe8e32786888737)) (q (w 0x15740c4804b0945 0x1e924a7c293052e 0xb5c17449518fbe 0x25562b384fe92a7) (w 0x1d6c4abc7e90f09 0x256e3f4872892b3 0x47c17e895d8dae 0x1f7c3ee495f85ae))) (q (q (w 0x19dc4b1c79912c3 0x24b3c57712cb 0xbea4b4c05500be 0x7ac125839103fe) (w 0x1ac435c86f30e1a 0x25ae00086af0d6e 0x47a4b6c2a30161 0x255c36b496f81e6)) (q (w 0x25ce32882fc92e3 0x1b1c3f687310d12 0x25d63c4878d0d8a 0x25de2ae855308bd) (w 0xbf24bcc65709e1 0x135c271497b85ae 0x25fe081850292fb 0x1f6c4c0c7e90fcd)))) (q (q (q (w 0x4ec06e815c9307 0x15542088500930b 0xa641818220930f 0x237c19888829313) (w 0xe641d082549317 0x263e2ca85bc931b 0x264628e851b1201 0x264449085191211)) (q (w 0x208428b88249323 0x1de24c8c991105e 0x26563c289938fd2 0x265e49081b511bd) (w 0x266639087d50dd1 0x1d12172c2e5029e 0xcbc4c5499b8fbe 0x267e31682a4933b))) (q (q (w 0x225a4d0c7d90ed1 0xcae4c5899d0656 0x1f9c4c5c7e90f2d 0x268e4ca84e4933b) (w 0x269636587cb0cb1 0xc961928329112d 0x1c824d3c3b304a9 0xe9434949a98faa)) (q (w 0x1ed43e4878a9357 0x26be32985aa935b 0x1e644d8c7df0ef5 0x262e4c587849367) (w 0x1b2c38e49b589de 0x1e763cf879c936f 0x266c38f49b98e96 0x26f63ce85789377))))) (q (q (q (q (w 0xd1629583450271 0x14ae361871f05d5 0x20ba4dfc4150a09 0xcac40a881b065a) (w 0x270e3ea877c9383 0x27160a784e70dd2 0x22c24e3c5590a05 0xc96192887f0662)) (q (w 0x15ac283c4170a0d 0x272e1c586889393 0x1d0a4e6c7e90e85 0x6940c049cf92b6) (w 0x274e294857493a3 0x2756451851d1161 0xa1e145828705f5 0xbea145c1a50305))) (q (q (w 0xb5c17549d78e52 0x1bae36386ea93b3 0x1db24edc2d10c85 0x92c22787110f2a) (w 0x242432e88a293bb 0x278620b801293bf 0x1c4e12586c10e25 0x25fa4f1c3a309dd)) (q (w 0x11bc22349e58ad6 0x1f7c38f49e7888a 0x21e447c801293d3 0x1e043cf872491f3) (w 0x13944f6c2eb13d7 0x144c28e891693df 0x242428a88fe93e3 0x1f243bf49f193e2)))) (q (q (q (w 0x27d627289f38f52 0x26cc2be49f78b56 0xea61d4825493f3 0xf0c4e6c9cd0fcd) (w 0x27f632b84e693f7 0x27e427442ed85da 0x27fe3cf878093f3 0x23524f0c3dd13c1)) (q (w 0x1402500c1bb0372 0x1fa43d74a038ab2 0x281e3398688940b 0x1642388c7110495) (w 0x18d2504c1af0abe 0x11d422f4a0b8936 0x16442c984990a5a 0x5060a08532941b))) (q (q (w 0x23fa507c2c70c95 0xf02508c41b0826 0x1ca417f4a13939e 0x26a43f04a158d96) (w 0xdb433d82e9142f 0x286e3ea87e09433 0xbbc50eca170cf5 0x28860438132943f)) (q (w 0x1f6a511c0510891 0xe2c33d82fb12b6 0x1a644184a258cda 0x205c1888818944f) (w 0xc74194889a9453 0xe2c17d4a299452 0xe2c50982fa9457 0x266e4cd87dc9427)))))) (q (q (q (q (q (w 0xd845124a2d8782 0x28c63ef86fe945f 0x1f543a34a338e3e 0x14c42b74a358e02) (w 0x6240c084990a63 0x28e62618448946f 0xdb451dca1d05cd 0x289e3368a26947b)) (q (w 0x19ea51fc65705d1 0x26843e14a27944e 0x290e3108a41889e 0x1b1c3f6878d13c5) (w 0xbec39687310d8a 0x1e224f1c38b0a8a 0x291e3f68a458faa 0x195c4e58a4989de))) (q (q (w 0x278e2a289e30ca2 0x1e6c3afc7d50ebd 0x1fb43ea872c9497 0x293e34482fb149b) (w 0x1ada528c0690fe9 0x43868a538fa6 0x1c063ea870094ab 0x113c0008a530ed5)) (q (w 0x1a141c6862094a7 0x15ca52bc66d1292 0x1f7433d496592ca 0x258c33d4a598d86) (w 0xb9a52ec57d14b7 0x19342d44a5f85ae 0x298e2a284ee94c3 0xd8440d869d1062)))) (q (q (q (w 0x1b143c287e1144e 0x13843bc877d0d96 0x196c40b882707ca 0x1d72513c4d70cba) (w 0x289a532c77b0fbe 0xe2c1e14a2787fa 0x29a616b82fa94cf 0x1a22535c1e10b55)) (q (w 0xd341da4a6d933a 0x1afa537c1890306 0x28bc41846bf8d82 0xb5c35386991036) (w 0x138432985a68d83 0x1b0c3bd87a514e3 0x29ce32e88168f4b 0x205c36081131031))) (q (q (w 0x208c330865d0a06 0x1e32360c1fd144e 0x29d63988a278f3e 0x15dc33d83bb1291) (w 0x1b143cb87db0fda 0x13bc3c287890d96 0x20c42a2866d0f13 0x135c35386991036)) (q (w 0x1b0441084151046 0x135c3c446c187fa 0xd8453947898cda 0x29de3ed8a738cf6) (w 0x1df422784d909c5 0x1f8435a86c50ed2 0xeec52b867b0f86 0x19b42b98577094e))))) (q (q (q (q (w 0x1f7453943bb9292 0x11841dd87990d86 0x20ac416856308be 0x1f9c336853d103a) (w 0x10544108a770d96 0x20c433687891046 0xf7435386991036 0x126429e85b107fa)) (q (w 0x182c32043bb8d82 0x1b063bc84e28d6b 0x13bc415c7850d96 0x135c1fe8a578a8a) (w 0x29de305864294e7 0x15f253cc66d0cf5 0x84c40a496392c6 0xb9c51281e11032))) (q (q (w 0x1f84362872103fa 0x195c33683610cf6 0x1f84362877d09c2 0x29ee33683610cf6) (w 0x29f60f085dd0b55 0x270253fc60b13b5 0x1e9c270865314fa 0x29ec3f086c50efa)) (q (w 0x208c20a882107ca 0x205c32d882714e6 0x86a540c8310cba 0xa441688a83862e) (w 0x75c33b860b0c86 0x17242e3804d1502 0x29ec40d866d0776 0x208c20a882107ca)))) (q (q (q (w 0x205c32d882714e6 0x1ad2539c8310cba 0x6a440746b5894a 0x2a062b5868e94f7) (w 0x208a542c7db0cf5 0x2a2626b8a879502 0x1e34363873114d1 0x2064543838309de)) (q (w 0x2a240fe83fd0426 0x1a4429e865d102e 0x17241dd8a730d1e 0x15dc4dc83c0950f) (w 0x2a1c1d8821a9513 0x1340eb86910532 0xeee53983bb0b92 0xc024dac9b50aed))) (q (q (w 0x13bc3c686c70e62 0xff445284d701e6 0x226c2b583830a7a 0x23423c6c1fd0cba) (w 0x29a2539c8d707ca 0x1de436587290706 0x2a2e0ce8576950f 0x1e6454383a5116a)) (q (w 0x234a543c77b0d86 0x1c744a98361065a 0x22f417d87290d96 0x2a1c271865709ae) (w 0x1e342b583830a7a 0x7f40eb82990436 0xd441e7478d809a 0x2a3626b84ee950f))))))) (q (q (q (q (q (q (w 0xeec2e4878d0d21 0x2a3e516867a8f1b 0xba4548c9bb0781 0x1b2c3948a689527) (w 0x1e343474a958fb6 0x296c2bb478d8b92 0xc0e181869094b7 0x9b6324826d0c81)) (q (w 0x17243c683b10d21 0x190413686188f1b 0xa4411a821a84db 0x6741b08a12846b) (w 0x22944698a1385ae 0x22f410d8327065a 0xbfa54bc1fd03ae 0xb5c27a8a9994ea))) (q (q (w 0x1e7c3b14a9b81e6 0x10d454fc705153b 0x1b243704aa18462 0x1f94551c1250dc3) (w 0x2a9e2b18502954b 0xf9445e84151175 0x2aa627184e909ae 0x1382555c19d14cd)) (q (w 0x195c4ef8aad87ca 0xe2c54b82fb082a 0x1cb4196889d13c6 0x84402681fd07fa) (w 0x1cb6109865d1136 0x29dc44e82a71555 0x1d1c3f0867714fe 0x1df439649e38cda)))) (q (q (q (w 0x226c45989e30d8a 0x84c2e485c70cba 0x278e32d88a88e5b 0x270c3f0472d8e5a) (w 0x2aae33b84e914ff 0x2abe33d864f09c5 0x1b1436387e10f02 0x254c558c7210e4a)) (q (w 0x2aa2559c8e106c2 0x19ec46087e313fe 0x284e33683611426 0x241a554caa91181) (w 0x92c1f28913082a 0x1ae4379870d03d6 0x435786b70d62 0x2a5417f839101de))) (q (q (w 0xd640e6801d1552 0x136c17482eb06d6 0x138c1e9865709ae 0x1ca4390877d09d2) (w 0x1f6c3f086cb0d8a 0x10544ed88d0952b 0x171c02683e5152e 0x182c10882130b92)) (q (w 0x84627184d709d2 0x254bc32d11ad 0xf5c554c6b90d6e 0x79c12586590e1a) (w 0x3ac07781cd0b3e 0xbec17f82eb0722 0x1b1c39487cb0e4a 0x8443bc87810d96))))) (q (q (q (q (w 0xdac50982d7152e 0x19dc2ff867b06b2 0x7f41118213152a 0x276c45a42118cda) (w 0x2a5433b860b0422 0x171c0fe866d1426 0x84610982230b92 0x2aca2cfc6cb13ad)) (q (w 0x196c10888cb065a 0x846109865d0e5a 0x784396c65b1259 0xd8455882ef0f97) (w 0x1b143be84e293af 0x19ec17487e10cae 0x19440649db9562 0x190c15382d50456))) (q (q (w 0x1bfc3f086770c16 0x1dec3be86c30d8a 0x276c32b82e309c6 0x242c1f2872c85c7) (w 0x138c26b8919082a 0x1c94363878109d2 0xb8e17187cb05d6 0x1b1c39287cb05d5)) (q (w 0x193c32884e30f02 0x22644eb88e105c6 0x8442e485c703fa 0x2a0a171c3bb0f1a) (w 0x1340eb86430522 0x182c53188d30f97 0x1b143c287e10cee 0x138c3bc877d0d96)))) (q (q (q (w 0x1e1633683fd0cae 0x20360f0865b121d 0x1f2a4ebc4d714ad 0x1b143f086770c16) (w 0x234c40682eb0e42 0x17242e384150f0a 0x276c1b083fd13ae 0x28c43bd47218cda)) (q (w 0xf942ee84e9045e 0x19dc0c68aa48f0b 0x190c199860b079e 0x1f2e14c8291042e) (w 0xf3c18b82990435 0x234441f82d5037a 0x75c032806b1002 0x235c3c288d0901b))) (q (q (w 0x75c3e58a828f0b 0x7f432d880d0f0a 0xb842e485c7009a 0x276c1b6836106a2) (w 0x84417187210cda 0x138a3c2c3bb0f1a 0x2514092480d8cae 0x86c03587ca928b)) (q (w 0x196c48188d7062e 0xd84390878503c2 0x1340eb89db06a2 0x1e3410885c90b8e) (w 0xb8c33683bb05c2 0x1e1625286408e43 0x12943fc819b0af9 0x220c321864105aa)))))) (q (q (q (q (q (w 0x19ec33b83610c16 0x1b0c36287990fc2 0xf94274877b0efa 0x284e32d888e8f97) (w 0x222c20a88890f96 0xb8c33689d70e42 0x8442e485c707fa 0x1862171c3bb0f1a)) (q (w 0x1c86321864908e6 0x6123e5c5dd0865 0xa9c1184a31827a 0x1f74382867714ee) (w 0x1d743b186c30d8e 0x177433683e50866 0x21fc45988a900d6 0x7f41fe865d0cb6))) (q (q (w 0x1e3410885c90b8e 0x2292108c2e30776 0x277c459841513ae 0x48a1ddc3fd0cba) (w 0x27f417d46c780ca 0x8441dd47638efa 0x1d8a108c78d05c6 0x1f8436586c50e52)) (q (w 0x1ac3e542e38fb6 0x228c1f288a88777 0x1b2e1b089da8d8b 0x22ea394c7130f8d) (w 0x19da3b1c8c107ca 0x1b24383477d88d2 0x1cce36487328e0f 0x9523c6c3830d0d)))) (q (q (q (w 0x1b2439347cb827a 0xfb41f389028d93 0x295652a824a93bf 0xba252bca4b0af9) (w 0x2a0e3288a779562 0x21fc365c6cb06c2 0x1c341254a959106 0x2a5e32a82fa8e1b)) (q (w 0x19dc558ca7f09c5 0x138c32786769567 0x169a55ac7790fb6 0x1ac2194ab78c9a) (w 0x1dae3b5844e9573 0x9521b8c37104a9 0x19ea1bac37d06ea 0x1dec3ee84e10c9e))) (q (q (w 0x4fc2994abb8d86 0x1f7c36c4abd8aca 0x254437f4abf8e3e 0x2b0e011808c9583) (w 0x9ea3b0c7c90ec1 0x29942724ac5812e 0x1b0c3bd84e8958f 0x2b263a383c28ef7)) (q (w 0x2b2e03580670ff1 0x494566c9430af9 0x2b463288688959f 0x1394569c9b10db1) (w 0x1ac4357800095ab 0x1ac609d81848d5f 0x1c0a56bc9570e39 0x2b6636e87038f92))))) (q (q (q (q (w 0x13ca56dc97109e5 0x3cc16b8add9532 0x1e262a2878895bf 0x47a570c6c905d5) (w 0x138a571c4e315a6 0x7441754ae595a6 0x159434b4ae7839a 0x2bae077812295d3)) (q (w 0x1ae435b89690002 0x84633182108d6f 0x1d1c35cc7d50db5 0x2b8a4b4c11f0db7) (w 0x75c11a4aed89ae 0x2bbe26b8a62846b 0x2bc646983171179 0xa3431083870e51))) (q (q (w 0x13ca394c6850d12 0x1ac0914af38cae 0x19b41c58a8e95eb 0x7842ee822e95ef) (w 0x2bee04b80c495f3 0xba457ec6510cf5 0x1b0c38f87dd15ff 0x13d44c5857a8d87)) (q (w 0x1f7616680c489eb 0x2be2580c06b15f1 0x2a7e03583bb153e 0x1a5a581c13b01ad) (w 0x1c9457f4b058756 0x26e42be4aff8fc6 0x1eac2d64b078786 0x1fa437e4b098f3e)))) (q (q (q (w 0x86c12687209617 0x29de1b68a76961b 0x1e42069c0d30305 0x26862a6844f1342) (w 0x2c21bfc34b06fd 0x4ec0c140b18536 0x2c4615a83c4961f 0x13ca589c36d1075)) (q (w 0x65c52d4a7594ea 0xddc1b84b1586ce 0x2c5e198821a86e3 0x2c66108804d03ae) (w 0x1c82108c31d0421 0xb8c33b4b1b8cb6 0x94c1488b1a85c7 0x198c1088b19049a))) (q (q (w 0x2c32108c5c70b92 0xc7419882350cb6 0x2c5a129c1d71276 0x94c3488299063a) (w 0x2b7a129c04d03ae 0x273c180466389ae 0x157c34749cf8786 0x2a6c4534b0d8b92)) (q (w 0x2c3441288bf121a 0xff40fe868f0a7a 0x2a042e482110cba 0xc0e2e483030b92) (w 0x197426b8adf1165 0x2a061fe84151232 0xbfc48c80e9138d 0x1cac3c084e509ae)))))))) (q (q (q (q (q (q (q (w 0x1c7c39287df0f3e 0xcb4470836112a6 0x24b41f28a9f1132 0x2a0448583fd0cb6) (w 0x198c48c4a8185ae 0x198e1fe8a810a1a 0x232c331865d1165 0xc0c0fe88311246)) (q (w 0x171c2e4821104a6 0x11dc511822a8cc7 0x1924320826d054e 0x2c044854a23899a) (w 0x1c7c3ef86ff1446 0x24b41b081e105de 0x238449d865b0cce 0x226432e88b3062e))) (q (q (w 0x20c449186630426 0x171c0fe82530606 0x162a109c2110b92 0x12442c542538ab2) (w 0x84435289228607 0x29fc27045c98426 0xf12331c3e50cfe 0x6441e2471f92d2)) (q (w 0x182c13d493b86ce 0x84c34c85c892d3 0x17261b689da8427 0x1e9c17586550b51) (w 0x1f843a787d50e4e 0x29fc33d47278fca 0x11cc3214a2392fa 0x1ac11844738c92)))) (q (q (q (w 0x13cc32985bc9503 0x2a7e05380c69537 0x174256fc7d50fd9 0x299421b4b0d8bc6) (w 0x286e50d87a694cb 0x155427f4b178cf2 0x2c6e2a784fe9633 0x2002415c82b1295)) (q (w 0x20aa58ec06b00ca 0xdec12a482b89ae 0x157c349437386e6 0x2c86572811c963f) (w 0x19ea591ca7309c9 0x2c963368ab19562 0x2772593c9ad09e5 0x1702594c61d0c3e))) (q (q (w 0x13342244b2b8ca6 0x25f44ca84f2965b 0xbb2597c4d70802 0x29fc33e42ed86da) (w 0x1e9e3ea87a69663 0x77433e8a1b0b51 0x27cc2d347d58c1e 0x26de4db87e693e7)) (q (w 0x1f9a3d9cadf0f65 0x22bc4bb47e79326 0x1f243da49779142 0x264e36284e48f6b) (w 0x164256fc42909ae 0x15542c84b338ab2 0x14dc2c94b358976 0x163259cc4c7166f))))) (q (q (q (q (w 0x1eba59dc54f0a6a 0x186c34747af9616 0x1e0658487809617 0xbb2584cb170b59) (w 0x139a176c77f0e46 0x1f243d44b1793d6 0x2cf61fe85d08f53 0x170259fcb2b09e5)) (q (w 0x4f41a74b4187fa 0x2d1609e81609687 0x19da5a3c0430ba1 0x18943474b4994fe) (w 0x1afe35f80009697 0x6225a6c069086d 0x2940634b4f814e 0xea61d783a896a3))) (q (q (w 0x16fa1d7c61b0d21 0x155c2814b538b2a 0x1d363a7874c96ab 0x17025abc4d30191) (w 0x202a5acc4010b2a 0x2a42514b5b856a 0x13342f3844696bb 0x10402280c096bf)) (q (w 0x10b621684e496c3 0xe0612682510701 0x1a1a3c0c78109c1 0x10645af4b638cda) (w 0xbf41c1869296bf 0x269c3494b658ca2 0x2d9e3128b05134f 0x2da612a83ab0d25)))) (q (q (q (w 0xa6014827103f1 0x2c20fcc4a112d9 0x7540144045808a 0x2c60eb821e8053) (w 0x109a10fc6090c69 0xf74211427187ba 0x10861ee84208847 0xfda1fdc3db07f5)) (q (w 0xf6c1fc43f787b6 0x109e285898687f3 0x88210dc1d70435 0x75c10e422183ae) (w 0x10961ee8424843b 0x7da250c6070c31 0x7540fd41f783aa 0x7ee0eb898883ab))) (q (q (w 0x184230cc6091415 0x73c10746118bfe 0xfbe1e983ee841f 0x103a205c3d50815) (w 0xf54206440f87aa 0x7a60e681e8881b 0x1882311c6010c45 0x180c2cb46218c02)) (q (w 0x7ae0e681ea8b2f 0x27220f6c1cd03d9 0x175c5ac46358222 0x261e1ed8a0c92db) (w 0x253a4c4c6011651 0x7344b54295852a 0x1af635e8000929f 0x2359c6b30001)))))) (q (q (q (q (q (w 0x1c2412540018d76 0x1c26385824a8d77 0xa3a125c70f0495 0x1cd41a3428f8e2a) (w 0xd1e39b83468e17 0x113a387c767089d 0x1db422747158ed2 0x113e3b7844e8e6b)) (q (w 0x19622cbc7a30b2d 0x1f4432c47378f9a 0x19663e786588ecf 0xd1a385c7e90e15) (w 0x1f7c39b43478fbe 0xa3e3e4828e8e6f 0x1bb236fc79f0dbd 0x1f5c35d46ed8e9e))) (q (q (w 0x1c3e3eb870e8d77 0x1c22359c7d90d65 0x1f6438a47098fb2 0x1bd63e986f48e2b) (w 0x1eea3a7c7d30ead 0x1f1400047578fa6 0x92e3e2824a8003 0x1d4a378c7950de1)) (q (w 0x1e543ba47538f2a 0x1db63ca87928ed3 0x1cd235ec7950d79 0x1d0437347358f2a) (w 0x1b4e3a086d28dcf 0x4a38dc7410e35 0xf4400943db87b6 0xf761ee801287a3)))) (q (q (q (w 0x4a229c4530025 0x221c009445d88ba 0x1dbe47880128e83 0x4a3bac8e50025) (w 0x23f40094793919e 0x1e7e47480128f2b 0x4a3d1c8b90025 0x23b400947bb903e)) (q (w 0x4e45080128f8b 0x117a008c01108bd 0x1c22f47c990ba 0x36006845e800f) (w 0xf4222fc8750f91 0x74c2cb43d190b6 0x1d0642687408b2f 0x1dd23b7c86d0edd))) (q (q (w 0x21643c9477590c2 0x1e5643e87948f27 0x1e8a3cfc8650f3d 0x204c3dd47a390aa) (w 0x1f1643487c48f77 0x2d7a009c8510025 0xb6452a47c980ee 0xba40ef87cd85b6)) (q (w 0x4447c47cf85de 0x1f4649c8007001a 0x1fcc3e9c73305f9 0x184c26386408faf) (w 0x13342fd84468fb3 0x97c23489dc8fbf 0x1fa62d485ab0bfe 0x207e45184011155))))) (q (q (q (q (w 0x21661b08367106d 0x21762ad84bb0b11 0x21861f6808f1389 0x294a434c9751295) (w 0x13a243ac4db09b2 0x2286092888795a6 0x277245cca57086d 0x13640ee8285067a)) (q (w 0x8cc11883c50786 0x26c4381874709c6 0x49436c86dd0d72 0x239602a8874919f) (w 0x27a44d889fd05d1 0x23b654189da91d3 0x23c6100820714a9 0x23f616482bf04a9))) (q (q (w 0x281a4b5c0eb1551 0x33409b49c98a82 0x276e1028b52826f 0x27f609182f90461) (w 0x4ec503c10b01ad 0x202a506c0dd1417 0x294e43c893911fa 0x27f638386e113f9)) (q (w 0x3e607c80010da9 0x1b56271805f11c9 0x3ac08f48e5824a 0x17c02a86be94ab) (w 0x2a0e52a812514af 0x2724594c99d0aed 0x3ac17e49c98a82 0x7fc38986bf05ba)))) (q (q (q (w 0x8c40f181dd0406 0xb7c17e4b598466 0x2d625b5c0eb16bf 0x232252bcb6b14ae) (w 0x15042bb4b598616 0x2dbe2b5869296db 0x2dc61ce83a51195 0x26c44c083a309c5)) (q (w 0xe8e2bb87990f2e 0x1b560ce86d5119d 0x2dce3ff81a71075 0x25525bac2050b81) (w 0x158c3e84b778822 0x443c94b798ad2 0xbea5bdc007001a 0xf9421b4b7d8ca2))) (q (q (w 0x1fc0644b7f80d6 0x1cc5a84b81812a 0x2e0e1d283ce96a3 0x25aa5c2c0970181) (w 0x444283496b81de 0x2e1e4c086d68a0f 0x9ea1b7c73906dd 0x92c39e41f583ea)) (q (w 0x19da1cac33d072a 0x19bc4d047398c0a 0x15a42804b898cf6 0x2e36338867a9717) (w 0x2d4447c435b86b6 0x44447c4b8f9702 0xa0c3434b918216 0xf4c2704b938502))))))) (q (q (q (q (q (q (w 0xa0c3454b9587ae 0xec43494b978502 0x1a840d48b829733 0x2e7608985049737) (w 0xa0413f8b7d1725 0x2e0e3508b8296fb 0x2e7e15c86bb0e2d 0x12c4387c70f0ee1)) (q (w 0x2e8e32a85c09743 0x2e96140827f0601 0x1ce25d3c1e3045d 0x96c33f47398bfe) (w 0x18341f587a49753 0x2e361ab8b8c8f4b 0x2eae31285e70c89 0x19da5d6c1b11705))) (q (q (w 0x2ebe3068463156e 0x2ec6141827f16a5 0x21d25d9c05f0249 0x2e5427184e907d6) (w 0x122c24785bc976b 0x2ee620a85d0976f 0x2eee48589350bce 0x169a5dec6250c91)) (q (w 0x1ac1174bbf8b2a 0x2f0e08983089783 0x2f1630286010d09 0x172a5e3c6250d29) (w 0x2f2631285e7082a 0x1a125e5c06b0869 0x2f362a3857b0912 0x2f3e307825b0cf1)))) (q (q (q (w 0x19e25e8c3870781 0x1ac0924ab7956e 0x2f56257843697a7 0x2baa530ca61179d) (w 0x33c2714aeb80aa 0x44006876e819f 0x97c5d44bd7800e 0x2f6631286969753)) (q (w 0x47a5edc22705fd 0x1c0c1184bdd8dbe 0x2b641194bdf8dba 0x18942e94ad9824a) (w 0x2dee46e8b7a97c3 0x19da5f1c0551769 0x13842938be58b4a 0xe455488750ed6))) (q (q (w 0x48c1198231019e 0x2e545d9873917c6 0xb543fe4039890e 0x149e2a38688819f) (w 0x24c25886d30eed 0x19d434346d388ce 0x2f9e315868e8eef 0x3125f4cb8107f5)) (q (w 0x1e325f5c0a9097e 0x106c251478d8c36 0x15a405484bf0c4e 0x2fbe00883dc97db) (w 0x18424d5c6a11355 0x18825f8c7350f82 0x182c3254bf38f8e 0xd5c5e84bf58cee))))) (q (q (q (q (w 0xaa4157871097a3 0x18a410b85cc97ef 0x1c006879e97f3 0x10da48ac9150022) (w 0x26043444a4b9496 0x69c5c74bfb8e86 0xa9c2688a0d17fb 0x24225ffc2b51016)) (q (w 0x1d7c5ff8c0196fe 0xf02601c57d0f36 0x211c1b38c05872e 0x2e34125873d1806) (w 0x1e843cc874d12c2 0xaa449b88770afa 0x2d845614c03855e 0x9ea014c0290192))) (q (q (w 0x9543e880970c2e 0x4f405380a90052 0x69c0c283090312 0x268429181130762) (w 0x45c5ff89090956 0x24e449b88790446 0x14f449e891711ee 0x129415a880b054e)) (q (w 0x270c4724029890e 0x19ec3f287e10dc2 0x21dc472c9a10cde 0x2d861b388f7126e) (w 0xd0c2a6876d17ed 0x1d3437683c10296 0x1834233867f0fca 0x52e1b384870896)))) (q (q (q (w 0xa4423836711ca 0x24dc43b8c03090e 0x2324495891711ee 0xb3416187ca8053) (w 0x13440d38b8f030a 0x283408980651016 0x245c49c88791546 0xd9c42383c30706)) (q (w 0x119e3d0874d078a 0x1e6c3af8c010a7a 0x2e34384476d8afa 0x12c44e187730fc2) (w 0x1dce02f806517c6 0xf0c1cbc73d072d 0x1c0c5c687490496 0x1dcc55182310fca))) (q (q (w 0x61416687ca8e93 0x24e443c81a7171e 0x1f2e20a85088ee7 0x202c467c065119d) (w 0x23dc49b88770ee6 0x239646489170226 0x9f43a483650fa9 0x1f2c499859511ca)) (q (w 0x44c1d8830903fa 0x21dc4d0866f141a 0x129429e88f7126e 0x24f4464876d090e) (w 0x1c223a4c9171212 0x44c3c8877304fa 0x24dc43b854d141a 0x121c252853d122e)))))) (q (q (q (q (q (w 0xf0c1ab83650706 0x1e944058745078a 0x1db43a4844b095a 0xe213ec9091192) (w 0x258435c8701175e 0x1d143a389b112a2 0x9f44238367078a 0xe6464876d10ee)) (q (w 0x25430b82cd03e9 0x4f447c87d104aa 0x61405280a70152 0xec40d385230312) (w 0x21e44d08a0d0226 0x245c47b8939126e 0x1db4243853d127a 0x26c436a41f59192))) (q (q (w 0x211c1b383c50e8a 0x12ac257880b03ea 0xa43b684870072 0x24ac47b893710ee) (w 0x300c3b640299192 0x2d820fac8c9122e 0x21dc5ff88470296 0x52e2438917126e)) (q (w 0x26843378aa50cf5 0x52c484806b0956 0x121c1a888f7126e 0x25845c4414b83ea) (w 0xe41e284ab0e8a 0xd440fa84870296 0x24ac47b89370052 0x1e843a68c048053)))) (q (q (q (w 0x2e34154824b0e7a 0x24dc2bb879912c2 0x242201cc2af10ee 0x211c5ff814b97a6) (w 0x1b8448b803906ce 0xe601485770f42 0x15dc48b856b08cd 0x24240358aa283eb)) (q (w 0x15dc3d0803903ea 0xa6464893d0052 0x1e9401ccbd113b9 0x7d63d087990e9a) (w 0x1f844e187a714e1 0x2e8430684630cee 0x24dc43b81f50afa 0xe20fac66d11ee))) (q (q (w 0x22e43d083e30e9a 0xe62a085470afa 0x9f65c6899b17a1 0x277403584ab0071) (w 0xad415482af03ea 0x9f447b893710ee 0x8c201cc5410a8e 0x15361e1844b946a)) (q (w 0x7d236ac8cf1741 0xf141e18365071a 0x1b5425687a50e8a 0x21dc48484670afa) (w 0x151c29e88f7126e 0xe646480390a82 0x10a40fac5210a05 0x45c29e81130072))))) (q (q (q (q (w 0xe646489170ae2 0x5721dcc3b91291 0x5d447c86d581ca 0x2de404c80c3014a) (w 0x202c23384d1034e 0x14403580651212 0x211c1dc8aa3141a 0x1e5c1a883671302)) (q (w 0xe42bb8a5b0f42 0x245c46480290cda 0x2aa2014c8df1256 0xe617c870d174e) (w 0x88c01482f30671 0x18342274029822e 0x119e59489ca8773 0x1054380c6250b95))) (q (q (w 0x1d2608985088e7b 0x24f23b6c4150a7a 0x134440547918e7a 0x1e9615382b50c96) (w 0x110c5bc847502c9 0x134404a8773034e 0x14403280e51016 0x85c10c822b11f2)) (q (w 0x44c506830903fa 0x211c3d283c30706 0xd441b3860b0b46 0x19b453c86ad0cee) (w 0x1c1c4b087910d02 0x15dc3d087990e9a 0x237c2b888c90eda 0x176449984150baa)))) (q (q (q (w 0x85e49585dd1212 0x277430583eb05c5 0x8a415482af0f4a 0x19b447b893710ee) (w 0x15042a3827d0716 0x1774484873d127a 0x8662ea85d91266 0x19dc2be861b0d69)) (q (w 0x26044b0879d0d0e 0x19b43a187450e96 0xf0c10c84668453 0x1ab4336838b0452) (w 0x242410b873d127a 0x17542ec85dd1266 0x24ac48b85710052 0x2fec1e0402991be))) (q (q (w 0x86626c84e0842f 0x8a635c87470781 0x1b843b58b6b0d6d 0x1e841f483e30e66) (w 0x1ac2ee857d1172 0xb8e36d812484fb 0x1ad65c88b790a01 0x24f435bc53d1355)) (q (w 0x1a841cd86928db7 0x1db63d782308e7b 0x1894499820513b6 0xe9434a47738c36) (w 0x1e9636d80288f23 0x254412f825914c1 0x26f43db47af92c2 0x6c440589db095e))))))))) (q (q (q (q (q (q (q (q (w 0x186c31283cf1266 0xe9439e869506ee 0x24e443c82a70ad6 0x1a84484892b0bba) (w 0x1a421bbc30b1192 0xe6e35082cb0736 0xddc3b9856b0f21 0x2424035892b0bba)) (q (w 0x1e9418588c90d42 0xdde0148917127a 0xe4422787af0e25 0x9f41f18799071e) (w 0x1ac2ee88b90afa 0x26045be82b88e7b 0x1d743ad87330f5e 0x2e9415c47738eca))) (q (q (w 0x1b6436b87af12b6 0x2b0411742b98246 0x1e462ca82050b56 0x78c1f48433081e) (w 0xae407580ef1552 0x113c3a7871b0ee6 0x1cf425784ab0ed6 0x1e8215cc06b0bba)) (q (w 0x17742be827d13fa 0xe44389427d80d6 0x19dc52b860f071e 0x1b744b0895b0e06) (w 0xfa633686d90dae 0x9f4255844f1506 0x151c2a08b590572 0xedc47b893710ee)))) (q (q (q (w 0x242449585dd0052 0xe3c01c427d86ee 0x2524075860f051a 0x2bac09186770d0a) (w 0x1b8438389611302 0x15dc3d087990f2e 0x19b413e830b1192 0xa447b893710ee)) (q (w 0x2424035892b0bba 0x814117403986ee 0x2ed43068b4884fb 0x21dc07586bf089e) (w 0xee215cc8f7126e 0x258452a86770d7e 0xdde3d087990dc2 0x169c2d6865517b5))) (q (q (w 0x1f943f087330f4e 0x2e8423284630cee 0x19b415c83770afa 0x10a447b893710ee) (w 0xae6032805500be 0x17542ec8bb91265 0x294053821b0572 0xb5426881b1018e)) (q (w 0x88c02880651016 0x1e8215cc2f31256 0x118c45043779546 0x2cc1bb857d1742) (w 0x2ce21488f7126e 0x19dc3068a83089d 0x1e843cc86e112c2 0xdde47b893710ee))))) (q (q (q (q (w 0x3bc55483ed1141 0xee647b887701d6 0x1c441c782dd05f9 0xfa44ad87af174a) (w 0xee409186d90dae 0x21dc3b5844f0e6a 0x202a1dcc8f7126e 0x15f41dc84ad0166)) (q (w 0xf3a059c66d06ee 0x2ca1bbc2d50362 0x1b6c5ac85410a8e 0x19dc2d088a08167) (w 0x113c54186d912c2 0x19b447b893710ee 0xee41f588a08773 0x151c2a082b90166))) (q (q (w 0x245c4958b590db6 0x170201cc0390052 0x16542ec89db091a 0x189423940b3840a) (w 0x1a84312839b0bce 0xee62b589aa8573 0xa448b83e9927a 0xe3c1c88710881f)) (q (w 0x19dc34486bd0c1e 0x26045758a551766 0x1e643cb86e112c2 0x21dc33685770f42) (w 0x24ac5ac88f7126e 0xa620780390052 0xe62f38415088d 0x103e25b84c30fa1)))) (q (q (q (w 0x5b429c84710189 0x2540ae81650a5e 0x15c40fa8b9101ca 0x2d020b6c2d506f2) (w 0x1b5404641f5940a 0x31406480a502ea 0x5b45bc80990996 0xb541bc8223022e)) (q (w 0x5b42688b8e82db 0x237c4058a0d05aa 0x64c0ce819b108e 0xa648b8029031a) (w 0x15da0b6ca2d14f1 0xb8c1e145ad890e 0xd943078b0885c7 0x19b452d46d583ba))) (q (q (w 0x1c6e34c8b4a8db7 0x1a4a39ec7330f71 0xd9c54747738766 0x151c2a087348f4b) (w 0x151c2a0876a8f5f 0x189c50885d28f97 0x233e2cf86fc8fab 0x23ea472c9b90aed)) (q (w 0x1db42e049ab8ad6 0x26e62ec8595040a 0x9524fec4ad0af9 0x1422508c2cb0582) (w 0x15ea516c0e907fa 0x15ca51ac1251286 0x105c5f74a4b9496 0xb0c0624a578822)))))) (q (q (q (q (q (w 0x1d0c4ad82fc94c3 0x2a0e1f9844894e3 0x4fc0ae4a8f898a 0x266e4cd83c4954b) (w 0x2b06208856909fd 0x2c264f383fb0889 0x17442e5829d0435 0x2b2635c8ac8853b)) (q (w 0x13a2547c07f151d 0x9421f4b299366 0xfec21f4b41888e 0x15dc4d984e29693) (w 0x2e264c0868696c3 0x14025c7c79d0aed 0x1a125d2c417022a 0x2ebe2bb8ba7933a))) (q (q (w 0xa25dcc66d0d09 0xeac34840298cba 0x2f4e16682c304aa 0x3125edc62b04d9) (w 0x2fbe1618be3814e 0x2fee31683b30d21 0x2f525e9cbd30c91 0x122c2bd4bd580ce)) (q (w 0x13825ffc4a70862 0x2ec41e14c018b42 0xf8c30685a69807 0x2ede5db857a87c7) (w 0x1f02205c03d0815 0x1d4e30883ef0ea6 0x2532602c9ff09c1 0x25844d8860d07d6)))) (q (q (q (w 0x16b62d6857c929b 0x90202dc05b0249 0x82c17d4c078442 0x83417f4c098712) (w 0x1c4438686bd12d6 0x122424285bc9817 0x1f0c3114489976e 0x31c00f80c4976f)) (q (w 0x303e15983c4981b 0x101e203820d0b81 0x7a2608c56109fd 0x179c2e5426384c6) (w 0xfb42744c138c4a 0x172c10985cc982b 0x13f421042138d02 0x28a60bc04b0932))) (q (q (w 0x7e06280c7003e 0x1642051c1970aed 0x306e2ae8c19896a 0x9c260ec7370fd5) (w 0x1fc43434c1f8932 0x18941cd4c21944e 0x143c08189c68737 0x2d1e0208b469847)) (q (w 0x13c2612c6130c95 0x140a4c5c5771316 0x29643f54c27820e 0x41c2824c298cda) (w 0x1abc3a883ee9857 0x1d464b1867e87df 0x170a4b1c0970191 0x2cac49f4c2d940a))))) (q (q (q (q (w 0x1e061f287809657 0x30be2e582110b99 0x30c649f89951559 0x30ce30584a50c8d) (w 0x15da61ac3e509d1 0x178c6174a6d94da 0x30de4d685c08bc7 0x5221d4c3a90d25)) (q (w 0x1a743494c39826a 0x2e265c487da9877 0x2a6e4ab8a051535 0x1a1a61ec4cd0c95) (w 0x27cc27247b38f66 0x30fe29e894a93e7 0x310629f84dd1315 0x2ea61b28ba90789))) (q (q (w 0x142c621c4cd0b21 0x149629284e2988b 0x311e0e781d105f5 0x1c92624c0f309e5) (w 0x312e1748bdd97ba 0x1b24626c36d12a5 0xf4c1eb84e50f06 0x22dc09f883d189f)) (q (w 0x314e32e889e98a3 0x64c4504c5198a2 0x221e443811e98ab 0x64c2be4c578326) (w 0x316e28a897e98b3 0x108a62ec6e1023d 0x26c45ca4c5f8e36 0x67408f4c618f0e)))) (q (q (q (w 0xf544d18c4898c7 0x319e1e983d718cb 0x25d2634c97509ed 0x2212635c5450716) (w 0x17942fc88f316ea 0x1ed41ec83d50baa 0x31b43bf8b9498db 0xf5c1ea8c4898db)) (q (w 0x31c64f582e898df 0xa8e34a82a30311 0x31ce266850b0b11 0x163a63acc4911cd) (w 0x314447b4c7789a6 0x18c420985ca98a3 0x31e605781888c63 0xb5c1b089a51509))) (q (q (w 0xc0a542c3d907ae 0x156c34a43038aaa 0x1c1e84c7b8c56 0x31fe25d8c7d8022) (w 0xba2640c69f1411 0x125c0c44b17962e 0x12bc45c4c838b22 0xf641ea8b74990b)) (q (w 0x31fe2638c7e990f 0x2d0263cc55d18f1 0x1a52644c415099a 0x15b434a4c8b8abe) (w 0x2d045a44c8d8c56 0x298c2a289749693 0x298e1eb83d501e6 0x323e1ec83d314d5))))))) (q (q (q (q (q (q (w 0x1eb2648c5111581 0x32561758c938d92 0x522510c1ad1441 0xba264bc2e91332) (w 0x271a64cc9a50e3a 0x1cdc39549c78a1a 0xf4c1eb8b169937 0x327e3bd8744993b)) (q (w 0x325e16b836d192d 0x321a650c16f0d25 0x1a643474ca38bb6 0x32962b385090936) (w 0x329e4d282d718a5 0xf5c654cb950ef2 0x329447d866d07b2 0x324664888f6994b))) (q (q (w 0x329a0b8c17109fd 0x329e1ec83d70cda 0x23ec34c862b0d29 0x1de427c816f194e) (w 0x22dc47b8ca5172a 0x1a640b7869489f3 0x329c47d4cab91ee 0x5c460b849b1956)) (q (w 0x32445ca877909f2 0x5c647b88b7194a 0x239a27cca710781 0x329c3bc417182e2) (w 0x14242888c5e94e3 0x1a645b44c5f8a06 0x216c0a2824f04a2 0x216c4d3414591ea)))) (q (q (q (w 0x130c507485b91ea 0x175c2ec88e3110a 0x186c1638472934f 0xf5464385bd110a) (w 0x269e30b89a707b2 0x186c4d385d50b79 0x196c34a88f311de 0xf641ea86990e36)) (q (w 0x1a5434c885a8d2b 0x1a5409e81448d2b 0x3540b783d1000e 0x23d453888fb18be) (w 0x2e543bc8a0511ce 0x51453889aa828b 0xf0a0a2c8e7172a 0x17ac4f343d1856a))) (q (q (w 0x5c40a24695882a 0x51647b8c51116e 0x16aa0b8c65b11dd 0x23bc44281e10bb2) (w 0x197432d8331113e 0xf641e9871b11e6 0x20743bf87a910b7 0x23ec546853d18de)) (q (w 0x2e543bc895715de 0x51447588f707aa 0x23d463f4145916e 0x1a6c28d8a09134f) (w 0x29c633689ca941f 0x32a2542ca85113d 0xf5c50788fb0cda 0x30745384a0f87b2))))) (q (q (q (q (w 0x283c45b4aef8cda 0x283e0a288f718a2 0x2a763db8a9d0775 0x2bda62fc2d70e6d) (w 0xc8c4668c7f86ce 0x54441e8c97113e 0x4d42c88589031a 0x3cc27b41518d4a)) (q (w 0xf542868c7489ef 0xf5427b4c7587ae 0x156447344f787ae 0xb5c32c8a2709ee) (w 0x14f433683d907ae 0x163a648cc53190f 0xb5c32c4c978382 0x329633683d907ae))) (q (q (w 0x314a653c9a702a1 0x329a654ca27194a 0x31446548c751922 0x22dc0a28a0f103a) (w 0x155c6504c5191ee 0x31944734c7596aa 0xf4c1eb8c7518cb 0x1a6c507881d116e)) (q (w 0x23dc0a28c5111f6 0xf5c2868c6498a3 0x2c2c2de4c6587a6 0x2c2e1ec83d5140a) (w 0x323c63ac1e11929 0x22dc6328c50991f 0x23dc0a28a0f103a 0x283e0d98590828b)))) (q (q (q (w 0x314627f804b0a05 0x2072632cc6d116d 0x143428a88eb0052 0xb5c6474c6d89d6) (w 0x31b64778c6d113e 0x1076088841d0a01 0x23ea648c323113d 0x23bc65285d71616)) (q (w 0x197432d8661113e 0x238c5ca877913fe 0x26aa330cc510a22 0xf641eb82d715de) (w 0x19863308c530a7a 0x196c47785d9191d 0x221444f82d71357 0x1984466832d0646))) (q (q (w 0x1412330c145116e 0x5c2577c0490a22 0x221457788e30bba 0x14220b8c41f042a) (w 0x5c42e84b0b8222 0x196c6364171883e 0x12410a88850a0a 0x23cc20f81710ba2)) (q (w 0x51445b8c650cc2 0x5c60248504828b 0x163210ac4c70b25 0x318454646618376) (w 0x1c6c29e8c6587aa 0x3192636c14511ce 0x2d1c5844c8f8a8a 0xc2f584190cb6)))))) (q (q (q (q (q (w 0x227c6028ca4992b 0xf5c63688fb0cba 0x84a636c8b707a6 0x27d453e42138c4a) (w 0x27d61ec83d307ae 0x1a42109c5e50425 0x319c40e4ca18c4a 0x2212633c8eb0a36)) (q (w 0x31bc651881d0662 0x2e543bc8957140a 0x31a2651c8e711e6 0x207407981510a7a) (w 0xf5c1ea84cd0652 0x5463368a850716 0xcbc2c88c871039 0x23340da8c91099a))) (q (q (w 0x328c47186a502a2 0x239c63688eb18ce 0x310a0a8c8b7028a 0x23ec2af8b1f02d2) (w 0x328c47186a502a2 0x51447388eb18ce 0x20720a8cc6d116e 0x255c3d48c6f10b6)) (q (w 0x14f45ca87790efe 0x3244466416998ca 0x298c513838b194a 0x216e1eb83d51892) (w 0xe2c16b8205149d 0xcc4466889f110a 0x216c40e832f0652 0x23ea42dc5450cda)))) (q (q (q (w 0x514473885b02d2 0x54463688f3116e 0x5462a28a70828b 0xba242dc717056d) (w 0x12942b94a6386da 0x31960568188950b 0x162a283c5590a0d 0x13042c54c67898e)) (q (w 0x31b62ab8c4498d3 0x269a0a2c14511ed 0x6bc2c949a7801a 0x32462ab858898df) (w 0x269a63ec00d18f9 0x31f24d3c4bb11ea 0x2b5c17448f591ea 0x23d62a988f498fb))) (q (q (w 0xdb464e4ca38aba 0x329e29b8ca5907a 0x314a2e9c4150ba5 0x313e29b883d189e) (w 0x313e62786a518dd 0x155c4738c6109ed 0x22dc29e8c8711f6 0xb5c3528ca70b12)) (q (w 0x22dc47b8c4f103a 0x14dc0d5858a89ef 0x23dc27b8c52989f 0x314e1c582fc89ef) (w 0x283a637c5351949 0x6d41994c878abe 0x1b241b082e8994b 0xcb446684e70f06))))) (q (q (q (q (w 0x23dc1e983d7194a 0x329645b889f05ae 0x233441e835f1939 0x23dc652832f0376) (w 0x197445b889f05ae 0x23dc27b8ca30b22 0x31ba27bc8f70d4a 0x1974299889f05ae)) (q (w 0x23dc0a288b7134e 0x124c47a414589ee 0x1d1a0a2c4f7028a 0x131c0a2483d8ebe) (w 0x3184624414589ee 0x143428d88e7103a 0xf5c1ea88f7028a 0xd841734145916e))) (q (q (w 0xa7457785d089ef 0x227a47ac5eb082a 0x23ca4d3c65d0d96 0xcb444288f51356) (w 0x227c16b89a7119a 0x22da479c8b70cba 0x5a647988e702d2 0x23ac0b48c8f11f5)) (q (w 0x51647988e7028a 0x196c44f89f511dd 0x5160a288e30cba 0x132c0b4c0990191) (w 0xcb41b088cc91d7 0x1b2432e889f12a6 0x5144428b950f06 0x12dc3244145916e)))) (q (q (q (w 0x5160a288f6916f 0x23da479c1970781 0x18542d748fb863a 0xe0c15383be934f) (w 0x23ee47d81449357 0xfea4fac3b10611 0x11de21f8b4108ee 0x1a7c22884bb17b5)) (q (w 0x2e564bc82fe95df 0xdd45edc3ab1685 0x318616682c304aa 0x31be29b809902bd) (w 0x10ca647c02f07f5 0x32764b68401044e 0x328e1c7839113b9 0x2d72652c66d12cd))) (q (q (w 0x19b45d74ca78972 0x3400887ba975f 0x34a3ddc82d000e 0x25e417e40d381a2) (w 0x20b64ab895b01e6 0xba2654c34904a9 0xdb433d47cd8f9a 0x1c4c5f94cab8cda)) (q (w 0x32be1b5867a995b 0x13da658c4850819 0x2a440e8c1cd03a2 0x1c9227bc84f06c2) (w 0x47a548c1d1171e 0x2c9c2e042298452 0x19415a82e2964f 0x7340e78bc085c7)))))))) (q (q (q (q (q (q (q (w 0x2f0632e8876971f 0x74c0e683e50b55 0x32d626884489967 0x32de26981c5018d) (w 0x13c265cc0650249 0xe0c6234a999532 0x32ee5268686988f 0x1a1265eca050b7d)) (q (w 0x49265fc66d0a8a 0x29043114cc1831e 0x330e24d84209483 0x2c7a45bc62b116d) (w 0x27fc2714cc58706 0x213c5738cc78e4a 0x1eda573c4d71782 0x1b243dc4cc98f3a))) (q (q (w 0x333604581329997 0x13da667c4930b25 0x2a4443344f79782 0xe0c349853d0aae) (w 0x213c573886309ee 0xc0442944f79782 0x1a4c07483050706 0x73c286855716aa)) (q (w 0x2792548cae710c6 0x13dc0ce88110a2a 0x1c744ad8a9110ce 0x218c5e0884f03a2) (w 0x32ca27bc69915ce 0x1f9453c4a918bba 0x744659c6c916ab 0x21ec5e0884f06c2)))) (q (q (q (w 0xcb442b41d189ee 0x311c1e744f783a2 0x20cc2f1862906e6 0x6340c982a710de) (w 0x21ac092822b0bb6 0x217c548806b171e 0x73c286851110ce 0x2b9c43188730396)) (q (w 0x256c27b884b0d4e 0x1c8c3d487030e3a 0x214c4ec87250dbe 0xcbc40881cd062e) (w 0x2f0442781d110ae 0x1441fe84448397 0x16ac11785c107be 0x217c47a886f0bb2))) (q (q (w 0x72c32d886b1522 0x1c8c50287030f52 0xc5c42989d90e3a 0x218c0e981cd039e) (w 0x212c0e8885715ce 0x72e5e0884f09ee 0x215c1978b8f1021 0x1eb438385d503a2)) (q (w 0x212c2fb885f1522 0x72c2f8886b09ee 0x7362698b328397 0x73e0e284d30b21) (w 0x7460df84cf1701 0x20720e5c1cb10ed 0xf642cb41d391f6 0x13de285850687b3))))) (q (q (q (q (w 0x2172283c5190f91 0xb545d645978d3e 0x1a5628886948bc7 0x2bba3e4c1bf18dd) (w 0x17745bf445b88b6 0x1e960cb87a49023 0x1e42171c19905c5 0x64c1d147918bb2)) (q (w 0x20ce2ec89da903b 0x202a15cc4570571 0x58a22bc8970112 0x29aa425c47508f2) (w 0x2944410484f8b2a 0xb5c5704853963a 0xa34467822c90af 0x20cc10285d91762))) (q (q (w 0xb5c29586fe90bb 0x136c3b3485f83c2 0x1fa400d86bd0cde 0xdc42b87ad0b56) (w 0x1c4442f822f045a 0x170405982f3028a 0x21742ca82050bb2 0x20cc30081e105ae)) (q (w 0x21d43b347e98396 0x1fa40e584690ce2 0x1eb42d585a904be 0x2cc179814510ae) (w 0xdc11688330c02 0x8142ec85c1045e 0xf644d240378b2a 0x100407a82f70d7e)))) (q (q (q (w 0x13bc27889490806 0xbcc0a289571302 0xf941f386c10396 0x99465642f789ae) (w 0xffc200833d0722 0x1a145e286770cf6 0x26043f184ef1292 0x13843bc89ff12ae)) (q (w 0xbde0e584d705ee 0x138242ec1e705d5 0x135c1f2886394ca 0x81c02a822e90cf) (w 0xfbe0e583ee840f 0xbba435c69f18ed 0x1da43e0486f93d6 0x1ea464e85aa8ed3))) (q (q (w 0x1de43bf8a050ec2 0x1f062ca84d7155a 0x21ce4ad89571729 0x21de1758c930b55) (w 0x16342c784cd0a3d 0x233e0798b2e90f7 0x23ee32886571561 0xcfe19e833f05f5)) (q (w 0xa0c1408a970b7d 0x165420085bc93b7 0x2996079812094a3 0x73a535c92917ad) (w 0x13c20e7c5570a1e 0x10042794a9181da 0x3d416f82fe952f 0x26c43be84e095cf)))))) (q (q (q (q (q (w 0x9640f64aef92c2 0x28be16b8a2e83db 0x163a58ecccf0b19 0x2c7a597c4c70a6e) (w 0xd9433d4b7f874a 0x2e560cc8c0e971f 0x58414f82751951 0xa7e0c2828b02be)) (q (w 0x2c6a5d6c10b0a05 0x15243424b1b882a 0x1d642064bb18ce6 0x15242a589dc9783) (w 0x72c3944bd78396 0x26260e589888e53 0x23c23e7c1cb0f9d 0x72c35748f18396))) (q (q (w 0x60e580008d5f 0x21d2359c1cb0d65 0x72c35f48758396 0x2aa60e58aa88d7f) (w 0x1c4235ec1cb0d79 0x72c38947118396 0x1c360e5870c8e27 0x1c2235dc1cb0d75)) (q (w 0x72c12547098396 0x2ed60e58bb48497 0x277207cc1cb01f1 0x72c5fb49dd8396) (w 0x2e7e0e58b9e97ef 0x25aa1cac1cb0729 0x72c605496b8396 0x303e0e58ca29817)))) (q (q (q (w 0x271a0e5c1cb0f99 0x37c47c47cd8226 0x1bec1074c4781b2 0x1af43884c6f8d7a) (w 0x2e8415989dc98ef 0x243c0f0888a8567 0x9cc13486449927 0x9ce35786cc84d3)) (q (w 0x113a366c6bd0ded 0xe145fb4c9d8d7e 0x10c2651c3c1078a 0x29a2654c4a707fe) (w 0x82c30f83911976 0x32ee0868502995b 0x2772667c1e105d5 0x143c2c94cd18c1a))) (q (q (w 0x9dc0b24cd3838e 0x92c1cb4cd584f2 0x150c29f876a8497 0x335e1af82e8872f) (w 0xbf266cc3e11939 0x173266dc2d701e6 0x1342e54cdd8bc2 0x103266fc6090b9a)) (q (w 0x2c2a670c76b0e9e 0x151417b441f883e 0x81453442f78cda 0x24a432d89389617) (w 0x338e34e86909253 0x8140f0885f0459 0xc5c19188c7115e 0x225449485d9054e))))) (q (q (q (q (w 0xe3c13287e890bf 0x27a416b8b0b05ce 0x16a437e8a0512b6 0x16540f086ff12a2) (w 0x8b611688958bb2 0x217e168885f1271 0x164a463c3170469 0x28cc17341c98392)) (q (w 0x24a60f082d70466 0x28ce42f85e51261 0x28cc2e68cdf118d 0x217e42f89310c12) (w 0x2fca463c6bf1781 0xbc1fb49318e26 0x217e42f89389467 0x29ba5e0c0f509e1))) (q (q (w 0xf725f9c04b008e 0x6dc09980df01b2 0x283e2ac8a0e99bf 0x339628685170841) (w 0x22ba673c0890891 0x22be46e865d0d96 0xefa42fc93910be 0x217460548dd9376)) (q (w 0x1d144b08a789377 0x7841164ce9877e 0x111a116c5d9040a 0x213a675c513010e) (w 0x10045954ced87ca 0x1b6139806c9657 0x9ce20480f7167d 0x2c7a59fc19d0785)))) (q (q (q (w 0x2e8c17d4cef8762 0x33c63998a051747 0x5c2679c06b0465 0x28145954171809a) (w 0x1c4c3e34b2b92ae 0x1f062ed87c099eb 0x217c30386090c85 0x15ca303c8af0d4e)) (q (w 0x135c27046098a8a 0x22be47283c490bf 0x29c44ba89790fad 0x2ab23ebc38b01e6) (w 0x25d633b88e594fe 0xb9a303c6650c0d 0x11c2114a7f83c2 0x33e61f288a099ef))) (q (q (w 0x169a67dc96b0e19 0xb9a131c5ab04c6 0x18743424cfd85b2 0xff45e54cff8a8e) (w 0xf944744d01894a 0x34161f282189a07 0x100426e854909dd 0x341e35d87bc89bb)) (q (w 0x8ca684c6bd17ed 0x12ca119c1dd055e 0xfb42d544b38e1e 0xa24389470f83c6) (w 0x94e28582529a17 0x162a686c06b086d 0x80c5544d0f899e 0x19bc33b4d118e1a))))))) (q (q (q (q (q (q (w 0x3b407886be9a27 0x83c38486f89a2b 0xe341c387109a2f 0x346e26b8aee9a33) (w 0x2aa268ec64d0b7d 0x8945344d1f81ee 0x8341394225877e 0xa1414685be84e7)) (q (w 0x215e0f088569a43 0x2ab44d7c3e5135d 0xf460cf83d09a47 0x3332023c0470305) (w 0xf940f54ccd8a26 0x181e30389389a4b 0x24e602a80f10241 0x1382693c0f70d7d))) (q (q (w 0x12345dc4d2987d6 0x21aa695c54b09de 0x183c33c486b8abe 0x14d429b8b7a9a5b) (w 0x34c633886789a5f 0x8c2699c38b0d0d 0x6020f6c22f03da 0xd7c1774d35827a)) (q (w 0xffc227435f83c2 0x3c40768d1507de 0x7941774d3787aa 0xd946964d3986ba) (w 0x34ee34f887a9a5b 0x26921a0c3411349 0x1c3269ec6050c06 0x19cc22742ab8556)))) (q (q (q (w 0xb5c0ed894e8ce7 0x2940274d3f83c2 0x19d419e86889a83 0x350e2f08700867b) (w 0x33f2155c2b10555 0x194433b42b186b2 0x351628c8c4299fb 0x16fa6a3c1ab10f5)) (q (w 0x23c616d82d911e2 0x35260ed836905dd 0x33726a5c4690c21 0x8142e14cdd8c4a) (w 0x2d7e07a8b5e9a9b 0x261a12ac60704a9 0x181c4c649878c0e 0x1c863038720931b))) (q (q (w 0xdc21bac60706e9 0x181c1b943718c0e 0x9b6303826c86e7 0x2da25b3c60716cd) (w 0x181c0034b698c0e 0x23f630388fc800f 0x42006c6070019 0x181c50840118c0e)) (q (w 0x2f4e3038bd29423 0x295a1cdc6070735 0x181c1d44a578c0e 0x31863038c608753) (w 0xd0214fc607053d 0x3374438434185ba 0x181e0eb886d10fa 0x1c426a7c0070025))))) (q (q (q (q (w 0x1aec1b74d518712 0x354e1c88bd686df 0x355600380110f45 0x2dcc0d881a90fed) (w 0x2f862f48be096e7 0x2a5a6abc9b11559 0x6a44224d59932a 0x353e0068d4e9ab7)) (q (w 0x7c44d34d5d8022 0x443a049a78bea 0x2fec5b44d5f800e 0x358e2ca85a89ac3) (w 0x19fa6b2c3b304a9 0x19441734d6786c2 0x100c2794d698cf6 0x35b62ca85aa9ad7))) (q (q (w 0x35aa151c3b30545 0x6bc4214d6b81ee 0x17ec61e4d6f834a 0x14e02981229ae3) (w 0x35ce15e82c704a9 0x9526bac5fb0482 0x6ec41d4d77827a 0x14646874d79838e)) (q (w 0xeb41d382549a1f 0x35f624d868e9af7 0x2dea6bfc2710932 0x351a6c0c5650ada) (w 0x7941734d478abe 0xb1c321435d86ba 0x357a6c1c5e90c4a 0x346aa4d5f801a)))) (q (q (q (w 0x36160da88be9aab 0x188266cc3e719b1 0x26c46944621851a 0x362625d858e9b0f) (w 0x362e6bd8a3104a9 0x20ea6c6cb93077d 0x12dc10f4d8f8356 0x98613081ea9b23)) (q (w 0x2cc6271836d1661 0x364e087810911f1 0x11024d6c9ad152d 0x22aa6cac4c107e6) (w 0xd9c5584d978426 0x36664238ab18cda 0x5726cdc5451055 0xc34458409b8136))) (q (q (w 0x3fc47c430d8636 0x14d43e84d9d81f6 0x163459784bb1b3f 0x368e34f8da18b22) (w 0x34ec597845b1b3d 0x36962fd869f1a77 0x36925edcbdb04a9 0x368a6d2c1ab0abe)) (q (w 0x13ac28f81ab0abe 0x369e569896e9b47 0x369a61bcc371891 0x20bc6d3c4e30322) (w 0x1f426d4c84709ae 0x15943e84dab8aba 0x1514635894a9b5b 0x135c6ac8aac9b5f)))))) (q (q (q (q (q (w 0x36c64d8897c9ab3 0xa4c0c44db38e56 0x2396472867a9b6b 0x250422782730d7d) (w 0x3ee07d876e9b6f 0x1e126dcc61b0b99 0x100452884310c36 0x1e0c32a87d28f0b)) (q (w 0xb7460e87768fa7 0x28146db47778cea 0x101427a4c1d92ae 0x36de0798dae89eb) (w 0x36ee29a85370021 0x30ee29e83a51875 0x11a6decd591211 0xa2434340478096))) (q (q (w 0xa243068bd69b7f 0x1a1c33b8b8d171e 0x1ccc4c087e30602 0xe2c3c1877913fe) (w 0x51426b84e30cda 0xc7c46f838b10d2 0x20bc18688c901e6 0x24ac1938223064a)) (q (w 0x368c4904869864e 0x36a46d28da9127a 0x248418f88df09d6 0x1f425c7c327127a) (w 0x21a45c74da3827e 0xc344648223064a 0x26546b54869864e 0x16aa4cac4d7155a)))) (q (q (q (w 0x2bb22d5c4e10fa6 0x67446487d381e6 0xc94417831f11be 0x21a418683270446) (w 0x1f4e0ce87d290d3 0x27fc32687e30ced 0x18341f584e113e6 0x48400d84e495db)) (q (w 0x2b265648122971f 0x7a2434c65f10d1 0xc042d5820f0486 0x1ccc3d486f70df6) (w 0x26543c1877f0d7a 0x135c1f28d59155a 0x133c352859083d3 0x145c0c681990ff6))) (q (q (w 0x1840f445ab9162 0x1b844518b6b0242 0x14f43c185ab0e66 0x135c571882b09c6) (w 0xc9440b80f3028a 0x2274186889b0446 0x22a445388b1065a 0x1a6c58f41e990d2)) (q (w 0x7a41c1838b1166 0xcb444e830d1136 0x196c43488a71162 0x22720f4c8691162) (w 0x205c458832d0fa6 0x21a444d8223064a 0x24ca0f4c1e9061a 0x14dc6cf45ab9696))))) (q (q (q (q (w 0x184c1f885ae8def 0x21a62b68dac8df7 0x353a4cac18f15c5 0x2a326a7c5351b76) (w 0x152c1ff8a71148e 0x72c1c68d8c9ab3 0x1b241778d3903ce 0x34e63a287eb0f06)) (q (w 0x34e26c6c6cb03d1 0x359a474c4e511d2 0x48269cc9ff0fc6 0x1b640788d9f80ae) (w 0x135c1f28d0311d2 0x369630d85ce91d3 0x1f426d4c13b11f1 0x1b241744dad8982))) (q (q (w 0x370616b836116aa 0xbf439589e905d1 0x370e16b83610716 0x1c946e2c9ff12f9) (w 0x372636c81209b8f 0x2d4a6e5c4d71649 0x135c61847b38f66 0x138c4f58cd696a7)) (q (w 0x1aac46f4c3185ae 0x1a9c46a4dcd9242 0x37366c68dcd0d4a 0xbfc1cac2850729) (w 0x88c4e04dcf99b6 0x23226e9cd8d1ba3 0x366c0798dd58626 0x374c35088df127a)))) (q (q (q (w 0x375e6e68d8d11be 0x22d2683cd070c21 0x20ac0798dd98636 0x375c47085451ba2) (w 0x375c34c8dcd1b1a 0x28c26e6cdd70d4e 0x363446f4dd78756 0x154c26387d09bb7)) (q (w 0x2c762c9858d163a 0x15ca6e8c3b71ba1 0x376a4d9c4e31366 0x1bdc10a4dd19ba2) (w 0x36842a9855d0fa2 0x138c1b68c70842b 0xb5c10a884718e3 0x135c0da83131192))) (q (q (w 0x45c27584290a3e 0x15cc30d8c32842b 0x19b42a28cbf0cee 0x23241a889529867) (w 0x368616883131706 0x4744338d370869 0x2f54048808f13a6 0x53c0a48067095e)) (q (w 0x6c4423880b06da 0x1b846d0818d0352 0x1d843c186ed0d92 0x1f8c619893d0efe) (w 0x26044d8879913fe 0x248426b84e30ef2 0x23e0f482d1042a 0x182c49e866d1565)))))))))) (q (q (q (q (q (w 0x331c6d0409189ae 0x30f404884d7036a 0x192a048c5fb05a2 0x25bc6ea411d8986) (w 0x1b243708da1031a 0x1f8c619893d0f06 0x26044d8879913fe 0x248426b84e30ef2)) (q (w 0x23c48482d10122 0x7a46e88ddb1b9a 0x24636588d0811f 0x206a10ac31b011d) (w 0x10d60f488191b82 0x164c2a985370f75 0x196c4604c338b22 0x5141b088e91b82))) (q (q (w 0x354c4a548e98cda 0x255c1ac836b19b6 0x1e0c3bc8b170e66 0xb5c26b8b2314e6) (w 0x10a4047865b01e6 0x2bb446b4b2383d2 0x23a445a8b230cb6 0x7a40a2808f09ae)) (q (w 0x8540478331086a 0x2bb60798dc291d3 0x1644591c53d1055 0x22d428b84cd01e6) (w 0x10d447486cb11a2 0x23c1988dcd03d2 0x371c4a94435842a 0x2384465836111d3)))) (q (q (q (w 0x10d60f48215086a 0x34de41383e5162d 0x13cc41483fd0e01 0x946034701952e) (w 0x18541fb8d830006 0x2da46b989a703e2 0x1c02151c2a31bae 0x34dc15180e918fa)) (q (w 0xb5c40985f90852 0x30c44078b2f06c2 0x135c0f48cef1032 0x157c6e6808f0662) (w 0x20844c88c428547 0x15c46e6881b0546 0x10d42af808f0662 0x230c6c18b668547))) (q (q (w 0x19544f9860b0f0a 0x340c58b875d0f62 0x10a426b88c10ec6 0x157c2fc865b10aa) (w 0x373404788e919de 0x145c621470183d2 0x22ec66389528f0b 0x33bc26b83610e02)) (q (w 0x23c2af878503d2 0x36cc6e747019b9a 0xb5c07988e906d6 0x33bc1518701116a) (w 0x10d43408dcd03d2 0x6ac558880e8547 0xcc426b88311036 0x20e221ac2a3011e))))) (w 0x2122380c8cb1562 0x8543808c3115da 0x6ac0f4843509ae 0x7018546)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(6,119860593524871),(8,119860593524883),(9,810728206269186100),(15,515044718053547161499015979150),(20,8412530502476195242009),(27,59488956659663841706005026728650768388),(28,8523368657784785150088),(34,113260906021007),(35,999908529421893767),(41,10330320810210796642311),(45,1261025489527644165),(54,178283313818643190094904737796),(71,1116985623434821719),(72,109964048269365),(77,56825896815999337094086789),(81,1585320401457127453),(88,1035927981128999046),(89,13208332683068297371689),(103,869294795519344656),(105,999887088206897294),(124,25994340335139282386731012),(125,8412404431376664789092),(142,9445795942808457650352),(155,1270064574820999191),(160,999920078253432979),(162,1491011),(165,10331293683938851291161),(168,14093884482798926438455),(180,62871706577752443885592712),(182,571992890965196832),(184,118761685573767),(228,77379554481080115716956305),(229,6247244621162532862840330510188548),(230,9445746394417134305425),(231,9445881507353757687953),(232,8301940153461960220805),(233,548888),(234,1026919682362613892),(244,761166618121920564),(245,10773348923201055662084),(246,6004316231099598000573751083728900),(250,15237906878391454023718),(251,810742502202318980),(252,131401304367238),(253,126456656355462),(259,89464348038143194538647559),(263,10847144907794660253702),(264,1121523314164293729),(265,17114800359),(266,824251647655739479),(267,38387896201692564689485856),(268,22817759300),(269,819750800968704134),(270,1035923583082487942),(271,1144045712428351662),(272,1035927981531652230),(274,6491138615640223706682639711019045),(276,2398355985746635202582),(278,38387195256937462955900969),(281,89464348029149190027550728),(282,100067437764742),(293,38085074311363111413989420),(297,8302025743298780012704),(298,102266259734690),(304,10773348932546904498180),(305,7221260807318735326679160785797124),(308,1071984268623061157),(310,9445804950009255952588),(312,1035945575865442438),(313,108211478896886720403791879),(318,89464348038150891455676424),(323,1396146124410445839),(325,8191061518541202309262),(327,128452426897000134244352014),(330,68009752131199995640807559),(334,8560329690579020873862),(335,4503239674595355761083128193663124),(337,68009161664243500615270487),(341,14610298719827592028177),(344,169328750534692),(345,144294679032498808326202026140991415001134),(348,9408879921819226218658),(369,292768063391211537),(370,18135842874291025558609932),(374,1909563628957499421),(379,572010484829069367),(385,68010194893611054185111712),(390,12282306612),(402,10268082216),(405,10268180520),(414,1720444882952626235),(415,1396149423549374502),(416,15237452002731642806327),(418,155039394127890),(419,126035017979635242799349786),(429,25501851677),(430,11363649248705133297709),(431,11363649248705133223965),(439,262462633392378466706752110620),(440,869298644079460514),(441,869298643609600157),(442,851279847053607069),(443,1153027620231151761),(447,864795044384964763),(448,103915929854108),(458,38085074315869460290175015),(459,119687567288493311217205314),(461,1148544911525945506),(465,572010485298741280),(468,9445881505702342918306),(471,140754602672239),(476,17114521793),(477,99135643779503741924089881),(488,11806353092076256960529),(492,224307217989731),(493,887298196832829572),(494,896305396087570564),(497,13134550210374361784393),(500,136353871831166),(503,247610980104290664207699984388),(507,112163609419908),(508,125357748953220),(509,125358017388676),(515,108202698242201285713911815),(517,12027664488512367419431),(518,12027736546106405347334),(519,136354073288905),(526,999917878962151559),(527,127008492937351),(528,963883583378350214),(529,1035941177416278150),(530,1035945575462789254),(531,1013428127551529110),(534,1531268958182236169),(538,628941549118637393462422069272),(549,11843278096073809510408),(551,15053020595190753755202),(553,923326993851793540),(555,1117003217700716560),(557,1148545463630962895),(558,986377388634980484),(559,119860593524899),(563,38387896215219306691485728),(569,1153052362061488304),(571,71637415128356456089854150),(580,886471457437845056170932953120),(592,130307430383788),(601,262472305868950137102397882384),(622,12618144960200965808201),(634,255044968012293734397450125334),(635,123709488177287),(636,19647332235249081641074710),(643,1040455222470844551),(658,22817792091),(659,14093884496543492988990),(661,229251731570724),(664,9371954918370892693659),(678,257511175503540295367743766536),(715,1148541614803321039),(719,1860020734655873062),(725,1153061708984205414),(726,193520556695584),(740,8187715613),(745,8781695141207319584934),(753,140200686092433),(771,89618654216292),(772,1585336894333050960),(776,1639370194458083372),(780,1144045712428294318),(784,1648378493358686271),(785,1648386740299874350),(792,1148545463832142025),(794,1148536666665328775),(812,1927607717301207090),(816,77379554490089514531528857),(817,486444290596741180),(825,123315119627687931564097602),(842,9187518998432538239112),(855,1751936540138848260),(856,8191210140627708854419),(857,1769950938648330244),(858,9150557956290641444996),(859,17114341471),(860,3449113),(861,1751958533056086060),(862,1823994134176776196),(863,1842008532686258180),(864,3375186),(865,27984887861),(866,1026930678283411508),(867,10330361346455935041553),(868,3547445),(869,532533),(870,1319590975911280644),(873,24483625863555102978187268),(874,36876074875914471537483817),(877,572010485298724896),(879,3514649),(880,3547417),(883,3350811),(885,3514653),(886,3547421),(888,3318049),(890,3252517),(891,1117016417478754461),(893,1044961021390299300),(896,628941549118637393462422069313),(897,3481897),(899,3547433),(900,1769972931565568044),(901,124826092160020613624643610),(902,1783483730447679532),(903,13134550210374361489413),(904,1819512527466643500),(905,1842030525603495980),(906,14499618272979467206722),(909,140204444541150),(911,2398346971950310694934),(912,9445804950009255690412),(915,14056905430107817418788),(916,7748194942241065255946334895611948),(918,139654687866980),(921,3547447),(922,14942340130748496445506),(923,1878068121400131634),(924,3113067),(926,2941239),(928,756685010740740136),(932,122060220711095),(934,3547457),(935,3252551),(936,486442091439161376),(937,32946918275626545650696196),(939,3252585),(943,3449161),(944,3481929),(945,1026930678417629238),(947,1945622115810689074),(948,2990417),(949,14610298737421724516418),(950,13245230645675735433224),(951,1026900988382969956),(953,140754602934447),(954,900800198816596040),(955,38387453497858540018556983),(957,3416132),(958,208915397189701),(960,3984965149813350408228),(962,9445854485756463620256),(964,572010484829044801),(966,1720506462113882234),(968,31133566403654604560826376),(969,864771401797632064),(970,1143994578694602878),(974,3514721),(975,963850593599782998),(977,819735405523927094),(978,549492485215731741),(979,3449189),(980,3481957),(983,122408425186410819356295234),(985,314473646274736963223181312038),(986,3481959),(989,981897982155882520),(992,3800484190580187365417),(994,1008886589873487968),(996,8301958157414907936913),(997,119688342092277903713206338),(998,136904298913975),(999,6247244621162532862840330510475270),(1000,136354073264332),(1001,436896996973273113),(1002,8560329695525748785224),(1003,4685896380920317272089),(1004,9445804950009323200717),(1006,7674624745369370738828),(1007,8302007721203017785480),(1011,3137877),(1012,886396201694690895436865437737),(1030,2785331),(1032,12101519019901194674201),(1038,4685909895567288541209),(1039,8486403092793753395252),(1045,6308945942),(1046,15237433991081979469849),(1049,13208364209366676987945),(1054,2695489),(1061,7564052382712339865754),(1063,107598235332395619655786537),(1065,900803498021822473),(1067,1950114167680049193),(1068,98966516015165),(1069,14314894102872073764880),(1070,1387164214124494853),(1071,22817726532),(1072,30528402481531046802366469),(1073,3837292106486395731976),(1075,3837377678728076271624),(1076,140204377366732),(1077,1148541614802862225),(1079,187470759501860),(1081,15237433991081509568534),(1082,32039596730626465721270276),(1083,31435797993673398306619428),(1085,633900261816965561004399526040),(1091,37385543032854),(1098,89767428043307229095829545),(1104,37385543032840),(1111,3579091724402780667936),(1115,9445881511201511907504),(1116,31435650338658765123092488),(1123,252563344724350999821138575364),(1127,463918595274367001),(1134,1391648023146627120),(1138,549494685379928124),(1141,7563957791726800871560),(1142,491573),(1144,3991983132392807325053001755908692344842821636),(1145,11806353092076257116189),(1146,9187518998432269648040),(1148,136349240836228),(1149,491571),(1150,869296994543485073),(1162,981902380337037398),(1172,257522055762161382530610438152),(1176,33551602663459632861003820),(1180,1261055727171215367),(1181,1441187618107924505),(1183,12618036868861838114889),(1184,12618036870511105556559),(1185,2892057),(1186,436900843049132040),(1187,436900843049132054),(1188,210015244501054),(1189,188022797295638),(1190,27985223757),(1191,28318010464902690997973752619012672195767316824068),(1192,3416421),(1193,169328817659957),(1194,1148536666665377990),(1195,3383639),(1196,2810185),(1197,3383607),(1198,2547993),(1199,2287643992258695602198),(1200,3416445),(1201,62870636653085369849487496),(1202,549498534677430352),(1203,549498534677430304),(1204,6936768500367971418221),(1205,14647012062339038109700),(1206,13208332683068834390054),(1207,1261055728110796825),(1208,2810137),(1209,1396183508611162134),(1210,549498534945767497),(1211,1013432525396541492),(1212,1540282755446104086),(1213,1396149973036736534),(1214,2785367),(1215,122060287959193),(1216,3383679),(1217,3137917),(1218,6936791011218812985484),(1219,77379554463061318557016224),(1220,314470321470415540720478142508),(1221,3579091736498884837398),(1222,106115691282594),(1223,13208364209916567396422),(1224,119303454654488),(1225,12544812900800778616884),(1226,369311114040885265),(1227,136350247157824),(1228,2531613),(1229,1715907196182986784),(1230,3137889),(1231,9408695258289840373902),(1232,311992929939422362203222278210),(1233,23019012164),(1234,1860053722890649650),(1236,3449141),(1237,1441256895997812796),(1238,13245226163519336554518),(1239,13134550210373355118628),(1240,3416405),(1241,53332622852176),(1242,3579091736498885148704),(1243,3137845),(1244,31133566412661804285370376),(1245,231997674965759239698600960166171356478977818618961938),(1246,1932097572764778528),(1247,1040450275608436886),(1248,4295295000),(1249,3449173),(1250,3025572305850524213260),(1251,136904298913942),(1252,572010485097414688),(1253,14093884496543291547703),(1254,3137857),(1255,19647332212727234408218646),(1256,7010469897823791005838),(1257,12986944727088527310875),(1258,977380085454143540),(1259,69825498636358),(1260,169328482099236),(1261,886458763716739078921877053478),(1262,262470492037476332793191841836),(1263,125357747904517),(1264,7933005284632488460420),(1265,136901278072884),(1266,140202229817497),(1267,8560262140434176327816),(1268,3416373),(1269,2793781),(1270,187470289715236),(1271,369332556396904484),(1272,119307279974472),(1274,140200014823574),(1275,3837377684775524401188),(1276,53331683213344),(1277,1724914395571945504),(1278,1585320400316006417),(1279,3514709),(1280,725165861937872960),(1281,1013428677844189334),(1282,3383655),(1283,118207835963539),(1284,9445881507353825247385),(1285,118208037290131),(1286,118209647976595),(1287,9445746394417134698641),(1288,106115355779234),(1289,136900472766504),(1290,1860016886029533206),(1291,3121461),(1292,67073766473757),(1293,3121509),(1294,20737638460),(1295,67074236260388),(1296,7969898747490334834833),(1297,8187994172),(1298,4685765761687045423142),(1299,3514711),(1300,136892821962776),(1301,11437553318590417354790),(1302,122060219670551),(1303,571992890495377446),(1304,8191210155471317213334),(1305,112163609419925),(1306,3579091732647238639624),(1307,628941247698974383220416757902),(1308,8560262140434176311432),(1309,549472143445213220),(1310,549468294953074717),(1311,169330361204789),(1312,311994441502525245713119985710),(1313,274854729019115366590001463342),(1314,3449175),(1315,3137879),(1316,1724930340168548422),(1317,31435650401713008532815880),(1318,3137847),(1319,38387896201690914952200230),(1320,108202919607636520111628361),(1321,1116998822943662096),(1322,1261038134381191187),(1323,65894390187793823386845316),(1324,27985395772),(1325,549492487161872416),(1326,549492486222348320),(1327,1387141674270367780),(1328,7674633752568625479820),(1329,169328347856925),(1330,1261055728110739464),(1331,11806488200064608370720),(1332,1396149973036736550),(1333,1026940575633997924),(1334,4686022487209387999264),(1335,628940642424331266672850813070),(1336,1720444882952658999),(1337,1026930679088717888),(1338,1400667318371532822),(1339,3557179421),(1340,25502408764),(1341,869283248969318424),(1342,107598124629397786098835497),(1343,11363649245956354228265),(1344,89464347903039054343880729),(1345,70125667467949770584162437),(1346,193528073035870),(1347,9445602264932790042685),(1348,3579091724402914983968),(1349,1585320401457127449),(1350,188022797295686),(1351,8560262140434175893637),(1352,12617996332616565071891),(1353,2398355985748044693536),(1354,105565197238312),(1355,12618036865013211799574),(1356,28412966863738020437475350),(1357,124825649627337670324174870),(1358,108504818881517118028062745),(1359,7674638264415596716168),(1360,257515709381291302889053274120),(1361,238046415101960),(1362,8080520668986196787340),(1363,120411020517526),(1364,1787965337157812228),(1365,8188166212),(1366,186923755389001),(1367,25504153660),(1369,8188166226),(1370,3375212),(1371,114861087431616193937047612),(1372,99135754459968184181399577),(1373,27984953404),(1374,140202498285725),(1375,2531609),(1376,118761685901513),(1377,7379454324941129851014),(1378,71333560125763489279221905),(1379,22079488068),(1380,19647332181193240051105800),(1381,756683907134595081),(1382,154487893917728),(1383,436893146467737608),(1384,1720444882952634419),(1385,2793753),(1386,18858262596),(1387,2810165),(1388,31433842382078812738494472),(1389,1265559329550417942),(1390,26297162157928486757777430),(1391,12544812889799421141044),(1392,238047824592932),(1393,45082124427286),(1394,2302034),(1395,1396163716931960851),(1396,140203706245310),(1397,10330424401798990340103),(1399,229256362344525),(1400,1121513960731312182),(1401,1540278906014556182),(1402,10330505466592283009046),(1403,571992890830938144),(1404,89464237222577360865640456),(1405,62870636653085369849487502),(1406,25501859891),(1407,28723085365),(1408,89464237222577360865640473),(1409,86321730322579),(1410,140203706269883),(1411,3579028674008131698720),(1412,70126110225834137407783044),(1413,11437445230550093045801),(1414,1121523316177813670),(1415,8191075030989150511246),(1416,11806208974137992675345),(1417,864776894657568821),(1418,549492487161913373),(1420,1013428677844263110),(1421,8523409192380991725769),(1422,9445849982156702154912),(1423,140754602959038),(1424,369312763308326920),(1425,14965989398),(1426,8523497532),(1427,257522661627167870579594543126),(1428,2891844),(1429,124825428261900238379884582),(1430,8560302678878136598664),(1431,9445746397714998100125),(1432,549498533670461469),(1433,9445746394417134698656),(1434,9445746394417134690464),(1435,77379554463061318959366301),(1436,9445746394416463216797),(1437,77379554476576516559077533),(1438,127558852329543),(1439,11806353092076257017881),(1440,8560262142083443769477),(1441,104466222637213),(1442,8117414171977224265876),(1443,127558852092039),(1444,70126110225837986101665990),(1445,140754603008222),(1446,99135754491495030840434705),(1447,8191210148874247389329),(1448,7674750854956036792455),(1449,463926293265309769),(1450,28992069692),(1451,8301827554674377588872),(1452,136352395337782),(1453,1116971876787560489),(1454,8781650092566125265041),(1455,1396163717401862163),(1456,53332622852128),(1457,210015244632126),(1458,93701196901639459355156502),(1460,9445881505701738938530),(1461,1396149973036507155),(1462,1585336894333083680),(1463,140754602877118),(1464,106115690905654),(1465,88514981232656),(1466,108202698242201285109932073),(1467,1148536666665377993),(1468,136354408882380),(1469,981897982156210240),(1470,14094708658021262041135),(1471,140754602959041),(1472,62871559003799854209179781),(1473,1148524020469465248),(1474,53199119357155448965939336),(1475,3137817),(1476,1715941285204705342),(1477,972895730905170070),(1478,25501900859),(1479,12545047023099813478405),(1480,136353871487108),(1481,1720444884831576111),(1482,11806208974138261053457),(1483,1720444882952527919),(1484,140754602934455),(1485,1148524020469465245),(1486,118761685827767),(1487,32038895664264827462058000),(1488,262470492148165809933201719312),(1489,886458763716739087169086742566),(1490,8191327264457543311495),(1491,1589840495638331486),(1492,1711543784623677472),(1493,9408902454111484059824),(1494,122060287959187),(1495,572017632325910560),(1496,1720444884026613847),(1497,1261030437799796741),(1498,12544263407213568114692),(1499,1765480330611507246),(1500,210015244632158),(1501,9371914354632258535496),(1502,9445881511203122577584),(1503,13134568226422474448964),(1504,12617996332616565317651),(1505,118210252169382),(1506,210015244607582),(1507,1153061707843354814),(1508,140203236450505),(1509,99135754491495030974652441),(1510,115465402853049207104331808),(1511,1711434935388479533),(1512,1441221704109482016),(1513,77380661366798127675490449),(1514,99135754568056224505602065),(1515,2576128491667288936085707345477676),(1516,140203236507838),(1517,9408686249990872645789),(1518,169876694179862),(1519,10367538570177045381128),(1520,1148544911861424294),(1521,7674638264415596716172),(1522,1711434935388643365),(1523,140754602934479),(1524,4624904434351556853623944832589969),(1525,932341890627543180),(1526,127008023109777),(1527,936844940499099788),(1528,269902968788186869195566759980),(1529,628940642682630724100044357767),(1530,14020678545081174982778),(1531,14905446628855839596585),(1532,127558852468911),(1533,17181958319),(1534,74961075566961964667256977),(1535,871608923411475773052359835680),(1536,1531283803736940626),(1537,7261894951168312449307894763348000),(1538,28790374468),(1540,11437445232199360462895),(1541,3456759802610970293228846808983953707041439748),(1542,7674638256168252850309),(1543,2576128490155799620174094440783916),(1544,1148538315999994054),(1545,140203236335814),(1546,22817841157),(1547,122608969900183),(1548,77379554490087314904653984),(1549,9445746394416597770400),(1550,37726193094674034116331834788630563544042649567236),(1551,1035950524204638342),(1552,1544804499364626494),(1553,15101255833),(1554,9445777926760882086064),(1555,999917878961954969),(1556,25703735356),(1557,972895730301067417),(1558,15237506058024617820198),(1559,1121527164670107745),(1560,369330907263705117),(1561,5192853996842175082208334248607768),(1562,22817841225),(1563,2109625644049759195788039638269977),(1564,1279107510351167517),(1565,140204444229727),(1566,9445795942809799827632),(1567,188031454339094),(1568,436899197472735254),(1570,9445746397715669524640),(1571,1116979029519540358),(1572,12617964804669589348377),(1573,2213848007115335213078),(1574,169328482099229),(1575,8302034751047790600349),(1576,122060287959175),(1577,11437553318590417354774),(1578,436886549196644360),(1579,436886549196644374),(1580,1585320400517308441),(1581,136904097587353),(1582,238046415101974),(1583,15385134050509878386741),(1584,9408654726442077364369),(1585,1261061226339966998),(1586,8191286718314249896071),(1587,8302034753247350726816),(1588,68010268698602297154412704),(1589,103670074941846170930438166),(1590,9445881507353758081184),(1591,252559716987521837668862312452),(1592,45083533918237),(1593,9445746397716005183689),(1594,1607840595865649193),(1595,262463237744553761983627837444),(1596,8301967182757513920662),(1597,1153061707440578750),(1599,571992890495205405),(1600,1148541614534819993),(1601,633893310382795283698187239574),(1602,31435650307130816536387592),(1603,9445881507353825247377),(1604,70126220946839223790018693),(1605,1153061708313141438),(1606,140754602811582),(1607,125358017388693),(1608,77380661308244735987212496),(1609,8412679160296561352741),(1610,1121523315305422983),(1611,77379554490089513994952861),(1612,4501446951832616607794),(1613,1400686560898859058),(1614,262470492037476332790507159556),(1615,2629700),(1616,140754603008190),(1617,1000352269719158943043713048608),(1618,572016532814282784),(1619,8781650092015966797969),(1620,99135754568063921825587268),(1621,208915732537373),(1622,4686022490505305563183),(1623,208915396993069),(1624,12027736547755672788998),(1625,20737679420),(1626,8560262138234817093768),(1627,8301827550826086908040),(1628,1261030437799796753),(1629,999917878961954963),(1630,15237506058024618049574),(1631,1720444884026662999),(1632,1261023840260202504),(1633,1076477972109123718),(1634,140754602958911),(1635,2531410),(1636,2941281),(1637,2941237),(1638,64987179156600257604927636),(1639,1387164214124494889),(1640,2211045120615058287348242096439340),(1641,77379554481079565961142425),(1642,8744747577974843482260),(1643,1387144422915194909),(1644,262470492037462823644113813510),(1645,11437373172956055117849),(1646,140203236565158),(1647,4381493223491685054086858595696774),(1648,2150187984958800258232302042628102),(1649,1148554810150625470),(1650,9187491977934352736390),(1651,70125667467947571225632913),(1652,571992890965196848),(1653,70125630574459423940616337),(1654,107598235332395619991330857),(1655,140754602959031),(1656,1072180899449401205105204060198),(1657,89464347903039054343864345),(1658,1652879341253935148),(1659,1035941177416278159),(1660,454903696686522376),(1661,2150098843603716468584700197396484),(1662,25502253107),(1663,14093884496543895789647),(1664,99139628843695908269137945),(1666,186923755462729),(1667,32947139744644019507281964),(1668,2150098845719447346883892655210500),(1669,15089936610131060293671),(1670,99135754491495030840434713),(1671,68010268698594047796912273),(1672,17613609726801645310645872814238875652),(1673,25502253147),(1674,15089828501747556081668),(1675,262474118076930293647676858374),(1676,14905541226988472623148),(1677,229256362385485),(1678,13208422760010325221414),(1679,119989097627488584571437060),(1680,13208337187768711503919),(1681,13135613061535889956900),(1682,88254278367275257577119748),(1683,123615875086332472095555588),(1684,186923755389005),(1685,14094852773211485651023),(1686,1711434935388610605),(1687,8302030241949530955840),(1688,208914457526331),(1689,14093884496544365289527),(1690,7010605009111415439502),(1692,187473980825653),(1693,348491517900018685580860841230456612692120),(1694,227056332455986),(1695,3456788386828252150479121295447848218536230916),(1696,7305658333200229924999),(1697,140203236565190),(1698,9445746397714729664665),(1699,633902378285713624794976723096),(1700,1387137825308483613),(1701,1639370194458026028),(1702,108202919607636518030991401),(1703,68010231742057156204273716),(1704,122105418783589787358388268),(1706,981897982156128310),(1707,229254953058377),(1708,4685864851325416120375),(1709,1026926828717899804),(1710,981897982156111924),(1711,981897982156013608),(1712,1153061707238965410),(1713,13134568226422474448932),(1714,1148522920823586978),(1715,208914457567285),(1716,1711537187218432036),(1717,12617964804669790674951),(1718,13134550211474074664996),(1719,88520954478620),(1720,9445795938959898312873),(1722,60755385385630143480086664),(1723,783720904035377307),(1724,1013398437112578076),(1725,105015642783906),(1726,1153061707239252167),(1727,9445881510102470025350),(1728,1148540514217754688),(1730,869294794445946934),(1731,229254953058381),(1732,9445746397716005118112),(1733,549700692219197857197966205078),(1734,761166618121920577),(1735,1013415480079679516),(1736,9372022476213258363054),(1737,136351724003460),(1738,68010047270111171421732997),(1739,1148554806257565748),(1740,1116978478018347073),(1741,69825498636310),(1742,136349710737540),(1743,1261048029516054535),(1745,1117005970977038491),(1746,1044962120431878255),(1747,3210102799732725489689),(1748,1116979029653635204),(1749,1117016417613070540),(1750,9150598490336890831049),(1751,4685909891719199383574),(1752,3416151),(1753,2547799),(1754,8191151602079091572878),(1755,4685909891719199383577),(1756,127558852329583),(1757,1013431426018943123),(1758,9150485837117039239190),(1759,14093884496541143916583),(1762,3514455),(1763,2531415),(1764,228700096479240),(1765,8523538492),(1766,1157518020081156183),(1769,761166618121920536),(1772,1121501871673442358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0c370896f1bb1 0x23c26b870109c6 0x10d621a82a3031a 0x206461881ab101d) (w 0x7a426b881b042a 0x1c06151808f0662 0xef2424caa30f05 0x53c58f80b50706)) (q (w 0x1d3437086ed024a 0x20e43fe84e30f06 0x2afc4a948e986c2 0x135c1b088e912de) (w 0x22d40798ae291d3 0x33bc0d581b311d2 0x10d4380818d09ae 0xa8e6e681e90546))) (q (q (w 0x246a21ac4c116f5 0x196c41347018cb6 0x269e32d88d691d3 0x336c17f836b0729) (w 0x27fc2a2873315fe 0x3cc271882b0f06 0x22d446a82d71ba6 0x7a426b82151b1a)) (q (w 0x84c46542158546 0x8524f9c8c30547 0x3272047c08f065a 0x369210ac409080a) (w 0x2a40634aa387fa 0x2bb66d181849563 0x2a1a58bc3851aa1 0x4ec0b14a878706)))) (q (q (q (w 0x2d9e28d8590963f 0xda1ecc6bf07b1 0x21dc38e83ed140a 0x7842ca889505d6) (w 0x77c69f4c0785ae 0x1de439983411863 0xbac0ef83d90f06 0xb5c3c186c905d2)) (q (w 0xf664c681848683 0x100e101840315b9 0xa725a6c4af1699 0x66c3634c439986) (w 0x32e263ec7fb0d8f 0x19544fb4c9d8336 0x33661e98cd89987 0x226a3e7cd490f9d))) (q (q (w 0x30ba681c323062e 0x189c2e74d378c36 0x22fc28b88ba9a7f 0x354655f81209a93) (w 0x354e1e78b431421 0x2a62055c0ab04a9 0x23e26b9c0f70406 0x1242e84d8380ee)) (q (w 0x1ed438780369b1b 0x1cac39789510e06 0x1cbe16b81e10b2a 0x1dd26d0c8791319) (w 0x368e0088007001a 0x254a6c2c0f31b09 0x98637989d904c2 0xbba62fcc5f1159))))) (q (q (q (q (w 0x15746414da5957e 0x37060da891c9907 0x242269fc4131a7d 0x2a7a6e1c5e50bce) (w 0x20c6c14a9f8586 0x50e0a185329b07 0x358a397c72f1615 0x37363d48d638bb2)) (q (w 0x1e02551c1fd1545 0xeac6b2478183c2 0x373e6bd81889acb 0x15ea603c5d9180d) (w 0xff414e457b8952 0x15602a81229ba3 0x374e28d81bb0b25 0x2b426eac1db05cd))) (q (q (w 0x1bc47c4ad19302 0x100e07b84029baf 0x142258dc50b1635 0x17cc37d4dd98ac2) (w 0x34fe2f38d3e8df7 0x73a427c5d9109d 0x1a8c5bf41cf8d3e 0x21ae0d9886a8d47)) (q (w 0x1e125bfc1c51a1d 0xf5c43a47858d4a 0xf4e1e983ee90eb 0x1b21f7c5dd19d9) (w 0xf54463406d83a6 0x2f6e1ba8bda918f 0x852670c3d519c1 0x69414f421587aa)))) (q (q (q (w 0x276e10589da853f 0xda3bbc38f0eed 0x2f14394403783c2 0x29462eb8a508e53) (w 0x1b0a3e0c3e50f81 0x1ac5324ced86da 0x343e1fe843e94cb 0x19226edc1af1835)) (q (w 0x4926eec4b70c5e 0x1c8a6efc19900ce 0x1c0c01b4dcd9b9a 0x154c6d54037940a) (w 0x35ec5a78d8a9b57 0x130425a8006969f 0x1e0c6788778896b 0x1cf639e85c08983))) (q (q (w 0x47a678c4d716c1 0x285436b4d8b8322 0x378609f8184942b 0xfea6f1c1df05d5) (w 0x195456e4de58056 0x2b2261bc0f3186e 0x4ca564c0650332 0x6ac2c74de780f6)) (q (w 0x36d66da8a6e9bd3 0x163a6f5c4c71b55 0x2e8a6f6c1ab1b56 0x1e3c3c587330f6a) (w 0x1e5608787949747 0x37be43f85dd1151 0xb6c0768bdd05d5 0x2f7668c83c085b7)))))) (q (q (q (q (q (w 0x47a6f8c2a913b9 0x123446349439286 0x157405481889be7 0x62424980c69beb) (w 0xa4c12a4df78152 0xd541b187109bf3 0x2cfe1568b3e9bf7 0x61a16cc2d905d1)) (q (w 0x125424982a51aee 0xf541eb84ee9bfb 0x156078805487ab 0x30a6ffc1410021) (w 0x2f02012c02b004a 0x7fc5344bc189be 0x2940614e018722 0x237646e8a7e9c07))) (q (q (w 0x2c2a702c2d714fd 0x28143f44e078e66 0xcbc194889c9c13 0x267e053899e8653) (w 0x37dc0c085310311 0x14fc60e4531814e 0x202c0338908983b 0x78463a8d629c17)) (q (w 0x36940924c7585ae 0xbfc329873c9b4b 0x84c438473d95ba 0x30dc32b873c9c1b) (w 0x383e2a88b4a986f 0x30da708c3a51919 0x384e1028c3781e6 0x176c1028401186d)))) (q (q (q (w 0x328e6fd8ca2986f 0xe2470ac2a90785 0x3852651cca31c2f 0x9d400f4e15871a) (w 0xb0c12a401f818a 0x78c02e87909c33 0x345602f8d148f23 0xf561ea8bc11a4d)) (q (w 0x3382310c6210d09 0x2f0627784f10076 0x24ba68fc0f51a3d 0x2eda497c60114a2) (w 0x29444b687150512 0x12e45584715925e 0x18bc05782a48973 0x18be0848794815f))) (q (q (w 0x163a3cac4011571 0x10c21f492f8366 0x131c3dd4a518892 0x12dc26180069563) (w 0x2a4626f8a909573 0x281454d82f90b85 0x26b64d685c08b87 0x2a6e49a8c751259)) (q (w 0x1c5e15b86bb0e2d 0x79c384835305cd 0xd741078c6f0df2 0x29a45af82fd01ee) (w 0xd4e16b87330d92 0x11c42c1852f0a71 0x2d7e064816502ba 0xe7e1cf86a11941))))) (q (q (q (q (w 0x17be20a85ef0ba1 0xf9443b865713ed 0x249a4fbc1e10bba 0x104427f4bb78cb6) (w 0x189c2e54ca18a16 0x325e3558c969a4f 0x9a270dc5eb0b95 0x93422884c3043e)) (q (w 0x34460ff8d109c3b 0x95270fc46d0125 0x60c65b834d059a 0x12ec54f8df50152) (w 0x82c3d9434d838a 0x13410d47b38722 0x19f265bc5cd0b96 0xba61b682e9142e))) (q (q (w 0x19f60ef83e713dd 0xed2710cc510845 0x11418443b58542 0x38961f28bbe9c47) (w 0x282650c5551941 0x9e0b18161004e 0x306628585551831 0x334a713c4c71ab9)) (q (w 0x6d46224cd3898e 0x6c2744e298ab2 0x26c43d086e1024a 0x13ec2124e2b8f32) (w 0x45408683da884b 0xd941ab8bd687b7 0x4940198bb489f7 0x228a716cc15023e)))) (q (q (q (w 0x3372717c7fb010e 0x375266ecd43009a 0x6c43a4dd586d6 0x49427484e30066) (w 0xab45d04e31823e 0x31de01a8c769743 0x1a1a719c3dd09fd 0x1a6c67749b7936e)) (q (w 0x21fc6f78d0c8d37 0x2ab2686c6c51146 0x357271ac9f70ca6 0x117a2b3c5670ac2) (w 0xc743d14e378a6a 0x38e60058005001e 0x183c52f8ccb0fd1 0x784397838506c2))) (q (q (w 0x2c0098c750bb2 0x1d043d1800f000a 0x19743c98331063a 0x1cbe00780050016) (w 0xd8433689b714bd 0x186c198874103c2 0x21f471c85cd0716 0x1cbc4388e0d0bca)) (q (w 0x1974009879303ae 0x3c002800b10f2 0x75c32d886c83af 0x38da0ebc81310f2) (w 0x14dc634472f8a6e 0x21f6666833490e3 0x108a4dbc4db09c5 0x2ca42b94c698922))))))) (q (q (q (q (q (q (w 0x16fc20585bc9653 0x1c7401b87228817 0x2b5c624403785ae 0x2b5e0da8b328b7b) (w 0x27d2665c4710b19 0x66465c49f58226 0x44c1ce83089973 0x383628684fe999b)) (q (w 0x280e28781031405 0x57271bc06b0241 0x2b4c5564e39812e 0x2d2a71dc4d714ca) (w 0x134c0e44e3d8d3e 0x348460141c98d56 0x1cc7014c038b2a 0x135c2de89529a43))) (q (q (w 0x1d144b0867e9c7f 0x17ac2098b489c83 0x35a64b08d689c87 0x27a44b08afd14fd) (w 0x2c460cf8b1095fb 0x31c26b4c9e91ad1 0x17943244e4589ae 0x26bc2704e478d4e)) (q (w 0x15f24d7c9b112a2 0x106c6934e498956 0x32424b80c09a4f 0x100439e4e4b837a) (w 0x12ec5b3473d840a 0x9f6035827c9c9b 0x2c626c6cd8d0539 0x165443b4b198836)))) (q (q (q (w 0x34406a815c9c9f 0x39461b682ee81ab 0x592729c3591a21 0xf121bfc15f06fe) (w 0x393a72ac367032a 0x153c2814e4f83c2 0x396606c80d69caf 0x28dc29882911a81)) (q (w 0x195c5984531814a 0x21c5964a378ca2 0x1a7c5de4b318a32 0x1a4c1828502977b) (w 0x22926a0c56b060b 0x22c428889b112fa 0x129c01d88749cb7 0x177455688110866))) (q (q (w 0x1ac57a89e307ca 0x1d7c4588e5b1146 0x1e843cd8e2b0dc2 0x20464d8819d115a) (w 0x1b6a57ac6170239 0x38bc40b46db8a8a 0x1a72dc19f033a 0x357252bca570822)) (q (w 0x3976296849308e2 0x16342c984c712ed 0x81461687429cbf 0xef430d84010bb6) (w 0x331434788a51156 0x2bdc45989e51696 0x28a40ca82b510b2 0x228c29a88370652))))) (q (q (q (q (w 0x134c2668d5d0ff6 0x45c2638e5d0976 0x6bc72f833110fe 0x30a453843bd8a36) (w 0x45c1948a2910b2 0x22a43e088aa9853 0x22cc29b8c28985b 0x2d9c504853d12ee)) (q (w 0x6bc28d8e5f077a 0x30a630d8c8a877b 0x4ca1dec6a50779 0x390472a4c8b81be) (w 0x398e3e088a29cc3 0x39962f285f71156 0x116c2114e6790fe 0x199427f8b4b18a2))) (q (q (w 0x2b9c26f8c9a88b7 0x1ac62a44df85be 0x159e239856698ab 0x377a64dc79d0f55) (w 0x38ca734c4af159a 0x38ce28181110216 0x39ae08181130665 0x16542ed8a9d0b81)) (q (w 0x389e25d8e26953b 0x3572736c5590b19 0x353c2c64e6f8a6e 0x6ac6a7cb35165e) (w 0x196c22d4e718ab2 0x283c3fd445b8aae 0x21fc72b82b51c4e 0x1d3418d81131276)))) (q (q (q (w 0x29e457b87e51136 0x39c441b88590322 0x205c44e845b1166 0x2b5a22dc429077a) (w 0x39c672b8a0f9c4e 0x39ce1de8123102d 0x6340c781cd0ff5 0x205c73880e91ce6)) (q (w 0x153c73741cd877a 0x70459a8d4f1cda 0x383468085909a9f 0xef440b8a0f0a9e) (w 0x73436e8761036a 0x21fc0358d4f106e 0x116c1de8817065a 0x228c2668ad6839b))) (q (q (w 0xcb443f85d9039a 0x22ac286865b1152 0x11d472f445b8d52 0xff421f8b49036a) (w 0x145c2668d031c26 0x17641de88170d52 0x21fc73188a910fe 0xcb443f8e651152)) (q (w 0x2294455865b1152 0xb0410f445b88b6 0xdcc1e74a0f8c82 0x353e16e8d109a03) (w 0x156c2a88e6f0b25 0x154628b8785099a 0x15444518c371b2d 0x340c452869d0382)))))) (q (q (q (q (q (w 0xcbc40b832d10fe 0x18b468045519162 0xe943fd869105aa 0x30ec43986d70d8e) (w 0x229c34e80f310a2 0x154410988ab040a 0xcbc40b8d03114a 0x1b1e458832d10fe)) (q (w 0x21cc0de86d718f9 0x22ac1028c3b0d8e 0x3cc2a888a70426 0xcbc681887f102e) (w 0x154645888a5065a 0x28141d283af1065 0xe6c2f28566875f 0x1a7442886250e36))) (q (q (w 0x15461dc85508acf 0x2852363c1d912d1 0x195c57580ef0406 0xf7c65a86c490e7) (w 0x327427480510ff6 0xebc36b8779024a 0x340c32d86651152 0x20dc0c9832d10fe)) (q (w 0x229c19788170aa2 0x159c455869d0d46 0x21cc36643af9162 0x1c0c27181ed09b6) (w 0xf9c36c86dd1362 0x31542ed812507ca 0xebc28888a300d6 0x64c2b388ab040a)))) (q (q (q (w 0xcbc681887f102e 0x227c35188a7065a 0x7b62a888371162 0x7a445485d71b2d) (w 0x30b21d7c8ad0cb6 0xebc43f865b0426 0x3cc61d882a875f 0x22c41978d03102e)) (q (w 0x20aa0f6c1ed114a 0x159e2a2855181e6 0x22c4681832f102e 0xdba351c1ed1166) (w 0x4a1b7c38f0722 0x4440bd810b181a 0xff40d8850509fe 0x22946818205153a))) (q (q (w 0x205c196887f0d46 0x2ad20bdc8b1065e 0x186c3058bb91302 0x22cc2f28e470c96) (w 0x1b3645886a703da 0x1c1c4b08be504f9 0x10ac2e087b90f62 0x22ac102859502f6)) (q (w 0x12bc3fd82d50d9a 0x205c43f866d094a 0x7b44598d03065e 0x22c419685991bde) (w 0x8bc17c868882f7 0x1b8438389810242 0x25943d087970b4a 0x37bc0bd85731496))))) (q (q (q (q (w 0xcb443f866d00d6 0x22cc681832f102e 0x5ee458859903da 0x81c27180b310e9) (w 0xfb438389b1140a 0x1e643cb860d0b4a 0x15cc4b28b290f42 0x283c32540b38bb2)) (q (w 0x11dc0fa8ab4840f 0x2cc25282070c16 0x8142ec85951582 0x228c2fb88f51156) (w 0x19b445686a702f6 0x205c196887f062e 0x7b44598d03065e 0x166445886a3114a))) (q (q (w 0xeea059c8b113c6 0xff420a88a30d8a 0xdbc343417b9152 0x26bc55d898103ba) (w 0x1d743ad8def18aa 0x5ec45186c50c36 0x13fc47a88a9185e 0xedc456865b0cca)) (q (w 0x2cc29e83170cda 0xcbc40b86a3114a 0x22c4681832d10fe 0x303a0fac1ed1166) (w 0x253418086770c1e 0x1ee43d8873312c2 0x3a42ec85950b82 0x13fc28188a907fa)))) (q (q (q (w 0x19b4456889f0cb6 0x151c0fa88ab040a 0x2294059853d0a82 0xcb4681887f0d46) (w 0x2ce45881ed1166 0x1c820f6c1130a05 0x7d61b9837b0c52 0x22c21b7c13f030d)) (q (w 0x340a059c0b30cce 0x229c1de88170aa2 0x8d21bdc8b10166 0x1362e585cd009a) (w 0x23d44518def0399 0x143432d832d062e 0x2cc453845b0d52 0x13b409042359162))) (q (q (w 0x1dfc37087610866 0x177426b8aad0f06 0xef440b806b1152 0x6d43c286c51146) (w 0x8d4452837b0a7a 0x2ce05988a71162 0x22c4059832d10fd 0x8d6569897c8167)) (q (w 0x196c059437b94ca 0x130c61240b39162 0x116e4a1857c8857 0x4a2d2ce211821) (w 0x6a40c246298216 0x26c427146658226 0x135c2a289b28d47 0x350c66e84208d9b)))))))) (q (q (q (q (q (q (q (w 0x136c68882fe8dbb 0x216451148738cae 0x22743368e270a6a 0x31743f249438166) (w 0x216407481910cf6 0x205c29a8503106e 0x13fa4b4c66d077a 0x22944b48d5d0922)) (q (w 0x22c42388e5d1286 0x250e2c180b3113a 0x205c62483b11135 0x1de44ab88a7077a) (w 0x1e124b4c4d709c6 0x161e4588e5d0b0e 0x25a42c38213103d 0x22cc2c28e5d0d26))) (q (q (w 0x161645888a71286 0x31a24b4c49112a9 0x228a507c4290426 0x31446088a0f0b0e) (w 0x161445289691aba 0x229c2c189431166 0x161645884711cba 0x19dc4c786571801)) (q (w 0x25845028b6505fa 0x1e643cb87331362 0x22a40cf857d0f42 0x134432d889b0ff6) (w 0x129420a88ab0226 0xe0c059889d0b0a 0x3a4347861b0d26 0xff44588e5d0a06)))) (q (q (q (w 0x1c6c63445879822 0x39746288c110b0e 0x84c45845879162 0x2ea415687129287) (w 0x253422783c3171a 0x150c4b4c74d12c2 0x15f44da87a10f32 0x21fa4c7c4d7033e)) (q (w 0x228c2eb87c1011e 0x22ac4c787fb09a2 0x227425288ad113e 0xe0c29185850166) (w 0x22c41098e5d0d26 0x1e624c7c587114a 0x67c2be87a112d2 0x207c20284d10ff6))) (q (q (w 0x227c4c789431156 0x22742c284a5115a 0x1a4c1c185230166 0x22a42c388a51cba) (w 0x47a2c3c8b10cb6 0x250e1fe8dd901d2 0x275428a83af1149 0x3cc5b243af9162)) (q (w 0x168433b83b11136 0x22b426b81e909c2 0x175c4a1843092d3 0x228c362871b1156) (w 0x21fc4b488a50a22 0x25844a6875f1022 0x1e6c39986e11362 0x6742be87a10f32))))) (q (q (q (q (w 0x196c45483af102e 0x397425286930b0e 0x2cc44e88b10b0a 0x10c618d889a875f) (w 0xb4c321861b1a66 0x161e459866d0bf2 0x182c2c3865b1a19 0x25844c0875f0cee)) (q (w 0x13543cc87970f36 0x11c425285110afa 0x22cc33684590ae2 0x22742c2819d075e) (w 0x31da26ac8b10166 0xc0409186870506 0x1b844c083c316d6 0x1e843cb874d0e66))) (q (q (w 0x541b283570afa 0x226c22e838b15ee 0x140c07481130216 0x22b444f84d518a2) (w 0x19b472e84a510a2 0x16140ce83af1166 0x252a141c0b3113a 0x2ec711445d8a8a)) (q (w 0x117407481850316 0x255c4c089490706 0x15e43eb87971136 0x67414188a50a8a) (w 0x22742c28e5d094a 0x22cc29784590166 0x1b3445240bb875e 0x22cc05d881718b6)))) (q (q (q (w 0x161472e84a5075e 0x15c423885391162 0x1b3445940bb8b0a 0x22c42c284a50d32) (w 0x116429c418b8176 0x3a408f88168507 0x1b84334850312fe 0x129405d857d0f42)) (q (w 0x22944588e5d0b0a 0x316c40b40bb8316 0x195c57743af833a 0xe2c69982fd1312) (w 0xebc05d445d8cda 0x62c45280b3113a 0x2ee72e88b10b0a 0x62e2b185691ab9))) (q (q (w 0xafc0d880a7003d 0x13560818a20803f 0x321a2bcc9731a65 0x17846934585899e) (w 0x188631086888b0f 0x15ca334c06f1c05 0x1632366c547094e 0x1382408c5910176)) (q (w 0x1a8410f494390ea 0x3224b4c6450c96 0x2bda0e1c1c305aa 0x444314497390b2) (w 0x69c42c889c8c53 0x6cc2c5498f8362 0x27741b2839293ab 0x1a245dc828d067a)))))) (q (q (q (q (q (w 0x1cfe39a873f0cda 0x3572507c0431c05 0x2faa2a7c54f0aaa 0x2940624a21812e) (w 0x2a763508bc69447 0xf42569c1bf0b15 0x28fc2714aeb8716 0x26c43d086c9147f)) (q (w 0x258455b4aef8f32 0x11e41fb495192a2 0x9ac6fc43f78056 0x1314690426b8692) (w 0x23f41cc8d3488f3 0x7f46dc44c5834e 0xc240228180956f 0x16c438a4b29827a))) (q (q (w 0xcf41468cf48e2b 0x15245d889490c42 0x194c43b433d8cda 0xc6072803096cb) (w 0x20d247dc8fb14ed 0x29dc4234bc794ee 0x2a3452389ca94ef 0x291e15a8e549397)) (q (w 0x19fc140846513b9 0x2ea45c683c50782 0x2ecc02a8aa8951b 0xefc12f86789753) (w 0xa345dc467986ca 0x21bc272428d9292 0xe2c1b38ce890df 0x3cc53a830097cb)))) (q (q (q (w 0x4f40c34a7589ae 0x30463508e109803 0x1092133c2671c3d 0x158c62d44258096) (w 0x30b628c8dda984b 0x10aa61dc1b31be9 0x176c3ca442b8be6 0x19961ce86648f2b)) (q (w 0x24c247dc36d11f5 0x69c5a749318c02 0x31462288e42969f 0x26ba13ec5db04f9) (w 0x176472749af87ca 0x2b2615a8ac898ab 0x2e821a6c55d0699 0x176c39e42498492))) (q (q (w 0x2e861b38e608e7b 0x37f262dc19b1cd1 0x9241594497892e 0xace1eb88728493) (w 0x2a321ebcbc50e7d 0x317c46247398e72 0xbfa302c6050c06 0x351239fc2d71b66)) (q (w 0x162a439c6ab038e 0x2a362b885191ade 0x31c262ec69f1c1d 0x154c6f44a37946e) (w 0x22dc3dd4c5f8a6a 0xd945ca4c779062 0x31f62af8e3c972b 0x128a1cdc39b1779))))) (q (q (q (q (w 0x15243104cb58976 0x188633987c7089e 0x1afa339c66f0cf5 0x494030805714aa) (w 0x27c30b84808d7f 0x96612c85a8813f 0x58a23cc09908f1 0xe844c68373012e)) (q (w 0x198629a86608b53 0x8bc01b801b10ed 0xb5c102889514be 0x2ed252ac1e10b2a) (w 0x2c34392890313fe 0xff4245890513b2 0x13c40fe8205044e 0x256c4ab82ff1892))) (q (q (w 0x17c49c82d709ae 0x3cc48382350242 0x3122245c4d70d82 0x16e62dc85b71842) (w 0x231c68d805f1b91 0x19e44ee46c199c2 0x1e1c3a689611a36 0x80c3608c490f1e)) (q (w 0x152c2a481ff040a 0x135c1c587d70602 0x1b844b7420381e6 0x231e02f81208d83) (w 0x194417a86791a21 0x228a610c2df05ba 0x2344444848b0646 0x1a7c677448b9212)))) (q (q (q (w 0x15646658b3299bb 0x29862698a609667 0xe2c17e8c210601 0x61a610c2f3028a) (w 0x34c09d815d04d6 0x33a60d28de081a7 0x1a4a223c237088d 0x395c29d4cef82d6)) (q (w 0x11c42c84cf58a1a 0x268c54b4d038b1a 0x388427f49a389ae 0x348626b8aac9a1b) (w 0x1ed439987ef0af1 0x24a22bcc38b0f72 0x194c60247ef8bba 0x322e0418c8a9a4f))) (q (q (w 0x34d621f84751691 0x1cac6a1c9e9199d 0x38da6b7c2ff1a8b 0x25c626b8a9712e2) (w 0x1e5626b8ac70f29 0x2a5e2a4854b19b1 0x27dc3c1865515c1 0x2cb24fbc1e11c6a)) (q (w 0x6cc03f8ac7930e 0x27ba570c4cd1682 0x14d42994cc39986 0x1d341124db9827e) (w 0x144c26a42258e66 0x60c296853889ab 0x1894617453982c6 0x3cc102873e9b93))))))) (q (q (q (q (q (q (w 0x255c1ea894a8e7f 0x333c4f7871d07da 0xf560f082d709ae 0x1b24090822713b1) (w 0x252c54c878f0dc2 0x89e16b84d701e6 0xda6ecc4210539 0x3dc5934ddb87da)) (q (w 0x33242be4b278812 0x37862b286929993 0x9c26f4c47d0189 0x10546754def8bce) (w 0x14c62b6853099d7 0x138c26c84db19b1 0x197448b4df589d2 0x25126fcc9f7114a))) (q (q (w 0x2e6444d494580d6 0x22c436088b30d32 0x1e642bb853d0a8a 0x138c0ce87831362) (w 0x4925ccc8a509ae 0x226a68ac11f1a2a 0x22cc1c286991a82 0x1f943a68bd10782)) (q (w 0x22744588357171a 0x39041e24d418166 0x37f615783650c1e 0x1282640c4cd1901) (w 0x38a223fc27908fe 0x15141464e0f8d56 0x387e0ce857c9c23 0x144428b8b99114d)))) (q (q (q (w 0x3886059889d1146 0x88c34dc69b0665 0x388e45880b3022e 0x10a42cc86c50f29) (w 0xeec3bd875c9c53 0xff42ac8e0c9c6b 0x38a445286c51c6a 0x383645884290b32)) (q (w 0x38d6352850d0399 0x2a041198d051be1 0x1fcc3f587071362 0x8ca540c06b0bba) (w 0xe344ee8dc50e0a 0x7f454086871762 0x17742e585d10c36 0x22b41fe866d00d6))) (q (q (w 0x25d2119c8ab113e 0x26c456f438d8c1a 0x1b1411983bb0eba 0x135c1c684290b32) (w 0x256427742338cda 0x8cc1ff854b0776 0x1b1471a88a509ae 0x22cc70688ab0bca)) (q (w 0x22c4059889d1c46 0x8ce2ee84290b32 0x22cc30d866d1a65 0x13cc1fe8be10b9e) (w 0x2cc44e87870fd6 0x26c421489928777 0x226c07981fd0776 0x45c11183328b97))))) (q (q (q (q (w 0x2bcc17e47058166 0x34ca4acc95b12ae 0x29d439985b50fe6 0x3cc26b85b90602) (w 0x346c67045b98716 0xf458683bb0b96 0xff46d9830103fa 0xe2c07984d70bf2)) (q (w 0x22ac3eb85490a96 0x7a444d866d0b72 0xeee059889d115a 0x188469982dd1a15) (w 0x346c3f8867905fa 0x289c3a187db0e66 0x256453a878f0f0e 0x152c2dc83bb09e6))) (q (q (w 0x227c33687d70716 0x227445681e909ae 0xef440b80f30166 0x31f445943bb9136) (w 0x2e3c55445cb8776 0xb7417a86790e1a 0x82c2d9873705be 0x8364b089b1041a)) (q (w 0xe0c32a8c290b89 0xbf217ac30105fe 0xbd41068651198a 0x1b843da85cb1156) (w 0x1e1c3c5874d0e66 0x1a9444f8c490f1e 0x227445681e909ae 0xef440b80f30166)))) (q (q (q (w 0x8361dd88b31136 0x11dc11ec23d1ae1 0x145c32d84cd0fbe 0x17e435285b1103e) (w 0x22cc1068d9707fa 0x5b2106c31b0776 0xbd61c383570332 0x34c21ddc2cd1c31)) (q (w 0x1924305861b1712 0x1fec26983bb0c96 0xcec1ab838705ea 0x1a941de881710a2) (w 0xbd6059889d0cda 0x22cc17a823313c5 0xef440b85e50426 0x32e2119c20d10fe))) (q (q (w 0x2f2c3fd87650dc2 0x207c40b84a509a6 0xbd645585db0852 0xcee40b884912f9) (w 0x1ac059889d0332 0xef4106887f102e 0x35741668a20870f 0x214462f8b4f165e)) (q (w 0x64419d44778366 0x205c059889d106e 0x87c3ec88a88677 0x157404c8bef1c52) (w 0xbd4352855f12ee 0x22ac1c387fb0366 0x1ac19d80b3113a 0xef4106887f102e)))))) (q (q (q (q (q (w 0x18dc56185ae8b67 0x30340128cb50186 0x4c05488a9012a 0x43c0848d5d0f82) (w 0x204423b8b2f084a 0x6cc19d8c5f0b66 0x227417a83870ff6 0x205c03586a50166)) (q (w 0x10a4106887f077a 0x399a012c2331156 0x942f888a9041a 0x21fc1de88170e0a) (w 0x83434d4025841a 0x2cda061c0b3077a 0x2164592420d8356 0x3572119c0b3113a))) (q (q (w 0x6ac62f820d1836 0x135c06188b30466 0x944518e21099a 0x961de88170d4a) (w 0x1a942a781ab1021 0x30e01288a50a1a 0x9445280b31cd5 0x2bdc67788b28467)) (q (w 0x33d4119831b1136 0x16240c680c310b2 0x2cc44e854f1022 0x1a9401288a50a1a) (w 0x11ec11e8b2c8187 0x15642c4423388ea 0x30c352850d0466 0x8ce01288a50bf2)))) (q (q (q (w 0x8f601285591149 0x16240c6853712e5 0x84c459823d1022 0x228c0e685d71156) (w 0xc6c454889b0466 0x1434059889d0cb6 0x30c3528025114a 0x8f473585028187)) (q (w 0x229428680b30186 0x59c29940c3804a 0x389c2a78e6d1cae 0x1a9406184c70176) (w 0x9601288a50a1a 0x30e1fa80850891 0x205a0b3c0851505 0x1fc43ce83311516))) (q (q (w 0x140c29e81cd8d12 0x22cc336838b0c52 0x2cc44e8025114e 0x8f631485028467) (w 0x13fa119c2330ad6 0x29b217ac9e70316 0x22741c5866d0a7a 0xcee01288a70166)) (q (w 0x260422e438792fe 0x1e843cc87970e66 0x15e410585c4877b 0x1fec256898913ba) (w 0x165409f815d131e 0x22a452b802b005e 0x129406181670892 0xd942a383bd1c3e))))) (q (q (q (q (w 0x29b44e4883706a2 0x205c3d2816d1a82 0x214428180e9070e 0xe2c336889f115a) (w 0x9445380b3113a 0xcec20a88ab07fa 0x8cc2fe808505ea 0x1c55c81668057)) (q (w 0x30e2b183ae805f 0xbd4208802f0056 0x9445380b3113a 0xae11980850bfa) (w 0x7ec6b281ef1ae9 0xbc2b086930756 0x22cc34c821316ee 0x8cc00180850056))) (q (q (w 0x205a015c8510bfa 0x140c0748103110e 0x14f432d802b0d8a 0x229c336838b14da) (w 0xbe059889d004a 0x6740b3c331102d 0x227401288a7005e 0x18ac136402f8166)) (q (w 0x108c634865b08a2 0x84c34c800309fe 0x22cc015856b0bf2 0xae11e8431005e) (w 0xe2c0e6402f8ad6 0x227401788b30cda 0x226c01288a70166 0xae015853d0636)))) (q (q (q (w 0x67440b81030a09 0x29c43f8879d0aee 0x94453856b1166 0xbe29e80b3113a) (w 0xbe0178b9d1135 0x5ec4558cff1c59 0x62c23086110b32 0xd5c70a86bb0f7a)) (q (w 0x1b844d889810ebe 0x1e6c52d82650e9a 0x32943d087990f2e 0x22b440b819d0aee) (w 0x2cc44e8025114e 0xbc29e802b10fe 0x5ee2b588b30cda 0xd944c484d916c1))) (q (q (w 0x19b452d8baf06ae 0x2cc44e88a7113e 0x9423088b30a7a 0x26c461a41cd8ad6) (w 0x228c2bb879903f7 0x62a119c025114e 0x8cc20a88ab039a 0x337a0c5c02f0a7a)) (q (w 0x5720e6c417010e 0x4ec06c8abb06a2 0x1ec21980130eba 0xff44288cdf00a2) (w 0x228c36285dd141e 0x20dc2658099039a 0x67c0cb8d5d0ff6 0x16640c5818d0186))))))))) (q (q (q (q (q (q (q (q (w 0x229c059889d10a2 0x1264015887f004a 0x278c0bd802f09fa 0xcca061c97f005f) (w 0x30c01580b305e6 0xac0f6889a8057 0x1144141402b805e 0x2cc5cc889c805f)) (q (w 0x30e01288a70056 0x34b20bdc65b0d89 0x62e1b282af1336 0x59a0e6c9cd1c29) (w 0x33245ba41678186 0x111422483fd094a 0x2b9c38786bc83db 0x1d1439587a91946))) (q (q (w 0xf7c2708abb0efe 0x17641028b2703da 0x84c4558a290b2a 0x21640cb86db1166) (w 0x227444f88ad106e 0x9445380c30166 0x17dc01588a509ae 0x1af458b83d083db)) (q (w 0x1c3c573860f00da 0x176410285a704e6 0x22cc10988ab0b2a 0x28144c087a902a2) (w 0x1dfc3a6873312ae 0x22b427087830ef2 0x229c21480c3113e 0xac45284d7004a)))) (q (q (q (w 0x22740b3887f13c6 0x2af4459406d8166 0x124426187891aba 0x111422483fd0176) (w 0x227403683df0467 0x229401288a70166 0x278c0f685f70056 0x28a4028816710fe)) (q (w 0x30c514406d8186 0x22ac3e089e282cf 0xbdc4598213064a 0x229401288a702ce) (w 0x228c06188170056 0x8cc44e406d80da 0x229401288a70166 0x2820b3c5f70056))) (q (q (w 0x130c0b0815f04ea 0x151423340a18176 0x22ac10988b30cda 0x28421f83fd1372) (w 0x20c00982b50276 0x1dc0968e2f010e 0x229c0d281671cb6 0x1b4059889d004a)) (q (w 0x17dc01588a51452 0x30c40b83251146 0x8c2050c65b1152 0x9cc573870f1a12) (w 0x22ac10285950bb2 0x5445c688b30426 0x28144c087a90fc6 0x27fc399870712ae))))) (q (q (q (q (w 0x13843c187790efe 0x22a405083df09ae 0x229c44f88ad0cb6 0x2294059889d004a) (w 0x205c192806d0056 0x28641b80c31452 0x2da42f886150c85 0xa9c454861b0ee6)) (q (w 0x8c44b68d4d0a7a 0x1d6c3838a051656 0x1a6403688510eca 0x10a401588a5103e) (w 0x84c45582050bb6 0x30c40b83251452 0x2ec0bd84328177 0x84c455881f0bb6))) (q (q (w 0x1b401588a50177 0x10a40618817064a 0xbdc45941678142 0x229401288a702ce) (w 0x2840618a290056 0x2ee05d88b28143 0x30720b3c38b11e5 0x22bc06585d9129a)) (q (w 0x4c45587430e8a 0x84c52382b510c2 0x7b403b8e2f0106 0x135c36d88a91166) (w 0x227c45684290cb6 0x65c0a3802b114a 0xc94059889d06ce 0x9445380a11452)))) (q (q (q (w 0x2ea009c0c3102e 0xc9400988a30db6 0x1b4050819706ce 0xac45280c3102e) (w 0x2cc44e8025114e 0x963cc8e488027 0x92015c6bf089d 0x199c0094025929a)) (q (w 0x1b650d8bbe8027 0x1ca2050c0970fb9 0xfdc13d40b39a5a 0x30e06f8de68177) (w 0x5ee1b387390af9 0x7b62b984650ced 0x8ce16a84d116a1 0x1b72009c0131161))) (q (q (w 0x14fc0bd423d9822 0x367a0bdc1970146 0x127467b426581de 0x9d622f8a5684e7) (w 0x4a141c66d1479 0x156c6c442f58642 0xcee1b880128643 0xdc626685e70735)) (q (w 0xd1a1c3cb97173d 0xd1e33a82dd071e 0x69c0c3815517dd 0x3fc07d4155814e) (w 0x29ac298876e81f7 0x4f409f813b04aa 0x69c43689d10312 0x3fe04c809701f6)))))) (q (q (q (q (q (w 0x235c46081511259 0x21b44c68d7b1aca 0x154c2ae8a6a8757 0x15a42b18a6a875f) (w 0x15144bc84f8877b 0x128a1fac19d18d6 0xa5406340bd817a 0x2fc2514295897a)) (q (w 0x2fe4968633054a 0x24aa05ec0430179 0x31a152c3cf0d4e 0x1dbc01f8049092e) (w 0x230418b892a884b 0x2641de890f0aa2 0xc4449544318a7a 0x10c446b86cb0026))) (q (q (w 0x243c29e85511182 0x1dba218c099077a 0x60407f813b00de 0x2641de83af034e) (w 0x254218882701f6 0x5d472c876e81ff 0x10c441380fb014a 0x1a8c3f54431812a)) (q (w 0x10c407f83ab08bb 0xebc48d84d7012e 0x3fe04c83bd121e 0x4ec47e842514d5) (w 0x61c6008189027e 0x3fc04a8099034e 0xeae4368097131a 0x29c12a83731685)))) (q (q (q (w 0x25c436898d0756 0x5040ad8b428757 0x29453582550ede 0x25c43680a9014e) (w 0x50607f80950132 0xa5448d8daf017d 0x12c02488c1121e 0x1dbc0878111007e)) (q (w 0x4ec12a80e914d6 0x61c6008189027e 0x25c0d3886d0282 0x235c07f80950132) (w 0x36dc48740498756 0x246c07d8111104e 0x31c24884bd009e 0xed414c8293017a))) (q (q (w 0x35ec46088d704aa 0x13e4368d65125a 0x1a1c05ecdc50fe1 0x19b425e84a30c36) (w 0x209c4878db71236 0x2fcc53780fb0222 0xe0c46b804f04a2 0x35944968d7b1182)) (q (w 0x1a9462f404f90da 0x24b46db891b1256 0x235c6db891b09a6 0x24b46bd88c10756) (w 0x21b404b80491aca 0x209c487809914d6 0x4fc0c180fb0222 0x2640d3804f14d6))))) (q (q (q (q (w 0x1241d580ff012a 0x7a4447404f812e 0x19b449385b9186e 0x223c2fe8ce6817f) (w 0x240c10184cf0a2e 0x24ac33688ef124e 0x24c2087cdb71236 0x19e434381418512)) (q (w 0x37143a587e30fe2 0xc0416e810f017e 0x152c6d98cdb05fa 0x209c487866d0fae) (w 0x60c07480fb0216 0x13c3b780cb0276 0x25404c83fb034e 0xe0c1d588d701fe))) (q (q (w 0x35944968d7b1182 0x13e43680970092 0x1dbc06b81570a65 0x2a4052817314d6) (w 0x3fc024804f02f2 0x235a024c099012a 0x21b44c6804f8d96 0x35e6d98cda817f)) (q (w 0x27a455a86c713b1 0x277207fc72b12b6 0x149c27482890efa 0x26044ff87e50d0e) (w 0x19b438e87250d92 0x743058aaa821f 0x27640ec894f04f6 0xbf453480ef021e)))) (q (q (q (w 0xb5c476835901fe 0xe7449688c10cda 0x1b2c46b82c9074a 0x249c6dd81591236) (w 0xe0c065804911de 0x37400980d9104e 0x2fc6ff82570a46 0x4c0bf80a914d6)) (q (w 0x10f41fc401d81ba 0x32412a82770902 0x58c2c5826b0692 0x37d205fcdbb0992) (w 0x240c4ff879d0d9a 0x276404480ef0e4a 0x3fc0ec81d512f6 0x24b446080c904f6))) (q (q (w 0xdcc47e847108f6 0xe642d483a5073a 0x249c36588d7131a 0xe0c02481a710da) (w 0x2fc48d810f8026 0x36406e8827003a 0x4ec02481a710da 0x760bf80a70152)) (q (w 0x2fe364822514bd 0xd441ba88ed0025 0x21b4053801d02ba 0x7609d8049034e) (w 0x314238849314d5 0x5740af826b0a5a 0xebc29c415790da 0x56e0d381830092))))))) (q (q (q (q (q (q (w 0x246c0628293021d 0x5640ad853708e2 0x69c024818302ae 0x5660ce8a34821f) (w 0x56448d84c9075d 0x3040628051094a 0x58c2d4826b11ae 0x36406e8827021e)) (q (w 0x740c1853d02ae 0x4ec02481a710da 0x43e25e8dba803b 0x4a0abc3a106e5) (w 0x1b5c1be895b19b6 0x67449681231aca 0x246c0ab88d707ea 0x3040628051021e))) (q (q (w 0x23040af890f06a2 0x42c06a882701a6 0x5e40be810901a2 0xe0c00e80e901f6) (w 0x4ec02481a710da 0x2a42ae8186803b 0x243c3e9891b1b76 0x42c41388c102be)) (q (w 0x69c07d810901a2 0x34e00e813b0092 0xdd406ac6cb0025 0x21b40698181014e) (w 0x34e00e813b034e 0x57c296847114d5 0x60406280d10926 0xdcc05382bf030e)))) (q (q (q (w 0x69c43680d311ae 0x34600e813b0092 0xb5436582a511ad 0x261400986cb11ae) (w 0x1240d3801d01a2 0x1e6454280c4803b 0x138c46b89b105aa 0x29402481a70d96)) (q (w 0x34629e801d0ede 0x34e07382d506fd 0x19a406283f9013e 0xebc26984790a6e) (w 0x1240d380d11236 0xb8400e876f014a 0x19a406980c481a3 0x29402484cb013e))) (q (q (w 0xef423c83f905c2 0x69c06884d7121e 0x13a04fc01d0ede 0x27c23880c5098a) (w 0x135c48783bd0222 0x1240d3886d01a2 0x7600e876f014a 0x2f02024c2df1a9d)) (q (w 0x193c52e409f9a56 0x1e644d8836d09c6 0x14f434940d18afa 0x39e32e801281a7) (w 0x325420a83170539 0x3ee28b832d0bd6 0xb5c6678ddb18a9 0x48e0328b9e821f))))) (q (q (q (q (w 0x333c6cd873f0c0d 0x213442a82d701e6 0xbfc69e839482b3 0x3cc66d836b1b36) (w 0x1ccc26b82d712a6 0x25f43bc87830d92 0xdcc5b883ce82b7 0x32fc41c88cb0c5a)) (q (w 0x1924305861b146e 0x1ff406784d10c96 0x5640ad8881193a 0x1de437086c91302) (w 0xedc26b897d0f06 0x276432d8c9282b3 0x13445fa415f865a 0x200c0bec64f05aa))) (q (q (w 0x27fc3f28c9d09c6 0x57c39286c90dbe 0xedc0ac888b15e2 0xc5c19685f70d4e) (w 0x57e1028d6e82b3 0x48a0acc15901cd 0x17fc12f8e01067e 0x22546a28a55045e)) (q (w 0x7842ec8c75045a 0x190a091c20505ae 0x29a407f821f04f2 0xe0c1e3898d0742) (w 0x21141a88ac11aa6 0x48c43688fb11da 0x3fe34083b7040a 0x36420eac7270ced)))) (q (q (q (w 0xf1c321864b0542 0x66c0328ad883d3 0x7a41e782a7019e 0x23b41a881d50c16) (w 0x23040f085d90cda 0x24b2067c68101fe 0x2dba07fc8cb021e 0x80e1d281d58d4e)) (q (w 0x1b244ff880d05d5 0x7846b187ad0f56 0x94610180fe844b 0x144447a865b019e) (w 0xcb418b85f70d4e 0x138c0be8808819f 0x1b7c4ff87e5193a 0xb5c66787250d92))) (q (q (w 0x196c06788c3124a 0xc5c2fb86a711ea 0x1b244dd40cf865a 0x2ad43f284db12b6) (w 0x182c16b86771566 0xdac1ac8d5303d2 0x32b44768bc706a2 0xb5c10188990cda)) (q (w 0x224c440888f1122 0x196c47a80cf109a 0xcb418b814502b2 0x33e35380e70bee) (w 0xfac6578547181d 0x19b43438bb909b2 0x242c30d84e309d2 0x30bc4c089ff0fca)))))) (q (q (q (q (q (w 0x1c9436482131b86 0x43c4ec89050e3a 0x5660f0890711c6 0x5640bec3171175) (w 0x196c481832d1112 0x7a61e581f482b3 0x7d65318abf1981 0x562135c96b0f95)) (q (w 0x32ba067c0e7019e 0x378a0accdd5142e 0x20ac3c18d1f0d92 0x184213bc2d712fa) (w 0x1efc4d98ab308ca 0x19b42a2815904ee 0x9de16b84d703a6 0x9e619780cf11d1))) (q (q (w 0x20a44eb8c951ba1 0x205440c8821021e 0xa5608788288527 0x2084149882311ea) (w 0xa52149c819102a 0xa4c41882958426 0x20542fb83171032 0x2052149c821065a)) (q (w 0x2064418832d052a 0x2e9c3044295862e 0x275c2068cb1091a 0xf546b98759021e) (w 0x151433684d705ae 0xa6418b88188533 0xa4c2888823052a 0x2084196881504f2)))) (q (q (q (w 0x33e073832f019e 0xa9c64c859b1251 0x203c325836d05d2 0x2cb429b847b00a2) (w 0x34d424c89870f76 0x13342c9852d0b32 0x135c33688e905ae 0x208c3c288150bee)) (q (w 0xa4e23d820684f3 0x9e460c80fb0f76 0x17dc18b88190d02 0x1a9c26685930a5a) (w 0x209a13cc32d0f0a 0xe6c32d8829021e 0x205440c82791062 0xcb426685f7062e))) (q (q (w 0x204c41288211322 0x307c0218b2c84f3 0x246214ac4cd130e 0xa541098899044e) (w 0x196c69a87850a7a 0xa862fb84cd0b26 0x155c44c80ff1269 0x196c69a82a1082a)) (q (w 0xbcc26687850b26 0x43c48d42a18bee 0x2234109865b123a 0xcb435382a11246) (w 0x243435b82268543 0x145c2888923111a 0x2222113c32d0542 0x2414481810f065a))))) (q (q (q (q (w 0x89c48582130cb6 0xcbc07380cf04f2 0x155c14a8d34844f 0x1e141b8865b0b26) (w 0x22fc42a8d49099a 0xa562fb86a7062e 0x5f414a83171195 0x343a113c0cf044e)) (q (w 0x255c6aa84ef08ea 0x135c27187791836 0xa4c6aa42958b26 0x17dc3538c1901f6) (w 0xa4e3c2852d099a 0x14b4149829515e1 0x13343c285930a7a 0x1a9c1db88bf1a92))) (q (q (w 0xc5c2fb82270d02 0x2c8c3c24293819e 0x30e41a7429581e6 0x1c9440186eb031e) (w 0xf1c16a83cb1422 0x2104325836d14c6 0x164c2fb853708f6 0x219428b86a7099a)) (q (w 0xa8460d89148543 0x164c29682d7052a 0x1e1428b86a7099a 0x81c23d8274852b) (w 0x306432d80fb1a6a 0x1e142c9852d052a 0x1a043538517099a 0x23d448e42078bee)))) (q (q (q (w 0xedc32d891b0246 0x35143804275911a 0x223416b820505fe 0x16f4667429581e6) (w 0x246c14e84d707fa 0xa5448e865b192a 0xb5c2fb8275121a 0x32c3594275911a)) (q (w 0x8cc5c086ef0f8a 0x20140d182d509a2 0x25bc49c812100ca 0x31c411a8843118e) (w 0x144448680f309ae 0xb5c103888d04ea 0xcb418b81450526 0x39c0678279076e))) (q (q (w 0x122a065c227065e 0x143447f81a3865a 0x32c0d14207876e 0x39c19780cf04f2) (w 0x63c41f41a3876e 0x20044298b3b0236 0x271c2698da301d2 0x1c9436f8ad71666)) (q (w 0x196c59a8903199e 0xcb444481a311fe 0x9e435382d7040e 0x32c480832f01ce) (w 0x32e065817d019e 0x27a44d8880d199d 0x196c36c8903019f 0x6f44808801193a)))))))) (q (q (q (q (q (q (w 0x222447d883f0382 0x1ff208dc0cb065a 0x1e0c3708c9d0362 0x5f61db815b12fa) (w 0x68e0d48cab1081 0x24440d182131231 0xbac364810f0fca 0x22f4649890f05ae)) (q (w 0x5f46c28ae28347 0x32c0c681a309ae 0x3734728417d8cb6 0x70461e88390c16) (w 0x2b3464e41a383c2 0x192c25284d10ffa 0x68c45f82250c16 0x1a9c0c688c11186))) (q (q (w 0x3fa0d1c3cd0bee 0x3fe1db812303aa 0x192c25280d11ab5 0xf342fb86a7031a) (w 0x19b41748d5a81a3 0x344305825105ae 0x2022068c3c901fe 0x1c9436f8c9d0362)) (q (w 0x23d40688925199e 0x48c12840d185ae 0x6d448d40ff876e 0x23d40688dc101fe) (w 0x46c0be88f50346 0x2f1a068c65b0196 0x34444082d70352 0x195c29540d18196)))) (q (q (q (w 0x3fe08f8ae30db2 0x33c2068c31701a1 0xcb4068411b8a8a 0xb5c6388a7a81a3) (w 0x130c4b4417d89ae 0x18b42b0860b18ee 0x20a4671869318ea 0x22dc32d8213104e)) (q (w 0x68e2fb86a71062 0x20540d1817d1045 0xa0c53d417d865a 0x5f432d882703c2) (w 0xf341e4881905ae 0x20841968815062e 0x32e065832f01a2 0xb5c0af40d181ce))) (q (q (w 0x5f62a98db882bf 0x187c10589db051d 0x1d4a0d1c391050e 0xdb450e41b588d2) (w 0x81e2d68e2c83ab 0x8960c2849f0301 0xea2113c30b0025 0x10545a042358aae)) (q (w 0x19466042518bce 0x9e61658af484eb 0x20c5968def1b29 0xfcc22880030a32) (w 0x164429685928507 0xa3e2f98c3c850f 0x4341ed83dd087d 0x1cec1c94115822a))))) (q (q (q (q (w 0x28441b98b448527 0x184214ac1a90582 0xa8623284b10ed2 0x622149c7090525) (w 0x35a43cc42a58096 0xc1c28242c18aee 0xc2e24d8ce48593 0x206a19fc76309c9)) (q (w 0x1c4a1a4c31d062e 0x27dc468434f86ca 0x348a1bfc8d706e3 0x1c944ff87230f52) (w 0x20fc4fb88448727 0xa60148012872b 0xd7e1b08cb306bd 0x22fc365831711a9))) (q (q (w 0x12ec136439981ce 0xe521cdcce508a2 0x27dc47f43a98b92 0xc2c1cd43ab921e) (w 0x29643c3430b8d4a 0x135c2e883fd09e6 0xc1c33680e90756 0x4c18b837f06c2)) (q (w 0x44c32d85e50cba 0x5f410680068737 0x1a9426685171a7e 0x14dc29a8006875f) (w 0xc1c1d7839a876b 0x19b432d83a88737 0x291a1d4c65d0026 0x203c3fa8ced0e8a)))) (q (q (q (w 0xad40cc871e875f 0x201c1af87f6877b 0xd7e1b083af077a 0x1ffc1d7c4d71329) (w 0xd7c41d834915e2 0xd7e18b831d0026 0x133428b825115c2 0x196c32e839b0752)) (q (w 0xe6e07485e50d4a 0x1ea43928d2714f9 0x7841b682ed05de 0xccc4fb80d085db) (w 0x2b1a1d4c0130446 0x12ec1da43bd899a 0xbb45b3858d1072 0xef445d8763182e))) (q (q (w 0xc2c1d48129024e 0x230432e8013053a 0x1794352865b0736 0x222a185c2230006) (w 0x220c1b081131b96 0x197400983170636 0x1b2c45a439b8616 0x220432e8013065a)) (q (w 0xa8c185c30b0736 0x84c18d88988737 0x242a1e5c39b0616 0xf5649683cd93ee) (w 0x2eec1778dc71231 0xc1c47089f706c2 0x78410985b1062e 0x84c496865d0026)))))) (q (q (q (q (q (w 0x196c185839b0796 0xc2c109862e8617 0xf2e1ea88988737 0x2202151c39b0545) (w 0xe6e19683230752 0x34e404785a310dd 0x4c19f833306c2 0x1d8c26b88c1118a)) (q (w 0x197406a408f916a 0x23041cd833f916a 0x42c3d143d58cb6 0x376460b8e4c87b7) (w 0x12c1ee83bd01fa 0x146c09481271b1a 0x179442a83d50662 0x3f61cc830b0d4a))) (q (q (w 0x1d0439781b306bd 0x1e142c4810907ba 0xc6c352865d01d2 0x49e0258421099a) (w 0x14f4074882b0f3d 0x49e02581270212 0x1dbc3a089f70ee9 0x189c093810d082a)) (q (w 0x199c2e885cd0096 0x4c151830b0cb6 0xc1c18d85e50cba 0x4361bf88828097) (w 0x12e1cc804b01f9 0x4c18b86cb0219 0x3f632d865d0636 0x78426b8cc705dd)))) (q (q (q (w 0x34bc6c78592824f 0x49c1b6883b0253 0x4c06a8af11106 0x145c32d84cd18a2) (w 0x4c32d804f0d4a 0xc5c1cc865d01fa 0xe6402589c70636 0x10a4068833e809f)) (q (w 0x23c45e40d5809e 0x230408b839b138e 0x196c06a83990096 0x330a047c65d009e) (w 0x135c0f083e50bba 0x131c29b8dd281fb 0x22f458c8e571aaa 0x1d8c17680fd1072))) (q (q (w 0x220400980d51176 0x2064198851b0cba 0x12c02788c1011e 0x12e32d83990d4a) (w 0x19543f087a714f9 0xe4c1b082e714f2 0x4c19781e1116a 0xf942ee865d0752)) (q (w 0x39a027c65b1182 0x13c4f9408f86c2 0xcb4440404f8b62 0x3552027c33f009e) (w 0xf6a06ac4b70986 0xe41288505007e 0x144420a856301aa 0x13fc02788bb117a))))) (q (q (q (w 0x22ec45e8511082a 0x34ac0594039809e 0x27fc4ab89810fc6 0x19b426b84e10ef2) (w 0x10fc1ef803f8a8a 0x35432d88c10b62 0x22d401c871b1196 0x12c02788bb01a2)) (q (w 0xff43c440b38bca 0x232c06888b50166 0x13c02580390e36 0x3b40788df28167) (w 0x6744c583ed175e 0x206426b8789007e 0x34445a88bb0a3a 0x260404f40fd8a8a))) (q (w 0x1294304879712ae 0xfc1fe83eb1692 0x230446284d70f12 0x115401fc5451176) (w 0x232c07e80b30a46 0x23042f285b10e36 0x13c06888b50cb6 0x4fc0390096)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(6,119860593524871),(8,119860593524883),(9,1474612),(14,68916999673035602367643701),(15,62871669760841434258440337),(18,454916893846347808),(19,544755279439118145865691381904),(20,8412152194057900466201),(21,46525130010742826557783018533422366745),(23,15034196175),(24,59244043621148172366184581),(27,93393320049403090404974596),(28,1121523313022779446),(31,21194316320288588830287928399153871242675358277686),(34,113260906021007),(35,999908529421893767),(36,262463237633895815541051154436),(37,136904700592182),(38,1071984270166638769),(39,1121523313022672950),(41,10330320810210796642311),(42,10330568516987066195975),(45,1261025489527644165),(54,14056905430107952029764),(71,16710639677),(72,109964048269365),(77,56825896815999337094086789),(79,1121523315707920438),(80,7674624745370176069774),(81,1585320401457127453),(85,837764099563708551),(87,932349588282925222),(88,1035927981128999046),(93,71334002942205097625886884),(94,3137623),(95,130868618329269356340879401),(97,65287897924442826694860933),(101,136902150258741),(103,229254952820777),(104,16711688264),(105,140754602672223),(106,981899631222243382),(107,391847256133115929),(115,2039860),(124,25994340335139282386731012),(125,9187519003930767466689),(126,41376623102338060414854883775598886966),(127,238710573607624726),(134,8412616123101420716085),(135,463926290647785513),(138,4706053883131596377779641322233988),(141,69825498636320),(142,9445795942808457650352),(145,314467903544872230031234244633),(147,454911395147194409),(148,5192853996842175082225926433931292),(155,1270064574820999191),(160,4095636594410358407207),(161,999920078253678749),(162,1491011),(165,10331293683938851291161),(168,14093884482798926438455),(170,67103057689934427164221585),(171,869299744127860893),(172,549468294953148457),(173,3579060198655297757209),(175,3800484172986658922518),(179,96718751479049958212427805),(180,62871706577752443885592712),(182,571992890965196832),(184,118761685573767),(189,7708187255892936298190171066081309),(190,15101288605),(197,4501460453284643151904),(209,8620910540316525224013882622099503),(218,4021840607618468773892),(225,7674714813513627435144),(228,1013430876934512785),(229,6247244621162532862840330510188548),(230,14130777953351474946080),(231,1148541614467260561),(232,8301940153461960220805),(233,548888),(234,169882734207005),(235,12886237208),(244,633895426335075038124894863517),(245,10773348923201055662084),(246,14021110830164813267021),(250,1955580067739177459720),(251,810742502202318980),(252,131401304367238),(253,27985223753),(257,140204444410049),(259,871612556682229075378530680857),(262,9445746394416664912029),(263,10847144907794660253702),(264,1121523314164293729),(265,17114800359),(266,262474421489161483201370275844),(267,38387896201692564689485856),(268,22817759300),(269,819750800968704134),(270,1035923583082487942),(271,1144045712428351662),(272,1035927981531652230),(274,932349587209011350),(275,12953509940),(276,2398355985746635202582),(278,38387195256937462955900969),(281,905329638712156295),(282,77380661308241984993198242),(286,9408879935014238224577),(292,17614096561584327188257083269163991089),(293,38085074311363111413989420),(297,8302025743298780012704),(298,102266259734690),(300,107598382910851810972803117),(304,117277168147358637894205444),(305,7221260807318735326679160785797124),(306,1261048031529345031),(307,1207024624592855044),(308,1071984268623061157),(309,21103644608692608973194863281422131204),(310,9445804950009255952588),(312,1035945575865442438),(313,126457260597391),(314,1261030437598470161),(315,314466996703037149261106323480),(316,9445777913566272692397),(318,89464311009554755215458329),(321,8301998716202987495557),(323,9445746396066469249184),(325,8191061518541202309262),(326,210015244501039),(327,9445795941160532385968),(329,32038895686787773938122796),(330,8117436684477937197204),(332,314467298934492062264383152169),(334,8560329690579020873862),(335,549711874340239876355876110484),(336,32946918298147842523758608),(338,8191250689517230866567),(341,14610298719827592028177),(344,169328750534692),(345,6287809445507697159080203708973060),(348,9408879921819226218658),(352,3579091721653531738144),(356,972895730301067431),(364,169328817692725),(365,3209972179399069605907),(369,292768063391211537),(370,18135842874291025558609932),(372,549498531724279837),(374,3726571103049079922717),(378,12953264180),(379,572010484829069367),(385,68010194893611054185111712),(386,9445881505704557863095),(390,12282306612),(400,9445881507354093674656),(402,10268082216),(404,136899465838644),(405,10268180520),(413,869298643609600052),(414,7748194937405214353991784328568876),(416,3802449937406207079913780417741906870249078790),(418,155039394127890),(419,15385156547615750807578),(420,136901479104536),(422,68009715035036669172654216),(423,15089914069593136513070),(425,4828255632155160073100154185134072239816556584),(429,25501851677),(430,11363649248705133297709),(439,8191340761509778399374),(440,7379562376141908385833),(441,869298643609600157),(442,851279847053607069),(443,1153027620231151761),(445,391853303446970393),(447,8412616123094441304105),(448,103915929854108),(451,7748194937404919084473470171840528),(454,549494685379960905),(458,8412616103302493708316),(459,119687567288493311217205314),(461,9187347843501198712886),(463,140203236270263),(465,572010485298741280),(469,8412679177888747397161),(471,391829112177737745),(474,1013431426018943109),(476,17114521793),(477,102266460979345),(485,9371972920121930793013),(486,9371846778645937299497),(488,11806353092076256960529),(489,30225949719762040749342724),(491,7748194933777994114737284500135990),(492,67102504206532578171371670),(497,13134550210374361784393),(500,136353871831166),(503,13134545706773056495657),(507,13423386765),(509,125358017388676),(513,26297162171439285639913479),(515,108202698242201285713911815),(517,7261909808262209505806627541467208),(518,12027736546106405347334),(519,136354073288905),(526,999917878962151559),(527,127008492937351),(529,1035941177416278150),(531,1013428127551529110),(533,1153047412447191216),(534,1531268958182236169),(538,68010121075104613750276160),(547,70125667467947571359850663),(549,11843278096073809510408),(551,15053020595190753755202),(553,923326993851793540),(555,1117003217700716560),(557,436893146467737622),(558,3137618),(569,1153052362061488304),(572,7564070381717485133959),(575,15906668685),(580,886471457437845056170932953120),(592,130307430383788),(601,262472305868950137102397882384),(602,1013429776953188485),(604,7637857366808617689224),(608,103064763508823717417771046),(618,968384431072116881),(622,12618144960200965808201),(623,4501446954581060010003),(634,255044968012293734397450125334),(635,123709488177287),(637,2576128491667288936085707815362606),(643,1040455222470844551),(658,22817792091),(659,14093884496543492988990),(678,257511175503540295367743766536),(691,572010484828921881),(701,12986944728737727643665),(706,9445881507353825190033),(707,127008962699471),(715,1148541614803321039),(719,1860020734655873062),(722,631418941461512557183219908808),(725,1153061708984205414),(737,1022571721747150195295640870967),(745,8781695141207319584934),(753,140200686092433),(759,1040449724912836774),(770,1878101112252096594),(776,1639370194458083372),(780,1144045712428294318),(785,1648386740299874350),(792,1148545463832142025),(794,1148536666665328775),(812,1927607717301207090),(816,77379554490088964775714969),(817,486444290596741180),(818,8191322748762079862938),(820,7674566194725924208775),(825,25502113852),(828,14020966714974589665325),(830,3025594820001578426373),(842,9187518998432538239112),(849,3416146),(855,1751936540138848260),(856,8191210140627708854419),(857,1769950938648330244),(858,9150557956290641444996),(860,3449113),(861,1751958533056086060),(862,1823994134176776196),(863,123622995561076170835623961),(864,1950106471098482713),(865,27984887861),(868,3547445),(869,532533),(870,1585336894332985417),(873,24483625863555102978187268),(874,36876074875914471537483817),(879,3514649),(880,3547417),(883,3350811),(885,3514653),(886,3547421),(888,3318049),(890,3252517),(891,1117016417478754461),(893,125907840344228),(896,136904230862944),(897,3481897),(899,3547433),(900,1769972931565568044),(901,124826092160020613624643610),(902,1783483730447679532),(903,13134550210374361489413),(904,1819512527466643500),(906,59485508650031222213458178638443257922),(907,32038674262801896899411984),(909,140204444541150),(912,9445804950009255690412),(918,139654687866980),(921,3547447),(922,14942340130748496445506),(923,1878068121400131634),(926,31133049917338539434254358),(932,122060220711095),(934,3547457),(935,3252551),(936,486442091439161376),(939,3252585),(944,3481929),(947,1945622115810689074),(949,14610298737421724516418),(950,13245230645675735433224),(951,1026900988382969956),(953,140754602934447),(955,4685968444562810036279),(957,3416132),(960,32644834507270966544343081),(966,1720506462113882234),(968,31133566403654604560670725),(969,864771401797632064),(970,3800421132488487018521),(974,3514721),(978,549492485215731741),(980,3481957),(983,122408425186410819356295234),(985,314473646274736963223181254703),(992,463926292795433001),(996,8301958157414907936913),(997,119688342092277903713206338),(998,136904298913975),(999,6247244621162532862840330309050374),(1000,136354073264332),(1001,436896996973273113),(1002,8560329695525748785224),(1003,4685896380920317272089),(1011,3137877),(1012,886396201694690895436865437737),(1015,250085953045711798476992749576),(1038,4685909895567288541209),(1045,6308945942),(1046,15237433991081979469849),(1049,13208364209366676987945),(1054,2695489),(1061,7564052382712339865754),(1063,13134545706772720951337),(1067,1950114167680049193),(1069,14314894102872073764880),(1070,1387164214124494853),(1071,22817726532),(1073,3837292106486395731976),(1075,3837377678728076271624),(1076,140204377366732),(1077,140202833838225),(1080,68010268680581851062206621),(1081,1013431975439507609),(1082,3911083585281550499844),(1083,31435797993673398306619428),(1085,633900261816965561004399526040),(1086,41210429085107108116649118971953594516),(1091,37385543032854),(1098,89767428043307229095829545),(1104,37385543032840),(1111,3579091724402780667936),(1116,31435650338658765123092488),(1123,1261030437330010117),(1127,463918595274367001),(1134,250083535267882063511752671273),(1138,549494685379928124),(1141,7563957791726800871560),(1142,491573),(1144,3991983132392807325053001755908692344842821636),(1145,11806353092076257116189),(1146,9187518998432269648040),(1148,136349240836228),(1149,434205),(1162,981902380337037398),(1175,9445746397716005126289),(1176,4095636594410358423596),(1180,1261055727171215367),(1181,1441187618107924505),(1183,12618036868861838114889),(1184,12618036870511105556559),(1185,102762605728309663215173636),(1186,3579091728799551979545),(1187,436900843049132054),(1188,210015244501054),(1189,188022797295638),(1190,27985223757),(1192,15385071003414905258044),(1193,169328817659957),(1194,1148536666665377990),(1195,3383639),(1196,15237402456538739040278),(1197,3383607),(1198,2547993),(1199,2287643992258695602198),(1200,3416445),(1201,62870636653085369849487496),(1202,549498534677430352),(1203,549498534677430304),(1204,584377824726676274136057512110),(1205,14647012062339038109700),(1208,3800421132486674948118),(1213,1396149973036736534),(1214,2785367),(1216,3383679),(1217,3137917),(1218,6936791011218812985484),(1220,314470321470415540720478142508),(1221,3579091736498884837398),(1222,106115691282594),(1224,119303454654488),(1227,136350247157824),(1228,2531613),(1230,3137889),(1231,9408695258289840373905),(1232,311992929939422362203222278210),(1233,463918595274473494),(1234,1860053722890649650),(1235,136902083379264),(1236,3449141),(1237,1441256895997812796),(1238,2109625644049759195789689912344598),(1239,1878058225996734500),(1240,3416405),(1241,53332622852176),(1242,3579091736498885148704),(1243,2785299),(1244,31133566412661804285370376),(1246,1932097572764778528),(1247,1040450275608436886),(1248,4295295000),(1249,3449173),(1250,3025572305850524213260),(1251,136904298913942),(1252,572010485097414688),(1253,38387896201704659854303287),(1255,19647332212727234408218646),(1257,12986944727088527310875),(1258,8302034753247350751377),(1259,69825498636358),(1260,169328482099236),(1262,262470492037476332793191841836),(1263,125357747904517),(1264,7933005284632488460420),(1266,140202229817497),(1267,8560262140434176327816),(1268,3416373),(1269,2793781),(1270,187470289715236),(1271,369332556396904484),(1272,119307279974472),(1274,140202162446502),(1275,55530236583977),(1276,53331683213344),(1277,1724914395571945504),(1278,1585320400316006417),(1279,3514709),(1280,725165861937872960),(1281,123709488152729),(1282,3383655),(1283,118207835963539),(1284,9445881507353825247385),(1285,118208037290131),(1286,118209647976595),(1288,106115355779234),(1289,136900472766504),(1290,1265541735216627734),(1292,67073766473757),(1294,20737638460),(1295,67074236260388),(1297,7674638256168252833927),(1298,4685765761687045423142),(1299,3514711),(1301,11437553318590417354790),(1302,122060219670551),(1303,571992890495377446),(1304,8191210155471317213334),(1305,112163609419925),(1307,59379131260957),(1308,8560262140434176311432),(1309,549472143445213220),(1311,186937646743605),(1312,311994441502525245713119985710),(1313,274854729019115366590001463342),(1314,3449175),(1315,1441187617638162449),(1316,1724930340168548422),(1317,31435650401713008532815880),(1318,3137847),(1319,38387896201690914952200230),(1320,8560262142083443753095),(1321,1116998822943662096),(1322,314468205850280745918492221481),(1323,8043748802220925706402),(1325,549492487161872416),(1328,8301823051074750234764),(1329,169328347856925),(1330,10330568534580795875353),(1331,11806488200064608370720),(1332,1396149973036736550),(1333,1026940575633997924),(1334,4686022487209387999264),(1335,628940642424331266672850813070),(1336,1720444882952658999),(1337,1026930679088717888),(1338,3210048754887929675801),(1339,136349911261234),(1340,25502408764),(1343,11363649245956354228265),(1347,9445602257235134111805),(1348,3579091724402914983968),(1350,68010268698597898839072796),(1351,8560262140434175893637),(1352,1540282755445891091),(1353,2398355985748044693536),(1354,105565197238312),(1355,314468810017979604806708379654),(1356,28412966863738020437475350),(1357,628943061603883831368224251945),(1358,1148544913472233662),(1359,936844940499099784),(1360,257515709381291302889053274120),(1361,1044962114592628775),(1362,8080520668986196787340),(1363,120411020517526),(1364,1787965337157812228),(1366,186923755389001),(1367,25504153660),(1368,8302016732800855769112),(1369,8188166226),(1371,127558851878951),(1373,27984953404),(1378,71333560125763489279221905),(1380,2398355975300804952081),(1381,756683907134595081),(1383,436893146467737608),(1384,1860056471401119795),(1385,68010268698602297355378833),(1386,18858262596),(1387,9445746394417134698689),(1389,1265559329550417942),(1390,26297162157928486757777430),(1393,45082124427286),(1394,2302034),(1396,140203706245310),(1397,96718751479049957876768785),(1398,614085362469514625425823998102),(1399,23689920565),(1400,1121513960731312182),(1403,571992890830938144),(1404,89464237222577360865640456),(1405,62870636653085369849487502),(1406,1878056573977665577),(1407,28723085365),(1408,89464237222577360865640473),(1409,86321730322579),(1410,140203706269883),(1411,3579028674008131698720),(1412,70126110225834137407783044),(1413,11437445230550093045801),(1415,8191075030989150511246),(1416,11806353092076122742801),(1417,864776894657568821),(1418,549492487161913373),(1419,14905446628856175190060),(1420,1040455223477985487),(1421,1040455223679312073),(1422,9445849982156702154912),(1423,8117414157133615882380),(1424,369312763308326920),(1428,510088727061914898414886371472),(1431,9445746397714998100125),(1432,8560302670631463493777),(1433,9445746394417134674080),(1434,9445746394417134690464),(1436,9445746394416463216797),(1437,77379554476576516559077533),(1438,127558852329543),(1439,96717644530288697423372305),(1440,8560262142083443769477),(1441,104466222637213),(1443,127558852092039),(1444,70126110225837986101665990),(1445,140754603008222),(1446,99135754568056224505733137),(1447,67102135271651103778979985),(1449,463926293265309769),(1450,28992069692),(1451,8301827554674377588872),(1452,136352395337782),(1453,1116971876787560489),(1454,8781650092566125265041),(1455,4401748402645823513273701432918152),(1457,210015244632126),(1458,31435797926119403896061988),(1459,77380439947316950446899353),(1461,1396149973036507155),(1462,1585336894333083680),(1465,88514981232656),(1466,108202698242201285109932073),(1468,136354408882380),(1469,981897982156210240),(1470,14094708658021262041135),(1471,8302034753246343667857),(1472,62871559003799854209179781),(1473,1148524020469465248),(1474,53199119357155448965939336),(1475,3137817),(1477,972895730905170070),(1478,25501900859),(1480,136353871487108),(1481,1720444884831576111),(1482,1441187617906565137),(1485,1148524020469465245),(1487,32038895664264827462058000),(1488,486424497105379345),(1489,103669226418631032005124134),(1490,8191327264457543311495),(1492,983009019209995691255138557970),(1493,9408902454111484059824),(1494,122060287959187),(1497,1261030437799796741),(1498,12544263407213568114692),(1499,16710983780),(1500,210015244632158),(1502,9408884439714115485872),(1505,118210252169382),(1506,210015244607582),(1508,140203236450505),(1510,115465402853049207104331808),(1511,1711434935388479533),(1512,1441221704109482016),(1513,77380661366798127675490449),(1514,99135754568056224505602065),(1515,2576128491667288936085707345477676),(1516,140203236507838),(1517,9408654724793481052317),(1518,1000352270494106844473351045152),(1519,10367538570177045381128),(1521,7674638264415596716172),(1522,571992890495336477),(1523,140754602934479),(1524,4624904434351556853623944832589969),(1525,932341890627543180),(1526,127008023109777),(1527,936844940499099788),(1528,269902968788186869195566759980),(1531,14905446628855839596585),(1532,127558852468911),(1533,17181958319),(1534,74961075566961964667256977),(1535,871608923411475773052359835680),(1536,8191210155471317213326),(1537,886461786031288140784654999584),(1538,28790374468),(1539,4685936921012873895977),(1540,11437445232199360462895),(1541,3456759802610970293228846808983953707041439748),(1542,7674638256168252850309),(1543,2576128490155799620174094440783916),(1544,17114456257),(1545,140203236335814),(1546,22817841157),(1548,9445746393866841956512),(1549,9445746394416597770400),(1552,63144820938417884160177541239007264772),(1553,15101255833),(1554,136903896260761),(1555,999917878961954969),(1557,972895730301067417),(1558,1153045213558153369),(1559,1121527164670107745),(1560,421971238626495623837783361260723659489286),(1561,5192853996842175082208334248607768),(1562,22817841225),(1563,3800421132487614603289),(1565,1013423728363749521),(1566,9445795942809799827632),(1567,188031454339094),(1568,436899197472735254),(1569,591805464999309062231362437254),(1570,9445746397715669524640),(1571,1116979029519540358),(1572,12617964804669589348377),(1573,2213848007115335213078),(1574,169328482099229),(1575,8302034751047790600349),(1576,75264155693712196194918601),(1577,11437553318590417354774),(1578,3800484180133484576809),(1579,436886549196644374),(1580,1585320400517308441),(1581,436889300391632913),(1582,140203236532443),(1583,1153045214363517085),(1584,9408654726442077364369),(1585,1261061226339966998),(1586,8191286718314249896071),(1587,8302034753247350726816),(1588,1035942826683719814),(1590,9445881507353758081184),(1591,252559716987521837668862312452),(1592,45083533918237),(1593,9445746397716005183689),(1596,8301967182757513920662),(1597,1153061707440578750),(1598,17114652897),(1599,571992890495205405),(1600,1148541614534762649),(1601,77379554463060768196919446),(1602,31435650307130816536387592),(1603,9445881507353825247377),(1604,70126220946839223790018693),(1605,65289410570969868984828037),(1606,140754602811582),(1607,125358017388693),(1608,77380661308244735987212496),(1609,8412679160296561352741),(1610,1121523315305422983),(1611,8302034753246813757597),(1612,4501446951832616607794),(1613,2924897),(1614,1261061224729354257),(1615,2629700),(1616,123709488226505),(1617,1000352269719158940293994381341),(1618,572016532814282784),(1619,8781650092015966797969),(1620,99135754568063921825587268),(1622,4686022490505305563183),(1626,8781663611061588770958),(1627,8781695141205104771240),(1628,1261043632543309841),(1629,999917878961954963),(1630,15237506058024618049574),(1631,1720444884026662999),(1632,1261023840260202504),(1633,3837377675978491732004),(1637,77379554490087315038904480),(1638,118210453495974),(1639,1387164214124494889),(1640,2211045120615058287348242096439340),(1641,77379554481079565759815833),(1642,8744747577974843482260),(1643,1387144422915194909),(1644,32039854985041848588976134),(1645,11437373172956055117849),(1646,17114603703),(1648,262474119257666047147497807878),(1652,8191340761509577040022),(1653,70126220901798828529885329),(1654,27984830493),(1656,53332622893088),(1657,89464347903039054343864345),(1660,454903696686522376),(1661,2150098843603716468584700197396484),(1662,25502253107),(1663,14093884496543895789647),(1664,633883637795466583818462560413),(1665,9445746397715736666272),(1666,186923755462729),(1667,32947139744644019507281964),(1670,8486502191785355886792),(1672,2150098843603716459575852614696964),(1673,25502253147),(1674,123622995624126564679286809),(1675,262474118076930293647676858374),(1676,14905541226988472623148),(1678,13208422760010325221414),(1679,14647106643980540108804),(1680,186923755429961),(1682,88254278367275257577119748),(1684,186923755389005),(1686,1711434935388610605),(1687,8302030241949530955840),(1689,14093884496544365289527),(1690,70126110248360382553465030),(1691,1121523866067132513),(1693,348491517900018685580860841230456612692120),(1695,127007486189734),(1697,1878056573507878953),(1699,633902378285713624794976723096),(1701,1639370194458026028),(1704,169876224393224),(1705,77378373754336013234471069),(1707,229254953058377),(1708,4685864851325416120375),(1711,981897982156013608),(1712,1153061707238965410),(1713,13134568225872583925796),(1714,140200551743650),(1715,208914457567285),(1717,12617964804669790674951),(1718,13134550211474074664996),(1723,783720904035377307),(1724,1013398437112578076),(1725,105015642783906),(1726,1153061707239252167),(1727,9445881510102470025350),(1728,1148540514217754688),(1729,1117003218775326857),(1731,229254953058381),(1733,1261043631738003478),(1735,1013415480079679516),(1737,136351724003460),(1740,1116978478018347073),(1741,69825498636310),(1742,136349710737540),(1744,136352395419820),(1746,2213847999418753818632),(1747,3210102799732725489689),(1748,1116979029653635204),(1749,136354543165644),(1750,9150598490336890831049),(1752,3416151),(1754,628940642424331268322118254734),(1758,9150485837117039239190),(1759,14093884496541143916583),(1761,15638257736),(1762,3514455),(1763,2531415),(1764,1148554809748283489),(1767,67102135271651103980306574),(1770,1387137825644060713),(1771,9150274191577006022788),(1774,9445777914665784180911),(1775,1261048032200433681),(1776,140754602909886),(1777,1387137825644027909),(1778,125358017388685),(1779,65287897906426778783719557),(1780,66800826302577616448790670),(1781,136354543165649),(1782,77380403053827703516528797),(1786,1531282152657330182),(1787,62568921720526574835605640),(1788,963825851366449193),(1789,14905446628856040898589),(1790,454899299512557600),(1791,8191345273908451582099),(1792,11437553313092724973609),(1793,7674566190327542120583),(1794,11363649245956488470569),(1795,15975344272682642743337),(1796,1022569606016082725675769102377),(1797,1117002668414541833),(1799,123709488177345),(1800,1720444883154165807),(1801,31435871731111196889522201),(1803,11806208971389616332832),(1805,1121527164602753222),(1806,76775349870719781553152165),(1807,1585320400517603353),(1810,13134568226422474448969),(1813,194065949990917),(1816,102769025321349203754221593),(1817,999917878961782916),(1819,1261048030589820950),(1820,56825896815999337094086801),(1821,3726634156192776396825),(1823,3210048753788418170905),(1826,47832312987677),(1828,1585320400316342304),(1829,62569032400989367489888392),(1832,169328347742237),(1833,17613609734229285804612571495567343620),(1835,1013430327178879126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196c1098c510add 0x232a059c04b0ae2 0x35405980fd1b92 0x196c46085e50b62) (w 0x13ac025804f1176 0x232a059c09f0072 0x23042d880fd0aca 0xe4025804f0cb6)) (q (w 0x232a04fc0b3013e 0x115404f8213007e 0x22d401c80b30a46 0x196c2d8804f01a2) (w 0xc6c01cc04b0bca 0x25f43f38cbe807f 0x13e36588e111a6 0xe432e8013062e))) (q (q (w 0x12c617861b0426 0x844164409f8bca 0x1a2a059c0390096 0xe0c1e58a791306) (w 0xd8428183090a7a 0x174420a810d0226 0x196c18b86670166 0xfc01c865d0026)) (q (w 0x12c617861b0426 0x173a01cc09f0bca 0xa201fc6270836 0x197454a404b8d96) (w 0x2ce08a89be813f 0x238206ac6cb02b5 0x45619680fd8d96 0x22620adc3cd0e59)))) (q (q (q (w 0x13a208ac15b022a 0x254c0adc72513fe 0x45608a80e68423 0x4c21480cb01f9) (w 0x342065c1150cba 0x118439a40fd8852 0x94610980ca822b 0xd4a151c36112a5)) (q (w 0x38ca13fc3bf04fe 0x186c69942c98ad6 0x1f6c0fe89810b9a 0xb9e3368a79144a) (w 0x208a185cd37197d 0xd84173433f865e 0xe42f6835385ae 0xd7e07382130196))) (q (q (w 0x542173c2e704a1 0xd7c4e040bd817a 0x2ac4619435f8446 0x203c0e08b3b166a) (w 0x208441383e505da 0x197407d865b0026 0xcbc40a88250d52 0x143441240fb86be)) (q (w 0x209207dc0fb0a2a 0x131c6194393865e 0x32dc6218627001a 0x7a40be8d530742) (w 0xbb42f2880f0382 0xbcc19789c11026 0xd7c35483b70072 0x3441f284290b32))))) (q (q (q (q (w 0x199c1c980fb01ce 0xbb64d88df481f7 0x3ec32d832f104d 0xbcc32e833281f7) (w 0x3ec1af83938072 0xbf402483008733 0x27ba024c2f3028a 0x29cc19482d703c2)) (q (w 0x135c32d88d70072 0x1c942ce8c048753 0xdb41748a7f1932 0x10d21decd2f1076) (w 0xef42c685930aa6 0xea4616832905ae 0x19b40d7803909ae 0x220c28d865b11ae))) (q (q (w 0x308c06588d30d4a 0xe4065838b11aa 0x146c6658b668753 0xe6410983a8877b) (w 0x2d521d4c35f01f6 0x197400980bf817e 0xe41af888d0752 0x84c06580fb11aa)) (q (w 0x23e07d88d5011e 0x1c2a05fc361017d 0x123c4988a430a52 0xd842f282e68797) (w 0xb9e073803905ae 0x13465b824d0e41 0x35e4697858c809b 0x391446943cd9076)))) (q (q (q (w 0x256c17e80e90a06 0xf341b68a7f0e3a 0x215c3f9868d0a7a 0x32c026861b0c4e) (w 0x16642f286a50426 0xb5c28d83a905e6 0xd7c17388830072 0x269c07d8399011e)) (q (w 0x942047c0fb05ce 0xe64194808f0cda 0xdac729408f85ce 0xdc207dc2f3028a) (w 0x942194c5e519d6 0xca446989f70532 0xe41af8883011e 0x39c32d88d70996))) (q (q (w 0x2d344d7875c8653 0x234453985dd06e3 0xa6446943998b32 0x32c1cc842911ea) (w 0xe417981e10426 0xd7c44183290ffe 0xca607389a7011e 0xbdc0658d810e35)) (q (w 0xca404788d10072 0xa6413b42f791a6 0x84c32e80cb0026 0xe446982f70852) (w 0x9de1af8883011e 0x30bc3138c2516f5 0x23c2f2832904ee 0xa660818b8a84ef)))))) (q (q (q (q (q (w 0x32a13bc32f04ed 0x27dc41342f79b92 0x197400988150cb6 0x206c068827706be) (w 0x2fc073427784ee 0xca610980cb0716 0x2fa1ccc1ad0cd1 0xca444743a98716)) (q (w 0x196c13b835f0072 0xf362b2871a8653 0x11cc32484931229 0x1a6438d83cd0c4a) (w 0x2fc46e80cb054e 0x17941af888b0652 0x9dc1b0803905ae 0xe41c582f6879b))) (q (q (w 0xbde2f28277011e 0xf3617b83cd01cd 0x1fcc449874d04fd 0x5140a88a2f017e) (w 0x16c4128836105e6 0x9dc047835f0072 0x39c17b83cd0652 0x5d406c8a0682a3)) (q (w 0x140c1cc80c508a6 0x357c06184cb0132 0xfc28a8c250206 0x7f440a87f9106a) (w 0xedc0eb8a2f017e 0x63447985e502a2 0xefc15383c1033e 0x19740098361011e)))) (q (q (q (w 0xe41af827705ee 0x118414483ca811f 0x357c4a4868706ba 0xfc612898113d2) (w 0x224c40a87430e8a 0x28bc05f808f03fa 0xd8410980cb0cda 0x16c432e801305ae)) (q (w 0xe41af82f3028a 0xbdc2f2815104ee 0x4c05f8a12807f 0x9dc01c835f0cba) (w 0xfe128803f05ee 0x61a047c3e51111 0x38e205fc0a70766 0x4ec05f8bdb06ea))) (q (q (w 0x25c5ed415181ba 0x2d020c3c0bf02ba 0x231c61041d7896a 0x1d0c3ed86d70e66) (w 0x3cc62489590f1e 0x12213bc4d70716 0x2d1c222427f918e 0x15b434742f78832)) (q (w 0xd766fc890e8653 0x9421afc4c915a5 0x234a1ccc0390716 0x33ca1d9c8d50a1a) (w 0x7762ee8bcf03ba 0x81a1e5c66d0f49 0x34446943cd8326 0xf6e4fb888c87ab))))) (q (q (q (q (w 0x4821eecb6513dd 0x1bfa1f9c7310dbe 0x1ac16b8af91a86 0xfe66a88cce87eb) (w 0x106616b838b1525 0x25ac17f895d1c6d 0xbcc0a2870d1a22 0xf6c480442185ae)) (q (w 0x1b2c46a43db9236 0x84c02780e6884b 0x109421acd370863 0x39c2188424887b) (w 0xcb464a829c8863 0x11162f5803905e6 0xe00183fb05ed 0xa7417bc2370ba1))) (q (q (w 0xe4179865b0006 0x158c27f40038bd6 0xc58480070862 0x2d2430d8495088a) (w 0xe2f5865b1c36 0xa762f5843d01cd 0x333c14280351a2d 0x1b84364897b0242)) (q (w 0xdac1ac878f0e66 0x135c71f84f315ba 0x243448f891b01e6 0x105406a83fb85ae) (w 0xfc073865b07fa 0xf52218c5b10072 0x1054218843d8d96 0xe21480e70006)))) (q (q (q (w 0x104c69f84b7088d 0x17bc11b86948863 0xe07e8003053a 0x34414ec42501cd) (w 0x23d421a44258852 0xbcc001842501fa 0x4a2001c5eb0072 0xe4c3528431099a)) (q (w 0x234c26b8c711076 0xe407382d7022e 0xb9c00185eb007e 0x2c2417b88f48253) (w 0x105432d8b1b03ae 0x17ac01c82f30252 0x222a001c0fd0006 0x371c4ec40fd9c7e))) (q (q (w 0x243402583d48253 0x145c01f80390252 0x166421480030a22 0x13ca025c0e703c2) (w 0x3cc0fe85eb167a 0x345a094c039007e 0xbac4a981e506b2 0x1ccc3648cdb050a)) (q (w 0xb5c2d881290f1e 0xe401f804b01ce 0x1fc418582508097 0x16c41fd8c49144e) (w 0x144428b85eb007e 0xe42cc80e70006 0x12c302878683af 0xbcc0eb803d0252))))))) (q (q (q (q (q (q (w 0xf607382e10072 0x10a400185110879 0x1a8c395404b81ce 0x12c079803d05fe) (w 0xfc01c80e705ae 0xf426b804a807b 0xe406a8700807b 0x39c0018517007e)) (q (w 0x2862001c04b007a 0x5c00086e5068a 0x53c0a480eb01de 0x1b7c3758125023e) (w 0x514531836d0e4a 0x39c01c82d705e6 0xf6a01ec03f0326 0x83c11183ab138e))) (q (q (w 0x4e4123834314d2 0x1b8c37c8267029a 0x277c4b586b30da2 0x193c26c82e90cb6) (w 0x3ac0778c7109d2 0x16c40fa812101d2 0xdb400182f3028a 0x1bac36f871d12b6)) (q (w 0xf4531872513fe 0xfc01c80e705ae 0x1946378a68807b 0x4e413382470686) (w 0x5240a786d10dc6 0x514077811912d6 0x1c744ad836d05e6 0xb5c53187250dd6)))) (q (q (q (w 0x31bc03580d08097 0x25ec5398035050a 0x196c0258d8b05fe 0x136426d801b05d2) (w 0x16c463884e90c9e 0x256c00182f3028a 0x1c944ff86df0e3a 0xe407382d714c6)) (q (w 0x334201ac03d007e 0x1a1c33b85410722 0x32c33686cd1772 0x30bc01ec2130c36) (w 0x12e01c82f3028a 0xe417981450079 0x303c4b5897a807b 0x196430684d90ed6))) (q (q (w 0x51433686cd0cee 0x26c43cc873305e6 0xb5c42e89ff0fc6 0x1e0c36489d903ca) (w 0x236c0254119986a 0x26c43cc87791302 0x27640f289ff0fc6 0x1e0c364895306b2)) (q (w 0xc36588d1186a 0x4342f680e70072 0x39c365865b11ae 0x1ac1fc410d8006) (w 0x3444fb80e68253 0x19b44c0878c829b 0x32c3bc8d53009a 0x1a9c1098c3503d2))))) (q (q (q (q (w 0x53441a81a90bca 0x344002803905e6 0x138c1ac82b283af 0x26c44ad89531baa) (w 0x38dc36c86d713d2 0xe4452741e985ae 0x140c29e856b0196 0xe407382d70c9e)) (q (w 0x7d40ac870c83eb 0x193c476835901f6 0x3ee01c80e705ae 0x3ec271834104a1) (w 0x3a407580ef12d6 0x240c493888f03d2 0x5142d8801503ae 0xc073803905e6))) (q (q (w 0x66c4a240fb807e 0x140c29e801d100e 0xfc001890301d2 0x277c3bd401d81ce) (w 0x7471b81e90db2 0x240c4938845111e 0xfc00180e70072 0x53607d814d003b)) (q (w 0x1340f283590079 0x1e643f189d912a6 0x179435386c91302 0x1e0c3bc89b113fe) (w 0x534047889309d2 0xbcc07d801d01a2 0xcb400180e70072 0x24c41ac867a803b)))) (q (q (q (w 0x1f94293868703ba 0x7fc17c89810e06 0xfd438e87230d92 0x19b416b8129199e) (w 0x1e643f1804a807b 0x1de44d889ff1302 0xdac4fb8c351126 0x12e07388ed06b2)) (q (w 0x277c0ef89ed09d1 0x26c42a38df4809b 0x38041c8872b149e 0x3ac07784211a22) (w 0x249c447804d03d2 0x23b41b583590096 0x19b419680d10cd6 0xb5c17981450196))) (q (q (w 0xfc00180e70072 0x43432d8213003a 0x2ccc535401d806a 0x2cec07389f71632) (w 0x12e0e0850d0d52 0x12c59c8b191abd 0x1aa428681c11676 0x12c1ca88348097)) (q (w 0x39c068800307b6 0x2a92025c65b065a 0xf94108404d8352 0x20fc41d884506c2) (w 0x3ee07380030072 0xd4c6978d8f0b19 0x179435285591632 0x3ec28680e70072)))))) (q (q (q (q (q (w 0x12c14e82510096 0x7601a801d0cb6 0x23fc1ae832d1115 0xd632d8003003a) (w 0x2ef430d86870195 0xb4c26983990c92 0x222c32785ed0d4a 0x196c487835d155a)) (q (w 0x1b7c4ff8ddf1006 0x254c38e87251302 0xc47f803f0072 0x39c01a88d306c2) (w 0xd8420c4035803a 0xf4445404b833a 0x32c02588d3065a 0xe407385b10426))) (q (q (w 0x23fc01f8035121a 0x7432d890f0006 0x48421684f2803b 0x1964370878713fe) (w 0x180c26b87670e6e 0x39c01c80f305ae 0x345a01ac03f003a 0x254c1c7839106d6)) (q (w 0x1cc43928cdb05fe 0x299409080571b8a 0xe407982d70b62 0xd401f801d01ce) (w 0xbb201ec0cb0cda 0x135c4a58d6b0a96 0xf436c86d712ae 0xd401f803901e6)))) (q (q (q (w 0x7600e80cb0cda 0x39c00e80d10121 0x3432001c2130006 0x762ab84ff1afa) (w 0x30f201ac3270025 0x186414b824d0942 0xe62668b4904da 0x16242c881bb0a75)) (q (w 0x198201ec45908a2 0x12ec6af403f8aa6 0x157c50483bd0097 0x15e28d803f0376) (w 0x14f41de804b16cd 0x2264336832b1396 0x100428d803f00ae 0xfe0dd80031122))) (q (q (w 0xfc025c31d1101 0xb5c025403f8d4a 0x197441a801318e2 0x303201fc4d7007e) (w 0xde4009404b8776 0x1c9435d826080af 0x3714105808f07ce 0xd641b58add1346)) (q (w 0x10a444980fd09ae 0x222c20080f305ae 0x32e19180128123 0x34400180911121) (w 0xc5c44040fb8196 0xf8c38a40fb81f6 0x28143d485430a7e 0x217c3bc877f16a6))))) (q (q (q (q (w 0x16542eb808f111a 0x205432d888f007e 0x2244442888b01f6 0x1a0406884290006) (w 0x464009403f8406 0xcbc4e083230736 0x22345098595062e 0xc44883b71126)) (q (w 0xfe01f889901a2 0x12942698acb086d 0xf943bd875d15ae 0x143432d888f0bae) (w 0x1a9c00188910122 0xedc4e0803f01a2 0xc8c00983171102 0x11e0238270807f))) (q (q (w 0x23e1f681e710ed 0x2460de82d502d1 0x2e6a07dc13b0449 0x82c18040fd9422) (w 0x10442898298821b 0x4a62f385d28233 0x5364a48c0f07ad 0x2bec060804318d1)) (q (w 0x322021c273012e 0xfc04f41698996 0x27e2b58d60807f 0x379a070c0e10025) (w 0x15842d241bd835a 0x19bc52d41d788b2 0x79e34c8c8c83bb 0x2aba0f4c3b11bc1)))) (q (q (q (w 0x53a0fac7830fca 0x4a0fac1f50dda 0xc44009420b86fa 0x8464c28012841f) (w 0x4a072c0e50025 0x36c00940dd81ba 0x38e071801281b7 0x4a109c65f0025)) (q (w 0xc7c009424785e2 0x7ce0f9801284a3 0xcda130c30f0025 0xb84199429785c2) (w 0xace1708334853b 0x4a0fbc2e103ed 0xb841c042e786ea 0xbc65ac801285db))) (q (q (w 0x4a17bca0d0025 0x2f6c009430b98c2 0xb86170887c861f 0x4a018c0310025) (w 0x61c009415182a2 0x61e28781d68027 0xbba188c94d13b9 0x19c660431f83b6)) (q (w 0xc8e12b804880cf 0xb5c17f8e0119f5 0xcce32985be864f 0x138a13ec27d01a1) (w 0x1c0c13e43338666 0xe3c618427d8e46 0xcb413e888a866b 0xedc57880031222)))))))) (q (q (q (q (q (q (q (w 0x192c23785ae84fb 0x8c430982a7066f 0x79c2ed806b122a 0x1a746f080d10be2) (w 0x76464983351232 0xe0c07580ef04fa 0x256c3818a6905fe 0x239c489871d0e46)) (q (w 0x2bc410280cb05ae 0x2444196888b076e 0x184c19b427d8006 0xac470486fc866b) (w 0x8144878c931602 0x196c44582d71baa 0x24441db8af104fa 0xcb406880cb0006))) (q (q (w 0x9f61f982fe8197 0x76c534838f064d 0x19b450c41df83be 0x2cec6d685928563) (w 0xc9e60c850b0dee 0xd3a00fc01f0675 0x2fc173433786ae 0x193c58a40138026)) (q (w 0xd060d58b2e817f 0x281417d865516e9 0x96612f825885f7 0x2e1212fc5dd135d) (w 0x93e127880b14a6 0xd0e4d88c351255 0x1dc28981050265 0x234c065833e820b)))) (q (q (q (w 0xd1618e88bc8197 0x1ea4117801b109d 0x381439180370e06 0xd142ec820506c2) (w 0xc488888b1926 0x39c48b8331121e 0xcfc4694037922e 0x196c48b8117006e)) (q (w 0x1ea46b64037922e 0xd1623f80c8867f 0x7c15f80a71bd1 0x1f3a00fc1b10676) (w 0xfc44b42018402 0xafe34f8c7a807f 0x31921a7c4010b85 0x134c49743538222))) (q (q (w 0x254072816486bb 0xdd62878c2682cb 0x38c20b3cc9f02cd 0x102a1bcc4e908c6) (w 0xdf63aa87c30c46 0x369a1c0ca5712a9 0x75466b439389ae 0x27fc27386570c9e)) (q (w 0x1b4413341d595fe 0x77e0ef89d884cf 0xe563d589ff1869 0xf942eb833f0efd) (w 0x36fc534433f986a 0xe661c8895b1302 0xfc03e807111f1 0x179c26882688737))))) (q (q (q (q (w 0xeae2eb8e2484d3 0x1aba1dec1090611 0x36921eac0eb01de 0xfb4135405f80be) (w 0x56a114c22907d6 0x32020adc95307be 0x39c47c426b8a32 0xb46168803e87af)) (q (w 0xf6e1f284af13f1 0xdc62ee83e506e1 0xc3a1f3c4bf0fa1 0xc3e54f830b12c6) (w 0xfa03ac075007d 0xcc401f43f38bf2 0xfd61028aa08663 0x334a1b8c1e106e1))) (q (q (w 0x2946d443f98a6e 0x9ea1fdc189030a 0x39c41742cb8596 0x1060208e028817) (w 0x20ba205c2610815 0x2aa20c8c8470322 0x9840c844199522 0x82c0b24421841e)) (q (w 0x23e21fdc3fb169e 0x2fbc17381650082 0x1bdc1fd8dab0132 0x10626983091876) (w 0x2fac0b986f702c5 0xb9c04b82cd0142 0x5ce26983ad1af6 0x5cc0b28d930081)))) (q (q (q (w 0x298404c8daa8083 0x134c1738155014e 0x364c600804a8613 0x1bdc6d58c3b0152) (w 0x5821fdc4d30a6e 0x104212c13b01ba 0x202c0b9830907f6 0x664210820f031a)) (q (w 0x248410788790816 0x106107840b033a 0x32420b9c65b11f1 0x17ec01f420f8d3e) (w 0xfee2b4841c8613 0x8ca061c1b70185 0x69c23c42338362 0xc8634f83208817))) (q (q (w 0xd7a20ec1091605 0x132c048435f8a6e 0x8d634f82348123 0x341a025c0050095) (w 0x187c3d944218bfe 0x10c63008a42885b 0x54221ac5ff17e1 0x15c00f4151801e)) (q (w 0xe9e1d38b28803f 0x354a21bc5d914a9 0x69c009443d8352 0x7561b681d48027) (w 0xfa19ec44d0679 0xb1c01f42c5858a 0x7be0f7803e858f 0xfa167c2cf007d)))))) (q (q (q (q (q (w 0x17a401f44458bea 0xc6e18d803e888f 0xfa196c32d007d 0x94401f43138626) (w 0xb4e169803e84a3 0xfa15ec2bd007d 0x22401f42bb8576 0x22e045803e8113)) (q (w 0xfa040c081007d 0x1c401f407d80fa 0x1e603c803e80e3 0xfa0f9c1f3007d) (w 0xc3401f43198632 0x8fe11f803e861b 0xfa0f8c1f1007d 0x8dc01f4085810a))) (q (q (w 0x8ee11d803e846f 0xfa11cc239007d 0x90401f4035806a 0x2c611180b0807f) (w 0x87210dc2230435 0x88c0fb421d8446 0x906111833883ef 0xa5a046c2230119)) (q (w 0x88c14e42978446 0x88e11182b2853b 0x19da0a6cbc50299 0x1b2c3c942b38fca) (w 0xce64fb88f901a2 0x5ce19c81730edd 0x5cc365832d0f25 0x2e545ee417391f2)))) (q (q (q (w 0x5cc1eb43398332 0xb4c0df8b5687af 0x5a222ac09508a7 0x82c04d416985a6) (w 0x3940b58d6502de 0x3964db86bc8137 0x5ae28484390a05 0x274c5da842f07a5)) (q (w 0x43728139089a 0x24a000c0cd0066 0x1f2c12285750952 0x138c23588750002) (w 0x1b3c39289ff09d2 0x3e43578aa912a6 0x1b0c36c81250066 0x254a000c0cd15de))) (q (q (w 0x407c814f1332 0x1b0c36c81250066 0x195c4e24001819a 0x6400d801705ca) (w 0x270c4d48a3e8033 0x6400081490dd2 0x636186d9024a 0x6649b80d111b5)) (q (w 0x60c9836d0001 0x193c4c087a11799 0x1b5c3708369181e 0x312c4af8ae307d6) (w 0xb5c0008887023e 0x27c4280401b8326 0xcbc46c40338206 0x30aa049c0031052))))) (q (q (q (q (w 0xf5a066cc47082e 0x1e008800d000e 0x2f8a006c0a50439 0x8404640118576) (w 0xd8450081608043 0x1e41eb40f986a2 0x5c41104079810a 0x140413981888273)) (q (w 0x5be70e81f682c3 0x5c61f885f31471 0x82e099822301c5 0x282122c9fb0d0d) (w 0xf5a0bfcd7b02fe 0x62409d813d0156 0xd6416c40ab830a 0x102456d89388577))) (q (q (w 0x7bc01f42d981e2 0x476184811c83df 0x190415ec2bd043d 0xf2172c309023a) (w 0x704597403d8976 0xf4e2ab869286d3 0x1a204c1c11a01 0x29c006442f8976)) (q (w 0x2cec1fc8006801b 0x1a0e3c1c7166a 0x3064143859308f6 0xf241e942878a16) (w 0x1d404081728793 0x26c41ef84e880eb 0x6ec68180068103 0x1a7c2878187007a)))) (q (q (q (w 0x378400341878aae 0x1a1e9c69f057e 0x2c1eb43f98152 0x94a002c00f000a) (w 0xe04003400b899a 0x142c00285370a6a 0x3e2ab869f18e6 0x94e4d88961155d)) (q (w 0x1a1c0c3c918d9 0x155c5a543c9898e 0xb1406444398d3e 0x2c12162c1a7012e) (w 0x155c1ba444d8a7a 0x1166053821c86eb 0x26920dec1030379 0x60216fc2df09b6))) (q (q (w 0x4fc009445988b2 0x11a421040138aca 0x119e16b8dd488bf 0x359c55d8b8d08bd) (w 0x2b1222fc36112c2 0x108433b446986a2 0x1af40758c6288d7 0x28ea075c2f3028a)) (q (w 0x150c2bd446f86c2 0x11d60ba815c88e3 0xa9613982a50845 0x1ffc5b9809902d1) (w 0x6dc47541699076 0x108e1b08b12836f 0x69c47583f9018d 0x1a23bc2d307f3))))))) (q (q (q (q (q (q (w 0x23ac1fc8479897e 0xfdc2d743f985a6 0xfde30a81f10596 0x2a405085691b9d) (w 0x140d38113097e 0xfe60d383f88903 0x103c22b84771015 0x47c42e896a88ef)) (q (w 0x122e16b86e10d92 0x18540f880bb0b5d 0x322c1eb40bb858e 0x40c4df448f820a) (w 0x195c66144918a26 0x124e2ec81e118aa 0xf5c65d817f1785 0x2a3c2058bef043a))) (q (q (w 0x12040d380070132 0x44c553800509a2 0x14220bfc5f70006 0x264003449581d2) (w 0x1a7c1a08006892f 0xf22190c1ab0642 0x40c2c583031cae 0x6ec28785591406)) (q (w 0x1c62e81d68607 0x83c2cb84cd098e 0xc7e1b5831e841f 0xf260d483a1079d) (w 0x12664c68b790155 0x6240748a15023d 0x126e16b81fd0536 0x382a24cc0970931)))) (q (q (q (w 0xa5a24ec0510122 0x71a24fc13f0cca 0x2b8a0e3c50f0d56 0x64c00d800109b2) (w 0x25403e8e4a8003 0x6a405481891722 0x42c284401b859e 0x6c408e8e0a859f)) (q (w 0x4d43e881850c2e 0xe94608809f1bc2 0x1bac09281490ad6 0x1c9407486a10dbe) (w 0xac45318c4b127a 0x211c0c982d106da 0x232208ec00505ae 0x248408e81358626))) (q (q (w 0x28744a9411d905e 0x25ac7158e488563 0x1c341d1895f0f5e 0xac41ac836b0e22) (w 0x5e412744a18cda 0x2de435a850100fa 0x14405898d0352 0x24411f8472849f)) (q (w 0x25c5f5821f049e 0x12840cd880b0086 0xf241c1898d0a42 0x6a416888f7079e) (w 0xac44998cad06a2 0x4741dc893d0cda 0x242449b882f1242 0x12bc567421f800a))))) (q (q (q (q (w 0xf26484880b1c16 0x5407f8d25110d 0xa9428086b501d2 0x24240d48b790036) (w 0x33e46a5896688e7 0x118424e87af1142 0x12841e4838308e6 0x1ef437a871111ee)) (q (w 0xdac38689090d76 0xac41ac8933195a 0xee449e89370cda 0xb431e803e88e7) (w 0x29c0ae82210192 0x4fc088809500fa 0x1c28086b506de 0xb445bc801b054a))) (q (q (w 0x11ec58f42a58352 0x1f4008896907ae 0x264265823f00e2 0xb4415284510122) (w 0x8ec13d40118352 0x244265861712d2 0x10c04b8beb049e 0x202c00883a1131a)) (q (w 0x87c29084730336 0xd440d482f305a2 0xee449e866d0562 0x144178921023a) (w 0x10e24d80ae8023 0x9e0028d77004d 0xf5a042c08503dd 0x8840428b9101f6)))) (q (q (q (w 0xbc021802706a6 0x2be5bc830905e6 0x540f583eb0f5d 0x2e4407f8887128e) (w 0x3ee47b893701d2 0x4fc3e8801b015d 0x6a41688b79030a 0x15dc715896a8037)) (q (w 0x115c16240af928e 0x15f44fe84a51016 0x26344af896b1c56 0x1ebc230801b0706) (w 0xd4447b80fb015e 0xdac38686f50e22 0xac41ac8933195a 0x24841dc893d0cda))) (q (q (w 0xf6200dc005126e 0x158c09f82c50216 0x11dc22b84d117fa 0x4400d819b1016) (w 0x6a41688921105e 0x116a008c005023a 0x1f407480c9094a 0x2de47198503012a)) (q (w 0xe64235401b800a 0x1b6436b83e512c2 0x118424e81251142 0x6a416885210036) (w 0x19b4158836b06b2 0xee449e83c91212 0x6e4178921023a 0xbfc2d783430e55)))))) (q (q (q (q (q (w 0xfc1e781fd0c76 0x324519802d02f2 0x1f40ae80e90182 0x38cc09f8503012a) (w 0x6a41688b79000e 0x145f68909088e 0x1a143f38c34805b 0x19142d7861b1256)) (q (w 0x212c0b1823908f6 0x1f4719853d02ea 0x132c0488099018a 0x66c4058521005a) (w 0xb5c16889090036 0x19b415883510352 0x248408e83b9127a 0x140088447105e))) (q (q (w 0x110c6478cd48037 0x189c01382370c8a 0x12dc3ea80430b0e 0x10a422384eb005e) (w 0x7e40944027882a 0x1c1b7841f008a 0x9e0d482d1004e 0xb620a849512bd)) (q (w 0x2e0416280fb0155 0x1c4426880890dea 0xe0c1c880270e1a 0xb4449b8b79005a) (w 0xdac1ac83510352 0xee449e866d0562 0x2ba013c0051242 0xbe38687110f5e)))) (q (q (q (w 0xe441d1853d0059 0x24dc0138461005e 0xac41b5835911ee 0x24841dc893d0cda) (w 0x2ff42b182ce804f 0x66c405847709a2 0x4400d8415004e 0x4741688921105e)) (q (w 0xd641b5870c8023 0x4600881348037 0x44013c6cb11bd 0xddc1ce82968023) (w 0x76c21a8676805b 0x195c32784a705d6 0x1e8427185250afa 0xf844f489b112c2))) (q (q (w 0x251445086d90dc2 0x27dc03588f70296 0xf8421a403f9212 0x19dc366804389b2) (w 0x25843d084e309d2 0x19b436c86e11362 0x13a40218676808b 0x10e4d8896109c6)) (q (w 0x8c09e82cb04a9 0x2fbc010808d02ba 0x132c04c86131446 0x8600282d50122) (w 0xa5c2408aa7000d 0x11471b80e90042 0x24f4476836b06a2 0x6340cd880b0772))))) (q (q (q (q (w 0x14844fb892b007e 0x248400888f71212 0x237c47d8847105e 0x118c2a384348043) (w 0x19dc2bb857d16da 0x26c44b087a109d2 0x8e33686d90dc2 0x2440648b810931)) (q (w 0x202c02884d105aa 0x47c64e812501d2 0x8a01fc0050352 0x23dc01f86d9019e) (w 0x23b41b583b9127a 0x195c6f181b48047 0x258427184e90cee 0x1a2a01fc9e91362))) (q (q (w 0x8ac30d8b9f0502 0x1440ec81f704d2 0x24437d81fd043a 0x14f45bc8ccd014e) (w 0xa5c1ce86650302 0x24ac01f86ff0fd6 0x24f43368429126e 0x6a45c082330772)) (q (w 0xb545fe810b0276 0xfe40584d111be 0x7f402883870455 0x14f45bc8ccd0122) (w 0x1bfc3f582970cca 0x4ec01f81e1019e 0x202c26882d517fa 0xd641b580230336)))) (q (q (q (w 0x24dc1dc893d11da 0x211c41789210022 0x1b2c01088df11f6 0x863298cbc8023) (w 0x8e3a485c71785 0x1f4201fc2730e91 0x11628584271cae 0x142c2138e57000d)) (q (w 0x2ae0028254811b 0xb9a057c0051319 0x1419d40c1800a 0x3fe002837281f7) (w 0x2842085c0050571 0x145e9411d800a 0x4a60028a56823f 0xa7a0bac0050615))) (q (q (w 0x146bd4179800a 0x76e0028b4e836b 0x38ca0f5c0050699 0x141dd41ef800a) (w 0x7f600282c883f3 0x2ca10fc0050529 0x1411a40b3800a 0x8e6002843c846b)) (q (w 0x27a0abc00502ad 0x1407e409f800a 0x7e002801e81fb 0xc3a11dc00513c1) (w 0x14204423f800a 0x26e002809a849f 0x29da002c0050025 0x2aa400d401385ae))))))))) (q (q (q (q (q (q (q (q (w 0xe645b5826510ba 0x1de439986e10d92 0xb5c1f284e90f06 0x368212ac66d11da) (w 0x954495844507ee 0x23b41a888f7126e 0xf3c1f483831212 0x4c0e088ed06a2)) (q (w 0x237c16880110d56 0x4e46f8135105e 0xb5c49e866d05d1 0x211c30588c90702) (w 0xc2461e82870382 0x4c26686ab05a2 0x237c189801111be 0xcd209ac2970027))) (q (q (w 0x2ac003802304de 0xbb41a5852f007e 0x163c61d81850312 0xb542ac839d005a) (w 0x3a40c6880b09a6 0x1b6471b814b00ce 0x1aac0a3836d0d86 0x24ac09a801111be)) (q (w 0x4c417890913ee 0x1f442c3803e8047 0x44c24f83410312 0x4d43558559073a) (w 0x4c48489f71256 0x237c01188470382 0x383c46f40138022 0x4600880130047)))) (q (q (q (w 0x42009c1c1064d 0x1b0c36c40118d96 0x14f4019402d8296 0x106c14c403389d6) (w 0x19e47d8846807f 0x5ba055cc230021 0x17cc0b886fb0106 0x33fc4ce86cc8107)) (q (w 0x5be1958010826b 0x1d6a021c0430e55 0xf845a688630042 0x1a42ed86830f5e) (w 0x352c4b24021895e 0x1a425780211496 0x1f42010c66d0bb6 0x37dc0b8cb7919d2))) (q (q (w 0x8440582d5036e 0xe3c38886bb0f7a 0x32b40218b0b0706 0x301c3368159026a) (w 0xc54464820505ae 0x6e449b88f70262 0x24cc008810300ce 0x7060b788df1212)) (q (w 0x2de465284610c21 0x840d081610a7a 0x1c4435d86ef0f7a 0x2c2c1c1838f0e12) (w 0x56465681350086 0x24dc47b81030cda 0x8140dc8147022e 0x5bc49982d7180e))))) (q (q (q (q (w 0x19c0e083151192 0xfa448488df0022 0x8649086cb11be 0x1dc096841d11f1) (w 0x1ad4041892a8087 0x322c06c823b180e 0xc54464893d0206 0x237c0dc893302de)) (q (w 0x44010851300ce 0x41450588f880ef 0x6e40818c8b00ee 0x84289806711be) (w 0x1de46f83b90022 0x36411d89e70d69 0x69408182e11916 0xc64008851300ce))) (q (q (w 0xedc00883090116 0xedc17982228117 0x10c066813281b3 0x144c03381a51916) (w 0x3644648011020e 0x8601080770116 0x1bdc09983fb188d 0x6ec28783030206)) (q (w 0x1d2021c01100ce 0x280c0218273161e 0x19c0dd81030ab2 0x82021c0110042) (w 0x1d60088067038e 0x88c1df848116b5 0x155408181610706 0x29e43f2874d0dee)))) (q (q (q (w 0xc0c0c3893d06c2 0x6ec03a88df0086 0x19c01080110a1e 0x156443880448087) (w 0x10c0dd850f0206 0x8600880670042 0xbaa021c6cb02dd 0x19dc30585af03b2)) (q (w 0xb5c4f489610102 0x2adc5b140758cda 0x1d439587eb14d2 0x40c0b840758bc2) (w 0x10843d7896480ef 0xe3c388807708c2 0x161c03a83830722 0x23dc25783711256))) (q (q (w 0x24844848021126e 0xb5c0ac801100ce 0x132021c66d0086 0x2bc20f8097188e) (w 0x2de43e8807702ae 0x13409881b6809b 0x232203acbed05aa 0x1d440583150086)) (q (w 0xee449e80210022 0x3fc23a407580ce 0x1bc5f780c5188e 0x140c0db84cb0132) (w 0x6945f682d5009a 0x10c405404d8206 0x1d418a88c9009a 0x8403383b9127a)))))) (q (q (q (q (q (w 0x10e05580270022 0x4402184910041 0xd641b5802e8023 0x8633682b1195a) (w 0x1b24399820503bd 0x10e0778df4805f 0xb7c0d182bb1815 0x136502866d05ae)) (q (w 0x8143c187b90665 0xbcc0a28927005e 0x1ec433887e880cf 0x182c234883a80eb) (w 0x20618d88b480ef 0x794026408b865a 0x1e0c3bc877f0d92 0x7ec27483dd0e56))) (q (q (w 0x16542eb8a73011e 0x236446d88e111ae 0x51419688d11036 0x196c00182f305ae) (w 0x16ba026c0110116 0x18540f8835102b6 0x1dc3ff408b8176 0x2f5462689530756)) (q (w 0x7643ae86c90f52 0xcfc0fd87830efe 0x235c53985d7186a 0x234404f82c70116) (w 0x80c40d88d90102 0x1de34c83f30006 0xcb41d9801d11a9 0x13ac026869900ee)))) (q (q (q (w 0x249200ec0110006 0x1de001804d93ee 0x9f43c1861d0085 0x24b4035802f00ce) (w 0x51416b8827124e 0xbe4fb820505e6 0x10e4fb83171181 0x196c03b85db005d)) (q (w 0x196c021402f81a2 0x44068801d005e 0x10e4fb88c0805f 0xbc033c65b06fd) (w 0x44101801d0022 0x76008801d00ce 0x72017c2cd03b5 0xc6c40c401d8d96))) (q (q (w 0x22e32d801080ef 0x84245860d0565 0x19b465682b10036 0x5a45f484488037) (w 0x1ffc04482d309a2 0x20ec00d818d0336 0x235c46688b50002 0x14442fb808b0636)) (q (w 0x238400188d90032 0x10a400884eb01a2 0x5fc64e87fe8003 0x48c06788b50db2) (w 0x23ec41d865b11ae 0xc46c85110002 0x10a400880d111c2 0xba46c74001803a))))) (q (q (q (q (w 0x22d4305828705ae 0x2384336831b05ca 0x196c3528039099a 0x34400185110bee) (w 0xa7200dcca10852 0x446a801b0f9a 0x4400e842901a2 0x1b2c40d40018d96)) (q (w 0x4214801b81a2 0x212000c011003a 0x4e414e8173058e 0x18d45fd8305175a) (w 0x344001809f0ad6 0x14442fb86990852 0x6008801d0002 0x1eb442b831d1169))) (q (q (w 0x234446c88d707de 0x196c365832f0006 0x1ebc4de401d8662 0x1c4405b80b90f6e) (w 0xd645cf822f0fd2 0x176421b822d112a 0x118404188d703c2 0x56408c8c25000e)) (q (w 0x145416b8205195a 0x2364198811703a6 0x238433688db0006 0xcbc45a801d065e) (w 0x1d42374021863a 0x24b430781e115fa 0x309400380831536 0xd841d489350232)))) (q (q (q (w 0x7428a800305ae 0xbba03ac3310042 0x1c04188c103c2 0x1f9408c8c250d92) (w 0x232c33683610cf6 0xcc418e802100ea 0x7600e85150006 0x861978c2311a9)) (q (w 0x841d48c231245 0x22fa010c331003a 0x7418e80211846 0x44000851513ca) (w 0xc1c00681888003 0x466d589d4801b 0xa34149401d8816 0x862a489811292))) (q (q (w 0x1d622884bb1bd9 0x2a1a044c4d30c95 0x336c4a986ab05a2 0x1c94490899706f6) (w 0x23246e280d50e62 0x448b882f11be 0xc4c5728e368117 0x237c48b84d70116)) (q (w 0x22e41780011212 0x47409e8225074d 0x23e0d4839d05aa 0x25e355836915d9) (w 0x255c35080d3127d 0x25f44eb8779127a 0x245c20084d711be 0x8042e040ab8002))))))) (q (q (q (q (q (q (w 0x1e0c32a87b10d92 0xdb44be8c710d86 0x37ac2c940b789ae 0x2dc42386f7012e) (w 0x1aac64183130bb6 0x10040558921132e 0x242449b88f71266 0x23241ce80f101d2)) (q (w 0x245c417808b01e6 0x2ae000851f11be 0xdac19e84ab0299 0xffc47689b31302) (w 0x25f44eb85450ef2 0xb5404440b789ae 0xb4305818f1016 0x135c417836d146e))) (q (q (w 0xb63558001122e 0xb4423808f049d 0x2fe405b89210d56 0x24ac11e85e1127a) (w 0x2ac2d8831313ee 0x3a407988c9073a 0x24dc47b89090116 0x237c4178001122e)) (q (w 0x20bc06a88c8805b 0x30fa044c001122e 0x1bdc38e887b12ae 0x93c1a88ddd12a6) (w 0xb4435580f3079e 0xc2416b8e45108e 0x22e4178001122e 0x245c045838301ad)))) (q (q (q (w 0xa5c00088c9105e 0x237c0448921132e 0x66c0294089805a 0x237c189808880a7) (w 0x2ea4133814e8117 0x1b7c37580651ac6 0x1c946d2805f0f52 0xb6c728836d0e46)) (q (w 0x113a02fc1e10326 0xa84236814913a6 0x17c1b68d15029e 0x1e643768193146e) (w 0xc7c3708c9d1362 0x255c4a087830d92 0x17e26b897d0ef2 0x32fc29181ed1311))) (q (q (w 0x2e0c49e856f0cda 0x60429e80a701fe 0x364c09d8225030a 0x17c4238b8117fa) (w 0x202c26882d50362 0x1f8c64e831f0576 0x1b8436489810f32 0x1e0c3bc89b113fe)) (q (w 0x23dc499808b12fa 0xe740168429126e 0x20bc2b888df0112 0x3382045c001122e) (w 0xdac24284650042 0x2acc3bc803b06b2 0x275c41588ed1366 0x19b42a284d712fa))))) (q (q (q (q (w 0x22c2d8839f127a 0x237c0008917126e 0x224179802d0852 0xb5413a880a8043) (w 0x49c370892b051e 0x28dc1b687830c16 0x245c26b86ab12fa 0x1f4201dc82f0002)) (q (w 0x24ac2f9842b1bba 0xf3c1278351024e 0x22e3558001122e 0x23c0748ae50241) (w 0x22c16a880b00ca 0x133401d884718be 0x135c1ce86ab0626 0x265c4178001122e))) (q (q (w 0xb404480211242 0xfe4705402191be 0xe6c1fc402d80a2 0x8636580208077) (w 0x1a7c1d8834107a5 0x1a7c28f8c868113 0x49c495408b89a6 0x13441698bfc811f)) (q (w 0x2de19580208157 0xe9408588691539 0x2ee52486848173 0x3167088a4d1c01) (w 0x12b421086c910b9 0x26cc5598d1f0f06 0x46c0d08d9b12fa 0x8408b88f709ae)))) (q (q (q (w 0xb5c336854506da 0x31438886f10e1a 0x448b893d016e 0x23b41ac893706d6) (w 0x31418a88c8818b 0x2d0a062c02111be 0x31446f80fd074a 0x23b41a8836d108e)) (q (w 0x1ee03d8dd6818b 0x2ba2062c6cb0189 0x26d2066c1e90c72 0x117a05fc197017e) (w 0x1e6414082af03c2 0x15dc54488af0582 0x19c43d240cf86c2 0x34e39a89dd162e))) (q (q (w 0x35e15189eb1a41 0x2da06cc13f02f1 0x2b40c140b78d96 0x10041fa40ad82a6) (w 0x36ac06c87d081fb 0xf3c1a881ca81b3 0x1b2417e84670706 0x13c40ff878f0e66)) (q (w 0x3fe26b82d71532 0x1a344998e070fe5 0x191c325861b0bc2 0x248426380b70c26) (w 0x341409b4105818a 0x1c74392870b13fe 0xe3c082892b14fe 0x3fc68f86e30cda)))))) (q (q (q (q (q (w 0x237c35583690a7a 0x391442381bb0d96 0x23dc49b84030042 0x448b84d70cfa) (w 0xb5c0628921016e 0x24cc1a786fc820f 0x186c2ea85e10462 0x414323864b05f2)) (q (w 0x2dc00089170c26 0x4160628921098e 0xaac08287ef1255 0x347c034866d020e) (w 0x1aac1b4853d01fe 0x211c0dd86cb11be 0x24dc20180211c8a 0x245c26b867d11ee))) (q (q (w 0x31449080b70002 0x5dc1e740ff85ae 0xda407f835101f2 0x6ec03a821f01b2) (w 0x1aac16b8e45108e 0x245c01086cb11be 0x3e606289210002 0x3fe08e83c71461)) (q (w 0x17542f087811255 0x189c32386490c16 0x448b84d7016e 0x138426e8cd8820b) (w 0x100426b84c11746 0xe0c63c824e820f 0x81439e80f5020e 0x3fc08289330bb6)))) (q (q (q (w 0x1bdc2bf85830906 0x6ec26b8403126e 0x391442386ab0042 0xb5c0628921016e) (w 0x202a07fc001122e 0x1d407c80d90122 0x1aac098812f01fe 0x3144908e45108e)) (q (w 0x8436588df05ae 0xf203ac001122e 0x2c7429b86f71b56 0x4ac03a403d8376) (w 0x1b2c46f86ab007a 0x39144238021127a 0xb5c06289211212 0xf600089171192))) (q (q (w 0x157c1d28c11012d 0x8f44fb892a80eb 0xb5c484873d1266 0x2dc00089171192) (w 0x3a403a4091807a 0x391442381bb0122 0x448b88c905ae 0xf401080c51242)) (q (w 0x24cc2ed80fc807b 0x31742528069056a 0x21ac190858f1016 0x311a03ac55f0d3e) (w 0xf41114091815a 0xc54013403d816e 0x222013c021007a 0x3674048403d8abe))))) (q (q (q (q (w 0x65463f408981be 0x1bec13c81f68123 0x139c2ce892b0be6 0xba464c872513fe) (w 0x36ac14184d7189a 0x24446f88730d56 0x245c01380b705ae 0x19b4423836d1016)) (q (w 0x401080c51242 0x33b43a24091927a 0x237c15a8195078a 0xdb404888c9062a) (w 0x211c4058021016e 0x360c1c186b08123 0x4043a68133077e 0x29e404488c90fca))) (q (q (w 0x1bdc15a83610752 0x2dc4398a8d11be 0x6ec0a384cd0a32 0x8401380c51242) (w 0x141c041808e8113 0x2dc0008917188e 0x83435588df06c2 0x24f440580891b56)) (q (w 0x248404884cd0a32 0x20e0108027018a 0x20c099841d1b05 0x1aac46f83a91192) (w 0x36ac141820d1b3a 0x146405b80010112 0x6ec266880b127a 0x9c06289210122)))) (q (q (q (w 0x11f46d540838042 0x146443981c90386 0x237a044c087099e 0x24f405b80890752) (w 0x3144908083004e 0x2cc2047c8c90042 0x75449583df0be6 0x237c3368a1f03c2)) (q (w 0x211c49e836d062a 0x20c013808f016e 0x23e01080c51242 0x4cc37b801d188d) (w 0x224111810103d6 0x21c2678519016e 0x248404181c5004e 0x9ac0478021018a))) (q (q (w 0x3144908021004e 0x209c19788d6803b 0x9e01b88228043 0x32a01bc44b148d) (w 0x20e365801d0002 0x202044c32d0039 0x20c040c8d501aa 0x164a047c01d0112)) (q (w 0x145c2668c1b1a5e 0x23646c788cf11a2 0x391441d801d0006 0x22404188b505ae) (w 0x22600e831b011e 0x22435286a70101 0x2063658083003a 0x2a5c49f8db10f0d)))))))) (q (q (q (q (q (q (w 0x25c43ca82d901da 0x196c021408989ae 0x196c0264043986e 0x136040801d0006) (w 0x204041801d0086 0x196c0af88d68087 0xc46c88b501e6 0x7402180d10106)) (q (w 0x275a021c6cb0102 0x23e041804d0802 0xd641b586bb0ee1 0x187447684650962) (w 0x2acc4d9819b0c3e 0x135c08d804f0cda 0xc000801911b2 0x34404185450d02))) (q (q (w 0x33a027c01d011e 0x2042a2804f033a 0x2edc044404f8106 0x20400e804d13ee) (w 0x834211404d8106 0x196c46b8039024e 0x17dc26686a50a2e 0x13406888d111aa)) (q (w 0x1a0400e80810006 0xe63658083009e 0x152c30e84050175 0x10a418b8066809b) (w 0x13e0218081003a 0x9c40fb807f0885 0x102c37d83f1059a 0x79c0f480070856)))) (q (q (q (w 0x20400180010762 0x7434c85f70086 0x1c3c478404389a2 0x235c2ec8595199e) (w 0x134408f80430c36 0x1ea464e831f0ffe 0x1dfc37086c9140a 0x25f441d87830ef2)) (q (w 0x233400c808100be 0x238434c88d10bee 0x13c06888d90072 0x66041801d0006) (w 0xf7c21f8a511afd 0x133432d88d70926 0x1a6400c88d50a2e 0x234447088d90bee))) (q (q (w 0xc000804f01a2 0xe01c801d0102 0x77200cc65b0039 0x1b2c00140398a7e) (w 0x7432d80208007 0xc4e040438006 0x9c00c882701ae 0xc00e80010662)) (q (w 0x74001833100ee 0x643e08020809f 0x13c013801d0126 0x636580010006) (w 0x66001801d0036 0x6600c83310039 0x24c08786cb0085 0x22d4001801d0032))))) (q (q (q (q (w 0xc00080d10692 0x10ba000c6cb003a 0x2941eb4003898e 0x44c438808c8033) (w 0x7603783d68037 0x84a010c00101cd 0x6dc1f340438002 0x29bc6da813f153e)) (q (w 0xbea027c1ad0516 0x4113405f92b6 0x195432b89ac80cf 0x1be20082050e7a) (w 0x1de0008325105d 0xf043a186510b3d 0x2060cb83670f4a 0x8fa015cb6d0055))) (q (q (w 0xca2041c001034e 0x392401540898c56 0x1d1c3a586b90f3a 0x1fc1eb402b833a) (w 0x1604324407380e6 0x86c14d8291196a 0x12ec28384131a7e 0x4108407f8c4e)) (q (w 0x23e00080da811b 0x91a048c00101c5 0x406040938002 0x2b600080fa812f) (w 0xbc205bc00104c1 0x417b40bb8002 0xa600080288183 0xc2062c00102e9)))) (q (q (q (w 0x413140318002 0x33e00080dc8197 0x15a06ac00101c1 0x40a840578002) (w 0x7e000801e81af 0xd206cc00102c9 0x417a40358002 0x376000832481b7)) (q (w 0x7ca06fc00104a1 0x421240e18002 0x106000804081c7 0x26a073c0010619) (w 0x4002409b8002 0x4cc061801c8003 0x81402f400581aa 0x1341c58106803b))) (q (q (w 0x3dc26b82050cda 0x1362ed806f01ea 0x211c02fc19118fd 0x17042468a4080df) (w 0x2d72061c64d1a3a 0xd7c00886f70c4e 0x24cc405853d09a6 0x30dc56487d707fa)) (q (w 0x2424037827701e6 0x45c49b89170a3e 0x1bdc6a340118716 0x3d634f8383057e) (w 0x134c1bb801f06b9 0x1f422a401f8d56 0x1b9c09b8c5280fb 0x113c16e8357068e)))))) (q (q (q (q (w 0x8441740f793ba 0x7bc04881bc81f3 0x360d9800c8123 0x1de43cb83790af9) (w 0x2f7c65c40fb8dae 0x33420740fd80ca 0x4fc1fc40cd8762 0x44405280710306)) (q (w 0x3542474071834e 0x3fe28981030182 0x31c105808f0031 0x6b404384d509a2) (w 0xf0c57582a71016 0x40c28988c90716 0xff40198ad08033 0x1d0c4ad801d1456))) (q (q (w 0x124449982050032 0x10a449088c90716 0x211a00cc82f01ba 0xce0c6819701fe) (w 0x642ec84911265 0x20bc019892b01ba 0x355a00cc0431242 0x2d32019c7990c9e)) (q (w 0x250a047caeb107a 0x153400a89b100b2 0xf0c0ff83d70e8a 0x13c5fb8337014a) (w 0x151c39a844f06ae 0xe8c0128af70a7a 0x24dc0a280c100f6 0x202c081838b1392)))) (q (q (q (w 0x232449583e5011e 0x560218681105e 0xce53680330aed 0xe2c00a83cb108d) (w 0x293a00ac0771192 0x78c32b84db1a22 0x258412f84e1171a 0xe2c53887eb1362)) (q (w 0x7e202cc66d07ca 0x2540ae8b5f027a 0x29c052809707ae 0x1b5402c853d009e) (w 0x40c03d80050cda 0x65c42380c101aa 0x23c4058015031a 0x24dc464814500ee))) (w 0x24ac1f2882f0d02 0x158086 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1148538312040022161),(1,15101280465),(2,65287897924442826694869137),(3,14631420108),(5,1013430876867469472),(6,569520428339838402617437986857),(7,1148541614467653789),(8,5030594719408203305267658087538713),(9,77380403053824954267607197),(10,41210429062821163065479081131116077080),(12,5030592243830393375697215043411992),(13,557140121031371559899413872797),(14,124825428261887042562482217),(15,1013431974902612113),(16,249),(17,1117016417076060224),(18,454916893846347808),(19,14362001432),(20,1026874047126118425),(21,53337849459362020820056247190497452057),(22,74961444497329386017726473),(23,8191178624776166097041),(24,7231862353554092130437),(25,38387121451968211427246112),(26,2039848),(27,257511174986999934456613183496),(28,436899197472964640),(29,9150566931600166232104),(30,140202833535133),(31,1040450275608486041),(32,12281454625),(33,229),(34,9150598488687287804054),(35,69521425946093487897444506),(36,767554863178799545422083964932),(37,7674683292164526555269),(38,314468810313127509985793073193),(41,10330613544186575724551),(42,10330568516987066195975),(43,12953559197),(45,1261025489527644165),(47,74959156884874972923093021),(51,1581239),(54,14056905430107952029764),(55,9150287705673214468151),(56,8191322728968320245800),(57,110510717673609),(58,347129224891313467926438984385975326007337),(59,16643325976),(60,110510717607976),(61,1116976830026489993),(62,1013396237553016872),(63,4706091024355569130601872392134697),(64,3578961118363983855645),(65,1148532264726044808),(66,70125113921494776686878760),(68,17181958351),(69,77078171598920747150672017),(70,846764701413171340),(72,999917878961709201),(73,165),(75,12685000861),(77,1148522918877257861),(79,140754602877100),(80,7674624745370176069774),(81,1585320401457127453),(85,9150490370406500933672),(86,12953559214),(87,12953575596),(88,1035927981061619753),(89,574474001664461020513143545988),(91,1499289),(92,1148554259925115073),(93,16644579382),(94,572010484829003831),(95,3579091736498079801373),(96,14429692051),(97,487305287266716348077906380192577061503014),(98,140199612096657),(101,881501563393400308432514646020),(102,1148554258448720055),(103,10537312403),(104,16711688264),(105,144295842289536806560234485349711916400669),(106,10537345173),(107,9408839364680615092369),(108,8117414157133615865989),(109,1581209),(110,1253416),(111,1581096),(112,11074052136),(113,990895282853224595),(114,1824144770491006980),(115,1499176),(117,1002816060207492161224199684100),(122,77078171598920744264990783),(123,38093843211323486044661369510515355852739430416412),(124,1245208),(125,15200594551628720504857),(126,31434469602905265436565521),(134,11437445230550092996630),(138,14942785995908504469570),(141,69825498636320),(148,981902929958609095),(160,4095636594410358407207),(161,999920078253678749),(162,1491011),(165,10331293683938851291161),(170,67103057689934427164221585),(179,38386973747395288766013469),(181,999917328266731670),(182,571992890965196832),(189,7708187255892936298190171066081309),(190,15101288605),(197,4501460453284643151904),(200,1116978479695929377),(218,12819292332),(230,14130777953351474946080),(231,1148541614467260561),(232,8301940153461960220805),(235,9408875425917187055816),(237,8191178622027387027601),(250,32987496554508),(252,12483698833),(254,140202229817476),(259,871612556682229075378530680857),(263,1148541614803321047),(266,262474421489161483201370275844),(267,38387896201692564689485856),(268,22817759300),(270,1035923583015108649),(272,1035927981531652230),(276,11601851323299759088776049118920699274773550858265),(281,110513871790215),(282,1148541614467506348),(283,11208302632),(284,1153027620231151773),(285,968384434159108228),(288,1116998272919207977),(290,38387896273750158727315488),(292,17614096561584327188257083269163991089),(293,38085074311363111413989420),(297,3416124),(300,13134550210374361554989),(309,140202833682585),(310,9445804950009255952588),(315,314468809722755134034704408601),(319,6288240255592839508152576035201046),(326,210015244501039),(350,9372022476213056839720),(355,11879686184),(361,11879456808),(369,292768063391211537),(388,15638011944),(392,8458027278539772777923995492532268),(401,767575114309623100191906381828),(411,1842030526073380910),(412,1000352270494106844473350889489),(416,1153045214564819101),(418,71637267464309880411791496),(429,25501851677),(436,9445746397714998370461),(442,1148541614467506329),(446,65139433208091310841994807934703960110),(454,549494685379960905),(457,391848905400360985),(458,23958691913),(459,119687567288493311217205314),(465,572010485298741280),(471,391829112177737745),(474,1013431426018943109),(476,17114521793),(478,104465886920851),(486,871612556682229075378530656281),(488,11806353092076256960529),(490,14351864157159685283844),(491,9798992004),(493,454916893577576465),(497,13134550210374361784393),(515,108202698242201285713911815),(518,12027736546106405347334),(524,983027757818548724374880436228),(534,38387896246749454301323311),(536,33551455035463848864268334),(540,140203236532439),(547,15638257704),(550,140203705983071),(551,15053020595190753755202),(553,8301741978034784763944),(556,4665424676533369262663500282511401),(558,3137618),(568,12986944724889436946449),(572,119860794851473),(575,15906668685),(580,886471457437845056170932953120),(587,981897979001708685),(601,262472305868950137102397882384),(604,7637857366808617689224),(623,4501446954581060010003),(634,255044968012293734397450125334),(635,123709488177287),(637,2576128491667288936085707815362606),(691,572010484828921881),(706,9445881507353825190033),(725,1153061708984205414),(753,140200686092433),(785,1648386740299874350),(792,1148545463832142025),(816,77379554490088964775714969),(817,486444290596741180),(825,25502113852),(828,14020966714974589665325),(860,3449113),(861,1751958533056086060),(862,1823994134176776196),(863,123622995561076170835623961),(864,1950106471098482713),(873,24483625863555102978187268),(880,3547417),(891,1117016417478754461),(899,3547433),(900,1769972931565568044),(902,1783483730447679532),(904,1819512527466643500),(907,32038674262801896899411984),(921,3547447),(922,14942340130748496445506),(934,3547457),(935,3252551),(936,486442091439161376),(939,3252585),(944,3481929),(949,14610298737421724516418),(950,13245230645675735433224),(953,140754602934447),(955,4685968444562810036279),(968,31133566403654604560670725),(974,3514721),(992,463926292795433001),(996,8301958157414907936913),(1001,436896996973273113),(1003,4685896380920317272089),(1038,4685909895567288541209),(1045,6308945942),(1046,15237433991081979469849),(1049,13208364209366676987945),(1069,14314894102872073764880),(1071,22817726532),(1075,3837377678728076271624),(1076,140204377366732),(1091,37385543032854),(1104,37385543032840),(1111,3579091724402780667936),(1116,31435650338658765123092488),(1123,1261030437330010117),(1138,549494685379928124),(1141,7563957791726800871560),(1145,11806353092076257116189),(1181,1441187618107924505),(1188,210015244501054),(1189,188022797295638),(1190,27985223757),(1192,15385071003414905258044),(1196,15237402456538739040278),(1197,3383607),(1200,3416445),(1205,14647012062339038109700),(1214,2785367),(1216,3383679),(1220,314470321470415540720478142508),(1221,3579091736498884837398),(1224,119303454654488),(1231,9408695258289840373905),(1232,311992929939422362203222278210),(1237,1441256895997812796),(1240,3416405),(1242,3579091736498885148704),(1244,31133566412661804285370376),(1252,572010485097414688),(1255,19647332212727234408218646),(1262,262470492037476332793191841836),(1266,140202229817497),(1272,119307279974472),(1274,140202162446502),(1278,1585320400316006417),(1279,3514709),(1281,123709488152729),(1282,3383655),(1302,122060219670551),(1314,3449175),(1315,1441187617638162449),(1331,11806488200064608370720),(1338,3210048754887929675801),(1340,25502408764),(1350,68010268698597898839072796),(1361,1044962114592628775),(1366,186923755389001),(1373,27984953404),(1380,2398355975300804952081),(1386,18858262596),(1393,45082124427286),(1396,140203706245310),(1403,571992890830938144),(1411,3579028674008131698720),(1416,11806353092076122742801),(1419,14905446628856175190060),(1424,369312763308326920),(1439,96717644530288697423372305),(1444,70126110225837986101665990),(1446,99135754568056224505733137),(1457,210015244632126),(1461,1396149973036507155),(1470,14094708658021262041135),(1471,8302034753246343667857),(1475,3137817),(1478,25501900859),(1481,1720444884831576111),(1482,1441187617906565137),(1488,486424497105379345),(1490,8191327264457543311495),(1493,9408902454111484059824),(1494,122060287959187),(1497,1261030437799796741),(1505,118210252169382),(1508,140203236450505),(1512,1441221704109482016),(1515,2576128491667288936085707345477676),(1516,140203236507838),(1522,571992890495336477),(1523,140754602934479),(1527,936844940499099788),(1534,74961075566961964667256977),(1535,871608923411475773052359835680),(1536,8191210155471317213326),(1537,886461786031288140784654999584),(1540,11437445232199360462895),(1545,140203236335814),(1546,22817841157),(1562,22817841225),(1568,436899197472735254),(1570,9445746397715669524640),(1572,12617964804669589348377),(1575,8302034751047790600349),(1577,11437553318590417354774),(1579,436886549196644374),(1580,1585320400517308441),(1581,436889300391632913),(1582,140203236532443),(1587,8302034753247350726816),(1598,17114652897),(1602,31435650307130816536387592),(1604,70126220946839223790018693),(1611,8302034753246813757597),(1613,2924897),(1617,1000352269719158940293994381341),(1619,8781650092015966797969),(1620,99135754568063921825587268),(1646,17114603703),(1656,53332622893088),(1660,454903696686522376),(1662,25502253107),(1673,25502253147),(1676,14905541226988472623148),(1679,14647106643980540108804),(1680,186923755429961),(1684,186923755389005),(1686,1711434935388610605),(1689,14093884496544365289527),(1690,70126110248360382553465030),(1693,348491517900018685580860841230456612692120),(1708,4685864851325416120375),(1731,229254953058381),(1737,136351724003460),(1740,1116978478018347073),(1752,3416151),(1758,9150485837117039239190),(1761,15638257736),(1778,125358017388685),(1789,14905446628856040898589),(1790,454899299512557600),(1791,8191345273908451582099),(1797,1117002668414541833),(1799,123709488177345),(1801,31435871731111196889522201),(1803,11806208971389616332832),(1807,1585320400517603353),(1813,194065949990917),(1821,3726634156192776396825),(1828,1585320400316342304),(1835,1013430327178879126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x24ac00a85dd01b9 0x644848043105e 0x65c1ed40159242 0x6741c583a28033) (w 0x190415e864a809f 0x104411d803108fe 0x5ac28184150876 0x1e418480930a12)) (q (w 0x16606086810086 0x2c1c3cc82ad0621 0x273a047c19d1c3e 0x9244ee82450512) (w 0x164074808f095a 0x19b457b836506ae 0xe2c0ce89c90d5a 0x202c02785470a7a))) (q (q (w 0x1a0448480c10156 0x51446489371256 0x202a027c0431242 0x2e1c5c9403b8076) (w 0x2f4422789dd0d7e 0xf0c12d866d004a 0x6741c5802b0782 0x24dc0a280330a8e)) (q (w 0x23241c5819d1392 0x248402780431256 0x1af471589fc8057 0x6741aa8dfb13ba) (w 0x67411481668067 0x315a027c38b103a 0xcc4ee80ef07d6 0xf32019c36306aa)))) (q (q (q (w 0x1d2c4d886b90f3a 0x216a02cc7450e8e 0xf0c5be86bb0066 0x13c1aa836300b2) (w 0x3ec4ad898116d6 0xac423881d0a8e 0x54014819d1392 0x24dc49589210716)) (q (w 0x237c02181451192 0xae05b882e802b 0x2484015802901cd 0x5648b8043002a) (w 0xce1f18c9b1c91 0x20bc490802901bd 0x84021801501b6 0x13e021892a802b))) (q (q (w 0x2322047c1cd0519 0x20bc05e8093816e 0x67408d4095802a 0x8400a88df012a) (w 0x29606d882e812b 0x5405285670175 0x844908021012a 0x10c010892a802b)) (q (w 0x2d2420883b4812b 0x304627800b07ae 0x13dc266850b0356 0x2962f3800b8086) (w 0x1a053c3090015 0x24cc01f86f718ce 0x14440582b51372 0x395c0608133000a))))) (q (q (q (q (w 0x1564010850f01aa 0x280c1fe8103035e 0xad4048880a800b 0x1564002884717ca) (w 0x25400a850f0042 0x84049400581ba 0x1601380f9000a 0x3e406d802111bd)) (q (w 0x1c41eb4005800a 0xad4533402780fa 0x1564053403f8332 0x179c64480b280a3) (w 0x1ba038c4cd0a16 0x14608b801500a2 0x202c4ad8743007d 0x8140e880e90602))) (q (q (w 0xf5c622863f008a 0x6ac0058c4f1266 0x156427b80a50182 0x45c1c5806f00a2) (w 0x8c00a84cd0a16 0x382c4504023802a 0x9a01fc90907ca 0xfa013c0c10ab2)) (q (w 0x54013880b0332 0x1408b806f0046 0x19e413f403f812a 0x1d3439986e112c2) (w 0x902022c7f30fd6 0xfc08b82f3076e 0x1ac450403f800a 0x1f6484805187ca)))) (q (q (q (w 0x1d840908a2d0865 0x30d43c1877f0dc2 0x37c035855907ca 0x8c484803f11be) (w 0x840028095002a 0x1564285801a8047 0x54073807d0356 0x232405d88df0082)) (q (w 0x202c038800c8037 0x1d343708a470296 0xe0c3f28bc301ce 0x211c1b3816d14f2) (w 0x2ec46f80410036 0x8400a85591192 0x3604a80050046 0x4c00dc5dd1211))) (q (q (w 0x24ca009c6ab01be 0x183433b402380e2 0x382c0cc88a0807f 0x17741f280271016) (w 0x237c2ac800b1212 0x25400280150026 0x17a005c00d0baa 0x4e4648847022e)) (q (w 0x6e707801b01bd 0x1b842ec80230295 0x4c33d87e501ce 0x6c46f819106ce) (w 0x45c00a800b108e 0x3404a866d000a 0x8448b40058042 0xb740a04005800a)))))) (q (q (q (q (q (w 0x2604629830116c6 0x2d8a005c38b12b6 0x26044ac83011546 0x16ec5b1400d92b6) (w 0x256c4c089590602 0x1c6419c82b68027 0x34a427d8735077e 0x1d0c3ed87791a5a)) (q (w 0x3cc04a842d0026 0x152c26b866d0716 0x6e00287d70a92 0x8dc322847f08a5) (w 0x202c2e784d305a6 0x299c53a819907fa 0x186c2188b930512 0x15242a5806f16c6))) (q (q (w 0x1f6c01f87430fae 0x6c4998447001a 0x3cc1c5893711ee 0x37c46f80e71192) (w 0x1403b81170cda 0x8e0218095002a 0x31241048d210819 0x1ccc522830101ee)) (q (w 0x8c3f987eb0fda 0x34b401f876b0e9e 0x111c00687db0ef2 0x152c2a4801b1266) (w 0x24dc26b83930fae 0x19b41c580f311ee 0x37c46f8005012a 0x6e03b80e71192)))) (q (q (q (w 0x8e2db85b514e9 0x1fcc5eb87330219 0xfc0118d330eee 0x165400987db1a5a) (w 0x254336838b01e6 0x8e00287d709ae 0x1dac3ab8d210bbd 0x343ed8779007e)) (q (w 0x152c2a480231266 0x19b400d85d50fae 0x232446f80f30716 0x1404a80e701be) (w 0x3647b893700ee 0x2ba00dc0df11bd 0x8e00f83830646 0x2622013cdc300fd))) (q (q (w 0x19b401f8d2d171a 0x742768012807f 0x24cc2ec803f0fb6 0x152454686f7004e) (w 0x2543448d330a7a 0x237c1c5866d11ee 0x34464882f01b6 0x24242668847000a)) (q (w 0x1426b845d002a 0x8c40318d1e8027 0x1e0c3bc87070016 0x90c15481ff155a) (w 0x34cc2a4876b0862 0x35642ee838b0d12 0x25426b866d071a 0x36c46f8013009a))))) (q (q (q (q (w 0x3441789371192 0x3482005c8f7000a 0x4c00587eb1362 0x1102005c005012a) (w 0x14bc2f380471bca 0x11f423f853b0c8a 0x21c5bf80c90972 0x6bc2b889091322)) (q (w 0x239402184d3105e 0x1a24699853d0c36 0xad43ed880b1302 0xd9c5f28a79054e) (w 0xe2c26b800b028e 0x19b427580151192 0x237c002800d012a 0x20bc05b882f01b6))) (q (q (w 0x4ec3e48dfe8017 0x4e37b8bfd019e 0x4f40b18143092d 0x4c16181f9012e) (w 0x14f430d8ca70dee 0x1f5c1fe8d331016 0x9dc26680451592 0x19b403781ab0022)) (q (w 0x3427580150716 0x23240798117126e 0x8e2008c0050016 0x1ccc0248257015e) (w 0x252c36b878f118e 0x1aac0798937105a 0x852009c057002a 0x1cac4d88d87182a)))) (q (q (q (w 0x384c10284df0602 0x135c07985950bb2 0x179c313826c803b 0xda437b801d1266) (w 0x4c29e8549192e 0x2c49b800d000a 0x237c33686ab1192 0x5426680950022)) (q (w 0x1aac11c40138086 0x38ec484401d80ae 0x25400e83830026 0x4446f88c9001a) (w 0x4e0058005002a 0x202c29e88c70045 0xebc41587330dc2 0x4c423897d0f06))) (q (q (w 0x2324079801111be 0x24dc0068005002a 0x15420c40118016 0x1b84522870d1766) (w 0x85c3f987ed06ae 0x4e336808f1292 0x38c6c9802f17f9 0xeb40aa402381b2)) (q (w 0x12c6c94027812e 0x2840da81db1802 0x9c01186f70152 0xb8c40580130a7a) (w 0x6ac02088f7126e 0x19c46f84d71b32 0x2eca011c015099a 0x3b435e83ed15aa))))))) (q (q (q (q (q (q (w 0x346457184d701e2 0x14336818b09ae 0x12cc4334027812a 0x24242ee806b071a) (w 0x4c011854b0a92 0x19b40c5802705c6 0x19c46f804109ae 0x24dc47b800b0022)) (q (w 0x25400a8571001a 0x1da002c021000a 0x141be400b806a 0x1c240728407001b) (w 0x26c44b08b8d0e22 0x462ca89b1182a 0x4e1ab83850781 0x1c243cc84890019))) (q (q (w 0x4c2ca8c030022 0x274018400d833a 0x110c11d812901c2 0x2684291821907be) (w 0x15dc70f84a50952 0x1edc4d8894d0f3a 0x1403c819d0f62 0x365ca800c8023)) (q (w 0x26c435c879d040d 0x343a287470e96 0x344a006c429033a 0x26c44d082190b42) (w 0x56002894d12c2 0x52011c389167d 0x562bb8e1f0952 0x25ac02986e10f42)))) (q (q (q (w 0x1c444d88c1501ca 0x67400980230e1a 0x25ac0294027972a 0x9c36c805b01d6) (w 0x4c01187110e1a 0x52011c19d172a 0x8c3a2874b0f3a 0x2ac4058011001a)) (q (w 0x24dc0a283090182 0x1dc464819d122e 0x3c490400d809e 0x1448b893d001a) (w 0x5c24386d2801b 0x31642bb825d016a 0x1b643cc893b024a 0x24dc12981f500b2))) (q (q (w 0x211c1b381170322 0xb1c11080848023 0x2eb404f87730476 0x13341078d35082e) (w 0x142c2ab83090d3e 0x3400889210086 0x1dc02785b10852 0x360028917127a)) (q (w 0xb445c84af0075 0xf940eb89090182 0x24f408b85b10a42 0x13c48485d7122e) (w 0x1dc006819d0ae2 0x12244d04015800a 0x25843ce86730146 0x1d0c3a2874b140a))))) (q (q (q (q (w 0x1c5a00bc00506ce 0xe2400c839504b2 0x5c479893b0026 0xcc00a884706ce) (w 0x1dc2ca8145033a 0x24242eb88c9126e 0x1a00ac04f001a 0x155c0be83410112)) (q (w 0x248449e89170d3e 0x1bca00ac005002a 0x18444380cb07aa 0x540c88cf9072a) (w 0x3448485d707ca 0x51403b81171192 0x2fa006c04f0b2a 0x13d200ac543080a))) (q (q (w 0x1b200bc5430952 0x18343a8867f08c6 0x3cc0ce8ae28033 0x23243e9800c8047) (w 0xc2469d40278016 0x14021893d0d3e 0x9c490855f0356 0x24f42758393108e)) (q (w 0x34464800b022e 0x3cc0278dbd000a 0x39c00688c90016 0xf141c48716801b) (w 0x9e1b388f30026 0x7f45ec809b0a05 0x45c5e485210ad6 0x3449984390016)))) (q (q (q (w 0xb6002893d122e 0x7d41e2825d004d 0x441b3805918b6 0x24840ce802d108e) (w 0x232449589370872 0x245c49e800d1266 0x9e02180050016 0x232401387d30015)) (q (w 0x3463e89328017 0x140058921127a 0x24f2005c02101ce 0x2c00d400d800a) (w 0x3024061400b8042 0x2c0028651040a 0xe240ff80808037 0x11c44ee40278016))) (q (q (w 0x18341ad867b0cde 0x1d2c5d089610f3a 0xd9c52382b50e8a 0xb600581971bfa) (w 0xbe26880730105 0x31404188eb08f1 0x385c0054031834e 0x10c01489208067)) (q (w 0x279441740298016 0x245c41789f1001a 0x25343d840358052 0x5c31189dd1066) (w 0x5e002800b1882 0x5c68f83ed0f21 0x4c19b870d0f8e 0x67c5888dfd0066)))))) (q (q (q (q (q (w 0x134404140178016 0x36c43a2403b810e 0x38a00bc017007f 0x1a022c08d08fa) (w 0x2c5c5748631022a 0xfc1e140478706 0x33c429f8543008e 0x5c49986250bce)) (q (w 0x202c15a819f1bfa 0x23dc49589370076 0x5e021800b105e 0x9c00a801901a5) (w 0x65c1b380391bfa 0xd145d540158016 0x22ba00cc04309a2 0x6415381f9089a))) (q (q (w 0x5449986250033 0xb44058087035a 0x211c0cb8367004e 0x24ac47b8937002e) (w 0x237c4848043105e 0x344648921006a 0x78c02e822a802b 0x1e8468f82f90e0e)) (q (w 0x1a5c29e85771316 0xcc00983830e1a 0x189447b893707a2 0x202c0cf8dfd056a) (w 0x2c49584d70076 0x11c17e40138086 0x150c1cb8cfd1a3e 0x15dc2d083ed0a7e)))) (q (q (q (w 0x25844a6879d10be 0x1d143a5895b1362 0x67c6fe80130e86 0x23dc49b803b1016) (w 0x176449986250baa 0x4e021800b1256 0x202c04381ad0031 0x65c1b38027005a)) (q (w 0x24cc3128013108e 0x24dc41780150bb2 0x237c484892b11ee 0x344648921006a) (w 0x135c01180430016 0x232449088df006a 0x2c0348c848027 0x403d8030802b))) (q (q (w 0x67c00a400181aa 0x237c06080011016 0x20bc49585dd07ca 0x560058043001a) (w 0x1cd433784d911c9 0x1d743cc8ca317fe 0xd9c0128abb0e8a 0x237c00a8847032e)) (q (w 0xf9446488f7126e 0x10c005892b0bba 0x4c4908029122e 0x1145f78096802b) (w 0x21a426580178132 0x60d6800101ae 0x4417819d0d81 0x2d34405817b108e))))) (q (q (q (q (w 0x1d843cc87e31952 0x1dfc4d889ff0e9a 0x177400a885f0f06 0x237c464801307ca) (w 0x34490892b11ee 0xaa000c0430016 0x300a009c0010052 0xd5c12582850eda)) (q (w 0x19415a8b1107a2 0x56002800b1bfa 0xef409d810908b1 0xec401781a70012) (w 0xfc00a40098016 0x24dc49980091016 0x10405b882f05e6 0x3f2004c0431256))) (q (q (w 0xf441ab824b050a 0x1400582b51622 0xbc0d38016802b 0x202c01f8014802f) (w 0x2ba43188007002e 0x24dc00486250bce 0x2dc4178dfd05e6 0xec4066892b0082)) (q (w 0x26d2003c0430016 0x2f64609853d07fa 0x1c2ec893309ae 0x20bc00880410762) (w 0x24ac4908001016e 0x3446f89090026 0x20ba003c0430016 0x1e0c37080b70296)))) (q (q (q (w 0x4020801310be 0x24ac1f2842911be 0x6021800b000e 0x202c03282b5006d) (w 0x814135882f0b0a 0x2f2442389330bb2 0x142c495800f0d3e 0x237c46480430016)) (q (w 0x1e00689090002 0x8d4126821d13e9 0x342ab8ba500e2 0x1c00580010a16) (w 0x35c01740079212 0x2b2440581bf0abe 0x3cc1c9884701ea 0x245c484826b105e))) (q (q (w 0x1c66e800b1192 0x1e00688df0002 0x6ec33080030b21 0x1a7c2ab82410a1e) (w 0x26005800d0002 0x19ec306801b0b55 0x28144b089510ce6 0x24dc3a1874512b6)) (q (w 0x3e021892b11ee 0x73c417819100a1 0xd9c0078a471016 0x237c4648009108e) (w 0x24ac00385dd07ca 0x34000869f0aae 0x20ba004c0430016 0x24020837500a2)))))))) (q (q (q (q (w 0x4495800711be 0x26021800b001a 0x157c03a8be70ded 0x2448b88df0376) (w 0x3434f88c9000e 0x202a007c00b0002 0x3d40798ac90116 0x446f800f105e)) (q (w 0x1c00489170852 0xf4005800d1192 0x1a42007c00d0002 0x1a7c00186471356) (w 0x24cc3a28c5d0c4a 0x198c3e08abb0c16 0x135c007884706ce 0x1c1f28009122e))) (q (q (w 0x4006892b11be 0x2c82000c0430016 0x3cc26b80650336 0x8400040038016) (w 0xa2003c0db0003 0x34441789171c1e 0x2600380010852 0xb54058899f0159)) (q (w 0x202c11983a50bc6 0x24f42d882f30006 0x10a4068882f0012 0x1c002800b0002) (w 0x24f41d2801c8007 0x10a406880031242 0x202a007c0050002 0xebc2af83a5003e)))) (q (q (w 0xc490800f108e 0x20bc49e800901e6 0x14000842901a2 0x34449e4003800e) (w 0x1600080050852 0xc00280b91265 0xe000842901a2 0x32002c00701f1)) (q (w 0x245a003c0010772 0x13c48480071c76 0x8400580050006 0xc05d80008007) (w 0x42 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h15 h28 h42 h44 h46 h58 h59 h62 h64 h79 h92 h120 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,Z1773,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z181,Z4018,Z181,Z181⟩,(R u21 Z1131 21),Z1957,Z3211⟩,⟨⟨(R u79 Z544 79),Z4105,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1366 u28 28) u59 59),(R Z2218 u105 105),Z3510⟩,⟨(R u79 Z771 79),(R Z1551 u126 126),Z2464,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3928,(R u65 Z63 65),(R u65 Z63 65)⟩,Z988,Z1813,(R Z2829 u56 56)⟩,⟨⟨(R Z296 u69 69),Z4037,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R u120 Z3299 120)⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R Z4138 u60 60),(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,(R u92 Z1432 92),(R Z2275 u106 106),Z3566⟩,⟨(R Z798 u15 15),(R u79 Z1587 79),Z2553,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3951,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,Z1866,(R u120 Z2906 120)⟩,⟨⟨Z400,Z4057,Z400,Z400⟩,(R u120 Z1217 120),Z2048,Z3328⟩,⟨Z651,(R u21 Z1456 21),Z2385,Z3613⟩,⟨Z819,(R (R Z1629 u28 28) u64 64),(R Z2618 u59 59),Z3816⟩⟩,⟨⟨⟨Z156,Z3994,Z156,Z156⟩,(R u21 Z1081 21),Z1905,(R u122 Z3090 122)⟩,⟨⟨Z497,Z4078,Z497,Z497⟩,Z1288,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3439⟩,⟨Z720,(R u62 Z1513 62),Z2420,Z3656⟩,⟨Z898,(R u42 Z1723 42),(R u120 Z2674 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3911,(R u65 Z25 65),(R u65 Z25 65)⟩,Z953,Z1785,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z186,Z4022,Z186,Z186⟩,(R u21 Z1142 21),(R u37 Z1961 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z550 79),(R Z4111 u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),Z3517⟩,⟨(R u79 Z775 79),Z1558,Z2482,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3933,(R u65 Z67 65),(R u65 Z67 65)⟩,Z996,Z1818,(R u120 Z2839 120)⟩,⟨⟨(R u79 Z335 79),Z4042,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1187,Z2020,Z3309⟩,⟨⟨(R u92 Z599 92),Z4143,(R u92 Z599 92),(R u92 Z599 92)⟩,(R u92 Z1436 92),(R u37 Z2291 37),Z3572⟩,⟨(R u79 Z806 79),Z1592,(R Z2563 u58 58),Z3780⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3960,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1052 21),Z1870,(R u120 Z2910 120)⟩,⟨⟨Z405,(R Z4062 u60 60),Z405,Z405⟩,Z1222,Z2052,Z3339⟩,⟨(R (R Z694 u10 10) u46 46),(R u85 Z1475 85),Z2394,Z3617⟩,⟨Z823,(R u92 Z1638 92),Z2639,Z3830⟩⟩,⟨⟨⟨Z160,Z4000,Z160,Z160⟩,(R u85 Z1103 85),(R u37 Z1911 37),(R u92 Z3097 92)⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u46 46) u58 58),Z3454⟩,⟨(R u79 Z753 79),Z1517,(R u79 Z2426 79),Z3663⟩,⟨Z904,Z1728,(R u120 Z2680 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,Z969,Z1796,(R Z2776 u56 56)⟩,⟨⟨Z262,Z4027,Z262,Z262⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u79 Z556 79),Z4126,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u92 Z1424 92),Z2257,Z3524⟩,⟨Z789,Z1571,Z2486,Z3752⟩⟩,⟨⟨⟨Z87,Z3939,Z87,Z87⟩,(R Z1014 u28 28),(R Z1839 u44 44),Z2849⟩,⟨⟨(R Z349 u69 69),(R Z4047 u60 60),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1194,(R Z2034 u56 56),Z3318⟩,⟨⟨(R u92 Z611 92),Z4149,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u92 Z1440 92),(R u101 Z2317 101),Z3578⟩,⟨(R u79 Z811 79),(R u79 Z1598 79),Z2594,Z3786⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,(R u85 Z1066 85),(R u101 Z1889 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z434 65),Z4067,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1226 120),(R u120 Z2056 120),Z3375⟩,⟨Z701,Z1500,Z2411,Z3632⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,(R (R Z2644 u113 113) u123 123),Z3841⟩⟩,⟨⟨⟨Z173,Z4004,Z173,Z173⟩,(R u85 Z1108 85),(R u101 Z1933 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z521,Z4088,Z521,Z521⟩,(R u122 (R u92 Z1329 92) 122),(R (R Z2193 u44 44) u59 59),Z3473⟩,⟨(R u79 Z763 79),Z1527,Z2435,Z3689⟩,⟨Z922,Z1750,(R u120 Z2684 120),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3924,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,Z1801,(R Z2804 u126 126)⟩,⟨⟨Z288,Z4033,Z288,Z288⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R u120 Z3295 120)⟩,⟨⟨Z570,Z4132,Z570,Z570⟩,(R u92 Z1428 92),Z2267,Z3550⟩,⟨Z794,(R u79 Z1582 79),Z2541,Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3945,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1029 92),Z1846,(R u120 Z2893 120)⟩,⟨⟨Z372,Z4052,Z372,Z372⟩,(R Z1206 u56 56),Z2044,Z3322⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4157 u60 60),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u92 Z1445 92),(R (R Z2376 u106 106) u126 126),Z3598⟩,⟨Z815,Z1608,Z2604,Z3792⟩⟩,⟨⟨⟨Z151,Z3988,Z151,Z151⟩,(R u21 Z1077 21),(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z486,Z4072,Z486,Z486⟩,(R u57 Z1242 57),(R u57 (R u42 Z2070 42) 57),Z3433⟩,⟨Z716,(R u62 Z1507 62),(R u79 Z2415 79),Z3651⟩,⟨Z883,(R u37 (R u1 Z1678 1) 37),Z2651,Z3868⟩⟩,⟨⟨⟨Z177,(R Z4012 u60 60),Z177,Z177⟩,(R u85 Z1112 85),(R u101 Z1938 101),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨(R Z538 u15 15),(R Z4098 u60 60),(R Z538 u15 15),(R Z538 u15 15)⟩,Z1358,Z2203,Z3500⟩,⟨(R u79 Z767 79),Z1538,(R (R Z2459 u46 46) u64 64),Z3707⟩,⟨Z932,(R Z1762 u106 106),(R u120 Z2691 120),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3908,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,Z1774,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z182,Z4019,Z182,Z182⟩,(R u21 Z1133 21),Z1958,Z3231⟩,⟨⟨(R u79 Z545 79),Z4106,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u92 Z1372 92),(R (R Z2219 u105 105) u123 123),Z3512⟩,⟨(R u79 Z772 79),Z1553,Z2472,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,Z1814,(R Z2830 u56 56)⟩,⟨⟨(R Z298 u69 69),Z4038,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1171 85),Z2009,Z3300⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4140,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u92 Z1433 92),Z2276,Z3568⟩,⟨(R Z801 u15 15),Z1588,Z2554,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3952,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1044 21),Z1867,(R u120 Z2907 120)⟩,⟨⟨Z401,Z4058,Z401,Z401⟩,(R u120 Z1218 120),(R u120 Z2049 120),Z3331⟩,⟨Z654,(R u21 Z1461 21),Z2387,Z3614⟩,⟨Z820,(R (R Z1631 u28 28) u64 64),(R Z2619 u59 59),Z3820⟩⟩,⟨⟨⟨Z157,Z3997,Z157,Z157⟩,(R u21 Z1083 21),(R u37 Z1906 37),(R u122 (R u92 Z3091 92) 122)⟩,⟨⟨Z499,Z4079,Z499,Z499⟩,Z1293,(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u46 46) u58 58),Z3445⟩,⟨Z721,Z1514,(R u79 Z2421 79),Z3658⟩,⟨Z899,Z1724,Z2675,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3915 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z954,Z1787,Z2753⟩,⟨⟨Z187,Z4024,Z187,Z187⟩,(R u21 Z1143 21),(R u37 Z1969 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z551 79),Z4113,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u92 Z1421 92),Z2254,Z3519⟩,⟨(R u79 Z776 79),Z1560,Z2483,Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3934,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1010 u28 28),Z1819,(R u120 Z2840 120)⟩,⟨⟨(R u79 Z343 79),Z4043,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1188,Z2022,(R u120 Z3310 120)⟩,⟨⟨(R u92 Z601 92),(R Z4145 u60 60),(R u92 Z601 92),(R u92 Z601 92)⟩,(R u92 Z1437 92),(R u37 Z2296 37),Z3574⟩,⟨(R u79 Z807 79),(R u79 Z1595 79),(R Z2565 u58 58),Z3782⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3981,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),(R u120 Z2911 120)⟩,⟨⟨Z406,Z4064,Z406,Z406⟩,(R u120 Z1223 120),(R u120 Z2053 120),Z3341⟩,⟨(R Z695 u46 46),(R u85 Z1481 85),Z2399,Z3618⟩,⟨Z830,(R u92 Z1643 92),(R (R Z2641 u113 113) u123 123),Z3833⟩⟩,⟨⟨⟨Z161,Z4001,Z161,Z161⟩,(R u85 Z1104 85),(R u37 Z1912 37),(R u92 Z3098 92)⟩,⟨⟨Z515,Z4085,Z515,Z515⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2170,Z3456⟩,⟨(R u79 Z756 79),(R u62 Z1518 62),(R u79 Z2427 79),Z3665⟩,⟨Z906,(R u42 Z1729 42),Z2681,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3921,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z971,Z1797,(R u120 Z2791 120)⟩,⟨⟨(R Z270 u5 5),Z4028,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u79 Z557 79),Z4127,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u92 Z1425 92),Z2258,Z3525⟩,⟨Z790,(R Z1574 u15 15),Z2487,Z3755⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3941,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1015 u28 28),(R Z1842 u44 44),Z2852⟩,⟨⟨Z353,Z4049,Z353,Z353⟩,Z1196,(R Z2035 u56 56),Z3319⟩,⟨⟨Z613,(R Z4151 u60 60),Z613,Z613⟩,(R u92 Z1441 92),(R (R Z2325 u105 105) u125 125),Z3579⟩,⟨(R u79 Z812 79),(R u79 Z1599 79),Z2598,Z3787⟩⟩,⟨⟨⟨Z146,Z3985,Z146,Z146⟩,(R u85 Z1068 85),(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z437 65),Z4069,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1227 120),(R u120 Z2057 120),Z3380⟩,⟨Z704,Z1501,(R u79 Z2412 79),Z3639⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),(R Z2645 u123 123),Z3854⟩⟩,⟨⟨⟨Z174,Z4006,Z174,Z174⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R u57 Z3117 57)⟩,⟨⟨Z522,Z4089,Z522,Z522⟩,Z1341,(R (R Z2194 u44 44) u59 59),Z3488⟩,⟨(R u79 Z764 79),Z1529,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3690⟩,⟨Z923,Z1751,(R u120 Z2685 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3925,(R u1 Z39 1),(R u1 Z39 1)⟩,Z983,Z1808,Z2806⟩,⟨⟨Z290,Z4034,Z290,Z290⟩,(R u85 Z1167 85),(R u101 Z1996 101),Z3296⟩,⟨⟨(R (R Z586 u10 10) u28 28),Z4133,(R (R Z586 u10 10) u28 28),(R (R Z586 u10 10) u28 28)⟩,(R u92 Z1429 92),Z2268,Z3551⟩,⟨Z795,Z1583,Z2542,Z3760⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3946,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1031,Z1849,(R u120 Z2899 120)⟩,⟨⟨Z388,Z4053,Z388,Z388⟩,Z1214,(R u120 Z2045 120),Z3323⟩,⟨⟨(R u79 Z645 79),Z4161,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1447,(R (R Z2380 u106 106) u126 126),Z3608⟩,⟨Z816,Z1609,Z2613,Z3795⟩⟩,⟨⟨⟨Z152,Z3991,Z152,Z152⟩,(R u21 Z1078 21),(R u101 Z1896 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z488,Z4073,Z488,Z488⟩,(R u57 Z1245 57),(R u57 (R u42 Z2074 42) 57),Z3434⟩,⟨Z717,(R u62 Z1510 62),Z2416,Z3652⟩,⟨Z894,(R u101 (R u65 Z1692 65) 101),Z2657,Z3873⟩⟩,⟨⟨⟨Z178,Z4015,Z178,Z178⟩,Z1128,(R u101 Z1939 101),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z539 79),Z4101,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1363 u28 28) u59 59),Z2205,Z3505⟩,⟨(R u79 Z768 79),Z1540,(R (R Z2460 u44 44) u64 64),Z3708⟩,⟨Z933,(R Z1763 u106 106),(R u120 Z2692 120),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3909,(R u65 Z22 65),(R u65 Z22 65)⟩,Z945,Z1782,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z183,Z4020,Z183,Z183⟩,(R u21 Z1140 21),(R u37 Z1959 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z547,Z4107,Z547,Z547⟩,(R u92 Z1373 92),(R (R Z2220 u105 105) u123 123),Z3514⟩,⟨(R u79 Z773 79),Z1554,Z2475,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3931,(R u65 Z65 65),(R u65 Z65 65)⟩,Z990,Z1815,(R u120 Z2837 120)⟩,⟨⟨(R u79 Z331 79),Z4040,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1180,Z2011,(R u120 Z3307 120)⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z4141,(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,(R u92 Z1434 92),(R u37 Z2287 37),Z3569⟩,⟨(R u79 Z804 79),(R u79 Z1589 79),Z2560,Z3776⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3953,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1046 21),Z1868,(R u120 Z2908 120)⟩,⟨⟨Z403,Z4059,Z403,Z403⟩,Z1220,Z2050,Z3333⟩,⟨(R Z669 u69 69),(R u21 Z1467 21),Z2388,Z3615⟩,⟨Z821,(R (R Z1632 u28 28) u64 64),(R Z2620 u59 59),Z3823⟩⟩,⟨⟨⟨Z158,Z3998,Z158,Z158⟩,(R u21 Z1085 21),(R u37 Z1908 37),(R u122 (R u92 Z3093 92) 122)⟩,⟨⟨Z502,Z4080,Z502,Z502⟩,(R (R Z1309 u10 10) u28 28),(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),Z3446⟩,⟨Z723,(R u62 Z1515 62),(R u79 Z2424 79),Z3660⟩,⟨Z901,(R u42 Z1726 42),(R u120 Z2678 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3917,(R u65 Z27 65),(R u65 Z27 65)⟩,Z956,Z1788,(R u62 Z2770 62)⟩,⟨⟨Z191,Z4025,Z191,Z191⟩,(R u21 Z1144 21),(R u37 Z1970 37),(R Z3237 u59 59)⟩,⟨⟨Z554,Z4124,Z554,Z554⟩,(R u92 Z1422 92),Z2255,Z3521⟩,⟨Z777,Z1562,Z2484,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3935,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1011 u28 28),Z1822,(R u120 Z2841 120)⟩,⟨⟨(R u79 Z344 79),Z4044,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1190,Z2026,(R Z3313 u126 126)⟩,⟨⟨(R u92 Z605 92),Z4147,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u92 Z1438 92),(R u101 Z2304 101),Z3575⟩,⟨(R u79 Z808 79),(R u79 Z1596 79),(R Z2567 u58 58),Z3783⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3982,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),(R u37 Z1879 37),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z417 1),Z4065,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1224 120),(R u120 Z2054 120),Z3351⟩,⟨(R (R Z696 u10 10) u46 46),(R u85 Z1487 85),(R Z2408 u15 15),Z3619⟩,⟨(R u21 (R u1 Z836 1) 21),(R u92 Z1649 92),(R (R Z2642 u113 113) u123 123),Z3835⟩⟩,⟨⟨⟨Z163,Z4002,Z163,Z163⟩,(R u85 Z1106 85),(R u37 Z1915 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z516,Z4086,Z516,Z516⟩,(R (R Z1313 u10 10) u58 58),Z2188,Z3458⟩,⟨(R u79 Z761 79),(R u62 Z1519 62),(R u79 Z2428 79),Z3668⟩,⟨Z908,(R u42 Z1732 42),Z2682,Z3883⟩⟩⟩,⟨⟨⟨⟨Z35,Z3922,Z35,Z35⟩,Z972,Z1799,(R u120 Z2792 120)⟩,⟨⟨Z284,Z4029,Z284,Z284⟩,(R u85 Z1158 85),(R u101 Z1987 101),(R Z3261 u125 125)⟩,⟨⟨Z558,Z4128,Z558,Z558⟩,(R u92 Z1426 92),Z2259,Z3540⟩,⟨Z791,(R Z1577 u15 15),(R u57 Z2490 57),Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3943,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1020 92),(R Z1843 u44 44),Z2858⟩,⟨⟨Z365,Z4050,Z365,Z365⟩,Z1199,Z2042,Z3320⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,(R u92 Z1442 92),Z2359,Z3589⟩,⟨(R u79 Z813 79),Z1601,Z2600,Z3789⟩⟩,⟨⟨⟨Z149,Z3986,Z149,Z149⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z443 65),Z4070,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1228 120),Z2059,Z3427⟩,⟨Z705,Z1503,Z2413,Z3644⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),Z2647,Z3861⟩⟩,⟨⟨⟨Z175,Z4008,Z175,Z175⟩,(R u85 Z1110 85),(R u101 Z1936 101),(R u57 Z3118 57)⟩,⟨⟨Z528,Z4092,Z528,Z528⟩,Z1352,(R (R Z2195 u44 44) u59 59),Z3491⟩,⟨(R u79 Z765 79),Z1532,(R (R Z2457 u44 44) u46 46),Z3694⟩,⟨Z926,Z1754,(R u120 Z2686 120),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3926,(R u1 Z45 1),(R u1 Z45 1)⟩,Z985,Z1809,Z2823⟩,⟨⟨Z291,Z4035,Z291,Z291⟩,(R u85 Z1168 85),(R u101 Z1997 101),Z3297⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4134,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,(R u92 Z1430 92),Z2269,Z3563⟩,⟨Z796,(R u79 Z1585 79),Z2547,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3947,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1032 92),Z1859,(R u120 Z2902 120)⟩,⟨⟨Z392,Z4055,Z392,Z392⟩,(R u120 Z1215 120),Z2046,Z3325⟩,⟨⟨(R u79 Z647 79),(R Z4166 u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u21 Z1449 21),Z2382,Z3610⟩,⟨Z817,(R Z1627 u28 28),(R Z2615 u59 59),Z3810⟩⟩,⟨⟨⟨Z153,Z3992,Z153,Z153⟩,(R u21 Z1079 21),(R u101 Z1898 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z491,Z4074,Z491,Z491⟩,(R u57 Z1248 57),(R u57 Z2076 57),Z3436⟩,⟨Z718,Z1511,(R u79 Z2417 79),Z3653⟩,⟨Z896,(R u101 (R u65 Z1698 65) 101),Z2663,Z3874⟩⟩,⟨⟨⟨Z179,Z4016,Z179,Z179⟩,Z1129,(R u101 Z1940 101),(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨Z542,Z4102,Z542,Z542⟩,(R (R Z1364 u28 28) u59 59),Z2214,Z3508⟩,⟨(R u79 Z769 79),Z1543,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3710⟩,⟨Z936,Z1765,Z2693,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3910,(R u65 Z23 65),(R u65 Z23 65)⟩,Z946,Z1784,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z185,Z4021,Z185,Z185⟩,(R u21 Z1141 21),(R u37 Z1960 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z548,Z4108,Z548,Z548⟩,(R u92 Z1375 92),(R Z2221 u123 123),Z3515⟩,⟨(R u79 Z774 79),Z1557,Z2476,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3932,(R u65 Z66 65),(R u65 Z66 65)⟩,Z992,Z1817,(R u120 Z2838 120)⟩,⟨⟨(R u79 Z334 79),Z4041,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1182,Z2016,(R u120 Z3308 120)⟩,⟨⟨(R u92 Z597 92),Z4142,(R u92 Z597 92),(R u92 Z597 92)⟩,(R u92 Z1435 92),(R u37 Z2290 37),Z3570⟩,⟨(R u79 Z805 79),(R u79 Z1591 79),(R Z2562 u58 58),Z3778⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3958 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1050 21),Z1869,(R u120 Z2909 120)⟩,⟨⟨Z404,Z4060,Z404,Z404⟩,(R u120 Z1221 120),(R u120 Z2051 120),Z3337⟩,⟨Z671,Z1470,Z2390,Z3616⟩,⟨Z822,(R u92 Z1637 92),Z2630,Z3825⟩⟩,⟨⟨⟨Z159,Z3999,Z159,Z159⟩,(R u21 Z1086 21),(R u37 Z1909 37),(R u122 (R u92 Z3094 92) 122)⟩,⟨⟨(R Z509 u106 106),Z4083,(R Z509 u106 106),(R Z509 u106 106)⟩,(R (R Z1310 u28 28) u58 58),(R (R (R u42 (R Z2142 u10 10) 42) u46 46) u58 58),Z3449⟩,⟨(R u79 Z751 79),(R u62 Z1516 62),Z2425,Z3661⟩,⟨Z903,(R u42 Z1727 42),(R u120 Z2679 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3918,(R u65 Z31 65),(R u65 Z31 65)⟩,Z959,Z1791,(R u62 Z2771 62)⟩,⟨⟨Z258,Z4026,Z258,Z258⟩,Z1154,(R u37 Z1972 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u79 Z555 79),Z4125,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u92 Z1423 92),Z2256,Z3522⟩,⟨Z788,Z1566,Z2485,Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3937 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1013 u28 28),Z1831,(R u120 Z2842 120)⟩,⟨⟨(R u79 Z346 79),Z4045,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1193,Z2029,Z3317⟩,⟨⟨(R u92 Z607 92),Z4148,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u92 Z1439 92),(R u101 Z2311 101),Z3577⟩,⟨(R u79 Z810 79),Z1597,(R Z2590 u113 113),Z3784⟩⟩,⟨⟨⟨Z139,Z3983,Z139,Z139⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z421 1),Z4066,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1225,Z2055,Z3372⟩,⟨(R (R Z697 u10 10) u46 46),(R (R Z1496 u89 89) u125 125),Z2409,Z3620⟩,⟨(R u21 (R u1 Z842 1) 21),Z1656,(R Z2643 u113 113),Z3840⟩⟩,⟨⟨⟨Z172,Z4003,Z172,Z172⟩,(R u85 Z1107 85),(R u101 Z1932 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z520,Z4087,Z520,Z520⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3470⟩,⟨(R u79 Z762 79),Z1521,Z2429,Z3670⟩,⟨Z921,Z1735,Z2683,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3923,(R u1 Z36 1),(R u1 Z36 1)⟩,Z980,Z1800,(R u120 Z2795 120)⟩,⟨⟨Z287,(R Z4031 u60 60),Z287,Z287⟩,(R u85 Z1159 85),(R u101 Z1988 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z565,(R Z4130 u60 60),Z565,Z565⟩,(R u92 Z1427 92),Z2266,Z3545⟩,⟨Z793,(R Z1579 u15 15),Z2511,Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3944,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1023 92),(R Z1844 u44 44),(R u120 Z2889 120)⟩,⟨⟨Z370,Z4051,Z370,Z370⟩,(R Z1205 u56 56),(R u120 Z2043 120),Z3321⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z4156 u60 60),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R u92 Z1444 92),Z2370,Z3591⟩,⟨Z814,Z1606,Z2601,Z3791⟩⟩,⟨⟨⟨Z150,Z3987,Z150,Z150⟩,Z1076,(R u101 Z1892 101),(R u57 Z2928 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4071,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u57 Z1239 57),(R u57 (R u42 Z2067 42) 57),Z3432⟩,⟨Z715,(R u62 Z1504 62),Z2414,Z3645⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1677 1) 37),Z2650,Z3866⟩⟩,⟨⟨⟨Z176,(R Z4011 u60 60),Z176,Z176⟩,(R u85 Z1111 85),(R u101 Z1937 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z532,(R Z4097 u60 60),Z532,Z532⟩,Z1353,(R Z2196 u59 59),Z3495⟩,⟨(R u79 Z766 79),Z1537,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3696⟩,⟨Z930,(R Z1760 u106 106),(R u120 Z2690 120),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3927,(R u65 Z62 65),(R u65 Z62 65)⟩,Z986,Z1811,Z2824⟩,⟨⟨Z293,Z4036,Z293,Z293⟩,(R u85 Z1169 85),(R u101 Z1999 101),(R u120 Z3298 120)⟩,⟨⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z4135,(R (R (R Z588 u10 10) u28 28) u44 44),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,(R u92 Z1431 92),(R Z2273 u106 106),Z3564⟩,⟨Z797,Z1586,Z2548,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3949,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1035 92),Z1865,(R u120 Z2903 120)⟩,⟨⟨Z395,Z4056,Z395,Z395⟩,Z1216,(R u120 Z2047 120),Z3327⟩,⟨(R u79 Z648 79),(R u21 Z1452 21),Z2383,Z3611⟩,⟨Z818,(R (R Z1628 u28 28) u64 64),(R Z2616 u59 59),Z3813⟩⟩,⟨⟨⟨Z155,Z3993,Z155,Z155⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z496,(R Z4076 u60 60),Z496,Z496⟩,(R u57 Z1251 57),(R u57 Z2080 57),Z3437⟩,⟨Z719,Z1512,(R u79 Z2418 79),Z3654⟩,⟨Z897,Z1712,(R (R Z2672 u56 56) u60 60),Z3875⟩⟩,⟨⟨⟨Z180,Z4017,Z180,Z180⟩,(R u21 Z1130 21),(R u101 Z1941 101),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z543 79),Z4104,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2217 u105 105) u123 123),Z3509⟩,⟨(R u79 Z770 79),(R Z1548 u126 126),Z2462,Z3712⟩,⟨Z941,Z1770,(R u37 (R u21 Z2710 21) 37),Z3903⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
