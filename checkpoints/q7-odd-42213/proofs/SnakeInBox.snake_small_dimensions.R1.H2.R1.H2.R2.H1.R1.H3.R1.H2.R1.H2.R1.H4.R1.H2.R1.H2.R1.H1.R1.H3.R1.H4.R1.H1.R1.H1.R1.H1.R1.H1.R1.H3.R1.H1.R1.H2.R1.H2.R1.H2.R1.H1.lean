import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2756114 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (lf 96768366002340) (lf 119311039013061) (lf 68726792429613)) (node (node (lf 42333143965709) (lf 15435874339) (lf 42333143965709) (lf 42333143965709)) (lf 11879702673) (lf 1513254010252525584) (lf 8523849851)) (node (node (lf 100615985488007) (lf 14362894422) (lf 100615985488007) (lf 100615985488007)) (lf 33539064504349) (lf 16711885015) (lf 3490077)) (node (lf 319523) (lf 1613893) (lf 14832836817) (lf 3342667))) (node (node (node (lf 9592613182895642705925) (lf 109960827043856) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 1417261) (lf 1925325) (lf 13503516619794991923246)) (node (node (lf 26939175837705) (lf 15771959336) (lf 26939175837705) (lf 26939175837705)) (lf 3959840787) (lf 1728595) (lf 139105067180221)) (node (node (lf 10404369013426366930962) (lf 125357748158536) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557138605) (lf 14967070875) (lf 3522857)) (node (lf 125905692598437) (lf 125908377247941) (lf 57731139018789) (lf 3490135))) (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 100344827939109294114897932) (lf 1007715)) (node (node (lf 12013756563) (lf 138550545711156) (lf 12013756563) (lf 12013756563)) (lf 99517749035156) (lf 186922681647172) (lf 8523817025)) (node (node (lf 1279055281468424204) (lf 126458199326806) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 69823350956063) (lf 139103053766813) (lf 3359031)) (node (lf 30239321546759) (lf 56630687883271) (lf 13208364209916567371846) (lf 3506533))) (node (node (node (lf 2751537157) (lf 125354929586206) (lf 2751537157) (lf 2751537157)) (lf 16040452263) (lf 7449862223) (lf 1728691)) (node (node (lf 3691175955) (lf 13087801408) (lf 3691175955) (lf 3691175955)) (lf 1107989974220062870) (lf 1540278906820018198) (lf 3514795)) (node (node (lf 10671579287) (lf 15436071014) (lf 10671579287) (lf 10671579287)) (lf 4362592317) (lf 69825364418591) (lf 3293509)) (node (lf 819750800968704134) (lf 1646665) (lf 66527500755017) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (lf 96768365985928) (lf 936859236700815496) (lf 15906676941)) (node (node (lf 918828892453732493) (lf 1032227) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686289) (lf 1712335) (lf 16980599003)) (node (node (lf 819742003734659206) (lf 15436636262) (lf 819742003734659206) (lf 819742003734659206)) (lf 35738221977629) (lf 136903762026697) (lf 3440927)) (node (lf 29140078370853) (lf 46734143692805) (lf 1859683) (lf 3211601))) (node (node (node (lf 13221568645) (lf 15771762704) (lf 13221568645) (lf 13221568645)) (lf 3020201997) (lf 1794243) (lf 16040714415)) (node (node (lf 11879456905) (lf 100067638165556) (lf 11879456905) (lf 11879456905)) (lf 12148170899) (lf 6107619411) (lf 139105000063164)) (node (node (lf 102815008776339) (lf 136352864600136) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472861) (lf 1810525) (lf 3309867)) (node (lf 99517413499013) (lf 8412670172896167502018) (lf 13134550210374361710628) (lf 3277149))) (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 14832738501) (lf 811059)) (node (node (lf 117108525670547) (lf 13087719478) (lf 117108525670547) (lf 117108525670547)) (lf 1396149973036711974) (lf 121510599237781) (lf 3162371)) (node (node (lf 14832345243) (lf 138552827412566) (lf 14832345243) (lf 14832345243)) (lf 69823216672799) (lf 16980353229) (lf 3522871)) (node (lf 88858040197222780681601030) (lf 127007486189767) (lf 131407143526599) (lf 3424615))) (node (node (node (lf 40134926016521) (lf 138549069316126) (lf 40134926016521) (lf 40134926016521)) (lf 8781505959783715618958) (lf 16040730831) (lf 16712130743)) (node (node (lf 5838725143) (lf 125357211287616) (lf 5838725143) (lf 5838725143)) (lf 4228341811) (lf 122609976533143) (lf 3244301)) (node (node (lf 122606218076311) (lf 16913358972) (lf 122606218076311) (lf 122606218076311)) (lf 12953575601) (lf 14967070879) (lf 3227975)) (node (lf 26940786663461) (lf 57729259986953) (lf 66527500738601) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 86871082516496) (lf 1597587) (lf 1597587)) (lf 10994736881380318609442) (lf 630851) (lf 15906480301)) (node (node (lf 25840603766799) (lf 11274838056) (lf 25840603766799) (lf 25840603766799)) (lf 12953460881) (lf 114912724066449) (lf 8389615725)) (node (node (lf 2293782) (lf 16643981379) (lf 2293782) (lf 2293782)) (lf 68723570810925) (lf 6376104027) (lf 3227941)) (node (lf 55528088969221) (lf 97926090784102505085681668) (lf 1053968771944571074) (lf 3424597))) (node (node (node (lf 11074183301) (lf 86871887822876) (lf 11074183301) (lf 11074183301)) (lf 90673421238059478307602444) (lf 5436448837) (lf 16040730801)) (node (node (lf 5570224147) (lf 109963242962996) (lf 5570224147) (lf 5570224147)) (lf 1387141674136125476) (lf 14698586323) (lf 8523735135)) (node (node (lf 837756402579759250) (lf 125358553464916) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905906333) (lf 68725718556749) (lf 3277107)) (node (lf 810742502202318980) (lf 1630279) (lf 125909316706469) (lf 3318163))) (node (node (node (lf 13355901063) (lf 98966650126366) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 15906480269) (lf 2023651)) (node (node (lf 117110136348821) (lf 125356540198966) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579116744491030) (lf 990910679573217428) (lf 3252619)) (node (node (lf 12684861581) (lf 15772450916) (lf 12684861581) (lf 12684861581)) (lf 106115691372719) (lf 139103053652125) (lf 3408193)) (node (lf 96218610196615) (lf 127007083520135) (lf 1108016365720846502) (lf 3178861))) (node (node (node (lf 110510650499205) (lf 12214255651) (lf 110510650499205) (lf 110510650499205)) (lf 35737416622097) (lf 16040845519) (lf 2039929)) (node (node (lf 47830836371475) (lf 136352327729216) (lf 47830836371475) (lf 47830836371475)) (lf 12685107355) (lf 9076798002144061571222) (lf 3408153)) (node (node (lf 12953313425) (lf 16644030584) (lf 12953313425) (lf 12953313425)) (lf 565315) (lf 122610245099679) (lf 3457353)) (node (lf 26940786647049) (lf 99135754491495030974873608) (lf 909419) (lf 3473785)))) (node (node (node (node (lf 2483101701) (lf 100065222246416) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 12175328519692063703106) (lf 9298226494919463764140)) (node (node (lf 113810124972175) (lf 117659019165736) (lf 113810124972175) (lf 113810124972175)) (lf 3959857203) (lf 1712329) (lf 8389500989)) (node (node (lf 1269787) (lf 1032259) (lf 1269787) (lf 1269787)) (lf 106115557187765) (lf 14967087323) (lf 3375401)) (node (lf 88255274378863047984037892) (lf 112713432342661) (lf 59930162520133) (lf 3359063))) (node (node (node (lf 1105927) (lf 105563585773596) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 7315497029) (lf 130857723101360)) (node (node (lf 14161191059) (lf 126455917625396) (lf 14161191059) (lf 14161191059)) (lf 169328817643556) (lf 8043744303020015894674) (lf 69826438225983)) (node (node (lf 981886983952621714) (lf 136353669906516) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956091) (lf 12839492372788972978204) (lf 3424565)) (node (lf 1368103) (lf 56630687899719) (lf 1062975421309026468) (lf 3375461))) (node (node (node (lf 4899020807) (lf 13087522846) (lf 4899020807) (lf 4899020807)) (lf 12819243183) (lf 6376005711) (lf 2056403)) (node (node (lf 954862087519248530) (lf 136351656640566) (lf 954862087519248530) (lf 954862087519248530)) (lf 855784546461073558) (lf 1761367) (lf 3350935)) (node (node (lf 10551960982613777399830) (lf 15435915366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 105015642808479) (lf 52232909938719) (lf 3547567)) (node (lf 127004935774343) (lf 7896134315035445444742) (lf 9076870067985174806694) (lf 3244399))) (node (node (node (lf 900799099506311300) (lf 13422362659) (lf 900799099506311300) (lf 900799099506311300)) (lf 11215908654132681342992) (lf 1712209) (lf 16712122584)) (node (node (lf 47832446984199) (lf 13423370312) (lf 47832446984199) (lf 47832446984199)) (lf 16845856923) (lf 14564384981) (lf 3522841)) (node (lf 1581213) (lf 1614019) (lf 1827037) (lf 3195211)) (node (lf 10920940892388331913224) (lf 114912455614661) (lf 1958123) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (lf 792726454291169416) (lf 114912455598217) (lf 13429720636300764741676)) (node (node (lf 9887797121270329483268) (lf 1925155) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751766697) (lf 14027448521) (lf 8389615707)) (node (node (lf 118208171532423) (lf 15301640259) (lf 118208171532423) (lf 118208171532423)) (lf 68723570860085) (lf 136903762043081) (lf 3522845)) (node (lf 417827) (lf 46734412161093) (lf 1810649) (lf 3391821))) (node (node (node (lf 9463472261) (lf 116557896908816) (lf 9463472261) (lf 9463472261)) (lf 3288702989) (lf 1695939) (lf 13503584176538449985582)) (node (node (lf 44533509398541) (lf 136350717116456) (lf 44533509398541) (lf 44533509398541)) (lf 92484965266054652776169490) (lf 5839167571) (lf 139105067049149)) (node (node (lf 10404369013426501148690) (lf 126457259802696) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557138589) (lf 14698569883) (lf 3162411)) (node (lf 99517145063557) (lf 117111747289221) (lf 59930162274341) (lf 3539287))) (node (node (node (lf 4765048839) (lf 125354795368476) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488437388) (lf 14027432133) (lf 1007699)) (node (node (lf 14161240211) (lf 12080627764) (lf 14161240211) (lf 14161240211)) (lf 846776247694688404) (lf 1531274456545771588) (lf 8389599297)) (node (node (lf 1279072875734867994) (lf 14362173526) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 69823216705591) (lf 14832804045) (lf 3408183)) (node (lf 56628540153895) (lf 98530627489893313900199942) (lf 13208364209916567371814) (lf 3539301))) (node (node (node (lf 4899020805) (lf 126454441230366) (lf 4899020805) (lf 4899020805)) (lf 12819226767) (lf 100949364644900102929432590) (lf 1126035161941164210)) (node (node (lf 5838659603) (lf 109964048269376) (lf 5838659603) (lf 5838659603)) (lf 9076653868811560468630) (lf 1540282755446259734) (lf 3522821)) (node (node (lf 10671579279) (lf 16643981419) (lf 10671579279) (lf 10671579279)) (lf 4362575921) (lf 69825364353055) (lf 3342661)) (node (lf 1035923583082487942) (lf 44535120453701) (lf 66527500754985) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 483373) (lf 972888033719779464) (lf 15906676909)) (node (node (lf 918828892453707908) (lf 98967321215016) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751733905) (lf 14027448465) (lf 16980598971)) (node (node (lf 963857191810515078) (lf 876611) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723839311925) (lf 16711885001) (lf 3490079)) (node (lf 55528357437477) (lf 55530236715013) (lf 6913040483) (lf 3293521))) (node (node (node (lf 10000375941) (lf 136349106503696) (lf 10000375941) (lf 10000375941)) (lf 7315234853) (lf 1925339) (lf 1076488969238724782)) (node (node (lf 14026940553) (lf 105565196386356) (lf 14026940553) (lf 14026940553)) (lf 12550856883) (lf 5839151123) (lf 139104999932092)) (node (node (lf 120407194820755) (lf 138551887888456) (lf 120407194820755) (lf 120407194820755)) (lf 103915996946589) (lf 68725718605909) (lf 3326251)) (node (lf 125906229502117) (lf 7822338331541218279556) (lf 13134568224772871192612) (lf 3342685))) (node (node (node (lf 10134610055) (lf 10470015004) (lf 10134610055) (lf 10134610055)) (lf 3288719375) (lf 15906480325) (lf 679987)) (node (node (lf 117110136283283) (lf 109963377180726) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973036711958) (lf 119311307415701) (lf 3187075)) (node (node (lf 103914386186389) (lf 14362329174) (lf 103914386186389) (lf 103914386186389)) (lf 69823216607263) (lf 16980353181) (lf 3309885)) (node (lf 88859811084653856798556166) (lf 113812943986823) (lf 135805726941383) (lf 3457383))) (node (node (node (lf 4899282953) (lf 10604232734) (lf 4899282953) (lf 4899282953)) (lf 1450033) (lf 14966972615) (lf 16577781975)) (node (node (lf 3691175943) (lf 126456722931776) (lf 3691175943) (lf 3691175943)) (lf 3959840795) (lf 135804653068439) (lf 3326221)) (node (node (lf 8191210140077751713934) (lf 1032299) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12953559217) (lf 14967038159) (lf 3342663)) (node (lf 22542605918217) (lf 57729259970569) (lf 57731139051561) (lf 3375481)))) (node (node (node (node (lf 106662426886276) (lf 9663963152) (lf 106662426886276) (lf 106662426886276)) (lf 1433773) (lf 647235) (lf 139104127590605)) (node (node (lf 43432789811215) (lf 13087604776) (lf 43432789811215) (lf 43432789811215)) (lf 7084346957107568115856) (lf 1712333) (lf 8389615677)) (node (node (lf 18790662152) (lf 16644595832) (lf 18790662152) (lf 18790662152)) (lf 68723570810909) (lf 8255152219) (lf 3309861)) (node (lf 55528894341157) (lf 97926681079912863791333380) (lf 1876069) (lf 3473749))) (node (node (node (lf 13221666949) (lf 92369446043676) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 6241787981) (lf 15906513073)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 169328817643570) (lf 14295916691) (lf 8523735103)) (node (node (lf 981871590655615122) (lf 126458065109076) (lf 981871590655615122) (lf 981871590655615122)) (lf 7084401006900703232156) (lf 51132995575837) (lf 3309875)) (node (lf 1026915284316102788) (lf 47834058006599) (lf 129757741859012) (lf 3514795))) (node (node (node (lf 13356032135) (lf 100066161770526) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 8707854109071898083468) (lf 2023635)) (node (node (lf 117110136283269) (lf 126456051843126) (lf 117110136283269) (lf 117110136283269)) (lf 105015642841239) (lf 972894631594852500) (lf 3260675)) (node (node (lf 1302559) (lf 136354743648356) (lf 1302559) (lf 1302559)) (lf 106115691372703) (lf 9298154428528259072156) (lf 3440961)) (node (lf 127005338443943) (lf 127008023109831) (lf 1071983720075411622) (lf 3309933))) (node (node (node (lf 110512261111941) (lf 12885426211) (lf 110512261111941) (lf 110512261111941)) (lf 35737416605737) (lf 14966972559) (lf 25233924200)) (node (node (lf 47832446984211) (lf 138551351017536) (lf 47832446984211) (lf 47832446984211)) (lf 16845873339) (lf 9076770979996205891734) (lf 3424537)) (node (node (lf 1302673) (lf 16912466044) (lf 1302673) (lf 1302673)) (lf 581699) (lf 122609976598687) (lf 3490121)) (node (lf 10920940892388331929636) (lf 12101532526851584983048) (lf 876643) (lf 3506553)))) (node (node (node (node (lf 4630585349) (lf 105562780467216) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 1695949) (lf 1957999)) (node (node (lf 113811198828687) (lf 125355600674856) (lf 113811198828687) (lf 113811198828687)) (lf 3557187603) (lf 14027399313) (lf 68726792364093)) (node (node (lf 17044376608787) (lf 1597566) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472891) (lf 16846135515) (lf 3408169)) (node (lf 88255274414894044026257412) (lf 125908377215173) (lf 59930162520101) (lf 3408215))) (node (node (node (lf 2617319431) (lf 10469531676) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 5167947789) (lf 130857723101360)) (node (node (lf 10403111059) (lf 12080472116) (lf 10403111059) (lf 10403111059)) (lf 103915996881045) (lf 1744981) (lf 14093884496544365527102)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (lf 35738356211743) (lf 14832853205) (lf 3473717)) (node (lf 30239724216359) (lf 47833655336967) (lf 129757741613220) (lf 3391845))) (node (node (node (lf 1140924421) (lf 109961766567966) (lf 1140924421) (lf 1140924421)) (lf 16040468655) (lf 7449747535) (lf 2056371)) (node (node (lf 954862087519248516) (lf 138550679928886) (lf 954862087519248516) (lf 954862087519248516)) (lf 1107989974220161190) (lf 52232641372183) (lf 3391749)) (node (node (lf 10551960982613777399822) (lf 15772467302) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 864796144299262110) (lf 69825364451359) (lf 3178821)) (node (lf 100617059360903) (lf 8486430125394151096454) (lf 66527500755045) (lf 3285391))) (node (node (node (lf 1155085) (lf 14227767331) (lf 1155085) (lf 1155085)) (lf 106114751783081) (lf 44535523123217) (lf 16712122584)) (node (node (lf 100615985488019) (lf 14227767363) (lf 100615985488019) (lf 100615985488019)) (lf 9224227824150620029082) (lf 119311441764553) (lf 3244315)) (node (lf 1581201) (lf 1630403) (lf 14967054545) (lf 3244363)) (node (lf 92919941079177) (lf 110514274869385) (lf 1925347) (lf 3391869))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919873962120) (lf 972891882211819716) (lf 13429788191944845393964)) (node (node (lf 9887797121271134814221) (lf 16643981347) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 11879686313) (lf 14027448521) (lf 8389615675)) (node (node (lf 118209782210711) (lf 15302418532) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860061) (lf 14564368585) (lf 3359007)) (node (lf 811043) (lf 55530505183301) (lf 1810641) (lf 3539279))) (node (node (node (lf 10000343173) (lf 117657408552976) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 1794255) (lf 16040911055)) (node (node (lf 10035389090457605750792) (lf 138549740404776) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12282405043) (lf 6107603027) (lf 139104127525053)) (node (node (lf 87421711769747) (lf 13422649416) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472885) (lf 16846119067) (lf 3195179)) (node (lf 125906229469349) (lf 125907840311429) (lf 13134568226422340206660) (lf 3391835))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 14832771277) (lf 1007667)) (node (node (lf 7748434236364146507923) (lf 105565330604086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103366241058964) (lf 186923151433796) (lf 211114689265784)) (node (node (lf 1279072875734867980) (lf 15772336214) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 69823216705567) (lf 16980353237) (lf 3473719)) (node (lf 56627600613383) (lf 98531217785703672605851654) (lf 13208337187768711561254) (lf 3359079))) (node (node (node (lf 2751602697) (lf 10604077086) (lf 2751602697) (lf 2751602697)) (lf 16040583343) (lf 14027448519) (lf 16712130791)) (node (node (lf 2080563207) (lf 116561118134336) (lf 2080563207) (lf 2080563207)) (lf 1531963) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 12819095707) (lf 16644923512) (lf 12819095707) (lf 12819095707)) (lf 1441187619047702576) (lf 12913288357382577569822) (lf 3162439)) (node (lf 1035927981531652230) (lf 57729259987013) (lf 57731273269289) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 3244417) (lf 1204359) (lf 1204359)) (lf 483375) (lf 972891882211819656) (lf 16980484301)) (node (node (lf 1171471) (lf 100066832859176) (lf 1171471) (lf 1171471)) (lf 12953460905) (lf 14027432137) (lf 16846119099)) (node (node (lf 18790662152) (lf 1925187) (lf 18790662152) (lf 18790662152)) (lf 35738221912093) (lf 1117012018962530504) (lf 3522847)) (node (lf 29139809902597) (lf 55531042086981) (lf 106993846205060452603936802) (lf 3375445))) (node (node (node (lf 11074117765) (lf 138548129792016) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 1053962173398220994) (lf 16040960209)) (node (node (lf 7674638247921714299016) (lf 12080144436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282388627) (lf 6107586579) (lf 139104060407996)) (node (node (lf 120409073901723) (lf 13422805064) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 51133398294557) (lf 3391789)) (node (lf 125905692565637) (lf 8412634141899923931268) (lf 13134568226422339960868) (lf 3162463))) (node (node (node (lf 11208351879) (lf 10603487262) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 13758931085) (lf 1666398938913718322)) (node (node (lf 99516339626117) (lf 116560447045686) (lf 99516339626117) (lf 99516339626117)) (lf 1396146124410372118) (lf 121510330671253) (lf 3195139)) (node (node (lf 121506572230805) (lf 126459138850916) (lf 121506572230805) (lf 121506572230805)) (lf 106115691405495) (lf 139103053717709) (lf 3350935)) (node (lf 88859811120685952352403462) (lf 127008023060679) (lf 131407143297191) (lf 3506535))) (node (node (node (lf 110510650499207) (lf 11274616867) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622121) (lf 16040714439) (lf 16577781943)) (node (node (lf 5838659591) (lf 12885778496) (lf 5838659591) (lf 5838659591)) (lf 12819341499) (lf 9076798002144061571270) (lf 3457297)) (node (node (lf 12953313437) (lf 1925246) (lf 12953313437) (lf 12953313437)) (lf 106115624304816) (lf 14967038111) (lf 3375433)) (node (lf 57727112241189) (lf 12101532530700077023300) (lf 66527500509225) (lf 3408249)))) (node (node (node (node (lf 1089541) (lf 92368640737296) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 745551) (lf 139104127590573)) (node (node (lf 96216999387271) (lf 109962437656616) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 14027432081) (lf 68727732019293)) (node (node (lf 18790662152) (lf 16912449603) (lf 18790662152) (lf 18790662152)) (lf 68723570745373) (lf 6376087635) (lf 3211559)) (node (lf 55528894275589) (lf 117111747322053) (lf 57731139264581) (lf 3490133))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 7315529805) (lf 15973843152)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 169328347856932) (lf 14698602707) (lf 8523604031)) (node (node (lf 981886983952629915) (lf 14227955796) (lf 981886983952629915) (lf 981886983952629915)) (lf 9298010295745849426076) (lf 68725718556701) (lf 3375413)) (node (lf 1026919682362613892) (lf 56630151028807) (lf 129757741858980) (lf 3309923))) (node (node (node (lf 1122313) (lf 105563719991326) (lf 1122313) (lf 1122313)) (lf 7449468943) (lf 1695823) (lf 2023603)) (node (node (lf 810733704834072708) (lf 12214689846) (lf 810733704834072708) (lf 810733704834072708)) (lf 105015642742935) (lf 990909030104334484) (lf 3293443)) (node (node (lf 17044242358287) (lf 138553766936676) (lf 17044242358287) (lf 17044242358287)) (lf 106115691307167) (lf 1826911) (lf 3506497)) (node (lf 100616656707719) (lf 118211393151111) (lf 1108012517094375590) (lf 3342701))) (node (node (node (lf 110512261177481) (lf 548899) (lf 110512261177481) (lf 110512261177481)) (lf 26941055115281) (lf 16040714383) (lf 16712122584)) (node (node (lf 47830836371463) (lf 12885934144) (lf 47830836371463) (lf 47830836371463)) (lf 16845889723) (lf 9076798002144061472918) (lf 3473689)) (node (lf 1581215) (lf 680003) (lf 1004422578034032798) (lf 3539273)) (node (lf 10920940888539839889416) (lf 12101532530700077023240) (lf 1007723) (lf 3539321)))) (node (node (node (node (lf 4630618117) (lf 9664225296) (lf 4630618117) (lf 4630618117)) (lf 1925307) (lf 1679555) (lf 69826438291535)) (node (node (lf 927837190414786694) (lf 126455112319016) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959873587) (lf 14027399313) (lf 14020088513050138345532)) (node (node (lf 32437673631771) (lf 116561655005256) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021045) (lf 14832853147) (lf 3457321)) (node (lf 99517413531813) (lf 117111478853765) (lf 55531981545509) (lf 3424599))) (node (node (node (lf 4764803079) (lf 109961632350236) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 7315628109) (lf 15973613744)) (node (node (lf 12013723795) (lf 15772057652) (lf 12013723795) (lf 12013723795)) (lf 103366241173668) (lf 1531274456545771588) (lf 8523849849)) (node (node (lf 51131384569883) (lf 14228111444) (lf 51131384569883) (lf 51131384569883)) (lf 69823350956087) (lf 16980353243) (lf 3506485)) (node (lf 25841275035655) (lf 56629748359175) (lf 1892455) (lf 3424613))) (node (node (node (lf 22541129293829) (lf 116558836432926) (lf 22541129293829) (lf 22541129293829)) (lf 12819226791) (lf 6375989319) (lf 1859795)) (node (node (lf 1237015) (lf 12214845494) (lf 1237015) (lf 1237015)) (lf 1107989974220161174) (lf 1540282755446358086) (lf 3416479)) (node (node (lf 10551960982613777367054) (lf 136354877866086) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 860289795624386718) (lf 69825364418639) (lf 3227973)) (node (lf 127005875364007) (lf 8486466154191170060422) (lf 57731273498697) (lf 3342703))) (node (node (node (lf 15944059559941) (lf 14362001443) (lf 15944059559941) (lf 15944059559941)) (lf 11879702697) (lf 44535388905489) (lf 2040024)) (node (node (lf 118208171532435) (lf 14228676692) (lf 118208171532435) (lf 118208171532435)) (lf 1548349) (lf 136903762043093) (lf 3391773)) (node (lf 105563720745104) (lf 1728707) (lf 1827033) (lf 3260747)) (node (lf 97318121808009) (lf 114912455614601) (lf 1941613) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (lf 96768366002312) (lf 7969930299079227113608) (lf 16980484325)) (node (node (lf 774704907479523460) (lf 16912449571) (lf 774704907479523460) (lf 774704907479523460)) (lf 12953460909) (lf 114912858284177) (lf 8255135803)) (node (node (lf 118209782145159) (lf 15435874371) (lf 118209782145159) (lf 118209782145159)) (lf 35738221977645) (lf 16711885013) (lf 3408159)) (node (lf 1351717) (lf 55531042054213) (lf 122060556402896) (lf 3178833))) (node (node (node (lf 11074084997) (lf 9664552976) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 1925327) (lf 16040911023)) (node (node (lf 10035389090457605734408) (lf 11275321384) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12550840499) (lf 5704933395) (lf 139105000063196)) (node (node (lf 120407194837147) (lf 15772221512) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472877) (lf 9224371956933029675162) (lf 3244331)) (node (lf 125905424130181) (lf 125908377182341) (lf 13134568226422340206628) (lf 3178845))) (node (node (node (lf 11208302727) (lf 136349911810076) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 15906513101) (lf 811091)) (node (node (lf 99516339626131) (lf 12214362166) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 121510330785989) (lf 211114689265728)) (node (node (lf 12684861595) (lf 136353804124246) (lf 12684861595) (lf 12684861595)) (lf 69823216672815) (lf 14832803997) (lf 3506487)) (node (lf 56628540203047) (lf 118211393167559) (lf 13208364209916567142438) (lf 3408231))) (node (node (node (lf 4899086345) (lf 136350046027806) (lf 4899086345) (lf 4899086345)) (lf 16040452239) (lf 14966989007) (lf 16712130775)) (node (node (lf 3691241495) (lf 117660629778496) (lf 3691241495) (lf 3691241495)) (lf 4094124083) (lf 119311441649815) (lf 3383707)) (node (node (lf 10671546511) (lf 16912449643) (lf 10671546511) (lf 10671546511)) (lf 12953575613) (lf 14967070935) (lf 3211591)) (node (lf 1384489) (lf 40136939708425) (lf 66527500738633) (lf 3539315)))) (node (node (node (node (lf 1597575) (lf 3309953) (lf 1597575) (lf 1597575)) (lf 876603) (lf 972891882211803272) (lf 16980484269)) (node (node (lf 17043571204103) (lf 105564391079976) (lf 17043571204103) (lf 17043571204103)) (lf 11879653521) (lf 14027432137) (lf 2072701)) (node (node (lf 18790662152) (lf 1597547) (lf 18790662152) (lf 18790662152)) (lf 33538661785629) (lf 1794139) (lf 3178789)) (node (lf 55528894308389) (lf 55531042021381) (lf 15504023779) (lf 3391829))) (node (node (node (lf 13221601413) (lf 9664708624) (lf 13221601413) (lf 13221601413)) (lf 7315234829) (lf 1679437) (lf 16040960177)) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 14430150867) (lf 8523833439)) (node (node (lf 120409073868947) (lf 117661971955796) (lf 120409073868947) (lf 120409073868947)) (lf 139100905971869) (lf 68725718605853) (lf 3178801)) (node (lf 125906229436549) (lf 8412670172895966150788) (lf 130307497681093) (lf 3211615))) (node (node (node (lf 11208417415) (lf 92369580261406) (lf 11208417415) (lf 11208417415)) (lf 4228243495) (lf 15906611405) (lf 2056439)) (node (node (lf 117108525670533) (lf 117659958689846) (lf 117108525670533) (lf 117108525670533)) (lf 1396149973036613654) (lf 990910679573217476) (lf 3227907)) (node (node (lf 12684861589) (lf 15301697636) (lf 12684861589) (lf 12684861589)) (lf 106115691405471) (lf 139103053717661) (lf 3375425)) (node (lf 100617059377319) (lf 118210990497927) (lf 1108016365720846534) (lf 3539303))) (node (node (node (lf 110512261111943) (lf 12080021539) (lf 110512261111943) (lf 110512261111943)) (lf 26941189333009) (lf 13893165199) (lf 16577650871)) (node (node (lf 5838921751) (lf 15772155968) (lf 5838921751) (lf 5838921751)) (lf 12685107379) (lf 8191327264458147414166) (lf 3375385)) (node (node (lf 1302685) (lf 138555109113976) (lf 1302685) (lf 1302685)) (lf 1597507) (lf 14966972575) (lf 3408201)) (node (lf 57727649128487) (lf 12101424440460528091144) (lf 893035) (lf 3449251)))) (node (node (node (node (lf 872488965) (lf 98965710602256) (lf 872488965) (lf 872488965)) (lf 1925293) (lf 876635) (lf 139104127393965)) (node (node (lf 113809185431687) (lf 116559507521576) (lf 113809185431687) (lf 113809185431687)) (lf 3691421747) (lf 14027432081) (lf 8389501021)) (node (node (lf 2293768) (lf 16913031292) (lf 2293768) (lf 2293768)) (lf 95509714830349899919622172) (lf 104576584825608357357961242) (lf 3326247)) (node (lf 88253503491431971867082756) (lf 125907840344261) (lf 57731139264549) (lf 3539285))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 6241755205) (lf 15973843120)) (node (node (lf 12013707411) (lf 125356405981236) (lf 12013707411) (lf 12013707411)) (lf 1387141674136125476) (lf 14430134419) (lf 69827243532351)) (node (node (lf 981886983818403986) (lf 15772319828) (lf 981886983818403986) (lf 981886983818403986)) (lf 1564735) (lf 68725718491165) (lf 3391797)) (node (lf 1026919682631049348) (lf 43435608825863) (lf 125909249589412) (lf 3342691))) (node (node (node (lf 2751537159) (lf 10603749406) (lf 2751537159) (lf 2751537159)) (lf 11879702695) (lf 5436465223) (lf 2056419)) (node (node (lf 954848892909928580) (lf 15772074038) (lf 954848892909928580) (lf 954848892909928580)) (lf 135801968320663) (lf 990910679573102740) (lf 3326211)) (node (node (lf 34636696870927) (lf 15301853284) (lf 34636696870927) (lf 34636696870927)) (lf 105015911309471) (lf 69825364451415) (lf 3522881)) (node (lf 127005875314855) (lf 127008023044231) (lf 1108016365720617126) (lf 3211631))) (node (node (node (lf 756683911430455428) (lf 1597475) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737416572945) (lf 8781650092566125265038) (lf 2040054)) (node (node (lf 47832447049751) (lf 13422362691) (lf 47832447049751) (lf 47832447049751)) (lf 12550824091) (lf 9076798001593970114710) (lf 3490073)) (node (lf 1286289) (lf 811075) (lf 14967087321) (lf 3162443)) (node (lf 10920940892388331929608) (lf 12101532530700077006856) (lf 1941739) (lf 3187075)))) (node (node (node (node (lf 4630814725) (lf 13087408144) (lf 4630814725) (lf 4630814725)) (lf 128655344124076) (lf 1794253) (lf 69826438291503)) (node (node (lf 927837191354310790) (lf 11275165736) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405331) (lf 1712273) (lf 139105067180253)) (node (node (lf 50029859676187) (lf 117661166649416) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021021) (lf 16846151899) (lf 3506473)) (node (lf 95119098552453) (lf 125907571875973) (lf 59930430971941) (lf 3473751))) (node (node (node (lf 2617434119) (lf 116558702215196) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 7315496973) (lf 15839396016)) (node (node (lf 14161207443) (lf 136351522422836) (lf 14161207443) (lf 14161207443)) (lf 103366241173652) (lf 186923151433810) (lf 8523849793)) (node (node (lf 51131384569869) (lf 125358687682646) (lf 51131384569869) (lf 51131384569869)) (lf 69823350956079) (lf 139103053766869) (lf 3522869)) (node (lf 56628003282983) (lf 56630687948871) (lf 57731273252903) (lf 3457381))) (node (node (node (lf 40133315338245) (lf 117658348077086) (lf 40133315338245) (lf 40133315338245)) (lf 11745419407) (lf 7449731143) (lf 1859763)) (node (node (lf 2080563219) (lf 12885450816) (lf 2080563219) (lf 2080563219)) (lf 1107986125593821334) (lf 1540282755446358038) (lf 3457285)) (node (node (lf 86441664369572064459407374) (lf 138553901154406) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1581121) (lf 52232641437727) (lf 3260741)) (node (lf 127005875298439) (lf 8486466157489704943750) (lf 57731273498665) (lf 3482023))) (node (node (node (lf 24740957921293) (lf 15301640227) (lf 24740957921293) (lf 24740957921293)) (lf 12953460911) (lf 1513254010252525640) (lf 2056315)) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026805) (lf 14564384969) (lf 3440925)) (node (lf 303139) (lf 1859779) (lf 1827025) (lf 3293515)) (node (lf 792726454291169416) (lf 119310502125705) (lf 68726792429645) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb824bac3b909b9 0xb7216cc2d90caa 0x128c26f42e1854a 0x1eee3fe87ba92ef) (w 0x1bbc373879909c5 0xa5c1594979822a 0x25f6402879892f7 0x1924166497f8eda)) (q (w 0x20143a049818b8a 0xb2c4c2c6ef1307 0x1fea4c3c2970222 0x197c2e847fb8ffa) (w 0x3bc08849898caa 0x22c04b80ac9317 0xcc1d64097885a 0x1a9c26784d10c0e))) (q (q (w 0x1bba4c6c4b10d12 0x264626f898f92fa 0x137a4c9c067022a 0x196426849958c96) (w 0xa5c16549978d4e 0x12fa4cdc0f71333 0x2014401499d8946 0x13bc32984f49007)) (q (w 0x13d62b583c709df 0x34c4cfc39d09a5 0x268e18482b29343 0x181c45b49a58c96) (w 0x193c35349a79182 0x26ae0ba88689353 0xd5410f49ad91e6 0x162c2e0434f869e)))) (q (q (q (w 0x1bf63fe86fc86ab 0x26be3cc88050f19 0x219c4d8c17511e1 0x1ce43f786fe9367) (w 0x26de3fe8750936b 0x161a4dcc7f90ef1 0x26bc26049bb8932 0x26fe25184dd137b)) (q (w 0x1f8637387e10c99 0x1e7a39cc7ef0e71 0x1cd24e0c7cb0fbe 0x191c2d449c39306) (w 0x271e3fe878e938b 0x26de1b289b70e6d 0x13ca4e4c66f05b9 0x1fbc3c849cb879a))) (q (q (w 0x51426186ff0f23 0x273e2b684f0939b 0x87a4e8c395099d 0x274e0ce81a512a2) (w 0x1d3a4eac3cf09dd 0x1ce415c49d79306 0x87a3a9c3650ea6 0x1d0416442838506)) (q (w 0x276e14b82b493b3 0x19ea4eec6671295 0x181c35649df8cd2 0x1b86370870093c3) (w 0x106439487b10efd 0x199c33c47018422 0x27960ea82de93c7 0x32c4f3c2a9057d))))) (q (q (q (q (w 0x27ae146836c93d3 0x1aaa4f6c3250d55 0x27c629489ef85fa 0x1cae10886d90e55) (w 0x27ce39b87fd0fd9 0x1aaa4fac4af09a1 0x1a2c10f49f7865e 0x27ee2a784d093f3)) (q (w 0x27f620584430819 0x1cda4ffc233043d 0x244c0094a018ffa 0x280e30686ac9227) (w 0x1ecc39e4a058aa2 0xad4504c795140f 0x1e4a506c4c11417 0x1304507c7bf0fbe))) (q (q (w 0xcbc15f4a118b52 0x28560e782d89427 0x13ca3cac7b30f29 0x17f43564a178cc2) (w 0x286e4e387ec9433 0x20143e24a1d8982 0x28863038634943f 0x502511c6890a4d)) (q (w 0x161a512c73d0dc2 0x192c2604a278a92 0x1ca639482109453 0x27da515c1d9040d) (w 0x11b43154a2d8a96 0x28c62258634945f 0x28ce30782850c7d 0x1d0a51ac64f0d55)))) (q (q (q (w 0xa5c39b82cb0dba 0x216400946dd93b6 0x28de33782de90b3 0x81a509c2a51425) (w 0x1ce43ff4a39851a 0x28ee3f787fe8e73 0x1c6a51ec33d0591 0x16da51fc7370ffa)) (q (w 0x1a343314a418736 0x2916284867a9487 0x1f5a523c64b0565 0x26e631084191372) (w 0x1e7640387ef0f39 0x18f2403c6650ce9 0x1fa43674a4984ae 0x293600287271497))) (q (q (w 0x293e18e832d043d 0x10640028a4b0ef5 0x29463f4877a9497 0x19da529c2a50581) (w 0x1ff43b74a558cca 0x184c2d94a578f1e 0x296e14b82c894b3 0x297618f8331043d)) (q (w 0x1b5a52fc18f0b51 0x191c2d246d78db2 0x298611c821e8db3 0xb8416082bf06ae) (w 0xaac3314a63854a 0x12f41c085b294cb 0x1e863d987a094cf 0x31c4f34a698e8e)))))) (q (q (q (q (q (w 0x31e0638a1293cf 0x284a535c2ab043d 0xcf452d4a13819a 0x29be32384c094db) (w 0x238a538c6890cc5 0x16ca539c8e9070e 0x8dc31a4a758c12 0x13f433a4a778c7a)) (q (w 0x29e653484e289fb 0x29ee31a8a770c31 0x1dca53eca690599 0x29fe38f87738f66) (w 0x45c37cc6e50df1 0x2a0e1c384bc9503 0x123c8c7910ffd 0x2762367c6d10d9e))) (q (q (w 0x19441746d18dce 0x276637881168fff 0x2a1612e825706d9 0x2a1e15a864b097d) (w 0x1862544c4790c69 0x2a2e31b863d088e 0x290a546c5eb07e5 0x1ac5464a43896a)) (q (w 0x22c41c388b6951b 0x2a4606e8110951f 0x2a4e46883871195 0x29ae0ee8a6b05b9) (w 0x198a54ac2a50579 0x1b943904a9785ea 0x1d2637287488e43 0x1cfa54cc1d3043d)))) (q (q (q (w 0x293410846e58dca 0x29360d58a948e7f 0x232a393c7270421 0xfca54dc89503ae) (w 0x1dec20c4a9d80d6 0x2a7e18c821e8ef7 0x45a550c1270a4d 0x181c2da4aa380aa)) (q (w 0x1cdc3fe86f0954b 0x2a9e3dd876e8e6f 0xafa554c7bb0e35 0x8e415f4aab8062) (w 0x2abe1a48986955b 0x1f7c3b84ab181ce 0x45c559c6f50ee3 0x2ade52b84c0956b))) (q (q (w 0x2ae603580671029 0xb3a55dc6150b69 0x261408a4abd81ce 0x2b064e386f0957f) (w 0x2b1608b8ac38982 0x1b2636586c90009 0x1cd2365c3491579 0x1f7c38e4ac792fa)) (q (w 0x1382564c6f50e3b 0x128c077898b131e 0x2b3653e84e09597 0x442567c6e50569) (w 0x12fa568c4bf1582 0x1fbc3794ad39582 0x2b5615582fa8de7 0x214a56bc33b059d))))) (q (q (q (q (w 0x1cdc15a4ad981d2 0x2b7614b82cc95b7 0xb3256fc3a70b6d 0xaca373c6e70e82) (w 0x452503c6f7140e 0xe9c26b4ae19566 0x12cc156866295c7 0x23140eb888e95cb)) (q (w 0x2ba6402871895cf 0x12bc27847418e82 0x27612f809c95d7 0x1382576c0dd09c1) (w 0x2a7a168c2d114d2 0x270c1594a9f8642 0x2bc639081f295df 0x1ee2579c4af09a5))) (q (q (w 0x4a40b54af5900a 0x169a57bc35701f6 0xb4257cc2b50c92 0x2af2168c34901ee) (w 0x7da57dc0e7157e 0x15842714afd80d6 0x191c2e04aff8772 0x14d44ce4b0189c2)) (q (w 0x2c1605980d69607 0xaf2583c50113c5 0x8dc354865b0466 0x2c2e4c7810e9613) (w 0x14d425f4b0d95fe 0x47408f8700961f 0x2c4e560810e9623 0x1e764bb879d0d75)))) (q (q (q (w 0xd6a58ac5070cf1 0x175258bc213042a 0x42a58cc6650b1e 0xfda58dc009000e) (w 0x2c4c2604a5794ae 0x1ef651d87bc963b 0x2a5251dc56b09d9 0x2bca555c2a51556)) (q (w 0x159c2764b1f89f2 0x12dc2794b21896a 0x1302591c66f01fe 0x244a4e2c387138a) (w 0x15f42794b2581fe 0x15844b84b2789ee 0x25dc4d784be9653 0x1ac03288209657))) (q (q (w 0xc944b48a9e965b 0x2b4e569810e965f 0x19ea598ca730981 0x6cc15e467b8a16) (w 0x1f1a599c215054e 0x14c16f47c78ffa 0xc44894b3580a2 0xa9415f8a950166)) (q (w 0x187430f8700966f 0x2ce624c840e8c3f 0xfca59dc50b0cf9 0x163c2e8497f92fe) (w 0x2cfe0dc85c2967b 0xee44ce89af09c1 0x1e4434e49af8946 0x169a261c4c30f23))))))) (q (q (q (q (q (q (w 0x18040c5869d0f7a 0x2d063d987c08f7b 0x50a5a1ca0f0b49 0x1f7c3e54b45823e) (w 0x2d1e29a89ae8f97 0x13023c7c7c70f1d 0x1f1e1f084a3151e 0x1f123dec3150f79)) (q (w 0x24439f47c595d2 0x57408e811b011e 0x1584434408f82b2 0xb7a574c94912e6) (w 0x1efa5a4c1b901ba 0x196c15f47bf8fbe 0x2d360ee82da9697 0x13c25a7c34d043d))) (q (q (w 0x13e45754b518b06 0x2d4e1c085a895d7 0x2d5601280270589 0x2d5e2f685e31245) (w 0x24ea5acc6070d51 0x2bd43cc4b5b8d7a 0xee41c384e10b52 0x9644ff47998b16)) (q (w 0x2bd602485d493ff 0xb025aec65f0579 0x126431e4b5f8cbe 0x2d8e228808a96c3) (w 0x2c4236bc6d70009 0x2d960a1814500fe 0x2d925b3c56709dd 0x24c0488b11062a)))) (q (q (q (w 0x1bfc384815d02b2 0x163c33585d48dff 0x2da635e88dc8e13 0xd6a5b5c1df05bd) (w 0x6bc1604b6d85da 0x2dc613082da96df 0xa94170825d05bd 0x2dce244863c84bb)) (q (w 0x193c345825d043d 0x2dde2c585c296eb 0x2db25bcc66d05c1 0xb025b6c2e104ba) (w 0x2adc1f94aad955a 0x1d5e3ac8756956f 0xee45bdc58b0b89 0x9745318b6c96fb))) (q (q (w 0x11da531c2a5057e 0xe6c0d940998132 0x2dfe16084d316db 0x1bda5c0c4990819) (w 0x2d042d44b839682 0x2c7408786470dee 0x2e1600380d69683 0x13c16d4b87801a)) (q (w 0x1f263f787c89713 0x87a3f7c54509a1 0xcd25c5c3270636 0x173a5c6c2130432) (w 0x128c5954b8f8b1e 0x2e4613f8b8a9657 0x2e02386c7590e19 0x29443ae4b9387a2))))) (q (q (q (q (w 0x16e2528c3930832 0x2e5e3538b958cae 0x2e66495838712a9 0x18aa026c04d0139) (w 0xdec1ef409d8bf2 0xf6e1bd83da87bf 0xf622c8c37f0b21 0xde41d443d986f6)) (q (w 0x12e61be84b88753 0xeaa1d7c379075d 0xde41d643ab86f2 0x13d627f84f4875b) (w 0x18621eec37b07b9 0x17e451746198bee 0x28be33482e08c57 0x19da27ec66709f9))) (q (q (w 0x17bc3024b9b8cd2 0x180e2f786028c0b 0x7320e4c1810391 0x6040e541cd8302) (w 0xa8e0c182a28397 0xf0a1c9c3710725 0xdcc1e243c386e6 0x65e0bf8196878b)) (q (w 0xe42311c5f10c45 0x17c4310439186e2 0x16362f9858c8c43 0x66a0ccc17f0331) (w 0x1bc515419b82fe 0x2df62ee8b7c9457 0x2b5a57fc0e915fd 0xcb45844ad781ee)))) (q (q (q (w 0x29ae3368a6a9613 0x187a4c6c4291319 0x3c04b461f8be2 0x1b5636a8004812f) (w 0x12366c6cd0009 0x1b6c01040058da6 0x1b6e36f80208da7 0x842010c6e30041)) (q (w 0x1c9410846df8e46 0x8c639682308423 0xa8a371c7310545 0x1ddc20c42a38e66) (w 0x1c963bc84188e47 0x1062396c77d0831 0x1e0420c47318efe 0x11063c184408833))) (q (q (w 0x145a231c78508c5 0x1edc2c645178f4a 0x16363da858c8e67 0x19323bbc7e30c99) (w 0x1f9432647798fce 0x1c1640287048c9b 0x8c2369c7fd0da5 0x1ff422042318ffa)) (q (w 0x145e3fe85168883 0x1bb23bbc7fd0eed 0x1f7c36d46ed8fbe 0x1bde3d986f68db7) (w 0x1c0a385c7b30e15 0x1d6401047038eb2 0x1d663fb87648043 0x1b7a3b2c7f70f59)))))) (q (q (q (q (q (w 0x1fdc39146df8fee 0x1b363fc86cc8e47 0x1c92108c7f90421 0x1fa438847258ff2) (w 0x1d763f4875c8e23 0x1d7a3b4c7e90ed1 0x1f6c002475f8fb6 0x1cb63ed872c800b)) (q (w 0x1e2a3b0c7b10ec1 0x1ec436a477d8f62 0x1cc63d887308dab 0x1baa38bc74d0e2d) (w 0x108c00946eb8e9a 0xdf61be80128847 0x4a1bcc3790025 0x243c009474d90ee))) (q (q (w 0xdbe1b780128eff 0x4a1bdc37b0025 0x1074009437f86fe 0x10a62148012883b) (w 0x4a3c0c8930025 0x23e40094783920a 0x1e2e47e80128f0b 0x4a3d2c8e10025)) (q (w 0x246c00947ad922e 0x1ece48080128f63 0x4a3dac8c90025 0x22bc00947b79212) (w 0x4e40f80128fb7 0x10b2008c0110859 0x3c216400b8016 0x10b60c28732801f)))) (q (q (q (w 0xb622c6c1850b19 0x107c4c6473394d6 0x25e00380968fbf 0x2be23ccc5dd0f31) (w 0x63c2d647e3831e 0x12cc1ce837c8fcb 0x1f9e2a284d109ae 0x1fa62f685e91241)) (q (w 0x1fde14d82990e7d 0x1fe624c839b081d 0x2c00780111225 0x1eec2d347fd92ca) (w 0x12641cf840e900b 0x21de33685d4903f 0x1d24165489383ae 0x1a2c1428332915f))) (q (q (w 0x1ab4464c6a70c7e 0x27cc15948e18c0e 0x69415482c091f3 0x240650e867291fb) (w 0x17bc11284390e01 0x22e2482c5a70b52 0x1b3a484c8b10772 0x137c27184ab0776)) (q (w 0x20423e8440921f 0x11062ff8537070a 0x11f62af85590e61 0x245e4ab83871259) (w 0x255a48dc1a30581 0x216a4c6c92d0bce 0x232a4f9c8610bce 0x247250ec8d10bce))))) (q (q (q (q (w 0x25ca535c9310bce 0x2e763618af98d82 0x22da5cfc4890b0d 0x24aa5d0c8b10bce) (w 0x27325d1c9550bce 0x266a5d2c38f00fa 0x2e9e19d829715de 0xa9c5d4c0310579)) (q (w 0x1d6c1c84b339666 0x129c2528a4a9757 0x2ebe55a83f6975b 0x45c5d8cac10989) (w 0x271c51482b29767 0x8dc4fc4a299402 0x1cfa11bc6ad0d56 0x6ca39fc1bf038a))) (q (q (w 0xaf415f8031047a 0x27e635686ab0cb6 0x2cce1538b33057d 0x13ca5dac0e10d9d) (w 0x70c5bb4bb78cb2 0x2eee14f82ca9773 0xd4c16e4bbd81c2 0x219c33782a5020a)) (q (w 0x1c743f84bbf91b2 0x2f0e2948a189783 0x2f1646e835310d5 0xb2a5e3c0df0221) (w 0x260c25f8bc98c96 0x44437886ef138e 0x1a2c3554bcb81ce 0x2f3e226808a979b)))) (q (q (q (w 0xdba5e8c1c30b89 0x27425e9c0cb01a6 0x34c2684bd58a9a 0x15cc2b887fc97af) (w 0x3c00887a48ae3 0xe1c1fb45738016 0x7041664bd980d6 0x2c00787b097b7)) (q (w 0x3ac5da4bdd92da 0x2f7e07382ca976b 0x4324eac10313a9 0x40c4894be180aa) (w 0x41c5924be381fa 0xdd41b884bc964b 0x1c8c3e8860497cb 0x17bc112843517cf))) (q (q (w 0x2f9e2f78be6886b 0x1b7c3974be9844a 0x1c8c3c3427984f2 0x19ac1e684ec8e5f) (w 0x2fae11286048f0f 0x2a325f6c2a5057d 0x169a5f7c37306e2 0x9845274bf18be6)) (q (w 0x3fc3d64bf38bf2 0x91c1674bf5820e 0x1042e242498492 0x9341238b768083) (w 0x2fde0308116849b 0x169c5fcc7bf0fe1 0x17025fdc58b0ce6 0xc8c4244bfd88c2)))))))) (q (q (q (q (q (q (q (w 0xc945f64849864a 0xaf401881b297ff 0xfc0204c0197fe 0x10637c87f4807f) (w 0x1692601c673022a 0x1ac0fa4c058b16 0x30261928a94980f 0x16b2605c43d17cd)) (q (w 0x1692606c437087a 0xf342e74c0f887a 0x304e2c5803e9823 0xfd260ac49d0811) (w 0x17bc5f84c1780d6 0x306601a837897e3 0xb8a60dc06b022d 0x183c0d94c1d83ba))) (q (q (w 0x2ffc01886ad183f 0x308e1928c219812 0x1e0a058c0b1097d 0x30960058011001e) (w 0x309e0c8806103f1 0x30a625784fb1395 0xb82615c6f70221 0x34c3d64c2d8cde)) (q (w 0x1bd438e81f6985f 0x45c56481f89863 0x30ce3b987f29593 0xb8a61ac27f043d) (w 0x23bc2b94c37820a 0x30e63f886728ae7 0x30ee2f785f30b49 0x1fc261ec0e70599)))) (q (q (q (w 0xdea3f8c6730f96 0x1f4c3014c3f8022 0x1da43bd47d38e62 0x9b413987289883) (w 0x189c0ee85d09887 0x2c00787b2988b 0xdb2623c9450022 0x27c0564c4986a2)) (q (w 0x19bc59284f09897 0x32c5568b7e989b 0x13ca5bfc9a10552 0x313e33783cf020e) (w 0x13ba628c4a50979 0x7da2b8cbe30ae2 0x2aa40fa47c58f8a 0x2aa62c581c30b52))) (q (q (w 0x2f8e19180d117d9 0xb3a629c1c303e9 0x1a243fe4abf957e 0x2ee422f85c498ab) (w 0x315e0e1858b0bbe 0x316627d84af0f0d 0x316e08a89850d95 0x17542e78261043d)) (q (w 0x1aac30786570d16 0x18943fe4c5d8d5a 0x316e0738c5a98bf 0x1032630c33706d9) (w 0x123c3fe4c63879a 0x11241d64c65890a 0x32c633c4d109a6 0x1a2c3544c698012))))) (q (q (q (q (w 0x2e0e5c1811698d7 0x31b654a8aab0365 0x1aa2637c6270bad 0x87c5278c718c1e) (w 0x13b4028810898e7 0x6f40fb4c7589e2 0x31de0078c18837b 0x112463cc00b0759)) (q (w 0x1f3a63dc4d109a6 0x271c2604c7d8e92 0x1b46368871898ff 0x2f764b6801117b9) (w 0x281257dc33b15f5 0x1f142e24c81865e 0x1f162ef858b0386 0x30d2641c6f30219))) (q (q (w 0x19742ea4c35850e 0x1eec2d24c8589ee 0x32261488828990f 0x30fe1e383cf187d) (w 0x2682645c0cb06f5 0xe642074c8d895e 0x16462fd8590991f 0x324620680290809)) (q (w 0xb3a649c3af0809 0x32c2694c959306 0x2ea65d482be992f 0x101a64cc0dd059d) (w 0x124603883990922 0x13ba281c50313c5 0xdf24f1c3cf020e 0x1be43e74c9b896e)))) (q (q (q (w 0x2d361ac8b4c993b 0x217a64fc3b10819 0x307c15e4ca181ce 0x193c32a86a91752) (w 0xe142ff85a4983f 0x328e5f288fa870b 0x3296073833b0595 0x112c1d64ca78c96)) (q (w 0x32ae0c382029953 0xf0a656c3b107dd 0x115c2e043c38086 0x1f5c311445b88b6) (w 0xdc41f688f6995f 0x73c16d4cb186e6 0x32d611581969967 0x1aaa65bc46b07bd))) (q (q (w 0x151426b4cb98af2 0x32f630386a69977 0x19b45b54cbf8d12 0x190432384c296d7) (w 0x19061c383f28987 0x18fa57ac04715e9 0x17f42d24cc18c12 0x331630786ac9987)) (q (w 0x331e44a85e11139 0xe4a5b6c39d16d9 0x13523adc6c90eb6 0x6ac2da4cc98962) (w 0x25f44bb4ccb8c16 0x333e2c785b4999b 0x13ca5b8c26516e1 0x2e245174cd1895e)))))) (q (q (q (q (q (w 0x2df2517c2a50cd2 0xe1c2624b89943e 0x335602781e299a7 0x2f9a66bc1b905b1) (w 0x3b436b4cd98456 0x1dec20c890f01c6 0x138c4e085c099b7 0x181c4d4867699bb)) (q (w 0x1c46388877a99bf 0x133a670c9c10b89 0xe1c5084ce3895e 0x339e2c585dd19cb) (w 0x33a6282839b099d 0x2c024fac4f913e9 0x27fa580c97d143e 0x95c0f149ff869a))) (q (q (w 0x27fc54a4ceb85b2 0x33b628389de93ff 0x18fa677c5450d59 0x2d0c2604cf18932) (w 0xcae1958a4c99e7 0x334267ac0cd16dd 0x1b642604cf7820e 0x33ee241858699f3)) (q (w 0x145425f4cfd8ad6 0x3bc2704cff8a22 0x340e033881c9a03 0xdcc23c849f07de) (w 0x340c08a43ef86e2 0x31245a74d0382ee 0x260c3f54b4f86da 0x341e615873c9a0b)))) (q (q (q (w 0x1342684c6ab1229 0x442685c4cf0066 0x1be40884d0d9762 0x2447e83ac9a1f) (w 0x344e2848d0a9a23 0x344c26880b506dd 0x344e28e85230a12 0x34561ba83731a01)) (q (w 0x1e8c68bc6f91315 0x306268dcd151a33 0x2f4c26a82c11a22 0xa5c0e188ad1122) (w 0x342a688c2cb059e 0x215c095836f0a0e 0x1e8c3a48d110692 0xdcc68980ef1a02))) (q (q (w 0x1474291841f06ea 0x195448c8665120e 0xdc41ba84c09a23 0x34543cd89c71a27) (w 0x19dc68888fb1a3b 0x34464638b0711fe 0x246268fca090565 0x348e48a8d218d7a)) (q (w 0x149469089ed1229 0x1fac3394d258a3a 0x34844884d2792fa 0x13fc2c34d299a22) (w 0x27bc4bd4d2b8932 0x13043cb89ef8dca 0x352696c37106ea 0x134426780b50066))))) (q (q (q (q (w 0x23fa697c51d0a46 0x34bc27c8d319a02 0xca4159873512fa 0x34b447d86ab05fa) (w 0xdd41b98d29122a 0x22b414b851d0a4a 0x344448888c71a4a 0x33c1ce84d69a4b)) (q (w 0x34b617e82b29a53 0x34ce48a8d2f8d56 0x181c48185e70b49 0x34d61bb83710bfa) (w 0x237c69bc6c11231 0x34ee24c88f69a73 0x237c6888d371221 0xf242e74d119a4a))) (q (q (w 0x34f62f485a89a4b 0x245269fc1a50589 0x19ac6084d418d86 0x44005836e9823) (w 0x240a6a2c4891a87 0xc8c09b4d4796b2 0x2fe42d44d4985e2 0x22442f48d4b8ce6)) (q (w 0xdcc2f683f29a9b 0x19ac2794d4f86e2 0xdc40c78d3c9aa3 0x1fb43394d3d86ee) (w 0x355611e81b09aa7 0x2f424e5c66b1395 0x1aaa6abc37706e6 0x124c6a24d598652)))) (q (q (q (w 0xaa40d1836e9a8b 0x34026adc2bf058a 0xc941624d5d9a4e 0xdbc0d18d4c9abf) (w 0x35360c3837706e2 0x240c6a680c1057d 0xe6c2694d4d864a 0x358e0ba81349ac3)) (q (w 0x1ab4354854b0d16 0xc946af8d4d0c0e 0x32426a6cd231a22 0x8026afc3cd0932) (w 0x22440dc8d65851a 0x1fac50f8d5716f6 0x240c1b985db0ce6 0x15414682089acf))) (q (q (w 0x1dcc5f783f31122 0xdcc2f386730fe6 0x2ea25f7c90306e2 0x3524066813705ee) (w 0x34446a680b506de 0x19fc3498d08819b 0x1e3437287e10566 0x33c47d84c10f2e)) (q (w 0xdc41ba814b029a 0x5d4099414b86ee 0x2d445682970296 0x344405a836f118e) (w 0x5a4084414b819a 0x13ec62c89cb0176 0x179c2ed88f7120e 0xca4691414d895e))))))) (q (q (q (q (q (q (w 0x23fc2f38d5c82d3 0xbde28284f911ee 0x14143dc8d3511ed 0x196433f84d10fc2) (w 0x24542a786ab0d5a 0xddc1ba81691a42 0xdd41b982f682d3 0x1f0c3728d3285ef)) (q (w 0x134447b8d350cb2 0x151417b87e7132e 0xbde481868f052e 0x1a442d2814d1a61) (w 0x1cec4be87e10f7e 0x245418982b30e6a 0xdcc0b4883b05ee 0xa5c1bb837106ea))) (q (q (w 0x240c06688ad118e 0x3244649414b8296 0x126427f860d029b 0xa341e6816999e2) (w 0x176c48a88f7120e 0x1a4c47f88910bce 0x25ec68a8d3d0ce6 0x25f43f087bf0fda)) (q (w 0x1e343c989c70dca 0x52c47d84c10f2e 0xddc1b883751206 0x33445688c7052e) (w 0x1f843c68be48297 0x33bc294867f11f6 0xddc1ba89e10d52 0xca46b142f78c0e)))) (q (q (q (w 0x1af448a82f705e2 0x22b446382971232 0x336688814b019a 0x1e8a0a5c3ef1a75) (w 0x33469c42f7915e 0x4e40b78136819b 0x196435583ef85e2 0xdbc28385451a16)) (q (w 0x22be57887c28d23 0x1f82578c7bb0b55 0x2f961bb83750cfe 0x1aac345816f0271) (w 0x2eca09cc3ef0a96 0x23fc27a88f700ce 0x5cc0b0881d1596 0x1aac29485490016))) (q (q (w 0x4e409b813305f2 0xdcc34888fb07de 0x34444638371121a 0x4e61b780cd1222) (w 0xdd45f2878d0981 0xbe647d829706e2 0x34321f7c6e50f85 0x151447d80e706e2)) (q (w 0x4a6294812910ae 0x1aac09481491ac5 0xacc4da81428253 0xafc45682970612) (w 0x464294854b1076 0x237c35580b50182 0x2b2c47d41298252 0xaca0a4c3730a0e))))) (q (q (q (q (w 0xbe2348c7e10e6a 0x1fbc17c49b58a0e 0xbe615f88ad136a 0xbe24dac501139d) (w 0xbe605a80c10186 0x1d0a4e7c29717bd 0xbe40944c938eee 0x199c4da81348253)) (q (w 0x564385873c85f3 0x22b419d80e712f6 0xbe4092832f10ae 0x30c08c84f10aaa) (w 0x199c17882fd0176 0x5243f741258a02 0x49447f8d1d11f6 0x1fba092c0c3016a))) (q (q (w 0x28a43cd42f98a0e 0xdc417c88fb1a2a 0x23fc33389b485f3 0xc9409a88ad05f2) (w 0xbc409288df0652 0x30c05d812905fa 0x34444638139016a 0x134a092c0cd1222)) (q (w 0x81a094c4d10892 0x24346a24139851e 0x1f343b98a8c85f3 0x342614b8776936b) (w 0x271c5818d031075 0x34043d1879b0df2 0x141c47f88fb01de 0x19f41ba83730a02)))) (q (q (q (w 0x23fa41dcb3b11ee 0x20ec4884d03879a 0x49448a88c7019a 0x4961a489ce819b) (w 0x20ee276805109e1 0x40c688c3d509dd 0x152c2a48133001e 0x1c2c3a34d1d801a)) (q (w 0x34c608184f69a43 0x1a9a699c04f09e5 0x34ee32783ad0896 0x34f6303860d0759) (w 0x19f26a2c0670229 0x231c58388ff0292 0x12bc27d8bd48293 0x1a2c29281369a93))) (q (q (w 0x353618982b28a4b 0x19ca6aec485081d 0x5d40984d638bda 0x231a6b4c6ab05e2) (w 0x15b40994d6b9a36 0xbc43554d6d8a42 0x14946b44d6f8262 0x160c68e4525801a)) (q (w 0x5e46b685250a3a 0x23fc69c800d121a 0x3340a489111ad6 0x193c32c883a819b) (w 0x56469082ca8a3b 0x27562b689d48a4b 0x17b43398c331a9d 0x347614b8d4c9867)))))) (q (q (q (q (q (w 0x52448880cd1a45 0x13fc68d88fe819b 0x344c47d4d1b918e 0x3486146863e9a27) (w 0x19cc2f688911a6a 0x1efc3f6814b8296 0x23dc3c989c70ee2 0x1dc43f5814a9a6b)) (q (w 0x1e6c3cf897d0f76 0x344c27c88ff1a02 0x231c1ba83731a6a 0x34dc46f8d1b11ee) (w 0x1b0c46f414b9a46 0x30ce0358c329a37 0x1014259804906f9 0xe6c6748a41004e))) (q (q (w 0x30cc47b84990ff2 0xdd456181109867 0x1945624ac386e2 0xdc41ba8173103a) (w 0x2b160738ac2903b 0x30cc47d881d10ae 0x2b1656288c6903b 0x215c619c1751a35)) (q (w 0x11c03c4ac5958a 0xa340bd82090402 0x290456f86c311be 0x181c48a8ac511f6) (w 0x207444881a50b6a 0xbe240ec8c70296 0x178448042f9801e 0x344a562c37106ea)))) (q (q (q (w 0x344e25d87ed138e 0x23fc073856d10ad 0x12642c38acb1586 0x241c1b98ac511ee) (w 0x231c0a5881d0b1e 0x1fd40738d0e958b 0x2454619867310ae 0x23dc2d785e10d4e)) (q (w 0x2b1447d8ce9099e 0x195c32e858f120e 0x16be0a588c7103a 0x207647b806b1a9d) (w 0x34523f8c7f11aad 0x2e041e788ff1a4e 0x2b165c989070bb6 0x30ce1ef846b0b0d))) (q (q (w 0x16aa68dc28d1a71 0x18f42fe85cd1956 0x12641bb837119e2 0x2b145c08d1b1866) (w 0x34543cd87bb09b2 0x17a433945ab8932 0x25f43f585ab1122 0xb9410f45ab9a2a)) (q (w 0x1c3c142827d0dbe 0x186c12881970c72 0x17042e285fd0456 0x1eec50f85a90b4a) (w 0x224433987ed0fd6 0x318c48385db0fe2 0x24341b985ab11fe 0xdc4000890b10ea))))) (q (q (q (q (w 0xb9624c82af06ee 0x2f4c2d5c4b309a1 0x112c68d863e90eb 0x1bc1b78875075e) (w 0x240c17280290932 0x242e463814b0b5e 0x37447f84af1395 0x344c08a8d0111f6)) (q (w 0x1fd43f586f912fa 0x17a43f88673120e 0xb9402a890b1122 0x16bc481837506e6) (w 0x340a172c8c70296 0x1fac4be84051a02 0x17a43f88673120e 0x12641ba83731122))) (q (q (w 0x23fc07789788fe3 0x176c2aa8907079a 0x23ec68986730b0e 0x1bc039836f10ea) (w 0x1fc4207840500aa 0x231c1b9849905ca 0xb962d789030296 0x1c4c3be80670901)) (q (w 0x65a1b7c4110826 0xfcc115836f103a 0x1dcc2d485a51962 0x19cc3f687f30f76) (w 0x240c17288f70bce 0xdc400083730b5e 0x3502000c2af06ee 0x1fb44e38ca30a8a)))) (q (q (q (w 0x241a0cbc5290ce6 0x2fbc47b8d6718b2 0x61c47f819711be 0x25f465185a91a2a) (w 0x1fb43f589c70f76 0x14a41bb83710ce6 0x35a0cbc5930af2 0x14f46ad8ba90022)) (q (w 0x85415386190a8a 0x189454f836d06ba 0x18f4515844f0c4e 0x5d40bc828d0c7e) (w 0x224469c8585121a 0x176c2f488f7120e 0x42c981970bce 0x1a2c61a4197918e))) (q (q (w 0x181c192863f0d52 0x237c48c86bd122a 0x16140cb89031a6e 0x350a000c001121a) (w 0x181c6354197801e 0x122448682f885cb 0x65e486819685f3 0x16da1b7c4b31ac1)) (q (w 0x159c51144118b1e 0x16be50d86728827 0x318a3bec5e71a8d 0x340447f87f19546) (w 0xdcc26087970df2 0x241c47d837106ea 0x12645ac89030bb6 0x19cc5f2877d11ee))))))))) (q (q (q (q (q (q (q (q (w 0x1e344e3897d0fda 0xa5c1b883750982 0x52c00088fb115a 0x347c260477d918e) (w 0xbf41b88375103b 0x22b446382970efa 0x1df669188fb0002 0xbf468a8ac70565)) (q (w 0x1a2420986ab11fe 0x12c448c86bd122a 0x22b44638297019a 0x18f2066c77d0002) (w 0x65c13f88758c52 0x1aac2258b8b05f2 0x18f247dc90d0d4e 0xbe40cb858708e2))) (q (q (w 0xacc17e86ad0896 0x1a2c5f28c350e6a 0xa5c48684cf11f6 0x9a40dc82d091f7) (w 0x15bc239836710ae 0x65c13f86290b0e 0x23fc3068b8b05f2 0x196425786a70d56)) (q (w 0x1b0448a88df11f6 0xdd448683730d7a 0x52c0668919052e 0x1df44638001115a) (w 0x42a28d228003 0xf2420240018efa 0x52e32c86a6819b 0x110c2238197899e)))) (q (q (q (w 0xbe619e82ca85a3 0x600081491221 0x8220a4c32f13c1 0xe6c2024473830e) (w 0x18da3bec3c7090a 0xe6c67148578c52 0x231e25a84f0915b 0x19742db8d550b65)) (q (w 0x241e33782e291f7 0xb7a485c545099d 0x99410f490d83ae 0x182e30585b49437) (w 0x28aa511c1a514a5 0x112c1d74ac5851a 0x18da563c4051922 0x2e463038b591722))) (q (q (w 0x1e2a5e9c9950599 0x24dc007800b0022 0x13c41eb8c9a97cb 0xaf25f7c66b09de) (w 0xa0a619c1a5054e 0x9f431b428384f6 0x31ae3568a5d0c4e 0x326e0e9827d040d)) (q (w 0xf7a651c66d05b5 0x1014207846d0092 0xcc26683ae9963 0x30a63358c2899c7) (w 0x2982532c66d14c9 0x112435389e10d16 0x16d413080350756 0x2c6430385cf0b66))))) (q (q (q (q (w 0x19d42858b150b1e 0xd40d84a618cca 0x344e2d982391a07 0x9440e44d1b8b6a) (w 0x224a691c5c10b8a 0x121c04c4d358b1e 0x14f425a84128133 0x120c246800e8827)) (q (w 0x34de4ca82ca890f 0x34e64be898301de 0x8e016802303fd 0x27423fbc7f70565) (w 0x128c68049d18a86 0x141c3a3887b0f42 0x22244408a3d0772 0x35060c181810cca))) (q (q (w 0x350e3a387a112ed 0x4446a3c0410ce5 0x355e583887c9a9f 0x138a3ccc4a30f31) (w 0x356e1dc8b7d1382 0x32ca6b3c50113bd 0x1bdc08b4d6986a2 0x35b636088729ad7)) (q (w 0x301e0bf8181180d 0x279248dc0d31235 0x1af444249e5820e 0x35ce36188729ae3) (w 0x16a2646c4fb1919 0x1940fa4d75870e 0x5ec409817f0302 0x30e638e8c389aef)))) (q (q (q (w 0x22146bcc6c11111 0x35cc4434d7b9736 0x164454b4d73953e 0x220c0ce81a5043e) (w 0xa9417682bc952f 0x221c35e88889afb 0x10602081169aff 0x87c15e832d1ae5)) (q (w 0x220c05c8a971afa 0xb7c0eb82e104ba 0x2a5e5cd8885054a 0x35f410f82351751) (w 0x1d340d180250412 0x97417081d5152e 0x2a5e152888305be 0x35ce0d180250409))) (q (q (w 0x27fc6becd7910e5 0x11410282070576 0x220c16a8d730e9a 0x27fe0598b9b110a) (w 0x16ec30386c3110d 0x36066a785db10fe 0x36046c1c28d10e5 0x68c01980250412)) (q (w 0x13c0eb874d1102 0x37405989ff05b6 0x2e6c44282a5152e 0x81c3608d8293ff) (w 0xb5c6b9874d008a 0x22144ff88890166 0xa345a749ff9736 0x2a5e44182bb033a)))))) (q (q (q (q (q (w 0xaf454f83511429 0x27fc1528883152e 0x2e6c44288891ada 0x2a5e360888493ff) (w 0x35ec4398bff1afd 0x2e6c44289ff169f 0x2e6c5a7888493ff 0x35b61a88d6c969f)) (q (w 0x2cf26bdc3511af9 0x35ec16d4b3d83ba 0x2214152866d03ba 0x178c6a74d7b9736) (w 0x22146bd88811afb 0x3744ff886d1736 0x353a6c1c25d1b03 0x35b416c4d8581ba))) (q (q (w 0x22245cd88851b02 0xec460a88129adb 0x15403288790702 0x7d460384c10b8a) (w 0x1fac39089c7143e 0x128c33987f50fda 0x178c0c2817f0302 0x34c065874c980f)) (q (w 0x35b40ed8c0710f6 0x22046c1866f10fa 0x2e6c4428b4f1af6 0x169a5a7c9ff10da) (w 0x6ac10f4c078bfa 0x293c30382e50b6a 0x21fc2c78b4f1106 0x22142f188810bd2)))) (q (q (q (w 0x35fc4ff886d1736 0x21fa5a7cb9b110a 0x16bc25f4d6d8c0e 0x360603281169af7) (w 0x5ec38f88130dee 0x222436088731aee 0x22144ff886d169e 0x181c667471f9736)) (q (w 0x21fc44081a51027 0xb024ffc5e70bc2 0x34141664b4f8cc2 0x60c0c08d778ce6) (w 0x3c008874c9b07 0x1bc5c94d878016 0x32c43688810e9a 0x21fc3f785e90bb6))) (q (q (w 0x151445684af191a 0x17b4436474d8a0a 0x5d442649ff93fe 0x1c7c4388d8301ce) (w 0x1d0a5c9cd7910e6 0xb3443f838115e2 0x19640778ce91216 0x1d344f685fd10fa)) (q (w 0x6042a28cef0a0a 0x21c40c2817f0306 0x35e443983250e3e 0x1d365c989ff10f2) (w 0x183c1b68a1b0c79 0x17a443682830932 0x2e4c4ff88791106 0x27b434583250d5a))))) (q (q (q (q (w 0x1ab46b68d7910e6 0x286e6bc8873064a 0x6ac10f827f19e1 0x1aa432b868b0b6a) (w 0x21cc19288830c0e 0x2e4c4ff88791af2 0xcdc5e5884c93ff 0x21b4146836d02ea)) (q (w 0x14a44ff887f0bd2 0x2e4c3a6887b1436 0x21c46bc8873064a 0x160c4f6474d8e3e) (w 0x19dc327886d8cfa 0x286e3a6888513ff 0x21f42858d4110f1 0x21cc583867d0cee))) (q (q (w 0x221438f88711436 0x3bc166474d8e9a 0x29f653e84de9437 0x2aea578c1a51549) (w 0x13ec6b04b938356 0x2d417d4c8d895e 0x35b60ce82009a83 0x34026bcc44b0755)) (q (w 0x1a0425187770f36 0x19f4283888910f6 0x1c7c43881850306 0x21e41dc874d110e) (w 0x21f452a88811676 0x60450d4185960e 0x1d346bf41818306 0x31ba0c2c185110a)))) (q (q (q (w 0x12cc5bf471f83a6 0x286e18c8c328e9b 0x224c2e8846d07b1 0x31be283867c96ff) (w 0x2bb26bfc19f0411 0x2e6c4384aed8762 0x276c4e1818090e3 0x6060c2886f02fe)) (q (w 0x21c26c1c2fd1431 0x28046a941818302 0x6060c08a9690e3 0x21340748adb0221) (w 0x21bc0bf818302ea 0x6060c08873030a 0x2222426c66d1679 0x282425f41818302))) (q (q (w 0x2b6e0c08d56952f 0x361a59ec35105b1 0x11a404e4d579106 0xeaa6c3c6370c7e) (w 0x124c31f4d89806a 0x18a410f4d8b8c1a 0x122431f863d0c1e 0x21cc61a8d8b1aae)) (q (w 0x2b6c44288830d82 0x1fc26c6c6890d16 0x21e444084ff0932 0x32f443f85e70bb6) (w 0x1cf437b818110fa 0x28043f686731b1a 0x21bc0bf8183056a 0x1fc656d8885030a))))))) (q (q (q (q (q (q (w 0x1541f5840f10f1 0xad439e86f7022e 0x5fc0c2886f0306 0x2e426c7c3810912) (w 0x179c440887f0c4a 0x363c27f88790bc2 0x14f443d8d57098a 0x1fc429485490a8a)) (q (w 0x363433986c110e6 0x1e540c0887d1106 0xad450087ed0e7a 0x21bc0c18adb110a) (w 0x5fe444817f030a 0x60625784f90fdd 0x35c20bfc17f110d 0x5fe444817f15b6))) (q (q (w 0x10b20c1c3770b19 0x1124671418586ee 0x10b627f89d486ef 0x1fe22c6c4fb1159) (w 0x176c5bd47f18a0a 0x21be2ed8b768ff3 0x2d32439c5db1825 0x111416848798cda)) (q (w 0x11163378cf685a3 0x1df243dc66f13c9 0x14fc3ef477d89f6 0x1f9e28287e68fbf) (w 0x33f243ec5db17f5 0x17ac5ec487f89fe 0x220e2ef8aa89103 0x36606c800901b5)))) (q (q (q (w 0x36e2e986510bad 0x31a22e9c5df1771 0x17a44a645d78966 0x1bc48948858bc6) (w 0x67460448879146 0x22b62c58a5e9113 0x31da0a4c54b0291 0x2d2c4fb49d58022)) (q (w 0x27962a780d1065e 0x1fb24fbcb57198d 0x19ca52fc6731452 0xa5c56748f991f2) (w 0x94c36881f29553 0x174c0e185df049a 0x1c6c50082b484a7 0x1de2368c18f052e))) (q (q (w 0x1b541c88683094e 0x6c1f3843917d6 0x1f0c2d485a7120a 0x7d40f9803d1552) (w 0x1b7c3b087d10da2 0x315c16380010e52 0x162c0e185df0b8a 0x17c40c7829704a6)) (q (w 0x1de2129c17f0ba6 0x1de2256c687095a 0x1d743428391175a 0x5fc21c877b17ce) (w 0x1b242528baa8d0b 0x1a1434384ad0ef2 0xf9c21c822504a6 0x2aa43e185a90b4e))))) (q (q (q (q (w 0x17c462b82c70002 0x7d401e81f30ba6 0x162c0e185df0b8a 0x6143f044ad82fe) (w 0x1a1e0bf875a8d0b 0x1b4630782890c7d 0x12fc3adca090571 0x1a9c354852905fa)) (q (w 0x2b6e2a588388ec3 0x16d25a6c64f0ced 0x198a5bdcb590cae 0x1e3c5be4b918b22) (w 0x2eae2a485728f1f 0x2f4a5dcc44b0d59 0x2cc25e9c98312fa 0x34043cd89c715e2))) (q (q (w 0x239c47183b90946 0x1994333850b11d6 0x231433b867d0ca2 0x2f6663788e51736) (w 0xee4089898f1a01 0x1e8a5fdc0ef00d6 0xe045d94c139a1e 0x101462bc52900aa)) (q (w 0x155424c8587081a 0x346468089770762 0x223c5fd88e30a16 0x231407784a317b2) (w 0x31a663788e51736 0x2cc468083b114c1 0x1bc437789c712fa 0x142c471806b0226)))) (q (q (q (w 0x31a447586650cea 0x231447784a301de 0x2f644478c6f11ca 0x2c1c4734a619736) (w 0x11246c44a6194c2 0x337c2d985b517b3 0x38c2704c698c0e 0x16a263bc3b90956)) (q (w 0x25da663c2b507de 0x26ba4c7c111131e 0xee42e04ce381de 0x44a687c58b19ef) (w 0x25446124d1981de 0x183c19686ac984b 0x126428285869aaf 0x363607184de9ae3))) (q (q (w 0x292a6c7c5e9114d 0x25dc26e80e3077e 0x1ebc2b24a4b82fe 0xee427047af8e4a) (w 0x2df463e82cc9b23 0x322e0698c8a9b27 0x3656079829f0599 0x2f72693cd2712ed)) (q (w 0xeb426a4d978d7a 0x366e31380da9b33 0x3c00580110025 0x13e448540139052) (w 0x36763dd87e29053 0x19cc3fa87ed0dca 0x11402484ee9b3f 0x19ac1e68b209b43)))))) (q (q (q (q (q (w 0xd2407b82ce9b47 0x3a42ac84de9b4b 0x1dae3b583c49b4f 0x5fc2ab855d0e01) (w 0x36ae14c82b29b53 0x4526d6c65d09a9 0x5fc0474daf81d2 0x2c460bf8b10811f)) (q (w 0x2d9237fc17f0dfd 0x5fc30f4b6582fe 0x1cfe0bf873e8c3f 0x1b22482c17f1209) (w 0x5fc00246c982fe 0x1b360bf86cc800b 0x1b5a5d6c17f1759 0x5fc36746d782fe))) (q (q (w 0x1b560bf86d48d9f 0x1caa394c17f0e51 0x5fc393472b82fe 0x1b7e0bf86de8e4f) (w 0x243a108c17f0421 0x5fc380490f82fe 0x310e0bf8c428e03 0x2ed213cc17f04f1)) (q (w 0x5fc66d4bb582fe 0x5fe0bf87f699b7 0x234a3fbc4790c7d 0x29026d8c8d10bb6) (w 0x1b543944db38cba 0x36de36787d89b6b 0x36e62c781d70ba1 0x36ee49f818f1131)))) (q (q (q (w 0x18e21f1c3e30b89 0x10e43024dbd813a 0x63c2c588ad0b4e 0x8f411986388873) (w 0x66436a87129b7f 0x370e5cd88dc9b83 0x2582672c58b19c9 0x3bc4c74dc58cca)) (q (w 0x183424786349b8f 0x372e36b84189b93 0x192415b859b0985 0xb3432485c2856f) (w 0x1fac3a484c3943e 0x3fc278459b8fea 0x18fa6e6c4b70cde 0x374624c8dcf8c0e))) (q (q (w 0xad25dcc4491771 0x9c1004dd3831e 0x196c3534dd5840e 0x216c558892c9baf) (w 0x376e46588b11bb3 0x4da6eeca9901b5 0x13ba09bc0c30a46 0x263a6efcbef07b6)) (q (w 0x8641994de181d2 0xf5c2ea4de38426 0x2226f2c66b03b2 0xe0c6e540898482) (w 0x2436336890c9bcf 0x37a614b80ef0595 0x37ae2b080e909bd 0x2a1a6f6c28d1141))))) (q (q (q (q (w 0x1fd43f686e5138e 0x17e424c86349bdf 0x36242da4df18bee 0x17ec2fb84210b66) (w 0xfdc53f81f89be7 0x37d62f68dec94ff 0xf626dcc66d1b71 0x10042d94df78092)) (q (w 0x37ee0c781f89bf3 0x17e42e880530b9d 0x1da41e24dfd8bf6 0xf5c69847698ef6) (w 0x37fe32a8ba89a63 0x2f063398bc103ed 0x37b2700c1c314b5 0x70c55e4ded8bc6))) (q (q (w 0x32260328c88957b 0x37ca701c1c3157d 0x19f42d984010a0e 0x17ec2fb85f90c6a) (w 0x249c0348a7e8803 0x109c148801304d6 0x16cc1c084210856 0x11e42fd85b5030e)) (q (w 0x37c42fc85f70c6a 0x10044b28ded1142 0x70c16d88d68803 0x10044a84a7f8372) (w 0x37b63248cf68803 0x7da6f9c1e305b5 0xa9453f4e058386 0x381446b4a7f8cde)))) (q (q (q (w 0x7dc0c788bd14fe 0x228253fc5df03f2 0x30e453f4c899912 0x177c1b4826b1912) (w 0x109c2158c471142 0x94a53fc4010842 0x38041588343045a 0x287c4c18a01052e)) (q (w 0x1c6c3dd85a70e32 0x94e2ef858b031e 0xac616d8cd505b9 0x311a457c8af0b4d) (w 0x1084213842b160e 0x37ca53fca7f12ca 0x28be3348a2f054a 0x2f4c16786b916ed))) (q (q (w 0x7dc38c8983143e 0x70c2ef80ef00ca 0x235c6f9c2910026 0x108410d826b145e) (w 0x16f41b4842b084e 0x29fc4b684011142 0x37fc35e8b2e945f 0xb8466a82da9bff)) (q (w 0x30244b44cd5854a 0x1ae416749698d7a 0x10841358df29c0b 0x25b4200842b084e) (w 0x29fe45088d714fe 0x25a26f9c21b1bfd 0x29fc66a8df30366 0x86c10b8a2f12ca)))))))) (q (q (q (q (q (q (q (w 0x10042c985bd06d2 0x32240fc496992da 0x9ac33987f50e42 0x2284200818f0bbe) (w 0x2592517c969117a 0x28be5178a7f9736 0x70c644c25303e5 0x22f40c78a2f11ae)) (q (w 0x10042ef826b12d2 0x1006146896d1142 0x25a60dc83b101b5 0x1daa517c0ef17a5) (w 0xcc1d5476b8dae 0xb343258d0097a7 0x37d46f8892699ab 0x29544b24df38ce6))) (q (q (w 0x37ce200895b1be6 0x1a40fb896907e9 0x37c423c89271bea 0xa3400988a10c6a) (w 0x9ac52a89650522 0x10ac21384210bf2 0x1c84200895b0bee 0x37cc3f987730fea)) (q (w 0x16d468185b28027 0x17e424f863480d3 0x86c10b82930bee 0x2d41bd42178026) (w 0x1b044b644018066 0x16d2210c01311de 0x87410d895113a6 0x340210dc5fb0bee)))) (q (q (q (w 0x1fd43a480ef1792 0xf6210ec7eb12fa 0x173c33e85010a16 0x10844b286651bfa) (w 0x109e2fd84270bf2 0x342a215c4af1051 0x13522fdc545095e 0xa9416d482996a6)) (q (w 0x89c11685a69143 0x25a62108a7e92a3 0x17741c38a8907d9 0x1dc46f488bd0436) (w 0x34043d1879f0e92 0xee44b488d7067a 0x24dc4a289270946 0x17e428385010a16))) (q (q (w 0x259400988ef0bee 0x109c4ad896d0842 0x4e21089650cfa 0x177c0e1818f1911) (w 0x4e00982168437 0xaf210bc0e912f1 0x1ac0fc44218caa 0x22f60298d32884f)) (q (w 0x2b2a46bc05307b5 0x17e431b48ef8772 0x802009c0130bee 0x61c15c45f7830e) (w 0x249e2c186788bf3 0x24de2d28aa707d9 0x13024a2c3871765 0x1fcc339495b870e))))) (q (q (q (q (w 0x25a65da872692cb 0x81a4b6c0310361 0x38408849d380aa 0x16a402a847281c3) (w 0x32d42d2447387ee 0xe1c5144a7f8b52 0xe1c2958c50954f 0x1b7e36f87d096a7)) (q (w 0x7e23e8c73f0b89 0x12025dac18b04e6 0x3bc69144818e5e 0x1cbe2c5887309b6) (w 0x16a2439c0e30225 0x1fe25e4c191071e 0x1b3a0e2c1c50782 0x1b5a628c7270382))) (q (q (w 0x1ab2644c0e301da 0x1441ec4cb585fa 0xf401d8cd49a47 0x10c36b403b81de) (w 0xcfc19c872899ab 0x33e0678ae29a67 0x32aa21ac4350b49 0x3b40894ae38372)) (q (w 0x3a46a74cab80ae 0x1b5c1e084e09be3 0x303c25e4df39912 0x1b8c3f04c0f871a) (w 0x188a371c5f5041e 0x7a45bb87f908be 0x1f543ee8beb10fa 0x9366f986c1049a)))) (q (q (q (w 0x1f7652583bf17f9 0x2ddc0f9818b0c3d 0x2dde36089608ff3 0x21f25fec6c1114d) (w 0x7c467f845d17d2 0x38c439897709c2 0x25f43fa86f9049a 0x10dc1b887eb143e)) (q (w 0x128c260838f097e 0x93633987ed138e 0x1b3c37187dd0ef5 0x287c4be84a3000a) (w 0x1a5415087e08fbb 0x7c422e887d120a 0x38c439897709c2 0x714126852b0fba))) (q (q (w 0x1eec3fa86f90b16 0xdc43f58a1f12fa 0x13041c784bf086e 0x19cc3f689c70946) (w 0x1ea429c424d84da 0x1eac29c42a18e5a 0x138426e8c8919fe 0x10dc1b887eb12fa)) (q (w 0x271c25184bf0982 0x126420446958fda 0x21ac0b9882e8e5b 0x45c03286c110e7) (w 0x19cc6f887f50df2 0x2fa6551872c90fb 0x1043394df58762 0x2fc40f587f88083)))))) (q (q (q (q (q (w 0x1c8c1e28565041e 0x83e22e87590eca 0x83c3d386c30a71 0x287c3dd87f50e42) (w 0x10dc1b88df10fd6 0x128c2608387097e 0x19cc3f689c719fe 0x2fc4620420f80ae)) (q (w 0x83c12681f1078a 0x12fc21b83710f76 0x33fc25184c1070e 0x117433987ed138e) (w 0x3b43ee420f80ae 0x1fac2968d4f01c6 0x12fc260843706e2 0x19cc3f689c70946))) (q (q (w 0x10642ae88a6849b 0x138426e8c8919fe 0x10dc1b883811bea 0x227c25184bf0982) (w 0x25f43fa86f9112a 0x19cc3f689c70fd6 0x128c260838f070e 0x21f433987ed138e)) (q (w 0x1b8e2f986e28acb 0x174c6ca85f11b95 0x2fc439247598386 0xf146ca876703d6) (w 0xe3c01d87590ed6 0x346467f8437070e 0x1be43a484bf0982 0x1fb43dd89c70fea)))) (q (q (q (w 0x340422e8d15143e 0x25f407789770946 0x308201dc6730fd6 0x1d6641b88391092) (w 0x1d642c9832f13f1 0x14b429589ad0b26 0x3a42b284bf0a52 0x19cc3f689c71a4e)) (q (w 0x2f2460787dd0946 0x1fac15784a30b16 0x19cc3f687bb138e 0x1d6669380ed01c6) (w 0x1d964b08b7911b9 0x212647a87f9978a 0x3172174c2e90545 0x19b417185cf17e6))) (q (q (w 0x4c46288eb054a 0x308619289f890fb 0xba43f0858910fa 0x200c15786bb066e) (w 0x25f425184dd0762 0x293c0ee8d9a85d3 0x231447580130d56 0x25f425184dd0762)) (q (w 0xd4c170487d8fd6 0x27b443e4c418cda 0x164c42482e90cfe 0x14a407480dd0aca) (w 0x1dac22f86d5097e 0x271c2608387071e 0x349c07180ed0fda 0x25f425184dd0eb2))))) (q (q (q (q (w 0x23d2174c6730fd6 0x3456479887d8d7a 0x21a26cdc66d12c1 0x257c46d88f31882) (w 0x1af43fc8d149883 0x3742b282e91882 0xba63ac8d2701d2 0x7d40fc82470399)) (q (w 0x302401880d6839b 0x38c6a7424797fe 0xba41578cff0fba 0x2f243f58a1f038a) (w 0x271c3dd858b181e 0x1d6625186730fda 0x1a543d3845d0e45 0x130421b8cff0a72))) (q (q (w 0x1fb44e384a3097e 0x1b5c02b81128d2b 0x157447a47f99912 0x138400183c497ff) (w 0x1c9464487f90ece 0x23b45ff80038832 0x1fac4be87f50df2 0x12fc260843719fe)) (q (w 0x19cc3f689c70946 0x23540c38c08981f 0x3744244c4197e2 0x11742ae855f09c2) (w 0x1be46078c410006 0x1fac4be87bb0fea 0xe1c25f843719fe 0x271c25184c1071e)))) (q (q (q (w 0x1d92424c6730fda 0x157c2708bc501ba 0x1fac4be845d0aba 0x1af44b547658946) (w 0xa68ac9671883 0x21246078d150eca 0x33fc21b8387071e 0x1be425184bf0982)) (q (w 0x25f43f689c70fea 0x7d23b2c6730fd6 0x3b402b84e10086 0x1d642b287649093) (w 0xdc426042e985d2 0xec1744759938e 0x128c33987ed0eb2 0x1d664f688a485d3))) (q (q (w 0x229458181791065 0x128c25f85291842 0x19cc3f689c70b26 0xba62b282e9111e) (w 0xa8a2b2c6bd114d 0x7343f0819b0416 0x336c38a87130a26 0x1b540c2806b0766)) (q (w 0x3bc64486870d9a 0x13741b980ed01c6 0x23ca0cdc43712fa 0x2fdc343420b8d7a) (w 0x66a151c3730772 0x38c07780050dc6 0x25f426e837301da 0xa8e21b82a28337))))))) (q (q (q (q (q (q (w 0x13041518bf70335 0x1c8437c82af097e 0x13743f689c70fea 0x19cc3f5897d0946) (w 0xa8e69380ed01c6 0xa8a389c52913c1 0xee434342a385d2 0xdcc07680e30336)) (q (w 0x66e21b897d09ba 0x1b8c60b84590831 0xdc464480050d0e 0x1626d80e301de) (w 0x1fac17482af17ee 0xa8c67f87f30ee6 0x10dc3fa86f91956 0x271c25184bf0982))) (q (q (w 0x209a371c6730fda 0x1945288925182a 0x117402a806b00c2 0x1b8c27081130762) (w 0x33fc1c08371086e 0xba425184bf0982 0x1fb44e387f50df2 0xa8c33987eb12fa)) (q (w 0x1b8e36188f48547 0x1d9642a816f1071 0x23b2607c1791095 0x1ac08a4c158d86) (w 0x37f61518bfc9a2b 0x37fe00d83e70d0d 0x117400d83e714a1 0x33fc1f3c4e10226)))) (q (q (q (w 0x12fc260843712ee 0x5b44274a518946 0x193c3ac4e0781d2 0xd4c41982e1161e) (w 0x3a4446884f1c0e 0x223c52880dd01de 0x128c25f85291bfa 0x1be4174889f1122)) (q (w 0x25f43f689c70fea 0xa8e15186730fd6 0xae414c8951062d 0x10e2174c8ab031e) (w 0x230c0c782b9060e 0x162c3f082e90d82 0x14e420a85130ed6 0xba61b986d50e96))) (q (q (w 0x367c0c7869b0571 0xd4e35e88c2862f 0xe1c1748415862e 0x10dc07687bb0dca) (w 0x1fb44e384bf0982 0xdcc3fc87d50f56 0x1fac4be84a309ba 0x1fd437c8d2701c6)) (q (w 0x1c4a34dc13b0ce6 0x91447488f314ba 0x366c16f47138026 0x236c3038b968e97) (w 0x6e4360874b11a2 0x1ca43898c4315fa 0x144c3f082950532 0x14a406e8539082e))))) (q (q (q (q (w 0x4ec3fc87ab0702 0x61c36a81830df2 0x1a1c1dc81cd0312 0x38c6ff86cd0e2a) (w 0x25f426e837301da 0x12fc0cd80ef086e 0x1c843f689c70982 0x349c33987eb0fea)) (q (w 0x305466d41838946 0x1a1c1d981830a56 0x349c07680e30d36 0x1fac4be84dd06e6) (w 0x128c25f84c1086e 0x60e33987ed138e 0x191416e83370d75 0x23ac15a866d052a))) (q (q (w 0x292c0c788f508be 0x23b445588c50832 0x66e25184dd06e6 0x105e0c783090571) (w 0x14b40cd86c11186 0x200c3dd86e505d2 0x12fc21b80ef01ba 0x1fe43ea87ab01da)) (q (w 0x1fac4be84dd06e6 0x1fd437c8d2701c6 0x271c25184c1070e 0x20d20cdc6730fda) (w 0x1b940cd8b03062e 0x271c25184bf0fea 0x60e0c186730fda 0x60c0cdcdff022d)))) (q (q (q (w 0x3b407187f50df2 0x25f426e83731a4e 0x12fc26084370fd6 0x19cc3f689c70946) (w 0x19cc3fa86f917ee 0xba636088c28307 0xa8c0c1445f9156 0x144e0ba88508307)) (q (w 0x181234dcd2701d2 0x63c389c2b9045a 0x1fd4372869b1b3e 0x13741b98c890faa) (w 0x10dc69387eb12fa 0x271c25184bf0982 0x1be40cd86730fda 0x13741b980e30fea))) (q (q (w 0x349c07687eb12fa 0x128c25f84c1086e 0x66e33987ed138e 0x1a1c1d98c4119b5) (w 0x10dc0cd852b082a 0x1fd437284bf0982 0x3b407187ed138e 0x128c26e83731a4e)) (q (w 0x2fdc33987eb12fa 0x19cc3fa86f90306 0x162c12641838546 0x230c34a855d0006) (w 0x25f43fa86f91176 0x10dc1b88cff0fd6 0x128c2608387097e 0xec33987ed138e)))))) (q (q (q (q (q (w 0xc245ff84188007 0x17bc14d86950ff2 0x367c0c782b50572 0x33fc3fa86e50df2) (w 0x12fc260843706e2 0x19cc3f689c70946 0x141f340038006 0xdc4655897d1176)) (q (w 0x38c60d8686800b 0x1fd437c819b9956 0x12fc260843706e2 0x9363f689c70946) (w 0x17d42f9829b0fc1 0x13840898a511bfe 0xc002824d07cf 0x1fcc3b987eb12fa))) (q (q (w 0x33fc3fa86f91956 0x12fc260843706e2 0x19cc3f689c70946 0x10642ae88c28007) (w 0x44a126c8bb1912 0x22ac12684e1041e 0x1b9437c83170076 0x33fc3f5897d0fea)) (q (w 0x12fc260843706e2 0x60c0018b030946 0xa8c33987ed138e 0xf9c1b8819a8007) (w 0x33fc655897d000a 0x12fc260843706e2 0x9346a740058946 0x130421b837119fe)))) (q (q (q (w 0x1fb44e384a3097e 0x1f54302403b8ce6 0xae414d89510ff2 0x367c0c78599056a) (w 0xdc43dd86e50076 0x128c25f84c1086e 0x271c3f98773000a 0x1fac3fa86f90fda)) (q (w 0x5e441a403b8ce6 0xec58183170337 0x128c25f80050006 0x271c3fa86e50df2) (w 0x1fcc3b987eb0fda 0xe0c182a30ce6 0xa002c3531181 0x19cc3fa86f917ee))) (q (q (w 0x1a1c1d984188007 0xdcc07680e31912 0xc1c0c982b88077 0x10646448d4e8307) (w 0x33fc25f84370aba 0x271c25184c1071e 0x213a0c9c6730fda 0x936074820f82ea)) (q (w 0x1012151c6c11155 0xecc6e543178932 0x1b044b543538712 0xefc0df870087cf) (w 0x14ae0098b74882b 0x87a2ccc1df0ba9 0x4c16e834d06a2 0x73638a81cc8d37))))) (q (q (q (q (w 0x1c9a3a5c6c10415 0xc1c15c475984de 0x1c4c3f147f98312 0x1af44604713831e) (w 0x1d7c1d98392906b 0x14e43d387a90e46 0x9d43ac4723886e 0x1d7e2a588428eb3)) (q (w 0x16ea3d3c54b1079 0xc945ac47a98c0e 0x1c4e3ea871296eb 0x278417e85f9172d) (w 0x2ffe4ab85f98c0e 0xd4e1c183bb06a5 0x7da60ac73f0b85 0xc3c15c4c4180aa))) (q (q (w 0x1adc3424cab8312 0x1a1616682cb0386 0x14e660685110a71 0xb9e17582e70285) (w 0x1f82175c6570b65 0x3cc5dd46b78d6e 0x1ade14f86b701e7 0x16ca5ddc6150361)) (q (w 0x22e44d38c0d8b1e 0x4c10f4cff916e 0x25e0098096843f 0x1cca1a7c013069d) (w 0x4c54547338026 0x29760098a5c9517 0x29ea54fc013153d 0x4c5c54a7b8026)))) (q (q (q (w 0x293e0098a4e9717 0x2a531c01314c5 0x4c11b400b8026 0x3e009800e846f) (w 0x3172008c0130021 0x4c6394c5d8026 0x31ee0098c7a98e7 0x30d263cc01318f1)) (q (w 0x4c61f4c358026 0xa0e0098282987f 0x121a635c01318d5 0x4c4ea44878026) (w 0x366e0098ddc93ab 0x1f6a009c0131531 0x40416c4a998016 0x2c00887b49b3f))) (q (q (w 0x37f600887ac9bbb 0x123424184870016 0x12342418bdc9bff 0x4400787b69c0f) (w 0x79c0014e098016 0x5e40ba88308007 0x440078a989c17 0x182e0d0860a9533)) (q (w 0x35ea706c17510d5 0x443c04e0f8946 0x162c2d347818016 0x384e01e84e09c23) (w 0x2b5c0798cd509c1 0x1ebc20c833b01ee 0x2c0078dfc95af 0xbfc183872899ab)))))))))) (q (q (q (q (w 0x37f61228a4e860f 0x81270ac58b0b51 0x6942084e1783a2 0x14446f887ae9c33) (w 0x11e42c347af9c1e 0x387607481109c37 0x387e13e8285043d 0x5d442942038406)) (q (w 0x388e0d28a949c43 0x38967078535181d 0xd5e1ac8357043d 0x6e44ab82d90656) (w 0x24344b085c706aa 0x157c270886b01ba 0xcae152845d08c2 0x2582371ce250dc5))) (q (q (w 0x37c47064e259a6a 0x1302714c8f51c4f 0x4ec19582a1086e 0x229c70785110946) (w 0xcae37189190006 0x255c0e48dfd1c45 0x258438a872f0b8e 0x38c00d890d0d9a)) (q (w 0x117423080dd01da 0x1ebc2608d4f022e 0xa94195884b0a66 0x25cc00188a70946) (w 0x1fd437c88dd0dc6 0x287c4be87ed138e 0x383c48c86730fd6 0x1a541c78bfe8393)))) (q (q (q (w 0x1b9437189730a52 0xe0470789190fea 0x1fb44e384a30982 0x284041432b8ce6) (w 0xcdc0a083650452 0x1ba437d82e30246 0x2584367866d03ae 0x45c15c85c10036)) (q (w 0xc2414a86490532 0x3b4071832b1346 0x117423084e101ba 0x37c426084370f5e) (w 0x25f450f81c91186 0x1be43728703138e 0x1fd43f687eb0eae 0x14442518e290ce6))) (w 0x246400188a71c1e 0x14191ba 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,544992735355641897),(2,138550545686580),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,1040433780048076967),(16,15975186632399147565061),(17,792726454290980997),(29,2150183033198975158103979327676420),(31,13208337187768711176199),(32,8121024520),(38,113260906021007),(52,8707894651362471149736),(68,1067465272343003277),(71,389300641935207681905832873525591345864708),(75,4422080338314117699579800034803847),(76,71939277553794800009076881),(78,131407076245678),(88,1531274456545288211),(99,1139511323186667667),(102,8523368653936427344068),(103,8449599696438547423365),(108,116560313417877),(109,130857387475110),(112,18790932499),(121,1396163717401862163),(146,1396185707164639263),(148,972894631594926228),(155,116010960257179),(156,92919873806472),(160,311997463817137342027427127350),(164,139103590326429),(165,139104060408019),(166,68916741666351189388239046),(180,76472970774313388463407280),(191,6247244621162532862840330510188548),(192,139102651064468),(193,1387164214929825837),(194,224307217989731),(201,2576165633193640803338626223743042),(203,9335115471769868869828),(204,10773348923201055662084),(205,106114952101916),(222,89464347790448513903558663),(226,108203325431501441642864647),(229,10847144907794660253702),(230,7951437456570546440298380358909958),(257,837762450564874376),(261,1135012667737448512),(263,106114146697246),(264,1769972931565568044),(267,423386198426509320),(269,38387195256937462955900969),(270,1697904892972613687),(271,12483674284),(280,126034501461787381667758092),(283,1139531664621707438),(291,76472380379407893694480530),(292,1396146124343336982),(294,869287092898037783),(297,89767428043307229095829545),(302,1107986125795221654),(316,32038895664264827462058000),(321,106115355779241),(336,307041169708493860410606764060),(337,864790093025452084),(344,74357424264358147099312296),(347,6247291673463565650618358855860277),(360,1139529467276435661),(364,104465886920854),(368,1107989974220185750),(370,139103590383803),(371,1279072875667939357),(372,98964167204916),(373,138004548853956),(379,1544768760739938326),(380,11437553318590417354774),(387,14905446628856040955950),(395,118760746303684),(423,106115691282591),(425,2150158273491421285300415744196626),(426,13208364209916567396422),(427,105015642783903),(439,8449581680389965119635),(443,125359158239381),(444,108311694327940),(445,109411205955716),(446,116008275722372),(447,124804368744580),(450,107599010100150317097787465),(456,11953868503918762827780),(457,11953940561512800755716),(468,1026937276964864197),(469,954875284611965060),(470,1026932878649892996),(471,1026937276964839556),(481,12027664488512367419431),(482,12027736546106405347334),(492,963883583378350214),(493,1035941177416278150),(494,1035945575462789254),(495,1035945575865442438),(497,886396504000112933669085683750),(499,8121049153),(503,2924853),(512,896324638145159302),(520,127008962543780),(521,139102919516314),(522,144296839210555928168030771995941166981159),(523,11363649248705133223965),(524,15053020595190753755202),(526,112709740839044),(528,135802303979684),(529,113809252466820),(531,10920940906132697063460),(532,120406322233476),(533,139102651064516),(534,118210990170247),(538,484582695638971730457588180224453869322289),(540,7383678546517717019819654160678953),(544,126035128835749417312296977),(546,7969961830873688367239),(557,13208337187768711651407),(559,105565196853300),(561,130568047225458517709733902),(569,59157298878584728873828728503410434116),(574,122407650373614628820762655),(576,32039854998555396720312336),(579,119860794826887),(584,7969916788280344584325),(598,59488956659663841706005026728650768388),(604,981902380739747986),(609,1022632168259496368033604354070),(631,999917878962077846),(634,118211393167510),(638,16711868629),(641,16711868617),(649,106114952101918),(651,126035018123768025208995866),(654,1130525566757953671),(658,28412044404934394966654998),(661,9335183005420965167254),(668,7221399462647875081333182659067932),(690,92367366332456),(696,614083549412826601206813065336),(697,981897982156210240),(710,1031445275377049801),(712,15436906723),(716,9076838540037124972679),(717,113945317250806005604073494),(725,990910679572709523),(727,22885113960),(745,13208364209366676987945),(747,8412688192242479177875),(763,96768366002213),(764,11364333886019655467061),(765,1139529467410686085),(769,1639370194458083372),(770,1639378441399271468),(773,125909249401001),(780,1135037413527748780),(783,314470321470415540720478142508),(784,1648378493358686254),(785,1648386740299874350),(789,131407076188334),(800,99135754586077220420763656),(806,1927607717301207090),(829,16712122569),(834,562214267069036816479660004715971211501590),(835,247610980104290664207699984388),(840,4501446951832616607794),(845,9076667379610442629270),(859,8377402727519507583353374466564115),(868,1751936540138848260),(869,1396185707164516383),(870,1769950938648330244),(871,1787965337157812228),(872,139102180974737),(873,15384890822040441913349),(874,1823994134176776196),(875,1842008532686258180),(876,13134568226422340083780),(877,15680038727219794739205),(878,279253417023799318),(879,1643872141999194156),(880,3514653),(882,3547445),(883,1860016886029533206),(885,3350797),(886,3481873),(889,3449113),(891,3514649),(892,3547417),(894,3416349),(895,4683326650489069047411050351887272877389692945),(896,262470492037476332793191841836),(897,3547421),(898,3383583),(900,1040457422433992870),(901,3514655),(902,3547423),(904,10810269458237556883522),(905,8276104624689716095012824806760489),(907,3350823),(910,3481897),(911,1108012515215138985),(912,3547433),(913,168797668292200872429664898447055129903108),(914,14499618272979467206722),(915,1783483730447679532),(916,1819512527466643500),(917,1842030525603495980),(918,110514207752328),(920,14942340130748496445506),(921,1040435979809554582),(923,2531609),(924,3121461),(927,2150190453584585897409895756611588),(928,2548009),(932,3547447),(933,138551351042169),(934,7969952817076222886035),(937,2398355985748044677156),(939,3547457),(940,14610298719827592028177),(941,187470759501860),(942,3252549),(943,1139536064882180124),(944,76473782525558396882952228),(946,105557411479580),(948,2150187984958800258232302042628102),(949,252563344724350999821138575364),(952,3481929),(953,3514697),(955,1878068121400131634),(956,1945622115810689074),(957,14610298737421724516418),(958,1031442526463713481),(959,80273342496875),(960,8043708269822064246824),(961,1026900988382969956),(962,900800198816596040),(963,8523395679932775022793),(965,954843394345042004),(967,12581143384562709635110),(968,12581242475300793319484),(970,3514709),(972,31133566489239492302766102),(974,314473646274691918429740843030),(976,3514711),(978,864771401797632064),(979,1139532215181967388),(980,139103590449316),(982,1134987379439861884),(984,80273342496894),(985,963850593599782998),(986,819735405523927094),(987,1035908187637710950),(989,3416421),(990,2535603289261842429467073706270749),(991,3481957),(994,31133566412661804285370376),(995,102767107193236858792910900),(996,3449191),(997,3481959),(1000,3991977687542609296293890848450006720660520964),(1001,269902968788186869195566759980),(1005,810728206269186100),(1006,309052791132707841708386536293634101726974730301390852),(1007,1139531116745236680),(1008,1860053722890649650),(1009,107605761626497342771732521),(1010,107598382910851808959569961),(1011,1139527817203187846),(1012,1026930674324283433),(1015,1139529467276443796),(1016,125908377215112),(1019,15839133777),(1020,1387144422915153961),(1021,3416445),(1022,1117012568181407864),(1023,79173293252617),(1025,3383679),(1026,15385071003414905503780),(1027,16711999704),(1033,139103724937380),(1038,3136315825087490465842),(1039,1031443075413639301),(1044,7221082576900328431826064871538724),(1050,1135006070667681844),(1053,9076798002144061571207),(1060,846840451219166216171825692679),(1062,1071983720276615343),(1067,129756265054383),(1068,711649014467035166),(1078,1139548161389895861),(1079,13208413752811003355174),(1080,20737630312),(1081,8455962640),(1082,114363102265519),(1083,1040455772025577638),(1084,1040432131183337631),(1085,968374537145360519),(1086,105561505865792),(1087,120960709157065),(1088,12101519022650443767849),(1089,31133566403654604560826376),(1090,1035953266741813289),(1091,74960817064825511073480744),(1092,9334921796642577686697),(1097,1040455772025577641),(1104,1107989974220185766),(1110,107598235332395619655786537),(1111,267426484283635801780595769380),(1118,9076770979996205637767),(1123,9076798003793396162710),(1124,5132034003921010105882719129247900),(1131,1035941177416278183),(1136,626466878999079603339101806748),(1143,463918596079820855),(1148,544992733543440434),(1149,8449559153044570308740),(1150,1031423831812767891),(1152,544992735221399620),(1154,484579372508127609298420768501293839138852),(1155,7932955736241568268438),(1156,8486403092793753395252),(1157,1139529467276443844),(1158,1040432131183288470),(1159,983027757818548728225922727940),(1161,1116972980930379896),(1163,1026930674659663941),(1165,959366238378991749),(1171,16712122589),(1179,267426484283635819374929559620),(1186,454914145604149256),(1192,13134550210374361653293),(1197,1531279404348096585),(1202,28723585128),(1204,262463237744594295481530769412),(1206,810742502202318997),(1210,12618036868861838114889),(1211,1540282755446382614),(1212,423386198426435592),(1213,169328817659957),(1214,3383639),(1215,12654934849062871531528),(1216,886458763716739087168616841238),(1217,3383607),(1218,2547993),(1219,34088551882774),(1220,130857387319462),(1221,18791194679),(1222,1026930674659958889),(1223,51682885672982),(1224,1265563178176757782),(1225,3468379744109852803089),(1226,1540282755446104086),(1227,9335115471769868869780),(1228,1396149973036736534),(1229,11437373172956055117855),(1230,186923151450197),(1231,7969952822025367224453),(1232,7969952822025367494789),(1233,1387144422915194909),(1234,1387154319325175837),(1235,1067452076055625780),(1236,139104798736604),(1237,138551418126366),(1238,138546787123230),(1239,3800443658184346378262),(1240,136350113136704),(1241,136347495432222),(1242,13245217148622695071785),(1243,1391648023146627120),(1244,274854729019115366590001463342),(1245,122060556402889),(1246,188571949088836),(1247,423386199433461828),(1248,2941271),(1249,2548021),(1250,107606942200102011332534308),(1251,3416405),(1252,968378385771675798),(1253,8523368657784919367830),(1254,27808430166961558508511244),(1255,1396149973036736543),(1256,972894631594926281),(1257,96768366002185),(1258,981897982156251301),(1259,2629943),(1260,3407880),(1261,169328482099236),(1262,136905774579798),(1263,16711876791),(1264,139103590645948),(1265,8191327264457543311495),(1266,139102516584605),(1267,103366241001619),(1268,117110606307475),(1269,106115624304809),(1270,1139548159443738805),(1271,15976019915991914307637),(1272,139104998891581),(1273,8412616104406569263134),(1274,120960709206164),(1275,1035937876733272169),(1276,9335079442970970595496),(1277,9335025395928627650708),(1278,972890232944377992),(1279,139104932602037),(1280,3416373),(1281,139102986543292),(1282,139101979771037),(1283,154485410668594),(1284,2793781),(1285,187470289715236),(1286,3136315825087020679204),(1287,2924885),(1288,31435797993682746101760036),(1289,1139511323186667653),(1290,855784546259771542),(1291,9076770979995400429718),(1292,139102986403949),(1293,1031430430090764457),(1294,8412616117600708796470),(1295,3383655),(1296,139104194699472),(1297,1031424932129874068),(1298,1391645272152686604),(1299,1139532766012637389),(1300,1878047778421571637),(1301,1040442026653720711),(1302,139104999612573),(1303,1860038328989442086),(1304,130855844028613),(1305,139102180974761),(1306,139104798605500),(1307,968374537145335958),(1308,106114214838408),(1309,9076770979996205965510),(1310,11437553318590417354790),(1311,2531625),(1312,1031448573777617060),(1313,9076816018191838306482),(1314,136905708183753),(1315,169330361204789),(1316,130855843782823),(1317,3813571725788028250200155760373684982306095108),(1318,1031427681043259565),(1319,139100905971886),(1320,6937425968304303876752357196316694),(1321,100617461989524),(1322,2040039),(1323,12581147876616525348872),(1324,1139536614974398660),(1325,1396149973036736550),(1326,139100905914525),(1327,4464580486932766097461),(1328,1139547607808778304),(1329,9076662876011016405140),(1330,9224412492627606724791),(1331,102767402561894836414881874),(1332,2810167),(1333,8412670170691841892436),(1334,11437553318590417379366),(1335,186923621195844),(1336,9335160511064878760114),(1337,8412616123095850721344),(1338,125909249663172),(1339,15973613741),(1340,1400671166997774358),(1341,1135037963283595468),(1342,28412966863738020437475350),(1343,7221260807318735326679160785797124),(1344,3547144),(1345,12544240884268099321929),(1346,106115489980583),(1347,12545173129390964776996),(1348,15973843025),(1349,1135037963283333292),(1350,12101519016052702871593),(1351,8412616116498780954676),(1352,2293911),(1353,8412616117598292582454),(1354,103366375415972),(1355,169880721203282),(1356,981897982156111924),(1357,8523296573793340145704),(1358,12101532526851584983081),(1359,106115557138606),(1360,75566055071195379098968221),(1361,2293897),(1362,139103590695076),(1363,15385039467770274086965),(1364,238047958835236),(1365,103366375415941),(1366,99517749108884),(1367,571987392802840598),(1368,69822679785503),(1369,2695449),(1370,2695176),(1371,31435207625808195483107336),(1372,92368641007625),(1373,1139536614974136484),(1374,11437445230550092947487),(1375,279253416017051656),(1376,2793753),(1377,5704802326),(1378,1040442027794571399),(1379,71637267500358471861739718),(1380,468400752277356552),(1381,47834460635191),(1382,26297162157928486757777430),(1383,238047824592932),(1384,50583239802902),(1385,414377900465373192),(1386,9224227824150620070042),(1387,255943100702504953850590043403401955931253272887091204),(1388,819741999438938135),(1389,1139532214645030940),(1390,1396146124611698710),(1391,1031448573777313925),(1392,22078996488),(1393,792726452276879397),(1394,9224480046622218576019),(1395,8523260544995784310824),(1396,1135024764445753439),(1397,1108007568553975958),(1398,1540340484101824594),(1399,170978085085234),(1400,1139536614974202025),(1401,972895731307806868),(1402,1108012517093875847),(1403,8191196642473344655502),(1404,138546787590209),(1405,292764214899236872),(1406,10920940906132697063462),(1407,12618144960200697258015),(1408,124825649627337670324174870),(1409,1531292598621872157),(1410,954848893044170884),(1411,2040023),(1412,139100369068205),(1413,23018520584),(1414,38387195193896962300755976),(1415,1531292598487629853),(1416,2150128559605231334346751075393563),(1417,22884302856),(1418,16712122581),(1419,105565935476894),(1420,1121523316177813670),(1421,117658348609669),(1422,382851052866813960),(1423,118211795779732),(1424,1108005919353659590),(1425,972895730301067411),(1426,9150553435095270719608),(1427,1108003719927611542),(1428,1116958684661604383),(1429,423388948346871830),(1430,109960826789897),(1431,869298644079460476),(1432,102767107283366575700852800),(1433,1026924081684324520),(1434,1107994922022486151),(1435,74960337616136971368841336),(1436,118760746287240),(1437,2040009),(1438,869295345141858454),(1439,13208620918393929523298),(1440,31435797935126602009722888),(1441,12581165904211053658180),(1442,10478165015064549253149),(1443,37782732284096247601799190),(1444,1107986125592780823),(1445,138001327235220),(1446,2056441),(1447,116010624778388),(1448,9076798004892840640662),(1449,12544348975607361216585),(1450,103366240837765),(1451,1035937873579024425),(1452,139105000005820),(1453,1135023662853726292),(1454,124807187701924),(1455,124806717800596),(1456,15973556400),(1457,1067447680156934276),(1458,386578382959305069783817540949021254983697),(1459,986407080079966358),(1460,100063947726902),(1461,1040432131183132807),(1462,7859218307238809895077),(1463,1031423832416747653),(1464,1108016912255041711),(1465,15973605552),(1466,1139548160047718581),(1467,126451958202433),(1468,1040435979809628310),(1469,1139540463466283172),(1470,13208332683068834390054),(1471,4990044759108665685488665401540742),(1472,118760746303624),(1473,2924552),(1474,954848892909928583),(1475,116558702747783),(1476,15237474531176885067814),(1477,139101174472878),(1478,1135011022027219100),(1479,1108016365720871110),(1480,9224480048822248685746),(1481,1139536614974202029),(1482,1130533264211607716),(1483,9335115476717939490980),(1484,9298185943824139460677),(1485,2039991),(1486,16912425025),(1487,122060556402895),(1488,8412616116501197168692),(1489,9298185943824139755625),(1490,250091696365813772688004620293),(1491,3210026235790281318431),(1492,103366241173637),(1493,9335047916675275423808),(1494,262468981064678267941168398340),(1495,468418346611146760),(1496,154487558414404),(1497,50583239688200),(1498,89464348029149190027550728),(1499,9261373529272213880982),(1500,139101979844796),(1501,76473302878739515617616004),(1502,170428463505427),(1503,74961333785352945877303326),(1504,4464580466589988864008),(1505,139100838273117),(1506,869299739899117598),(1507,18790735891),(1508,107598235323386772274356229),(1509,414377899123466271),(1510,139102986404027),(1511,887303695062114436),(1512,108202698242201285109932073),(1513,954875284611965077),(1514,9335025395928628043977),(1515,8117540287063797440645),(1516,995412079304810661),(1517,11437229051169969717255),(1518,119860593524862),(1519,1396149973036711967),(1520,18791604246),(1521,959372835784401053),(1522,981901280825409620),(1523,37480722203628425615786028),(1524,153945118392516),(1525,1639378441399271473),(1526,103366375415956),(1527,8523395679932774531204),(1528,1603340298196131876),(1529,1139542110049312935),(1530,9298127387684947132540),(1531,18790817797),(1532,3088741),(1533,3800421137436625002537),(1534,92367097438248),(1536,5132014188719394347099830604890280),(1537,66527432982536),(1538,13134568226422474448964),(1539,13135149190774271000612),(1540,1139516820879220900),(1541,37480722217145821701881900),(1542,129757876101316),(1543,12953042972),(1544,1071983720075550921),(1545,2809878),(1546,3991983132392807325053001755931206494487461892),(1547,12101532530700077023273),(1548,108312969494662),(1549,18791079977),(1550,74357461157846294518423702),(1551,9335165015761937146024),(1552,9335079442971306139816),(1553,76472970796820940031697064),(1554,1026940575633997924),(1555,10920940921525859852293),(1556,1040449725718405270),(1557,3514390),(1558,968378385771700374),(1559,76170185763930494244798588),(1560,10367538570177045381128),(1561,1031427681311695017),(1562,12953534641),(1563,74356870862035935812698271),(1564,19932323944),(1565,1603340298196131908),(1566,1396146124410372127),(1567,8043748802220925706372),(1568,10921089541962830520358),(1569,14905446628855839596585),(1570,1108012517094252719),(1571,981902380337037398),(1572,869298094457880751),(1573,4219251282054889266484086431613062),(1574,614085362838499057492575682680),(1575,7969961829224622252167),(1576,17613609726801645310645872814238875652),(1577,89464348038150891455676424),(1578,9335183041156771053688),(1579,121509256437845),(1580,1040453574143418569),(1581,571987391796207624),(1582,9335160513813724840124),(1583,9150661547879103561848),(1584,106115489988671),(1585,8523368657784785150088),(1586,1117012568382709880),(1587,68916741670855888258367620),(1588,9335174023513498091720),(1589,9335115477817450897565),(1590,8412562074958963245224),(1591,2040021),(1592,139104999669933),(1593,1139548157161939118),(1594,609133602681357536392912289938),(1595,1540287703248609299),(1596,8412697195593711812805),(1597,564566552341255224669725327508),(1598,2941239),(1599,229253879316548),(1600,139101979713693),(1601,28253011976),(1602,74357461301979076122427542),(1603,15385071003414905503812),(1604,1842020080779714564),(1605,959376134184804486),(1606,1031442526463664276),(1607,7969930301278451204229),(1608,972891882211819653),(1609,1400686560898859058),(1610,1860020734655774742),(1611,7969952822025031950483),(1612,1396198901773951014),(1613,127005338443912),(1614,2941209),(1615,972891882211311687),(1616,963857187447693335),(1617,1040435979809603750),(1618,1396151622304153631),(1619,1396161518579933215),(1620,1067478469435760772),(1621,1387137825308483613),(1622,12101960372664677203976),(1623,1765480330611507246),(1624,72241804197143180798927044),(1625,9076653868811560542377),(1626,139104060407869),(1627,1035950524204638342),(1628,139104999956668),(1629,1139529467276329108),(1630,139105000005852),(1631,139103590645979),(1632,125908041703600),(1633,13135149190774271000644),(1634,139102986404013),(1635,31435797993673398306619428),(1636,990912328840544404),(1637,125909249466541),(1638,1860038328989687830),(1639,129757876101284),(1640,9076770979996407218326),(1641,1531279404817883209),(1642,1135026966690889852),(1643,104465886789671),(1644,37480722203628425615786021),(1645,56826646987983072070380302455825514500),(1646,272378244514564324466885181462),(1647,139104932896988),(1648,12654934865557425012774),(1649,3800443658184346378295),(1650,31435871794169839822118948),(1651,3800484189481279758372),(1652,1031445275242807497),(1653,69520245214845237038596230),(1654,16711852215),(1655,139104060350652),(1656,15839338672),(1657,32644834507279763442909252),(1658,1031423832416821381),(1659,108202919607636519910301769),(1660,107606942218118060183298116),(1661,999920078052516041),(1662,990910679707410633),(1663,7231934393003637768244),(1664,1540278906820018231),(1665,887308094182588581),(1666,3088695),(1667,2531350),(1668,15385134050509878386741),(1669,990910679573217413),(1670,50583239688214),(1671,108202919607636520111628361),(1672,8191327264457945694343),(1673,71335072983966311997833381),(1674,153936527171606),(1675,29058850871),(1676,153937466810376),(1677,8707894651363075195048),(1678,1387177408398270493),(1679,187470759501874),(1680,129756332302505),(1681,963883583378350231),(1682,9076870067985174880457),(1683,4464580491881843695638),(1684,8117540287063193264261),(1685,122060556394697),(1686,169337474687026),(1687,11364333897564526387250),(1688,74357461301979076927676551),(1689,14905541226988472623148),(1690,1040457421293019305),(1691,103374594981762692249214998),(1692,1860038328989499447),(1693,76473671809139382561579140),(1694,1139541011276013700),(1695,1031427680908943508),(1696,75564874335441879278198931),(1697,1400671166997897238),(1698,153936527015953),(1699,18858582120),(1700,1139528917520589001),(1701,4464580495730872451108),(1702,1387177408264028189),(1703,8121024534),(1704,8523368657784919343254),(1705,27918278760),(1706,1067452079008948356),(1707,139102986346669),(1708,1139548159443738781),(1709,31133566520765789206003734),(1710,972891332455989384),(1711,1040450275608436869),(1712,8449581680390569533588),(1713,206716306792489),(1714,106114214838436),(1715,16711868599),(1716,9076667379610442653865),(1717,3514376),(1718,815248301188522150),(1719,76473782453540939986329746),(1720,122060556378313),(1721,815244452427899013),(1722,107598235323386772274618404),(1723,4464580470438883541014),(1724,1067469673342738564),(1725,544992735691186258),(1726,66527366029334),(1727,792728653515522181),(1728,18790817809),(1729,139102985756733),(1730,10134429800),(1731,129757808558254),(1732,954875284611965093),(1733,16980222128),(1734,1540282755446358035),(1735,756674014751826021),(1736,12618036865013211799574),(1737,255046176679795867854066466838),(1738,1396163716931960851),(1739,981897982155661433),(1740,564567156693471053444235296900),(1741,8781690619463803961513),(1742,126041880375620437686001705),(1743,855784545655709831),(1744,999917878961578119),(1745,1040451924943102153),(1746,11437553330685045162015),(1747,1540281106178916383),(1748,2576128491667288936085707345477676),(1749,169328817692725),(1750,1022438075987951764),(1751,153937466613768),(1752,8486529194685113376822),(1753,1031441426817818788),(1754,262463237744553761983627837444),(1755,1652857348336697348),(1756,1071983720276615337),(1757,8412679160296561352741),(1758,8707899145068238733486),(1759,130855843766437),(1760,247607956756593339174915981316),(1761,16711139382),(1762,136905774579814),(1763,51682885673015),(1764,139104194502857),(1765,262470492037476332790507159556),(1766,999917878961954963),(1767,139103590547632),(1768,139103590490288),(1769,1387164214124494889),(1770,96768366002309),(1771,139104060407987),(1772,900806791724982325),(1773,900819993113116744),(1774,8043708269823003770934),(1775,549710667369995835210221011076),(1776,51682885672991),(1777,864795044384989340),(1778,1040455773166313607),(1779,17614096571487847391846150224063021060),(1780,1396163717401862197),(1781,1540300897388216351),(1782,108202919607636519171989555),(1783,1697907642758242340),(1784,66527433515039),(1785,1012738319093439253098075930628),(1786,153945118376007),(1787,963883583378350217),(1788,8707894651364954480841),(1789,89464348029142593159110664),(1791,1135026966892191868),(1792,11437445230550093045801),(1793,3800308532600386011144),(1794,93696436993080272397582358),(1795,119860794826878),(1796,1035947774888738918),(1797,12952256540),(1798,12953042974),(1800,13134568226422474448932),(1801,12617964804666367746055),(1802,13134550211474074664996),(1803,788222854529351815),(1804,1040457421158785193),(1805,122060556402769),(1806,18791194655),(1807,12483698857),(1808,106115086336030),(1809,1031427681043259561),(1810,8449500599101850370150),(1811,869264005436080215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756114,get4 s2756114 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756114 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7263398d170fe9 0x3bc69341418282 0x171e2a085728657 0x1aa431f825b149d) (w 0x1a56306848f1b92 0x145a371c2390d59 0x3c3c045178d06 0x1c560078ddc8d07)) (q (w 0x3124397c34d043d 0xc94146878186da 0x197c44947af9112 0x389448b4bff921a) (w 0x345e1d883e10772 0xe0468b8df51259 0x271c4be84dd0982 0x1fd43f687eb0df2))) (q (q (w 0x128c19588dd0ce6 0xe00188a70282 0x72a0a0c2a51219 0x32c45b041cb849e) (w 0x7546cf424f851a 0xc945a589ec8657 0x293c1ab8a149697 0x9f44e94d17865a)) (q (w 0x274e527810f039e 0x1cba6cfc05503fd 0xe246f3472f86a2 0x13041c38a509bbb) (w 0x240625189009bcf 0x2944644801b022d 0x155c21b84190326 0x1be41b880030aba)))) (q (q (q (w 0x25f43f689c70fea 0x35ec48086730fd6 0x181c17541938946 0x1d2c5988dfd997a) (w 0x2fa44714e0f8d82 0x128c26e83b10702 0x5d45f4885a9c4b 0xec41c08e2501d2)) (q (w 0x383a5f4c4a309ba 0x3a47054e0f8b5e 0xec26e4e259a4e 0x19cc3f58d2712fa) (w 0xe1c7078e250a5a 0x14a425183e10712 0xee00184370702 0x383e6ea81b70401))) (q (q (w 0x1fac37c897d17d1 0xec69386730fea 0x24040c980030d82 0xee5ff88ea8007) (w 0xe25180031af5 0x37c4432419387ce 0xc4c3c843e782ea 0x23b23c8cb0f0a6a)) (q (w 0xe001819307ce 0x64e08080fb1225 0xf9e6c889c116f9 0x1752480cb3b1161) (w 0x1a6c53149c1966a 0x2a7a5f4c2a5155a 0x10dc1504d279ad2 0xe3404089cc9ad3))))) (q (q (q (q (w 0x2cc5c249cd8a66 0x349e1528d26970b 0xb626bdcdf7040d 0x81412c88870166) (w 0x288c0f38d730402 0x388c52781cf034a 0x288e4b789531252 0x4e26b9c1a11575)) (q (w 0x61c5084e2580ea 0x189c2e84e29857a 0x38b602a83f29c57 0x128c2608ac11315) (w 0x33866708d009c5f 0xa82718c56f0ff9 0x2b8c1f342a1871a 0x128c64d895d0f32))) (q (q (w 0x18343fe4ae384fa 0x18ea719c6ad0d12 0x1a9413e8e358c52 0x11c4894e37949e) (w 0x1bdc3d08a509c73 0x38ee3a18747138e 0x87a71ec615043d 0x11241d54e3f9576)) (q (w 0x390e20f85749c83 0x293c6198b5d1c7d 0x38fe102820904ae 0xde410f88871c2d) (w 0x16dc55d82a90066 0x30cc1628b5d057a 0x16d2443c1a503ce 0x69471f4c339af2)))) (q (q (q (w 0x8160dc82049c2f 0x343c1f6861b1511 0x1d0c1654a898772 0x39160778c2a9c7f) (w 0x1e5c10486f91545 0x33942608e1f030e 0x19dc32a8e29063a 0x234c2c583870946)) (q (w 0x1adc36b4aa394aa 0x1bbc1e084191306 0x2b2c56885110aba 0x3bc2518dc71316) (w 0x24b4717838d071e 0x144652a89230b16 0x69416086550ced 0x16d40198d789c53))) (q (q (w 0x19541608d798b6e 0x67410f4e478ca2 0x392615f82c5054e 0x1b5c72287471779) (w 0x39365a689ec9c97 0x22e4484897f1b21 0x61c102497f9162 0x816251879907ce)) (q (w 0x39021f3cb430979 0x194455285b3034e 0x1a3c4d38cdf0cee 0x18a45b044bd8b26) (w 0x387c10f87fd0f33 0x1ab434586890c1a 0x2d0e24c8a330d56 0x392c0218747059d)))))) (q (q (q (q (q (w 0xe3c20c8acb1c8a 0xb3a722c0ef071a 0x69c1d540438086 0xec458c89089c97) (w 0x25f41678d010372 0x3bc3cb878d0e92 0x394635f88f09c9f 0xc729c6bf12e1)) (q (w 0x395e72988f09cab 0xc29a884702f2 0x396e2b08b2a9cb3 0x1afc4d98e5d81d2) (w 0x39660018e5912e2 0x87c06e804515c5 0x1a2c29589531252 0x28b40a489131686))) (q (q (w 0x355c50980c7065e 0x16243368e2a818f 0xe1c6728a1112ba 0x8040c381a512a6) (w 0xc745278e1f039e 0x14aa509c0030946 0x2ea435580d70166 0x219a571c2a517da)) (q (w 0x339606e80e91a2e 0x43c2c588050de1 0x61c02a85fd12ba 0x8041038cf10c4e) (w 0x284c511892916c2 0x293c70f81cf19ca 0x355c0638ae3063a 0x31e001896f0976)))) (q (q (q (w 0x1aa43df858b180d 0x504295879312ba 0x67406b80b3097e 0x2a545d48953030e) (w 0xa9425d8e2317da 0x284e2448e36900b 0x14f42a487fd100a 0x25bc06385290a96)) (q (w 0xc25188d91cb2 0x370a402cb9b018f 0x3a47104a238d7e 0x20dc29a89af15c7) (w 0x288c46289af82f2 0x20144698b3b1196 0x19da402c0c714aa 0x2344511c1a51c8e))) (q (q (w 0x236c59d88cb1546 0x12ec06388051736 0x201634b8c86818f 0x162c54485fd07cd) (w 0x1dc43c68a1f070e 0xf9e2518a830f26 0x14d40778b291655 0x23c44d98179108e)) (q (w 0x2a8e00180c71caa 0x32f2603c3871c5d 0xa41d586570a92 0x69470b87a9154a) (w 0x12ec4948c0712a6 0x3912643c00312de 0x371c717852d0aba 0xb1c000816f108e))))) (q (q (q (q (w 0x3bc2518ad1067a 0xcbc2a58b429c2f 0x1ad456b4e3792de 0x14b4299838f1c8a) (w 0x42518ad11c5e 0x2b2c22e80ef058e 0x1bbc4be89831b8e 0x33c256bc8471316)) (q (w 0x221c303831d1c3e 0x321c71b8ad712a6 0x25da443c00312de 0x43c377897d1652) (w 0x14a472d4ad780ce 0x24a41928b4312e2 0x5ec077882b15ae 0x25bc44388f11366))) (q (q (w 0x221e00180c71546 0x2a8e69f8b5d1af1 0x25545cc8e2d0409 0x36443cf87710772) (w 0x38a256bc4a31256 0x2b5c643c1a51af2 0x2cec33b80ef0ca2 0x295425d86bf12be)) (q (w 0x162c34b85a49a7f 0x24b44ab89171506 0x1e6c4e387bb190e 0x3bc59d892d1b22) (w 0x19dc3288dc512e6 0x1e6a643c4a30976 0x34fc6434805900a 0x460385109a7f)))) (q (q (q (w 0x23bc4a64511858e 0x29542888921180f 0x38a62ab8e448a23 0x19445788b3b0a21) (w 0x31c4438d3f0cee 0x2bc60ba88628a23 0x211429a8b2b0ac2 0x257c47580ef02f2)) (q (w 0x34044028ad69a7f 0xee42c583e701de 0xf9e25183871a7e 0x5e40778b471085) (w 0xf9c4aa88e9129a 0x201629a8ad087cf 0x24ac0778179107a 0x2cec51183e711c6))) (q (q (w 0x321c52a84a30976 0x31e2888887018e 0x29841f3c5831c99 0x221c28880c70cfa) (w 0x14460d28420818f 0x221e0018b9b117d 0x22e44bf80550409 0x2a3c45b88b10946)) (q (w 0x271c581819a840b 0x22e46c8819b8f36 0x221c45480ef14aa 0x1afc4558b3b1162) (w 0x230c00188bf0946 0x812443c0c71182 0x295459d84bd01de 0x22fc5cd88a90976))))))) (q (q (q (q (q (q (w 0x4c71542058006 0x195c34584bd843e 0x1f2c6f682ca92ff 0x36443d1879f0e92) (w 0x31c102888695af 0x8166fc863e818f 0x221e29e85491531 0x26f625189bd1b21)) (q (w 0x387c6bd4b47870e 0x2ffc155898908da 0x1da24c4c1d7121a 0x25dc270855d007a) (w 0x128c378879b0226 0x321e02c8112807b 0x102c207846507bd 0x69c1cf85ba9a7f))) (q (q (w 0x37b62ae8ddc9af7 0x25f437b879514a1 0x25ec528c7350e7a 0x28a437881129bf3) (w 0x37e2716c01f0032 0x19442db4df981de 0x75c5be895c9c8b 0x341c15c4e4d8372)) (q (w 0x2cd659a837a9cab 0x1eb2504ca091345 0x130272cc0fb0202 0x1b7c3014e5b8b3a) (w 0x1b7e35f896e8c07 0xc47889710006 0xa5c5048b0e9cbf 0xd661ac82e29cc3)))) (q (q (q (w 0xec41dc8bff12b9 0x5e44234bff89ba 0x2cac732c5351cc7 0x5d443380e90ac2) (w 0x18fa733c00312e2 0x399c4b74e69891e 0x2e6c72fce5f0006 0x266c2b08d429ccf)) (q (w 0x21546a1c0ef0692 0x2e9a735c6bf118a 0xe1c5284e6d8616 0xa5c251897b103a) (w 0x1afc46e481d81de 0x398435f884a9cdf 0x31c2518e671cde 0x399c4624e6182de))) (q (q (w 0x2c3c3cb86f91316 0x128c0b78e611072 0x2374736886a9073 0x20e47338e6b11ea) (w 0x2a043cb4839818e 0x39860778ad09503 0x162c54485fd19e5 0x3bc19e89869513)) (q (w 0x397c4b98b9b11b6 0x20e641c88f3018e 0x1fda679c33b130d 0x19da239c4730bfa) (w 0xadc23947f79b8a 0x1b9429a83130f22 0x1e4c3df87710f2e 0x211215bc3870982))))) (q (q (q (q (w 0x2954422447382f2 0xa342518681056e 0x287c0bc8a890fee 0x13043c987710f1a) (w 0x6da15bc4a3070e 0xadc41c4a899baa 0x232a15bc0c71cbe 0x1e5c372897b1736)) (q (w 0x5e441e8b0f0626 0x397c41c8b3b0946 0x382a15bc2b7018e 0x26bc4694e678692) (w 0xbf46308de8935f 0x3bc40e8c619c76 0x4063828d135e 0xc4c7338de8935f))) (q (q (w 0x29544d74e679c76 0xadc72f88391736 0x39ae59d8920935f 0x31860778c611bf1) (w 0x37e2736cb3b1195 0x473680ef1cce 0x397c41c89af1736 0x258215bc0c7056e)) (q (w 0x26be52a8dc311de 0x26bc733cb3b1259 0x26b215bce5f056e 0xd7c52a895f15fe) (w 0x1e344be8b3b1256 0x61c52882b4935f 0x236c722829701de 0x2e641c38b9b0cee)))) (q (q (q (w 0x24ac4d784c10702 0x397c41c84a31676 0x25cc06382b7122a 0xefc6e542b7856e) (w 0xa8425f48398782 0x28044e389a30982 0x138400f87228543 0x268c15a84c1097e)) (q (w 0x1d1c50089c70f42 0xa5c25182cb0e86 0xbde17b89768e47 0x1bc43cd8e130225) (w 0x34d44ae49af81da 0x2e662708d910762 0x155c19e82a11c7d 0xa8614b84a30aba))) (q (q (w 0x372e29e85490ff9 0x2ffa17cc29705f1 0xe1c260878d12fa 0x183c10f4bff8946) (w 0x1c8a71fc6ad1c27 0x2a92391c557067a 0x268a72fccbd0cae 0x14a42a58847152e)) (q (w 0x39be13d8236952f 0x37826e7c28d1b9d 0x219c4b88e718ac2 0x39d6001816f1ce7) (w 0x34cc395827106c9 0x28043aa81831b56 0x9c618486f10dee 0x44408b805b1911)))))) (q (q (q (q (q (w 0x273420c873104e2 0x155c2ae83090946 0x39e60b9882a9cef 0x39de42389111cee) (w 0x39ee33681d705c5 0x28a44ecc06713b1 0x45a73ec309070e 0x1cc4644827100b6)) (q (w 0x128c18489cd0832 0x194c02682e280b7 0xaac178852702d6 0xd5c34486ab0666) (w 0x9f473d809c809b 0x18346e48d8b1bae 0x1ff42b4804c84e3 0x1264519835704e2))) (q (q (w 0x9c66998364809b 0x45c0c181450142 0x1d5c37c86e50e06 0x12fc5d287970daa) (w 0x115402d40a18612 0x284294852d009a 0x5cc4158e7d1252 0x263c06e80e301da)) (q (w 0xabc25189711cee 0x31c1af8911056e 0x39cc0018e75108e 0x38ac10f404d8006) (w 0xb8c32f82ab139b 0x23625d2c66d06ae 0xe4a026c003009a 0x25f4716875d1732)))) (q (q (q (w 0x1bbc15c877b1452 0x44452885330de2 0x254c48884a315a2 0x27521c9c8470612) (w 0x37f434484890926 0x1d7665e8e5f11c2 0x2e664a9835f055e 0x31c0268e75056e)) (q (w 0x1b3c37d4e2d8006 0x5140a180170246 0x1e5c37c8703022e 0x14a454b84bf0532) (w 0xe4c07180ed1c5a 0x2444251855d0aae 0x211c0638309009a 0xadc4b881531cea))) (q (q (w 0x1a9a00bc00311b2 0x48e309839705d6 0x51400c82291b81 0x1b9438181170572) (w 0x14a425f87970df2 0x263c07180ed1732 0xadc0f384a3002e 0x31c184804d1222)) (q (w 0x39cc0018e75108e 0x1cdc4c540178006 0x13614b89a30033 0x3bc679816f10cd) (w 0x5c114c04d108e 0x39ca00bc0c70006 0x5c175c8f102ea 0x183c3c043938006))))) (q (q (q (q (w 0x2e663568781851a 0x2b443788d6918fd 0xa843914d698222 0x57a391c0ef0543) (w 0x1f2c2e041218242 0x37065cd88d282bf 0x2a4c716c5290bf1 0x271c26084bf0702)) (q (w 0x5cc40c4e759402 0x37741f98e7b80ce 0x26bc08880e309b6 0x214c73a86f10ede) (w 0xe4c2518b9b0002 0x155c2ae8561056e 0x226dc0c707c2 0x1c8c26d4e7f9736))) (q (q (w 0xe4c73f868f018e 0x39ec08b44db856e 0x2e6c4298e750de2 0x39c46e383e10946) (w 0xe4c15b80c709b6 0x39d65cd8e6c89b7 0x136c73a87231b8d 0xe4c73f868f018e)) (q (w 0x370c1c942b7856e 0x5bc4254393856e 0x3bc679886b009a 0xade06382b70726) (w 0x171a1c9c38718fd 0x27bc3d144db8aa2 0x128c59584df0a52 0x142c0ba885a8b8f)))) (q (q (q (w 0x23bc391c5610cfa 0xbf451a867691df 0x238c671881d0a52 0x31c6e388ef1676) (w 0x39ba477c2c70002 0x20742948c6105fa 0x3bc7338ce3168e 0x23d41638001018e)) (q (w 0x15844b0481d91de 0x2074475817510c6 0x214a40eca551b8e 0x337c46848ef9736) (w 0x271c25f85291736 0x128c1dc84dd0f36 0xee426e879b0726 0x5d447743938946))) (q (q (w 0x207473a83930ac2 0xe4c5cd88c48727 0x29546e04393903a 0x23bc1c98dc291df) (w 0x287c2564393903a 0xad46638735071e 0xa5c0c7858b04a6 0x27be59d8894903b)) (q (w 0x28360c783871419 0x307a505ca0b097d 0x164c4d34a3596b2 0xc942c189f898c3) (w 0x298653088aa98ff 0x13040f5859d1135 0x1b944e3811313b6 0x1e6c3d0864d0df2)))))))) (q (q (q (q (q (q (q (w 0x25dc53e867f0f46 0x128c07782970b8e 0x338e05982de8b3b 0x19245084dc183c6) (w 0xe342604dc3941a 0x1cf45008795007a 0x63c4ed403d93b6 0x39be3a18e3b1402)) (q (w 0xf273dc0ef1bd2 0x3bc251818f141a 0x7ac089403d852e 0x29f43d189db0df2) (w 0x3bc14b897714a2 0x2c2c4bb4a0d8946 0x44c34286ee94fb 0x276c0c481eb0e56))) (q (q (w 0x29441a18347059a 0x3bc14b8e7b1c76 0x1c5c0c246858946 0x63c1c38dc2830b) (w 0x1a163428a0c8e2f 0x364201ec81d0079 0x1584107481d9616 0x2c2e0ba8860941b)) (q (w 0x20726e1c3711bb9 0x2fec4584ddd80d6 0x340a73fc8b91152 0x2d642d985b5064e) (w 0x28d2740c8d10c0e 0x155c01e4a35864a 0x12fa01ec6850b3a 0x1b943ca82b913e2)))) (q (q (q (w 0x17f42d387c30f82 0x23440c7858b0ec2 0x4251803d11a6 0x16767388e20807b) (w 0x193c01e85930d0a 0x19dc33480010cca 0x28342e3403d8726 0xe4c01e888d01de)) (q (w 0xf633b86690c9e 0x2b422e3c325183d 0x39c428949f18a52 0xbda742c5c71d07) (w 0x39fa17bc5610692 0x3a1459d8b750946 0xe4c33486650c9e 0x213a73fc03d0cee))) (q (q (w 0x21b44454e859ce2 0x19dc327803d1cfe 0x1efc3f1403d8726 0x21b63cb87930dca) (w 0x39fe16d8a850561 0x3bc14b8e6f0599 0x2cec6ee892c9cdf 0x19a46e288dd01de)) (q (w 0x229c01e84a30cee 0x1f8a01ec393007a 0x1ab437287bb0bfa 0x137c29487a30f36) (w 0xae26eec4a31656 0x25dc17e87a30dca 0x15ca6eec18f1bba 0x360c3f14e878d12))))) (q (q (q (q (w 0x39bc5304d838572 0x19a447588c50386 0x223c46f86770cca 0x1e7201ec393007a) (w 0x5d443285610692 0x19a44b588d501de 0x17d42f888ed0cee 0x189406d403d807a)) (q (w 0x15cc34486aa8727 0x168426044db89b6 0x1e6c37289c713b6 0x128c07789770f46) (w 0x3a2628588ca8f3b 0x25f408983e91a01 0x13043cb878d0df2 0x1cdc0894e8b870e))) (q (q (w 0x29440f689da9d1b 0x6da0f6c0ef1cde 0xc946814e8f864e 0x3a462d985b5064e) (w 0x816303828d0409 0x19f42858e8b1245 0xf425188d301de 0x3a2e33b86690cca)) (q (w 0x17743ce87231ccd 0x1c8c1f389008e47 0x3a2c2ee867d1d12 0x1c8e33b8669007a) (w 0x2534744cb3b18d1 0x3a2e33286510976 0x415781ed1d01 0x28d448041ed83ce)))) (q (q (q (w 0x17940f681e70c9e 0x3a2c33486510c9e 0xb342df8aca83db 0x28d607782971c76) (w 0x81633e820518d1 0x12ec51a888d11a2 0x3a2c33480010ca2 0xf433b872303da)) (q (w 0x226c5ba888a946b 0xf9c45b4e818c9e 0x12ec74082050cfa 0x1c8c0f68a350ca2) (w 0x238a0f6c677007a 0xf42ee82059676 0x7b433b866511d6 0xf9c74488e887cf))) (q (q (w 0x12ec33b865103da 0x177459d892483db 0xb342df8d0087cf 0xa5c68487430f36) (w 0x22ea391c0ef0946 0xf9c4a7872316ea 0x19dc327866911aa 0x17cc4768a5512b2)) (q (w 0xf601e81ed0bea 0x18d20f6c6250c79 0x3dc17b43e78c4a 0xeac1938bb885ef) (w 0x16cc2da80351a06 0x36a51ac58f0c0e 0x2eec2db4b7584ae 0x17ac4a94bbb8b66)))))) (q (q (q (q (q (w 0xe7c0d785b69a07 0x3a065dc83aa9a13 0x121431f4e89835e 0x1a2461a839713aa) (w 0x1fa2745c5b50b66 0x2e2a749c895146a 0x189c5b04e958c4e 0x3a2a74ccc351d2f)) (q (w 0x181c5ac82e50cae 0xc6c61a8cf09d17 0x221474dc6071d16 0x363c4ab4e9d913a) (w 0x3a4c74fce8b1b1f 0x18dc30389569d43 0x2e2c45386270bd2 0x3a86750831b186a))) (q (q (w 0x3a8e45b85e91115 0x3a2274fce9f1259 0x28d42da85b3064a 0x226c744c58f0c0e) (w 0x3a042d94ea593ee 0x163c5528607034e 0x1042753c98d1d03 0x12b2208c39f034e)) (q (w 0x1eec38e87cb1792 0x63c2c587430e8a 0x3a2c43044ad852e 0x374444d4ea990b6) (w 0x2045b24eab912a 0x195c5334b65828a 0x181c4f08b590a52 0x12fc5e187e294cf)))) (q (q (q (w 0x1f8e50089c70f76 0xbaa5e1ce711365 0x1cbc65142eb807a 0x3ab615281d71112) (w 0x39ba5e1c03d1785 0x37844d94e6f8386 0x5d44334eaf807a 0xf475785611d63)) (q (w 0x3ace444872e9d5f 0x3ad601e8eaf12e1 0x3ade4658e8b11a1 0x17a4754c1751d51) (w 0x79c74989229d73 0x3a475c4e938bc6 0x3aa275cc003131e 0xc2f48eb90ac2))) (q (q (w 0x3ae600181e71d3e 0x3a4c0f38e991d39 0x3a4e00185e30976 0x2e2a74ecea112c1) (w 0x3ae418d83251d26 0x3a4c126898e9d27 0x38843c08cf0849b 0x1e74146898f01d2)) (q (w 0x11403c4ea18006 0x5ec4c482071baa 0x3a844918a9b143a 0xc26c85930f3a) (w 0x371c75b4a9b851a 0x3a861468cf10f02 0x3a844918e811241 0x1e1254dc4bb1536))))) (q (q (q (q (w 0x3ade008800b001e 0x278431f853d0912 0x3a846c589210c0e 0x9341468a9b0bb6) (w 0x22a2126ce930006 0xa3467887811b8e 0x3a4c126888b1162 0x3a4c0ba8e84849b)) (q (w 0x2b8e0778ae29537 0xa341b68eb3131e 0x2582126c24d1536 0x37845e24a9b8bb6) (w 0xc461879d06da 0x3a2c4964bc5851a 0x2f165e28e8592ae 0xdb47598dc711b9))) (q (q (w 0xc74f828d178a 0x165c3bb424d849a 0x1abc6f486dd0e86 0x128c14b80ef0d6a) (w 0x158428985978006 0x161431f46dd849a 0xa3471087810d5a 0x158474986dd141a)) (q (w 0x10c3b546dd849a 0x16541c789830d6e 0x38bc56583370dde 0x83c146836d1316) (w 0x128c16380ef0002 0xc2ed855d0ac2 0x3884759836c8087 0x1b740218a0d051a)))) (q (q (q (w 0x9342b08e931d52 0x10c74988a68087 0xe34717459585d6 0xb1c000896b08fa) (w 0x1a3c363880f1c1a 0x9361758043049a 0x23743c08cf11259 0xbac021824d051a)) (q (w 0x10c742424d8b2a 0x2272021c2eb049a 0x9362ed88951d32 0x11f64588e971171) (w 0x165600185db0f3a 0x1ade50e8e9711a5 0x1ada363c1cf1c1d 0x164c36385db0b2a))) (q (q (w 0x165c23e45958006 0xc2ed85930d6e 0x93414186c70b2a 0x3aaa126c0030b26) (w 0x374445b447d986a 0x1e8c372897b1162 0x23422cac0ef12ee 0x374446546dd8d8e)) (q (w 0x37402a8a7c8ed7 0x9843b58a15040e 0x1b74303863704ca 0x37e445b45958b2a) (w 0x203e1638001129e 0x1c8a506cdd11245 0x40018df90be6 0x37444584723858e))))))) (q (q (q (q (q (q (w 0x18dc3138a0d0e46 0x1c8e357880f0c0e 0x1140558dd100f1 0x73c50a82071baa) (w 0x181c3b5863f0e5e 0x2ae2ca87230dba 0x2aa2cac7370571 0x2e2c126847d0506)) (q (w 0xc9418d832705fa 0x644bd40ab9d26 0x1b1c46188dd0033 0x164c2ed8e9d0506) (w 0x230a126c0030976 0x11f617e83250032 0x2942391cdd11259 0x37415c8ac312d6))) (q (q (w 0x1b723b5c72f142a 0x11f445382830e46 0xbf47498b8b049a 0x2ac192831b064e) (w 0x1c5a021c2eb0086 0xfa44df40ab8bd6 0x3bc0018a7d07d6 0x38ec2f98776849b)) (q (w 0x1ad43578de90e86 0x179c2518297049a 0xb1c00080ef0006 0xbae74a8636849b) (w 0x269c146847d9d02 0x1abe3478ba11172 0x2344469860708f9 0x2624578447d851a)))) (q (q (q (w 0x11f44c780dd01d2 0x3a942f084d90976 0xf8400185e70bda 0x16144f046dd8976) (w 0x2bc238bc6070c7e 0x18dc38b8b8b0c4e 0x15841468b0b0c0e 0x3a94357824d0dba)) (q (w 0xc2f685e70bc2 0x10c1f084bb1786 0x128c1c38b1c849b 0x30d236ec0ef00d6) (w 0x1cbc1b6871785ca 0x1dde60483250356 0x2b2a407c1a51545 0x3ab44688e2f07ca))) (q (q (w 0x12ec752880f129a 0x179c2f6832507c2 0x93475780030bc2 0x3a9c4b0424d8086) (w 0x179c2f68ea50bc2 0xf841268eb50006 0x17da1f2c4bb0086 0x6423e876b039e)) (q (w 0xc9c18d8b8b0506 0x178435783e505fa 0x17b412685e71d4a 0x3ad4001804307c2) (w 0x203c4ab43e58976 0x179c75283e5064a 0x93475a80030bda 0x10e25d804307c2))))) (q (q (q (q (w 0x18dc34486250ae5 0x8e41198bb916b2 0x163c2da80690b66 0x178c47488eb0c0e) (w 0x3742126c1e70bd2 0xf9647482e51c3e 0x11f600185970f39 0x165e355860d1d0d)) (q (w 0x2eaa1c9c3c90725 0x165c35646af8a7a 0x11f457383930d5e 0x93445585db11d6) (w 0x238c01e88f10006 0x93444783e50086 0xf447888e30006 0x3a0447543e58086))) (q (q (w 0xf842f385e111d2 0x93444784bb07ca 0x10c01e88f10006 0x11f62d082b887cb) (w 0x1e8c3cd86e51452 0x3a45d288548b2f 0x149c2b9476b81ba 0x87c35382f10c1a)) (q (w 0x224c38f86570cba 0x13844bb83b10aaa 0x1abc51985970ed6 0x2b9c33683930932) (w 0x176c4758019118a 0x93444788ab0946 0xbf401e88f10006 0x1dae02188e307ca)))) (q (q (q (w 0x5aa3cec28f0c7d 0x11d442a8ad101ba 0x14a43578e7108e2 0x1a2c17682f1197a) (w 0x374424c8e1f0c6a 0x23a402184a30c0e 0x93444788e30ed6 0x10c01e88f10006)) (q (w 0x31ac47043e587ca 0x69c1d584430892 0x181c2c78aa50b66 0x179c2f088e911d6) (w 0x1dae126888f07c2 0xc3b583e511e9 0x10c25d803d11e2 0x1dae1cb8a5887cb))) (q (q (w 0x18fa0f6c48503d9 0x15cc24788e18c1a 0x1a243458e1f03da 0xebc00a86cc937f) (w 0x1ad43968767177a 0x1541d8845d078a 0x346468089af1656 0x1be43a484bb01de)) (q (w 0x271c3c6897d0f2e 0x10a21e2c4a3097e 0x15cc26d80b3170a 0x19b41c982df1752) (w 0x231457382a517da 0x12ec3558529078a 0x26fc34a859311be 0x17a444785db11d6)))))) (q (q (q (q (q (w 0xc2f388e307ca 0xf16021803d11e2 0x136e313827d16c1 0x223c1f283c5149e) (w 0x23ac2f388e30bd2 0xf447880030bb6 0xf1602188f50086 0x15cc31384850c69)) (q (w 0x2d641728689043e 0xfe45ba49bf8c0e 0x293c31386350c6e 0x2e4c2d98397137e) (w 0x178c47188eb0b1e 0x80a4dfc6070bda 0x18dc31f8bf30806 0xc742f0827d11c6))) (q (q (w 0x163c5ac88eb149e 0x6943d485b50cae 0x23a430389bf111e 0x10c4788003078a) (w 0x317201ec3e5007a 0x1a2434f87fd0792 0x80e52a89708087 0x87a021c64f0085)) (q (w 0x37456843c58c4e 0xd5c35587330a52 0xf96307860d0086 0x18d42a4853d18bd) (w 0x126446c83e50d5a 0x22fc73888670452 0xf9601e84a314aa 0x80a201c62517b9)))) (q (q (q (w 0xc243ad420387ca 0xf9629487a7097e 0x195c3458c451c7d 0x2954494475b8d56) (w 0x254a101c2030f4f 0x5bc73b49bf94aa 0xe044b88df509ba 0x1e5470e84c110ce)) (q (w 0x1cd439e897d0dee 0xf44b184a30572 0xbf452a88bf031e 0x80e3d38203137e) (w 0x18da3d3c6251a49 0x142c49649bf84ae 0xb8c1308a48941b 0x1c4a524c21f06ae))) (q (q (w 0xa6c37287bf1be6 0x12fc50587970f26 0x162c508838d071e 0x1c4e2ef84a3031e) (w 0x1fe414d82991b69 0x1ee412286e50fc2 0x1a2c2d3821f0f86 0xe3c2fe860f0cfe)) (q (w 0x284435686ab135e 0x177c2c583e50fc6 0x23dc4908923031e 0x128c33a850b124a) (w 0xf961018669007a 0xcf42ef84ad1c01 0xa5c2ef88d2895b 0x63c25f8a0b10da))))) (q (q (q (q (w 0x1aa435585fd0a52 0x268c4e18e0090db 0x1d7c47bc297067a 0x1aac436894d11a2) (w 0x128c1f286770c9e 0x24047338203007a 0x1d7e2ef8e1087cb 0x1d7a436c50b1245)) (q (w 0x1cec2fe8a0b8f7e 0x29460c782b90ec2 0x26fa52cc6290c69 0xcdc3a949bf84c2) (w 0x14e46ee80dd05c6 0x8840dc83330276 0x1f54621843903e6 0x37cc5f886d50f56))) (q (q (w 0x26bc14d82990e26 0x1a444be871d0f7e 0x1cec5008371071e 0x196c33f868b0e6a) (w 0x162c52882b91422 0x1a3c251818f0bbe 0x14e601e82fd06be 0x21b429c850b1241)) (q (w 0x80c33486790cd2 0x193c528453987ca 0x255c50684a30cea 0x39ea33fc2fd12c2) (w 0xf44ac88d3067a 0x1a462518a510002 0x25344a78e6f11a1 0x19fc33b864f0d22)))) (q (q (q (w 0xbf410185390002 0x25c41f2c90107ca 0x1cfc62188ae8a73 0xad417f829b0daa) (w 0x1f0c37282b90ff2 0x14a435685fd0ebe 0x28441c7868f0e26 0x63c3cd88490b16)) (q (w 0x128c01e87e30e36 0xbfe48889630bbe 0x8840f9835719ad 0x32243ea843917d6) (w 0x4442ef818f01ba 0x24443478e7110ce 0x128c508838d071e 0x63c3af85df0b16))) (q (q (w 0x1c743df86f7117e 0x63c15c873b0e7a 0x257429c82ff05fa 0xf9445f89530406) (w 0x88473788d88443 0x258c48888bf12ba 0x18fa101c20307ca 0x346c5ac42218466)) (q (w 0xbfe303864f0ca2 0xf96101838d8cee 0x319403482210b69 0x1ab435485410cae) (w 0x8cc2da42218c0e 0xbb4158443980d2 0x2d642a582350666 0x195c32f858f197a))))))))) (q (q (q (q (q (q (q (q (w 0x18d412d84390ca2 0x24a43038dd10932 0x80c1f2803d06be 0x319452c87fc8a73) (w 0x195c65e85510a82 0x8841988a5d00d2 0x13442342218c0e 0xf429c88d90442)) (q (w 0xf9445f89290406 0x80c4f788a28407 0x88605589568407 0x11e42fe83b1126d) (w 0x886251822087cb 0x87a055c4a30155 0x195c3458539988a 0x14a4540899c8a83))) (q (q (w 0x292406e881c8cff 0x1a2c32d8541129a 0x183c3068c250912 0x19fc35586ad0d12) (w 0x2ac738806b10c2 0x88633484a30442 0x138426e80ed1bd9 0xa6c33fc3530946)) (q (w 0x1bbc500897d0566 0x1a4629681170de2 0x1304348816f1085 0x1ac4308a81097e) (w 0x253c48189571ce2 0x128c11082fd0156 0x1a4605582028443 0x253c468868512ad)))) (q (q (q (w 0x80c11080010d22 0x1ac54087c68443 0x16041f388868d0b 0x88434245818d4a) (w 0x2ee46c442218406 0x2d6432b85b30b6a 0xe3411046858c0e 0x39f40b988148443)) (q (w 0x3874427816f1066 0x130401e87970df2 0x1a4644584a3070e 0x884348838d1135) (w 0x61c2da42218406 0x12fc3cb86e50572 0x14a42a588470612 0x128c5ac89e10cae))) (q (q (w 0x2ac4a98607007a 0x32f432b8068871b 0x254c303854b0662 0x22fc451838d0156) (w 0x1f42034c2030442 0x333c4ae85e50772 0x61c0c4818d143e 0xa6c14c87610f1a)) (q (w 0x2a5c35184bf0c92 0x24444b184a30a52 0x2ac4a98607007a 0x8e42da4299871a) (w 0x32f432b868b0666 0x181c01e835f0532 0x22fc1c680ab12a6 0x80c11088a300d2))))) (q (q (q (q (w 0x120c2b7858680d3 0x80e0328ac88157 0x1a9a110c68b1c79 0x29f214cc6130aa2) (w 0x137a198c0ed00ae 0x884356438d94d2 0x3102110ca5d0d56 0xbb419946918e42)) (q (w 0xd660ee83588e27 0x1b8e30a86e31575 0x88239fc2971345 0x19b41ac42218a96) (w 0x30c29184b886b3 0x30e1558a6505f6 0x222017c02f179d 0x13fc6d1408988a2))) (q (q (w 0x12e6152891a88a3 0x22b2291c4f90bf5 0x19b462245fb8bbe 0x1d861ba8bac8ea7) (w 0x1a1a3cdc4a91b4d 0x19ac642437186e2 0x1eae3478cfe8d0f 0xd4a3b4c3730ed1)) (q (w 0xdcc41c435386e6 0x1f460738cf28f8f 0x10520b4cdd102d1 0x1774687441586e6) (w 0x1fe62518a4a8fc7 0x2e2241cc06b1a31 0x339c55b878d03d6 0x128c4ab891712b6)))) (q (q (q (w 0x7ae2f283b907c2 0x2b2c1c083b10809 0x24b450684991c5e 0x19dc3288c689087) (w 0x210c1f081eb1093 0x12ec4b088a711ba 0x128c3c7895a83d7 0x29545cd81ea8f1f)) (q (w 0xcbc2a589f883d7 0x84c0068dc09087 0x2aac15f8c6d01ae 0x87a436c2a50cd2) (w 0x10dc3b4488784b6 0x38bc56881c30382 0x1bbc2ab8983059e 0x2b2c4c58dc708ba))) (q (q (w 0x128c0778b3b124a 0x70601e8e6d067a 0x10de2b4853d0b0d 0x27bc0f58b9b0381) (w 0xf845498ab68383 0x234c1dc85e51092 0x128c25d8b9b14aa 0x2562456c06b07c2)) (q (w 0xec41a9894f1632 0x3cc68081b90982 0x260c4be895b059e 0x1bc43778557138e) (w 0x3bc41c8bfb14fa 0x128c03588ad067a 0xd5c16d40f3807a 0x1e3c43681b9065a)))))) (q (q (q (q (q (w 0x19a425d889b1086 0x213c424889d054a 0x12ec4468a551ce2 0xee456580f307c2) (w 0x7040798a55113a 0x384a079c06903d6 0x70635586ad0d16 0x17cc3bc41eb94ba)) (q (w 0x37a415087490bea 0xcf425182971b8e 0xa8607782c70002 0x2b2c37785bf1929) (w 0x295406388b91316 0x1a3c07782a11176 0x399c73a803d067a 0x1174714435381e6))) (q (q (w 0x39ac7178acb1b8e 0x12ec59d89251446 0xf419e82c70002 0x3cc1a98e751cce) (w 0x16fe61d82b686a7 0x25f43df8d0107d2 0x256c58e878d0f26 0xfa607784a3070e)) (q (w 0x25ac3fb85dd056d 0x17ce0798353007a 0xf8425d884912ad 0x45a2f9c5f306a6) (w 0x177447745f580ce 0x1e3e01e82b70ef3 0x23423cec49f0f39 0x12ec3c78b9b1092)))) (q (q (q (w 0x2e6c46a478f87c2 0x31ac3ae478f8f1e 0x13022c0c8070b02 0x3bc251881d07d6) (w 0x269c2c08684900f 0x201c45c88b70d1e 0x22ec06388b71c9e 0x1e3c15083e9067a)) (q (w 0xd7c25184bb0d1e 0xd4c2f9803d07c2 0xfa43bc42a181e6 0x1e4c3df85bf007a) (w 0xf4251838712b6 0xfa460388d087d3 0xa845118b9b14aa 0x12ec079835307c2))) (q (q (w 0xa86505873a81e7 0x263c2088e7712a5 0x5bc5d280dd0326 0x28cc4b88e7110ce) (w 0x8a446c81d70932 0xd4e0798963007a 0x20ac050852d00b5 0x38c07683bf02e6)) (q (w 0x39dc2cb898f09ba 0x258c00b89110946 0x5bc423830912ba 0xf40348e7110ce) (w 0x5aa02dc0f3117e 0x11d423882e505e2 0x18d470f87fd0326 0x374429e85491af6))))) (q (q (q (q (w 0x16c4a9875d0c0e 0x39c4433816f06ae 0x236424c8a3306be 0x22fc034803d0452) (w 0x1a41a9897101e6 0x38c202dc0f3117e 0x3745d240a18ad2 0x39dc24f86d1131e)) (q (w 0x75c2fa816f1056 0x17743cb895d0df2 0xf400b84a312b6 0xd4e079897112c6) (w 0x1be40b985f51055 0x1d74294899d0f2e 0xd7c1a9895302de 0x24a401e8069117e))) (q (q (w 0x8a202dc0f300b6 0x39ca034c03d01e6 0x22fc03488d900b6 0x374666405b81e6) (w 0x128c4ad8bff0f1a 0x26242368d2280d3 0x87a114cdb91a6a 0x293c2a083570186)) (q (w 0x163c33683591726 0xd4e4ae80c3854a 0x7b453b80990525 0x15dc3fe86250792) (w 0x293c3ad85490a7a 0x1264152866d06b2 0x1be45fb87dc8133 0x39e21f4c7970f1a)))) (q (q (q (w 0x15464f441180ca 0x1be44be811709ba 0x15022bbc7970f1a 0x372434a83df0b96) (w 0x2ce420287fd0092 0x14a41c08d570156 0x13642bb84bf0982 0x10dc02d80f30946)) (q (w 0x104408b45778932 0x104625f87970df2 0x57a2c0c0f30946 0x1f1c20c879f0c3a) (w 0x13041c786d70ff2 0x1604299852d07d2 0x2644ae858b0bbe 0xd7c48889630946))) (q (q (w 0x228c19888d9055e 0x211c4c780e301ba 0xf4738886702de 0x15dc079805b12e2) (w 0x23644b88e7110ce 0x350406b409981e6 0x28545f68ba918e6 0xa9406e8ce50a56)) (q (w 0x2d0c37c89d282bf 0x2cac26f85290f46 0xcc602d80f30946 0x3a40af835710cd) (w 0x26471b8a330662 0x236402d84bb0d1e 0x9c204cc0f30932 0x1d54053813f00fe))))))) (q (q (q (q (q (q (w 0x45c37a86f70dda 0x20ac23f806504ee 0x1c9439881730f12 0x228c48889630a66) (w 0xf8425188a30822 0x5bc42385570aba 0xf404c856110ce 0x64a053c0f312e2)) (q (w 0x345c0e7827d1baa 0xbec639413f949e 0x35c2958a15016a 0x4fc5f68ba9166e) (w 0x29c51983570656 0x2642b0886702de 0x236415289710976 0x26624c805b01e6))) (q (q (w 0x2d6410f86571725 0x18d412d8a4f05ca 0x2644a98dd10c0e 0x26602d80f30932) (w 0x2ea2053cc1b1145 0x5044338193027e 0x1774034895d0ac2 0x25c401e8963002e)) (q (w 0x29c02d82a501e6 0x128c4ad87970df2 0x3cc04c892911b2 0x25d406e8352802f) (w 0x128c25d84d909be 0x31dc33f83f280d3 0x50603583b90bca 0x333c0d781930185)))) (q (q (q (w 0x1a42ab814112ba 0x1bd4433897d0ee2 0x228c0538e710dde 0x24444b184bb09b2) (w 0x24a446c897100b6 0x5c4a986070132 0x284c6e5406981e6 0x1a40d28e231cbe)) (q (w 0x236402d801712a6 0x1a66e3801781e6 0x39c443389631c2d 0x3cc4b88017007a) (w 0x271c5278a668133 0x262c31a86f104b6 0x128c24c8dd10c0e 0x2644a9801700b6))) (q (q (w 0x120c005405b81e6 0x19fc7174099891a 0x1bbc4c1897d177a 0x258c03485571316) (w 0xf400b833d1222 0x3cc02d892912e2 0x18d43138a4e802f 0x6bc1d584931772)) (q (w 0x181c2c78ccf0b66 0x1a663e85c480b7 0x1bba061c12d05f5 0xddc20340f38dce) (w 0x57e1e084e48283 0x2b32138c629043d 0xcc60778ce10c92 0x36921a9c75f12b9))))) (q (q (q (q (w 0xe362b080f7071a 0x3512186c30d06c9 0x185c00543c18df2 0x10463068c6a87d3) (w 0x227223fc7e91129 0x1396442889b0bb6 0x1fa423f85e71135 0x229c2f1896088ff)) (q (w 0x179c2f6889a8aef 0x165e3608d8e8b03 0x10e445385ed0e45 0x181c2c780170006) (w 0x1a243d38bdc8b7f 0x110c1d545cb8c9e 0x165c00143f987f2 0x16fc2cbc017007a))) (q (q (w 0x1a9c29e84028b7f 0xe5c24c85cb0c6a 0x163c2df85b300b6 0x5c00184bb0aee) (w 0x333a02dc5970c0e 0x16a2cbc58f1a26 0x16e00b803d0d82 0x2f7429e812d0a4d)) (q (w 0x1cb410f865d0732 0x15541d8871f0baa 0x1cc60984df09c2 0x37407d81010f62) (w 0x75c5d285410726 0x126451984a30cda 0xd844c3439980b6 0x23741b0c0ef0032)))) (q (q (q (w 0x13021ccc03d0732 0x28044e3830908fa 0x3a470e86f11ad2 0x37842af85590946) (w 0x2634461839910d6 0x1a3c4ab896b1232 0xe6600b803d0006 0x22e223eca9b12ad)) (q (w 0x11f22afc8b70bb6 0x1b0400b80030732 0x31aa1ccc017007a 0xf9a2dfc6070a96) (w 0x15241d589d50932 0x69c2df875d0a7a 0x12ec2c78ccf0b66 0x181c02d803d06be))) (q (q (w 0x4043d843e78732 0x11c457b816b0b7f 0x27423a82e505e2 0x18d413e8e1f06ae) (w 0x12646bd8dd11466 0x2b422e5c607125a 0x1d7429485f381d2 0x24b46e8827d0442)) (q (w 0xf41af84a310d6 0xf9c4b085e10b96 0x5c001805b0732 0x884026884a8b97) (w 0x24b446e8dd104fa 0xf42e589610bc2 0xc02d839907ce 0x5c01e86c1002e)))))) (q (q (q (q (q (w 0x13600b803d05d2 0x15041ab8a2d02f9 0x263424c8e251466 0xc33681d71946) (w 0x16c00b803d06be 0xc23e804d054a 0x2f3410f4399802e 0x1b041cc43e7949e)) (q (w 0x248a1ccc017007a 0x25322e5c5e70bb6 0x172e2e589210bc2 0x28cc4f884db07cd) (w 0x263446e849901de 0x16c00b80030946 0x21621ccc399009a 0x1b041cc44db8022))) (q (q (w 0xc23e8017007a 0x5c01e86c1002e 0x326c6fb8d9a802f 0xdfa01ec2190c4e) (w 0x284c00780110016 0x14f42a4865716b2 0x5c0d28e5f154a 0x1aaa00bc05b009a)) (q (w 0x3a44c8404d8cae 0x1eec6c1405b9c3a 0x4421ccc18f1402 0x6540bf467f9322) (w 0x36720c1c1830572 0x295449c46959402 0x1b9e34486a68da3 0x14145dd80311975)))) (q (q (q (w 0x1c8e2c7839b1482 0x1cb6303859713c1 0x1cc606484b313f5 0x2b7c3aec03109ad) (w 0x3a44d94779874e 0x15245f247898222 0x163c520478f8a7a 0x1f1e06a84d08f3f)) (q (w 0x3a442780651021 0x375411e81b68fbb 0x15343fe47e98402 0x96410f47f98a7e) (w 0x1a245ea87fc900f 0x122462a481d8cb2 0xa1451986a71b16 0x19b43ad8ba5047e))) (q (q (w 0x2dfa3adcb9b03ae 0x3192442c1d70cda 0x1cc685840f0962 0x1e0431f48ad873a) (w 0x69c56f48af851a 0x18c406d48bb8b1e 0x60e18381828c63 0x2f52183c4430759)) (q (w 0x254a0a5c60d0296 0x20e449487231ba6 0x1d0c3a38a010dee 0x228c00b8939052e) (w 0x1c8c17c89708e47 0x243c393472381de 0x240e20d8e429203 0xe84007801106f1))))) (q (q (q (q (w 0x1b340e6491b874e 0x10c621883f2839b 0x153c34484b11541 0x262600b86d08d9b) (w 0x2b624c5c2971949 0x3d4487498f81de 0x6ec52d40f58d9e 0x3e45ed4991868e)) (q (w 0x2676397873281f3 0xae24d3c3ad1215 0x183c39749af947e 0x133a4e9c36d0c7e) (w 0x374a4f7c53f0962 0xa5c4f8c7431402 0x1bc450089a493f7 0x25ea02dce1d00b6))) (q (q (w 0x35da505c1110e6e 0x283614b85e30386 0x28044be89950565 0x284e08886f10dde) (w 0x181c2cb4a3f81d2 0x292e0dc87e88b2f 0x2946329866105b5 0x1d1a533c485115d)) (q (w 0x29a607b8de91856 0xd2407b8a791335 0x1284323882894ef 0x1d244be8d369053) (w 0x29e633987f50fd6 0xaf22cdc59b0ce5 0x19c4944a81833a 0x38cc4f64a979056)))) (q (q (q (w 0xd723fcc3250ff2 0x18ea1aec213042a 0x135254dc60f046a 0x2c007837d01aa) (w 0x2a86309891b0022 0x374a551c34914d1 0x63c3af87c30dca 0x2a8c4274aab852e)) (q (w 0x1cdc6e94ab7914e 0x25f44ca4abb8222 0x387407486ef1576 0x9e402e86ce932b) (w 0x264411283430e4e 0x296c0fa8d9501f2 0x86c2ef89fb1556 0x414b81c304a6))) (q (q (w 0x45a02ec18f058e 0x896184821b8b2a 0x8046ea8e8f0d51 0x153c6ac42538fd2) (w 0x153e57083f484f3 0x32f46fe86891235 0xb3432380688b2b 0x1a6198864b159a)) (q (w 0x389a198cdf110d5 0x389a4fdc9711b1e 0x25c42a2872d0aee 0x15141cc49fb93f6) (w 0x2aee1cc8d529557 0x213c561c561147d 0x2232564c2fd02ea 0x30d455b836d0e5e)))))))) (q (q (q (q (q (q (w 0x1aac307868b02ea 0x2ade2a28ac919de 0xae2564caab0fd9 0xe042fe87e507de) (w 0x151434489ef0d4e 0x2b2433943ef831e 0x21824f7c5e90fcb 0xbf40ba89ef1586)) (q (w 0x218453488d09593 0xdb419b872f13de 0x183c3458175186a 0x15145648cef0d56) (w 0x1cf437b878893df 0x29a61af82fd0572 0x1cbc4c1899b11b1 0x1e241b686ef066e))) (q (q (w 0x183c34589b3186a 0x63c5348cef0d56 0xd7c55b89ef12a6 0x37c442847898a8a) (w 0x1e2445f8ea302ea 0x25b426a478993f6 0x30d471a496d8b72 0x122418dc31b1716)) (q (w 0x1a244b6891b1337 0x1a9c19386570cb2 0x1e24303854519de 0x229c3f289568f13) (w 0x11c454d49ef9b1e 0x23a412687e493f7 0x27bc360824d911e 0x1f963c4845f0f12)))) (q (q (q (w 0x2843668225108d 0x24a40358daf10ce 0xfbc1cc85050de2 0xdfa1f7c18f0a8a) (w 0x328c532804f0166 0x1c4c46c82ef0e66 0x53c4338ba70666 0x12643f78d0b086e)) (q (w 0x177c494895d0a0a 0x151425883ef0bd6 0x1e2447888a305fa 0x183c30686a1117e) (w 0x2364548873287df 0x1efc3af895d0e46 0xbf438982b90e76 0x228c45f818f11e2))) (q (q (w 0x1b360bb882a8d43 0x219c1a0836504ee 0x1d4437886a102de 0x22fc45182fd1556) (w 0x2a414946a191e2 0xf240f6840d04ae 0x24a44ae85050726 0x122435085eb0bbe)) (q (w 0x183430783ef0ffa 0xa4e45187890bfa 0x1ac0fc826b0c7d 0x20720fcc8a31252) (w 0x1ff424981f90a0a 0xe4e2a286a70d12 0x7e4282814f132d 0x63c19983930912))))) (q (q (q (q (w 0x1c6c2a286a70d16 0x228c45f89531556 0x29e05389288727 0x12646b889fb1039) (w 0x1bc41c980a70a0a 0x254c45f88a31556 0x20721c9c5450d4e 0x24a44ae85050f4e)) (q (w 0x195c1c985eb0bbe 0x25c414986a70c9e 0x1e243f288a312a6 0x27bc46142938a8a) (w 0x1b0412688aa8727 0x1efc1a9424d8726 0xae4053873b0f4e 0xd4e451818f0612))) (q (q (w 0xe4e494806b1b5d 0x20ac1f7c0650219 0x5bc43380e902ee 0x228c3788353108e) (w 0x2574021892886a7 0x1eec555875f0bd6 0x23c43fe818f06a6 0x93445188bf12a6)) (q (w 0x17f4306864f0d12 0xa4c67786ab009a 0x2a72021c5450f12 0x1b943b985f90702) (w 0xee433987f50fe6 0x229c4b0892d049b 0x33a439689f71186 0xa4e2a28cbd0cb2)))) (q (q (q (w 0x223c475824d11c5 0x27dc14986c11156 0x32f432c8ce90e5a 0x275c700424d8a8a) (w 0xb6c1a088d906ca 0x9ac12b825910ce 0x18a4244863b02de 0xccc4b6821f1236)) (q (w 0x23c445f88a305fa 0xfcc55980a684b3 0x8e45cb838100d6 0x24a42f283b904b2) (w 0x934451897112ba 0x1964345868919d2 0x1cb46eb864f0cae 0x10c3038cbd13c2))) (q (q (w 0x29e2021c7890a8a 0x9362b080f70692 0x96619282a51801 0x2162149c5451841) (w 0x3c005801102ea 0x19fe2b0867e86a7 0x353a149c2930085 0x15bc0b546a19b1e)) (q (w 0x194439416b8136 0x1fd437c8df1022e 0x15be4538d8f0ce6 0x223c46285e90391) (w 0x330c35347238d82 0x19b42ec86570b12 0xec447581dd0c4e 0xe044718a8d0772)))))) (q (q (q (q (w 0x15143f784d50a0a 0x11dc04d88548e5b 0x13842aa85610762 0xd5c0b5473389be) (w 0x1ccc06e80e910aa 0x18342b984890c52 0x128425881370d4e 0x1cce10c85450cb2)) (q (w 0x76c080835705b1 0x34c6f887a510aa 0x1c8c399872d0196 0x1fcc3dd897d0ee6) (w 0xf9c33987ed0fd6 0x1b0444788e90bd2 0x15146ab89e50ade 0x24122b7c2930086))) (q (q (w 0x192414e81ef03d2 0xb3c2ae855706ca 0x260c69c87550596 0x1bc437786f70f76) (w 0x7be19e80ef0222 0xa0403680950159 0x2f54050817d0aaf 0x12642a284cf005e)) (q (w 0x27e417e81ee805f 0x254c451891111b2 0x15146ab83e7048a 0x1c9a0f7c8f112e2) (w 0x5644878bb5023a 0x1bd4382897d0e3a 0xd0407483930dde 0x17ac4b189110ac2)))) (q (q (q (w 0x24020acc92900d6 0x9dc1b286b50672 0x1d540b98bb51056 0x1bd437b897d0e3a) (w 0x258c48881150dde 0x20a22aec06b0bd6 0x1ac41b2897503d2 0x2ed45be87e31a66)) (q (w 0x1c843dd897d143e 0x1dd43b7876d0eae 0x1b544ae83b9151a 0x37407180ed06b2) (w 0xbf40ac88670aba 0xeb400a8035058a 0x23c412289631222 0x254c2f58381054a))) (q (q (w 0x38e451892900d6 0x1bd40c8871d03f1 0x17ac122839302b2 0x7a64a988a31252) (w 0x7a443381931491 0x124c1d186a70c9e 0x135428280e30c1a 0x8644f288470fde)) (w 0x25c42a28d5707ce 0x15bc0f782a511e2 0x71c0430526 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,66527433515093),(2,138550545686580),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,1040433780048076967),(11,16979255381),(12,47832782790709),(16,15975186632399147565061),(17,792726454290980997),(23,23112760236267284961401860134203019865046901645432),(29,59848912444900099224289344),(30,69823362217059868673933481),(31,13208337187768711176199),(32,8121024520),(33,9335169511114690330711),(38,139103456428220),(45,3468379734762661863453),(46,2576128494085657133687525750513705),(52,31435871731111196889497622),(68,130302598054029),(71,389300641935207681905832873525591345864708),(75,4422080338314117699579800034803847),(76,119860794826885),(78,131407076245678),(80,1117015316825890936),(83,1261144248528732280),(85,990910679170490527),(88,1531274456545288211),(97,75565944255605904046964895),(99,6235476935654773530676),(102,8523368653936427344068),(103,8449599696438547423365),(108,116560313417877),(109,130857387475110),(112,18790932499),(113,626472621691893205899970510935),(121,1265541735216627734),(122,8052963392049551181626759591378948),(124,11437373169107428777991),(144,389329884951174371177438964367626783047694),(145,1139536614571745481),(146,1396185707164639263),(148,972894631594926228),(155,116010960257179),(156,92919873806472),(159,626472620252912044218952966264),(160,564567459035597412695129890952),(164,139103590326429),(165,9335043411976606294217),(166,68916741666351189388239046),(172,2765564651615262592649361918800504414758215684),(175,103366958029716177836752903),(180,9335020891778640822448),(181,7637807826662893764758),(191,6247244621162532862840330510188548),(192,139102651064468),(193,8194856082979735404887902930714630),(194,162184811020387),(201,9150409306713055330424),(203,9335115471769868869828),(204,10773348923201055662084),(205,103672510285883561860571188),(222,89464347790448513903558663),(224,139102986404014),(226,108203325431501441642864647),(228,66527433515063),(229,10847144917140509089798),(230,402911604467305548626650698080924291088388),(245,139102986289309),(246,127007486189744),(247,42041865968844710393245400510965416023),(257,468400752277356561),(258,136902083149888),(261,1135012667737448512),(263,106114146697246),(264,1769972931565568044),(267,423386198426509320),(269,32988905897992),(270,1697904892972613687),(271,12483674284),(272,139103590269085),(274,292763115253374984),(276,8523427204029648134313),(280,126034501461787381667758092),(283,1139531664621707438),(291,76472380379407893694480530),(292,1396146124343336982),(294,4686017987457581506591),(295,569517707961677439213285941417),(297,626473226154712924729873080486),(300,76472970675218252400263336),(302,1107986125795221654),(312,131405532577964),(316,1139548158973976733),(321,106115355779241),(329,76473708702623681219985495),(332,1139548160047816861),(336,11400574282943886073892),(337,864790093025452084),(344,74357424264358147099312296),(347,6235476935654773530689),(360,1139529467276435661),(364,104465886920854),(368,1107989974220185750),(370,139103590383803),(371,1279072875667939357),(372,98964167204916),(373,9335115477815639122096),(379,4685864854622742921247),(380,11437553318590417379350),(383,1139546510780170408),(387,1026935627428962436),(390,11806208975237974171677),(395,118760746303684),(397,9335115465172194959549),(405,855784545857036423),(408,711638018478112855),(423,106115691282591),(425,981897982156218398),(426,13208364209916567396422),(427,105015642783903),(428,8523220018653901873302),(430,105015575683230),(432,47833118335029),(439,8449581680389965119635),(440,30225949719762040749342724),(443,125359158239381),(444,108311694327940),(445,109411205955716),(446,116008275722372),(447,124804368744580),(450,107599010100150317097787465),(454,4685864852973475381279),(456,11953868503918762827780),(460,126039851738175487900819497),(468,1026937276964864197),(469,954875284611965060),(470,1026932878649892996),(471,1026937276964839556),(480,238049166540817),(481,12027664488512367419431),(482,131407143190700),(492,963883583378350214),(493,1035941177416278150),(494,1035945575462789254),(495,1035945575865442438),(497,886396504000112933669085683750),(498,586846752337617685906125824068),(499,1139531664151920812),(500,9335119974269313196165),(503,153934379532305),(508,954878033323925636),(512,896324638145159302),(513,1076487319165960318),(520,9335092953770993459357),(521,139102919516314),(522,17614360255194815450199064448174727207),(523,11363649248705133223965),(524,15053020595190753755202),(526,112709740839044),(528,135802303979684),(529,113809252466820),(531,10920940906132697063460),(532,120406322233476),(533,139102651064516),(534,118210990170247),(536,99135754496000829826842632),(538,484582695638971730457588180224453869322289),(539,1139531116745195679),(540,8707894651362471190696),(544,126035128835749417312296977),(546,7969961830873688367239),(552,127008291610825),(557,13208337187768711651407),(559,105565196853300),(561,130568047225458517709733902),(569,126456790040604),(574,1035953267077488745),(575,1026930677478531177),(576,32039854998555396720312336),(579,119860794826887),(584,7969916788280344584325),(598,314467903544966811121101479977),(604,959367338091946117),(606,9076838540036319576233),(609,1022632168259496368033604354070),(621,65894058146376852752597022),(626,1035953269896061033),(631,999917878962077846),(634,118211393167510),(638,16711868629),(641,16711868617),(648,1112515014659842217),(649,106114952101918),(651,126035128804232467466305562),(654,1130525566757953671),(657,139102651064453),(658,28412044404934394966654998),(661,9335183005420965167254),(668,9076838540036319666348),(672,9335183040058936975532),(679,3837283095438648590344),(683,7674750854405274304647),(687,8486529193585601749044),(690,92367366332456),(695,76473708702623679541878871),(696,614083549412826601206813065336),(697,981897982156210240),(699,1035920281728655465),(704,1026913082138239049),(710,1031445275377049801),(712,15436906723),(714,1139536614571811022),(715,9335092958717722132648),(716,9076838540037124972679),(717,36574064795469738422878230),(718,7121262937408895885366),(725,990910679572709523),(727,22885113960),(735,6752224486341374673022),(739,9335165015762272690344),(741,1035953272043544681),(745,13208364209366676987945),(747,8412688192242479177875),(761,414379000178819103),(762,18791079953),(763,96768366002213),(764,11364333886019655467061),(765,13134545706772720951337),(769,32947139744644019507281964),(770,1639378441399271468),(773,125909249401001),(780,1135037413527748780),(783,314470321470415540720478142508),(784,1648378493358686254),(785,1648386740299874350),(789,131407076188334),(792,1040446426176692390),(800,99135754586077220420763656),(806,1927607717301207090),(829,16712122569),(831,572004986935042070),(833,981897982156013608),(834,1139536614034833596),(835,8523395679381877997718),(840,15975497418159247663142),(842,15385071003414905135145),(845,9076667379610442629270),(848,1026913082473914390),(855,1139532215585603648),(859,564555670532967981389502529590),(867,68915524037109542349537449),(868,1751936540138848260),(869,1396185707164516383),(870,136349978918928),(871,1787965337157812228),(872,127007821070420),(873,15384890822040441913349),(874,1823994134176776196),(875,1842008532686258180),(876,13134568226422340083780),(877,15680038727219794739205),(878,3726634162791054237737),(879,1135043454063018049),(880,3514653),(881,1139536614974521517),(882,3547445),(883,139104060408027),(885,3350797),(886,3481873),(889,3449113),(891,3514649),(892,3547417),(894,3416349),(895,4683326650489069047411050351887272877389692945),(896,262470492037476332793191841836),(897,3547421),(898,3383583),(900,1040457422433992870),(901,3514655),(902,3547423),(904,10810269458237556883522),(905,7084410015749225414812),(906,981897982156128310),(907,1139536612759666865),(910,3481897),(911,1108012515215138985),(912,3547433),(914,14499618272979467206722),(916,1819512527466643500),(917,1842030525603495980),(919,106115691372716),(920,1139529467276009619),(923,2531609),(924,3121461),(927,1387144423049437213),(928,2548009),(932,3547447),(933,138551351042169),(934,7969952817076222886035),(937,127008761110703),(940,14610298719827592028177),(941,626467483461876808017211736184),(942,8117540287062857785477),(944,32039670540121858879045636),(946,105557411479580),(948,262474119257666047147497807878),(949,1139536614974398665),(952,3481929),(953,3514697),(955,1139536612759625909),(956,8449626720235536687237),(957,14610298737421724516418),(958,1031442526463713481),(959,80273342496875),(960,9335119960524209971369),(961,1026900988382969956),(962,900800198816596040),(963,8523395679932775022793),(965,954843394345042004),(967,1139532215988371540),(968,37783433354946641343717405),(970,3514709),(972,113812943798447),(973,188022595969055),(974,15839076497),(975,1040457422299799716),(976,3514711),(978,864771401797632064),(979,1108012517094449353),(980,139103590449316),(981,9334935305786890158132),(982,1134987379439861884),(983,1139516820879220905),(984,80273342496894),(985,963850593599782998),(986,819735405523927094),(987,1035908187637710950),(989,3416421),(990,2535603289261842429467073706270749),(991,3481957),(994,31133566412661804285370376),(995,544758907139085341219582263428),(996,3449191),(997,3481959),(1000,35737819324447),(1001,269902968788186869195566759980),(1005,810728206269186100),(1006,6198817656678209740809),(1007,1139531116745236680),(1008,1860053722890649650),(1009,13208364209366677250121),(1011,1139527817203187846),(1012,8744783610621226983590),(1015,1139529467276443796),(1016,125908377215112),(1019,16711139430),(1020,76473708635065838518837368),(1021,3416445),(1022,1117012568181407864),(1023,79173293252617),(1025,3383679),(1026,562996688168656918),(1027,105015844151468),(1031,8449563658843757912233),(1033,139103724937380),(1038,626473529124141192270933729400),(1039,1031443075413639301),(1050,1135006070667681844),(1052,1261055729318944809),(1053,9076798002144061571207),(1057,1139536062198382749),(1060,1139547610292060360),(1062,1071983720276615343),(1067,129756265054383),(1078,5050889512643931194787782383173788),(1079,13208413752811003355174),(1080,20737630312),(1082,114363102265519),(1083,1040455772025577638),(1084,1040432131183337631),(1085,968374537145360519),(1086,105561505865792),(1087,120960709157065),(1088,12101519022650443767849),(1089,31133566403654604560826376),(1090,69823804974946435258982534),(1091,131404123218092),(1092,9334921796642577686697),(1097,1040455772025577641),(1104,1107989974220185766),(1110,614084758375580238029991747704),(1111,9334989356135016226985),(1117,1040457422299537541),(1118,9076770979996205637767),(1123,9076798003793396162710),(1124,5132034003921010105882719129247900),(1131,1035941177416278183),(1136,139102181236912),(1143,16710942774),(1147,38387195094807876370505757),(1148,544992733543440434),(1149,8449559153044570308740),(1150,1031423831812767891),(1153,122609909473438),(1155,7932955736241568268438),(1156,8486403092793753395252),(1157,1139529467276443844),(1158,1040432131183288470),(1159,983027757818548728225922727940),(1161,1116972980930379896),(1163,1026930674659663941),(1165,1031444175731146949),(1171,16712122589),(1179,267426484283635819374929559620),(1186,454914145604149256),(1192,13134550210374361653293),(1197,1531279404348096585),(1202,28723585128),(1204,262463237744594295481530769412),(1210,12618036868861838114889),(1211,1540282755446382614),(1212,423386198426435592),(1213,169328817659957),(1214,3383639),(1215,9335183040058936885417),(1216,886458763716739087168616841238),(1217,3383607),(1218,2547993),(1219,34088551882774),(1220,1139537713545805911),(1221,1396151622304178207),(1222,1026930674659958889),(1223,100066162040855),(1224,11437553313092724973609),(1225,3468379744109852803089),(1226,3726665689086615167007),(1228,1396149973036736534),(1229,1139540461989929149),(1230,1040437629076996246),(1231,7969952822025367224453),(1232,7969952822025367494789),(1233,1387144422915194909),(1234,1387154319325175837),(1235,626466576620073274987484086404),(1236,139104798736604),(1237,138551418126366),(1238,138546787123230),(1239,163281503690788),(1240,136350113136704),(1241,136347495432222),(1242,13245217148622695071785),(1243,1391648023146627120),(1244,274854729019115366590001463342),(1245,122060556402889),(1246,3800421139085892550678),(1247,15839125671),(1248,74357461319975881103687815),(1249,2548021),(1250,107606942200102011332534308),(1251,3416405),(1252,968378385771675798),(1253,8523368657784919367830),(1254,9076838540036319576230),(1255,1396149973036736543),(1256,972894631594926281),(1257,9334989356135016226992),(1258,981897982156251301),(1260,27917885457),(1261,169328482099236),(1262,136905774579798),(1263,16711876791),(1264,139103590645948),(1265,8191327264457543311495),(1266,139102516584605),(1267,103366241001619),(1268,117110606307475),(1269,106115624304809),(1270,1139548159443738805),(1272,1400675013006606377),(1273,8412616104406569263134),(1274,120960709206164),(1275,1035937876733272169),(1278,972890232944377992),(1279,139104932602037),(1280,3416373),(1281,139102986543292),(1282,139101979771037),(1283,154485410668594),(1284,1535763210618421277),(1285,32989040254998),(1286,4464575966839457521686),(1287,2924885),(1288,31435797993682746101760036),(1289,423386197755600918),(1290,855784546259771542),(1291,9076770979995400429718),(1292,139102986403949),(1293,1031430430090764457),(1294,8412616117600708796470),(1295,3383655),(1296,139104194699472),(1297,9187509989583680348329),(1298,1391645272152686604),(1299,1139532766012637389),(1300,1878047778421571637),(1301,1040442026653720711),(1302,139104999612573),(1303,1860038328989442086),(1304,130855844028613),(1305,139102180974761),(1306,626467483794048822777889587368),(1307,968374537145335958),(1308,106114214838408),(1309,9076770979996205965510),(1310,11437553318590417354790),(1311,423386197755600927),(1312,1031448573777617060),(1313,9076816018191838306482),(1314,136905708183753),(1315,169330361204789),(1317,8744783610621226983463),(1318,1031427681043259565),(1319,139100905971886),(1320,116011228913830),(1321,100617461989524),(1322,2040039),(1323,12581147876616525348872),(1324,129756332417199),(1325,1396149973036736550),(1326,139100905914525),(1327,4464580486932766097461),(1328,1139547607807819828),(1329,9076662876011016405140),(1330,9224412492627606724791),(1331,76472195948001451646050473),(1333,8412670170691841892436),(1334,11437553318590417379366),(1335,186923621195844),(1336,9335160511064878760114),(1337,8412616123095850721344),(1338,125909249663172),(1339,38386863152501987872251935),(1341,1135037963283595468),(1342,423386199433068552),(1343,7221260807318735326679160785797124),(1344,846776247694762153),(1345,12544240884268099321929),(1346,106115489980583),(1347,12545173129390964776996),(1348,68915413338628502156787877),(1349,1135037963283333292),(1350,12101519016052702871593),(1351,8412616116498780954676),(1353,8412616117598292582454),(1354,103366375415972),(1355,1117002668415320073),(1356,981897982156111924),(1359,106115557138606),(1360,5132036482521614609740739795910812),(1361,572004985123282975),(1362,139103590695076),(1363,15385039467770274086965),(1364,238047958835236),(1366,99517749108884),(1367,571987392802840598),(1368,69822679785503),(1370,2695176),(1372,92368641007625),(1373,76472675203010463797780521),(1374,11437445230550092947487),(1375,279253416017051656),(1376,2793753),(1377,572004985458827295),(1378,1040442027794571399),(1379,71637267500358471861739718),(1381,47834460635191),(1383,238047824592932),(1384,50583239802902),(1385,414377900465373192),(1386,9224227824150620070042),(1387,2231322579062905063612209149960214),(1389,1139532214645030940),(1390,1396146124611698710),(1391,1031448573777313925),(1393,106115086606359),(1394,9224480046622218576019),(1395,8523260544995784310824),(1396,1135024764445753439),(1397,1108007568553975958),(1398,1540340484101824594),(1399,170978085085234),(1401,972895731307806868),(1402,1108012517093875847),(1404,138546787590209),(1405,292764214899236872),(1406,10920940906132697063462),(1407,12618144960200697258015),(1408,124825649627337670324174870),(1409,1531292598621872157),(1410,954848893044170884),(1411,2040023),(1412,139100369068205),(1414,38387195193896962300755976),(1415,1531292598487629853),(1416,2150128559605231334346751075393563),(1417,22884302856),(1418,16712122581),(1419,105565935476894),(1421,117658348609669),(1423,118211795779732),(1424,1108005919353659590),(1425,972895730301067411),(1426,9150553435095270719608),(1427,1108003719927611542),(1428,1116958684661604383),(1430,109960826789897),(1431,869298644079460476),(1432,102767107283366575700852800),(1433,1026924081684324520),(1434,9076694401208206639236),(1435,74960337616136971368841336),(1436,118760746287240),(1437,2040009),(1438,869295345141858454),(1439,13208620918393929523298),(1440,31435797935126602009722888),(1441,76473708666588286795718776),(1442,10478165015064549253149),(1443,3800484190580992712726),(1444,1107986125592780823),(1445,1139531664957284500),(1446,2056441),(1447,116010624778388),(1448,9076798004892840640662),(1449,12544348975607361216585),(1450,103366240837765),(1451,1035937873579024425),(1452,139105000005820),(1453,1135023662853726292),(1454,124807187701924),(1455,124806717800596),(1456,15973556400),(1457,1067447680156934276),(1458,47189744013587044282383003897085272081),(1459,986407080079966358),(1460,100063947726902),(1461,1040432131183132807),(1462,7859218307238809895077),(1463,1031423832416747653),(1464,1108016912255041711),(1465,15973605552),(1467,126451958202433),(1468,1040435979809628310),(1469,1139540463466283172),(1470,13208332683068834390054),(1472,118760746303624),(1473,2924552),(1475,116558702747783),(1477,139101174472878),(1478,1135011022027219100),(1479,1108016365720871110),(1480,9224480048822248685746),(1481,1139536614974202029),(1482,1130533264211607716),(1483,9335115476717939490980),(1484,9335043399330544672937),(1485,2039991),(1486,16912425025),(1487,122060556402895),(1488,8412616116501197168692),(1489,9298185943824139755625),(1492,103366241173637),(1495,468418346611146760),(1496,154487558414404),(1497,50583239688200),(1498,89464348029149190027550728),(1499,9261373529272213880982),(1500,139101979844796),(1503,74961333785352945877303326),(1504,4464580466589988864008),(1507,18790735891),(1508,107598235323386772274356229),(1509,414377899123466271),(1512,108202698242201285109932073),(1513,954875284611965077),(1515,8117540287063797440645),(1516,995412079304810661),(1518,119860593524862),(1519,1396149973036711967),(1520,18791604246),(1521,959372835784401053),(1522,981901280825409620),(1523,37480722203628425615786028),(1524,1107986125795016852),(1526,103366375415956),(1527,8523395679932774531204),(1529,1139542110049312935),(1530,9298127387684947132540),(1531,18790817797),(1532,3088741),(1534,92367097438248),(1537,66527432982536),(1538,13134568226422474448964),(1540,1139516820879220900),(1541,37480722217145821701881900),(1542,129757876101316),(1543,12953042972),(1544,1071983720075550921),(1546,3991983132392807325053001755931206494487461892),(1547,12101532530700077023273),(1548,108312969494662),(1549,18791079977),(1550,74357461157846294518423702),(1551,9335165015761937146024),(1552,9335079442971306139816),(1553,76472970796820940031697064),(1554,1026940575633997924),(1555,10920940921525859852293),(1556,1040449725718405270),(1558,968378385771700374),(1559,76170185763930494244798588),(1560,10367538570177045381128),(1561,69219342056131922356371588),(1562,12953534641),(1563,74356870862035935812698271),(1564,19932323944),(1565,1603340298196131908),(1566,1396146124410372127),(1567,8043748802220925706372),(1571,981902380337037398),(1572,869298094457880751),(1573,4219251282054889266484086431613062),(1574,614085362838499057492575682680),(1575,7969961829224622252167),(1576,17613609726801645310645872814238875652),(1577,89464348038150891455676424),(1579,121509256437845),(1580,1040453574143418569),(1581,571987391796207624),(1584,1067479017848799284),(1585,8523368657784785150088),(1586,1117012568382709880),(1587,68916741670855888258367620),(1591,2040021),(1592,139104999669933),(1593,1139548157161939118),(1594,609133602681357536392912289938),(1595,1540287703248609299),(1596,8412697195593711812805),(1597,564566552341255224669725327508),(1599,9335079441322038698152),(1600,139101979713693),(1601,28253011976),(1603,153936527015943),(1605,959376134184804486),(1606,1031442526463664276),(1607,7969930301278451204229),(1608,972891882211819653),(1609,1400686560898859058),(1611,7969952822025031950483),(1612,1396198901773951014),(1613,127005338443912),(1614,2941209),(1616,963857187447693335),(1617,1040435979809603750),(1619,1396161518579933215),(1620,1067478469435760772),(1621,1387137825308483613),(1622,12101960372664677203976),(1623,1765480330611507246),(1624,72241804197143180798927044),(1625,9076653868811560542377),(1626,139104060407869),(1627,1035950524204638342),(1628,139104999956668),(1630,139105000005852),(1631,139103590645979),(1632,125908041703600),(1634,139102986404013),(1635,31435797993673398306619428),(1636,990912328840544404),(1637,125909249466541),(1639,129757876101284),(1640,9076770979996407218326),(1641,1531279404817883209),(1642,1135026966690889852),(1644,37480722203628425615786021),(1645,56826646987983072070380302455825514500),(1646,272378244514564324466885181462),(1647,139104932896988),(1649,9076622340864584360083),(1652,1031445275242807497),(1653,69520245214845237038596230),(1654,16711852215),(1655,139104060350652),(1656,15839338672),(1658,1031423832416821381),(1659,108202919607636519910301769),(1660,107606942218118060183298116),(1661,999920078052516041),(1662,990910679707410633),(1664,1540278906820018231),(1665,9150611947252722769961),(1666,3088695),(1667,2531350),(1668,1031448572972146821),(1669,990910679573217413),(1670,50583239688214),(1672,8191327264457945694343),(1674,153936527171606),(1676,153937466810376),(1678,1387177408398270493),(1679,187470759501874),(1680,129756332302505),(1683,9076667382909313130665),(1684,8117540287063193264261),(1685,122060556394697),(1686,169337474687026),(1687,11364333897564526387250),(1688,74357461301979076927676551),(1692,1860038328989499447),(1693,76473671809139382561579140),(1694,1139541011276013700),(1695,69521204585161854402232454),(1697,4685864854622742945823),(1698,153936527015953),(1699,18858582120),(1700,1139528917520589001),(1701,4464580495730872451108),(1702,1387177408264028189),(1703,8121024534),(1704,8523368657784919343254),(1706,1067452079008948356),(1707,139102986346669),(1709,31133566520765789206003734),(1710,972891332455989384),(1711,1040450275608436869),(1712,8449581680390569533588),(1713,206716306792489),(1714,106114214838436),(1715,16711868599),(1717,3514376),(1718,815248301188522150),(1719,76473782453540939986329746),(1720,122060556378313),(1721,1139536614974136489),(1722,107598235323386772274618404),(1724,8449626715836416032917),(1725,1062975419631083653),(1726,66527366029334),(1727,792728653515522181),(1728,18790817809),(1730,10134429800),(1731,129757808558254),(1732,954875284611965093),(1733,16980222128),(1734,1540282755446358035),(1735,1026913082473914473),(1736,12618036865013211799574),(1737,255046176679795867854066466838),(1738,1396163716931960851),(1739,981897982155661433),(1740,564567156693471053444235296900),(1743,792726454291169289),(1744,999917878961578119),(1748,2576128491667288936085707345477676),(1749,169328817692725),(1750,1022438075987951764),(1751,153937466613768),(1752,8486529194685113376822),(1753,1031441426817818788),(1755,1652857348336697348),(1756,1071983720276615337),(1757,8412679160296561352741),(1758,8707899145068238733486),(1759,130855843766437),(1761,262470492295739760873408970758),(1762,136905774579814),(1765,1139547059999326328),(1766,999917878961954963),(1767,1139536613766340777),(1768,139103590490288),(1769,1387164214124494889),(1770,96768366002309),(1771,139104060407987),(1772,900806791724982325),(1773,900819993113116744),(1775,549710667369995835210221011076),(1777,864795044384989340),(1778,1040455773166313607),(1779,56831393532348856878730955387725955094),(1780,1396163717401862197),(1781,1540300897388216351),(1783,1697907642758242340),(1784,66527433515039),(1789,89464348029142593159110664),(1790,139103590645956),(1791,1135026966892191868),(1792,11437445230550093045801),(1793,3800308532600386011144),(1794,93696436993080272397582358),(1795,119860794826878),(1796,1035947774888738918),(1797,12952256540),(1802,13134550211474074664996),(1804,1040457421158785193),(1805,122060556402769),(1806,18791194655),(1807,12483698857),(1808,106115086336030),(1809,1031427681043259561),(1810,110512261349521),(1811,869264005436080215),(1813,1108012517094187174),(1814,11364333886018044010549),(1820,9150337241971252297848),(1821,93997893635188841955999766),(1824,995412079304810628),(1826,135805055565988),(1827,9113723013288842141860),(1828,846776247426293908),(1829,69218825511269061470003365),(1830,7261716711681375559422779744510025),(1832,1116998269227999352),(1833,136347831435329),(1834,32988905898006),(1835,136352327770232),(1836,9297983259302731743356),(1837,12544240888116390019109),(1838,572007736050098207),(1839,139103590645924),(1840,414379000178819127),(1841,136352394838044),(1842,9150454324015550668885),(1843,16711139400),(1844,129756131041456),(1848,69824827531295),(1852,136350113136656),(1855,609136019684333936175377432744),(1856,76473081517828225436713129),(1857,7121253930209641144372),(1860,76473081517828225436754088),(1861,1139536613296578748),(1862,20736819208),(1864,76473265985276658643869864),(1866,1139542112867983549),(1867,127007083331759),(1869,139103590490305),(1873,8412526037911579992116),(1874,5131974576753941799110387325239336),(1880,136352394838046),(1883,981897982156275784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756114 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219c0f4c0e90cfd 0x40443c83dc83f3 0x26c6b8816b08ee 0x13640fc80a106ae) (w 0xa4c0f782a512e2 0x8644f281370942 0x18343fe86290912 0x38c25886590d4e)) (q (w 0x15146ab856f07ce 0xe2c2d4409b8086 0x564071c5eb0322 0xbc6b841019252) (w 0x402017c5450a0a 0x406074867f0c8e 0x4de1ab819305b1 0x29c37887bb0201))) (q (q (w 0x183404b40a79146 0x12c4140806d0d4e 0x1264017817d0cb2 0x76c09b8867014e) (w 0x26c06580d31226 0xf9c122897103de 0x15bc4a988f1108e 0x15146ab89e50526)) (q (w 0x122452c406d8086 0x25e32c84d51236 0xf9c04b82bb0b69 0x32f44f086570d12) (w 0x15146ab806d0c0e 0x2e2c0e040438086 0x25e242840c80db 0x35cc70f8857043d)))) (q (q (q (w 0x26e30386570d16 0x29e23e8e971319 0x1514036828d1c4e 0x4de24488748203) (w 0x5662a286891a5d 0xd4c30684930c75 0x1a9a0acc28d02b2 0x5ae2a286890fd2)) (q (w 0xd4c3068d2d19dd 0x1b940ac826102d6 0x93414b86730fea 0x5662a2806d051a) (w 0x5660ac824d0a25 0x1b1a0b5cdf11c41 0x5aa0c9c213051a 0x1514036819302b2))) (q (q (w 0x84c01e85ca82b3 0x189c5518862807b 0x176c01e8b6102ea 0x282a01ec28d09b2) (w 0x1a24355816b85fa 0x151401e8c2501de 0x157a01ec28d1b16 0x1ada0e0cba11d2e)) (q (w 0x70401e8db10b7a 0x1b4146819302b2 0xf602181010a8a 0xdec126871f0b95) (w 0x1c54007835316c2 0x183413280cb01a6 0x31245a5864f0d12 0xc944f68cef13d6))))) (q (q (q (q (w 0x1514036828d007a 0x1b409b80430202 0xf6021828d0a8a 0x26ca080c56114ed) (w 0x236445f835f1546 0x25c42a2806d0326 0x56409b87f882b3 0x10c146803d00da)) (q (w 0x52c5ee403d8a8a 0x5660338dae826f 0x20ba0e0c5690661 0x49c0bb886b02b2) (w 0x70429382f10666 0x12c435386ab0c1e 0x1fd437c85450d12 0x387c6c541278ce6))) (q (q (w 0x56630686a70d16 0x24b44c6812717ba 0xbf451f41278a8a 0x1a2421b86ab10d6) (w 0x155446181370a8a 0x49c28284991ae2 0x32c6cc41278a8a 0x45a09bc1310012)) (q (w 0xeb426a82bb1b3e 0x72446e84b9039e 0x107c34484b10d56 0x1fd437c827d0a8a) (w 0x2f720e0c98d0ce6 0xf9c13e81c11b16 0xcc20e0c5451aae 0x362c5ee80a7086e)))) (q (q (q (w 0x9f40e085050932 0x49c2a28d5707ce 0x1fd4372897a814f 0x19b438f41278ce6) (w 0x15a456188548383 0x7be34486ab05fa 0x149c17881470665 0x1a9c355860f03de)) (q (w 0x22ac2a286890962 0x7bc0ac857283df 0x2c3401d41ef8a8a 0x7fc0248055008a) (w 0x135406582bb0f4a 0x231425c81cf075a 0x238c2f380e9049a 0xcac3d2403b91d2))) (q (q (w 0x72446284b906ae 0x21542b485270256 0x1a2425886ab0076 0x355c1f3827d083e) (w 0x23a447185e70a8a 0xec6c585728077 0x7bc6ab83e704fa 0x38940be403b8a8a)) (q (w 0x362c1308573086e 0xec282849916c2 0x27946ab83e704fa 0x151405386c103de) (w 0x5cc2fa882e8077 0x1fd437c8df110d6 0x29e496898d0ce6 0x4ae1f3827d10e9)))))) (q (q (q (q (q (w 0x8dc0f7ca5d02f9 0x11c45b0827d051e 0x7e62828d710156 0x269a053c545014e) (w 0x206a122c5451a16 0x37c442a81730bea 0x179c33987f50df2 0x4aa149c8e911c6)) (q (w 0x1b04149412b9aae 0xec0fc803b014e 0x15f43ef403b8a8a 0x282053c4d90aea) (w 0x29e2a280a702b2 0x34e44ae81c111b1 0x25e437783b10772 0x5dc41580671b5e))) (q (q (w 0x3a402d884703d6 0xcca02dc5610682 0x1a9c35582f10c1e 0x151434484b10a4e) (w 0x124c4648cee82b3 0x15140ac87fd0c1a 0x29c02d886702de 0x24a44788545117e)) (q (w 0xee466e40a792e2 0x189c4ae858b0bba 0x1f7c2bd863d0c36 0x254c433857501d2) (w 0xf9c13e84d91252 0xf401d80a71aae 0x5662aa80430a8a 0x9f40ac8d8b0141)))) (q (q (q (w 0xec0538d5707ce 0x5660218545007a 0x1a2425881370a4d 0x8644f28d8b0ffa) (w 0x15146ab83e704fa 0x3bc19e8abe826f 0x19c0dc81cf11b2 0x58c0b2882b04d2)) (q (w 0xf9c13e892902e6 0xf043e741c19aae 0x177467b882b01de 0x25740b988d90b16) (w 0x70430d8627027e 0x1a2425885270d56 0x15146ab83e71252 0x4fc6c587fc827f))) (q (q (w 0xf9c13e8159026e 0x15144b880a71aae 0x10c01d88f112a6 0x1d462540a7807a) (w 0x3540be800d051e 0x4de0a784991bc6 0xf9c065802f1225 0x13440a7808b026e)) (q (w 0x18343fe80a10962 0x20744568a330d4e 0x141424c8b431ae2 0xf401d8545014e) (w 0x1ac41aa402f8086 0x29e2ee83b912ea 0x18943ad8aed01b5 0x236472680a712ba))))) (q (q (q (q (w 0x287c4d282b3052e 0x1bc43778a0112fa 0x211c41583090bea 0x16c433816f02e6) (w 0x254c2a288bf12e2 0xec494802f11e2 0x2c0202dc043007a 0x4544bc86ef0d62)) (q (w 0x1514095805a814f 0x16e01784890086 0x2d8413e828f03dd 0x2d0c6b880ab08e2) (w 0xec017805b0a0a 0xbe2a28043007a 0xee65e809b0b29 0xbe0218545005e))) (q (q (w 0x144201ec0ef00d1 0x70c01e4043864a 0x70c1dc803c80b7 0x26e2828cfa80d3) (w 0x161a055c0b301a9 0x37a2095c505091a 0x1bbc6d7413795de 0x1ac4271413f9a72)) (q (w 0x1d143e583b90fc6 0x8920acc7470f42 0x196412241c1831e 0x7e667786ab0c1a) (w 0x151448d8aa1032d 0xa64007837c832f 0x242c39880cf0cb2 0x65e2a2891b032e)))) (q (q (q (w 0x2172017cc6f005d 0xa4e126822582ea 0x5c0178df11271 0xa6600b802f044a) (w 0x247449c89310bce 0xa4a15dc02f002e 0x1b0449e4293802e 0xaec198c8e50657)) (q (w 0xaee01780171272 0x1a41a9ca551265 0x24c401780170bd6 0x158409f4393912e) (w 0xeb66ab83e6827f 0xf0631286270f1e 0x5c15d83931239 0x15844ca4393805e))) (q (q (w 0xbc49e817510ba 0x277c63f88b3002e 0xe4c4668931112e 0xf7600b802f0576) (w 0x217210bc561042d 0x24f41dc821702de 0x225c03581c1107e 0x24c448e83dd11ca)) (q (w 0x24ca1eec017005e 0xaec33883dd1312 0x29a1eec017005e 0xee4527825d01ba) (w 0x24f452a893310da 0x1ac1ee88b31086 0x17ac1c988cd0cd2 0xbc498891d112e))))))) (q (q (q (q (q (q (w 0x94a053c2bb002e 0x94e14686770c9e 0x94c472815905f1 0xabc4988d930372) (w 0x5c5cd88cd052e 0x3bc49e8353005e 0x5c0178b9b119a 0x15409c882284a7)) (q (w 0x2b5c35889791326 0x239419e82cb0c96 0xf40ac81b913fe 0x2e6c466893d01de) (w 0x295449983b90bba 0x94c459802f002e 0x29c00b802f1262 0x5c017891d0576))) (q (q (w 0x1a62f28068814f 0x89209cc8491271 0x225c48e85ed1be2 0xbc49c802f002e) (w 0xbc49c8331002e 0xbfc4934159802e 0x18fc31a825b149e 0x337c342878f0912)) (q (w 0x5c0ac80a70c0e 0x1b9c5f24159805e 0x362c31f84890f1e 0x5c129c607051a) (w 0xcc40178159014e 0x29c09c802f002e 0x172053c02f002e 0x5c1af8897126a)))) (q (q (q (w 0x171c33b405d805e 0x17a4149893c8273 0xbc00b88971262 0x24cc02e88b282b3) (w 0x56449c86d10272 0xbc00b893d1262 0x4e60bd882280bb 0x2e6c49c85e90531)) (q (w 0x225c498805d119a 0x29c74d802f002e 0x17600b802f0662 0x1740accb3b1271) (w 0x17600b802f014e 0x21ba149c32b02b1 0x19cc3f58a1f1496 0x24c42ed828d055e))) (q (q (w 0x217412688cc8533 0x22cc192817513a6 0x126449885db0532 0xa345b0861b19e2) (w 0x17449e86c111ca 0x93600b802f014e 0x23340ba8aa310b9 0x189c4598b8b0f02)) (q (w 0x2d8412689330782 0x1b04472828d19e2 0x29c00b802f127a 0xbc00b815900ba) (w 0xa4c4724159814e 0x29c02e815904a6 0x3a42017c017005e 0x181c65e89e10cae))))) (q (q (q (q (w 0x29e140821e80bb 0x5661b9837509b9 0x3d2126c1df1945 0x2562078c90f01e2) (w 0x32ba07ac5f10fc6 0x1f8c5be872504a2 0x3ec2df40f581ea 0x23ac2ed88e881f7)) (q (w 0x25842f0892c84a3 0x22e42f088b08527 0xaee107888e8533 0x52e28285450295) (w 0x2e5a1b9c02d0361 0x12420243758702 0xd9c6594393881e 0xf0633086531716))) (q (q (w 0xea1eec4ab1b19 0xd3456a403b8a8a 0x86610c83ac886f 0x13760eb866d1141) (w 0xe2c03e805f0da5 0xf342ea405f832a 0x144e008837a8a23 0xe1c663864b1421)) (q (w 0x1dfa2aec18f0bd6 0x15be007800b0022 0x13b22bdc0dd120d 0x30ea2dfc4af09f2) (w 0x209c03383871706 0x2dc431d45c782f6 0xb446eb827f0cff 0x15141228ca900da)))) (q (q (q (w 0x12bc27c85230856 0x19bc2c985c7126a 0x3a5474042d1924a 0x178444f89591b72) (w 0x249425d80410bda 0x151401d805c8b8f 0xb422e3c5c7126a 0x19c2e3894f0bce)) (q (w 0xb46492817b104e 0x375c5c5836b0cfd 0x159c2b7860d0d5a 0x171e337856b0af2) (w 0x1dfc2b783c71921 0x161c6e6853d0a92 0x126427f85c713c6 0x1b044b388ed05a2))) (q (q (w 0xb466b389630d7a 0x2e3a2b7c3871875 0xb444b545c78c4a 0x12fa168c8d51286) (w 0x6ec6284685948e 0x20e21f80828d6f 0x17442e7805303c1 0xacc39c869c83c3)) (q (w 0x379a21fc3130a6a 0x128c37b87950f42 0x1b4668f8b0e8d8f 0x2ec17881470261) (w 0x12643ef46d382c2 0x1c7e29e89ba8dcf 0x24da391c6e71271 0xe1c2ee858b0bfa)))))) (q (q (q (q (q (w 0xec44a986a712ba 0x231c2778cbd0cd6 0x104c38f81611252 0x1a243918017128e) (w 0x19f429e858708f2 0x19c2f380408e47 0x87a393c91f127e 0x13bc33588d704d2)) (q (w 0x2092396c425118e 0x18b439687318e4e 0x58c38f8cbd0c66 0xbc096816102ca) (w 0x8fc2c381730e46 0x1a2429e86a70d56 0x126465e8726825b 0x1a240968413104a))) (q (q (w 0x161c0b98723005e 0x39c6a7412d8a7a 0x13bc00683da82c3 0x1aac17886d30262) (w 0x596360894a82c7 0x51c355472391ce 0x51e29e86890826 0x5f40a380170e61)) (q (w 0x1a2465e871f025a 0x1c9e29e8587093e 0x1ab41a6863306d9 0x2ec36981090262) (w 0x58c33588c71076 0x1a2421284b50826 0x14f40bc812d0b0e 0x179c1c38bae82c7)))) (q (q (q (w 0x209449f891f00ce 0x32f424f872702c6 0x14f42c384790d12 0x5f2319c71f002e) (w 0x14f42c3849f02c6 0x251a096c147025a 0x18cc00b812d0cfa 0x51e29e85870932)) (q (w 0x1b9c0b1c02f125d 0x4b40a3853d0b0e 0x51e01788e6825b 0x14f42c384990259) (w 0x1aac1948330825b 0x29aa194c6890a7a 0x5940a34331997a 0xca401784f904f2))) (q (q (w 0x32a213cc12d0d12 0x2405a84d5197a 0x1aac17886a70262 0x4c665e893e816b) (w 0x5d405a43298bce 0x149c178823f0666 0x141425886ab0d4e 0x4b429e8689125e)) (q (w 0x59205ac02f04f2 0x2d44f68147005e 0x4e205ac53d0d12 0xcac472804100ce) (w 0x13fc27c8331123a 0x4b429e8689016a 0x2a3c67c88b6816b 0x51e65e85ca8273))))) (q (q (q (q (w 0x596033817b102d 0xb8a13cc8b10082 0x1a246b7405380a6 0x1cbc60e821e85e3) (w 0xcac1938cc48657 0x4bc06084f707b6 0x5e4178800d0176 0x104c29e842502ea)) (q (w 0x4b427f84b50cde 0xc9c35640bb8ace 0x22cc00b88b48183 0x2e2c65e8192825f) (w 0x1a2429e89ed0d56 0x81c037810a85e3 0x73c50a82db055a 0x1aac1b3836b1716))) (q (q (w 0x43414a8a068217 0x26740ee80dd05b6 0xcc62f180408657 0x2264032832b1282) (w 0x27b445a8825128e 0x5d40858b9b02f6 0xd9c19382fd0176 0x1a2429e86ab1716)) (q (w 0x194198410b805e 0x20944a388991282 0x42c33682f1005e 0x42e0bd80bb1736) (w 0x4c2178c3290081 0xbf408b86f1154e 0x251c63786ab125e 0x209448f806705e2)))) (q (q (q (w 0x2ec29e89ed116a 0x247205dc17b0d12 0x2ea098c82300ce 0x10205dc10b005e) (w 0x181c4cd410b8bd2 0x64c03642f196b2 0xdb20c9c5450f5e 0x373412343298506)) (q (w 0x15142bc892f0657 0x1ddc4218c2118fe 0x30e40fa4331805e 0x22cc032818f0bd2) (w 0x208c44b89391262 0x33bc6148ca88667 0x6e40f183330856 0x1a6c16f8213064e))) (q (q (w 0xcc43378b0701fe 0xcce156800d0012 0x3740dc8b3d00d9 0x1bc438d810d03ea) (w 0x251c26ac5e90732 0x36ec2a28c6f00ca 0x24bc44c8825127e 0xcc40178333116a)) (q (w 0xf1c276433382f6 0x3742f48d4e89ef 0x1b4e2f48c388c67 0x196c1b38c710e5d) (w 0x7d40dc82df05b2 0x24e42f486330da6 0x19bc5838065031e 0x208c44b89311166)))))))) (q (q (q (q (q (q (q (w 0x5ec198802f125e 0x148c06a87ee8c67 0x1352369c4af09f2 0x24fc4a38dbb00ca) (w 0x1b4c45a8899104a 0x18cc2a28c6f02f2 0xcc4017817b0666 0x2e5c19383728667)) (q (w 0xe5c30984530d5a 0x33f45f24327891a 0xbc2193c4ff064e 0x15ac1e384ed0cb2) (w 0x2ec27f83270f1e 0x1ac02042f18cde 0x24741b9c5ed064f 0x24e2178c89705e2))) (q (q (w 0xcc449782f1160e 0x2092178c333005e 0x172198c06502f6 0xbc619982f10a8a) (w 0x64c17843338076 0x299c1d441938666 0xcce05d8bb917ca 0x101c4f180730845)) (q (w 0x15ac6e68483078e 0x4c453580408753 0xea43c78b9889ab 0x5ec19984d509fe) (w 0x94e1298b071272 0x434199c0551471 0xa54159873d0dee 0x73c50a82db01ba)))) (q (q (q (w 0x94c17e83671716 0x1a6a129c66f1166 0xa94444824701fe 0x19bc0bc82530753) (w 0xbc1788193125e 0x94e33783a88327 0xb74062834d0269 0x19bc15684b701fe)) (q (w 0xdec1f486ac85e3 0x13d427884f30af2 0x160c5cc43a989fe 0x2c9c46b856b09e2) (w 0xea633780bb0752 0xea432c87810d51 0xb7434d82df06ce 0xbc4337887b121a))) (q (q (w 0xea605d817902ea 0xfa61b38a151715 0xfa465c8b510d55 0x19bc1d4865b0cc2) (w 0xaac16983288753 0xdb417d828285a7 0xb5411e820085f7 0x1aa417d872f06d2)) (q (w 0x2ec0ba81790266 0x8c121413385a6 0x1a7c276837b033e 0x1b432c85790b06) (w 0xdb41a8872f05aa 0x19bc099868b0506 0x5d40bc82f1020e 0x9a2011c3a90176))))) (q (q (q (q (w 0xdec005846f08da 0x15242bc858309da 0x1194223800a8267 0x205a0cfc4ed0b0e) (w 0x23e4458424391f2 0x90e54b824300ce 0x67c2b5860d0015 0x1e42bf8404833f)) (q (w 0xde41bd820709da 0x244a0cfc133033e 0x51e4498dd5028e 0xacc2fe8c610271) (w 0xb4e1c38c048273 0x28044e387bb0271 0x51c121810f0de2 0x375c0cf84ff09ce))) (q (q (w 0xa5432d865f0266 0x2e2c1e081cf05b6 0x8c17e836706d6 0xbc41d480dd020e) (w 0x5d40bd825301b2 0x12ec05d868f02f2 0x8e583866f0326 0x22ba087c46d0c75)) (q (w 0x4ce3c086ad0b0a 0x1bc450085f70571 0xfa40e780dd0222 0x4cc17e836b1716) (w 0x5c01187af116a 0x42c4a340238326 0x31fc412867900ca 0x1ddc0bd8c1f127e)))) (q (q (q (w 0x5c0118899064a 0x165c745410b8326 0x17a448f8941127e 0x1fcc3398d630bc6) (w 0x4ce00b88990dee 0x251c0998331022d 0x42c01188991736 0x1b2085c193002e)) (q (w 0x1a5445f413386a2 0x185411e89531812 0x13fc27b41398bfa 0x61c54341478ad6) (w 0x254c3bb85b9117e 0x19640a38929070e 0xe0409c86a90cae 0x4cc2948dcb1766))) (q (q (w 0x45c3788a01138e 0x42c3378193160e 0x1941a88b8b0e5e 0x1c0413781bc8267) (w 0xc0449483831b86 0x129c25282b3028e 0x32ac25f864b0942 0x1bd450089c70e3a)) (q (w 0x115408b8bb30de2 0x14a42a58dcb108e 0x17e209cc0651222 0x2a1416d419f8702) (w 0x1aac1b6865b046e 0x254c0cf8a28837b 0x42c58381930732 0x19408b86f11402)))))) (q (q (q (q (q (w 0x67c19288be833f 0x2c1c33781bd05fa 0xdb20cfc1330216 0xc943bb82591612) (w 0xb440cf8139117e 0x8c1638193002e 0x2c1c41581330cde 0x8c451817b0216)) (q (w 0x1ab2099c10b160e 0x2b1c0b4813986d6 0x24a463283cd09fe 0x254c2ef85eb12ba) (w 0xdf20cfc8a300ba 0x51c4f18dcd1922 0x19bc27f8483078e 0x1ddc51a41bd8ad6))) (q (q (w 0x6f449485e512ba 0x64c25d819f1b96 0x8c45181330176 0x24a4681810b160e) (w 0x4cc0cf8dcb037a 0x64c25d80bb1146 0x4ce0858b070046 0xcaa0cfc5af0989)) (q (w 0x8c0c984bb18fe 0x37bc33942378216 0x67e0cf8a8f031e 0x67c121c3271241) (w 0x9662d78cd284a7 0x11fc12988951136 0x8c0c9856b046e 0x152c29481330216)))) (q (q (q (w 0x44123819e846f 0x152c11b8683184a 0x12ec05d85290a92 0x8c099847f0326) (w 0x1fb41cc8278833f 0x4cc23f819f1846 0x4cc23f86730046 0x4cc23f82430046)) (q (w 0x17f436c42378046 0x271c3dd86ad0982 0x297c3f682fd0487 0x226c1c382478ce6) (w 0x8dc23f888b112a 0x67c61181330326 0x2cb444a419f8046 0x27da11bc0411572))) (q (q (w 0x5ec11b42539d12 0x12ec0cf8253046f 0x8e0c981330046 0x2c1bc8c3f062d) (w 0x4ce27f800f0022 0x152430681391b15 0x2ec0de81330273 0x24fa011c10b0046)) (q (w 0x2ee44c89470bd2 0x42e623801717c9 0xf6a0c9c65d09d9 0x10aa0cfc465001e) (w 0x159c096425386f2 0x9be2b68108825b 0xde413cc4ff062d 0xbc627f812d187e))))) (q (q (q (q (w 0x3c2b58da10819 0x4b461f82f1090e 0x1144fe42f189fe 0x2eda17dc3cf09fe) (w 0xca635383018c9e 0x15241e782fb0c1a 0xbc6178841d09fe 0x42217dc0110016)) (q (w 0x3fc1bc432b800e 0x150c2674331820e 0x2b7a1d4c91b06cf 0x27d21e0c1af16be) (w 0x198427640d181a2 0xdf427643e98caa 0xcf43d8444786f6 0x121e36087b088df))) (q (q (w 0x135646780171199 0x2d2273c00311cd 0xaac61a40b58ad2 0x364428a80f489ef) (w 0x1eec4be8a1f070a 0x153c37886ef08b2 0x162c2de8979022a 0x36f207ac3b90bba)) (q (w 0x4da221c41b0886 0x2a7c7244137852e 0x1574323895a88b3 0x153e01788b48a2b) (w 0xfb22b4c6c10f49 0x16e21f6c45b076a 0x178c339445b8c26 0x170c1e185c08b2f)))) (q (q (q (w 0x3462a380d08787 0x13b22fbca190b49 0x133a309c6670a02 0x151c267461589f2) (w 0x142628484ce8c67 0x20ea34ac56b1075 0xbc4b746d38ace 0x1b4618986d08dcf)) (q (w 0x1c7e00b84a312e6 0x25c433e85071279 0x171e1e985c68e4f 0x275420184851b7d) (w 0x103c24e882e8e5b 0x361a398c05500ca 0x8ce1098233047a 0x3712399c0691259))) (q (q (w 0x2b7239cc9dd00d2 0xd43ae47458386 0x35841cd88fa8eaf 0x3f408187b08eb7) (w 0x1d7e017894a8ebb 0x1db634d82ab043d 0x1dd64ed80e71a0d 0x3744a5866f0d35)) (q (w 0xcd417781111c3a 0x4ec157872f06da 0x24b234dc28d0046 0x5ec4178cf10bea) (w 0x21ac146869b047a 0xc4c15c873d0dee 0x1a6e0c3802312e6 0x21ac34d877511b9))))))) (q (q (q (q (q (q (w 0x114084469b830e 0x101c3ae80b30cde 0x2f7470384f5028e 0x12bc4e8853b187e) (w 0x3794453477789f6 0x24b414985ed0b1e 0x246c1b38bdc8eff 0xd9e257856b0ace)) (q (w 0x1dfc45381a70f61 0x1dda3bfc92d0bda 0x32341cd858d0062 0x15144f04777927a) (w 0xc9a3c0c8f5173a 0x69406588a70efe 0x1c9c3bb892d127a 0x237414981268f13))) (q (q (w 0x25cc6e68bef0626 0x151442580d50156 0x132446183670a8e 0x342448dde824f) (w 0x5e4264c0d50156 0x49c27c83670b0e 0x13223c0c0310f02 0x13e41b38587029e)) (q (w 0x1e240188781024e 0x49e3bb8727127a 0x246a264c87113b5 0x2fbc279851908d6) (w 0x246a235c66b095e 0x2f4331851b0b8e 0xa4c3bf866b08d6 0x2f62d88035095e)))) (q (q (q (w 0x11ae0d2806b114d 0x61c3ba88c31806 0x1d74435833111ba 0x134405e80dd006a) (w 0x1ddc496812709a6 0x146e49e8727095e 0x16c6236847109dd 0x34741f9846b1185)) (q (w 0x1fd43f986e50ee6 0x19bc1d888dd0ce6 0x2bac277884b12e6 0x146c1b385470fde) (w 0x134c2688381017a 0x24b4093893d095e 0x314a05ec7270eee 0x13e405e412780d6))) (q (q (w 0xc457940bd927a 0x19ac1e98a3a8063 0x11ae06e86a086cf 0x3442018c4f90061) (w 0x32c5ee87b10ad6 0x133c26985430a76 0x13e42578031036a 0x237403588828063)) (q (w 0xf3c4b0866f125a 0x146e2778bef09e2 0x27544e883271259 0x1ec428d856b0ace) (w 0x255c25781870196 0xe0427c8d8f114e 0x11ac0188035036a 0x6d649e80bd0e4e))))) (q (q (q (q (w 0x319c29d84f513a9 0xd40da84d10252 0x1c9c23584f90062 0xc605e893d095e) (w 0x319a094c58b1a95 0x186467841b5806a 0x258423e812888d7 0x146e4ab81870253)) (q (w 0x11c420681fb01b5 0x275428d8c5908ce 0xe54268853b187e 0xd41c084af036a) (w 0x243446e41b589f2 0x322c05b88c30eea 0x19ac27983d70f62 0x132c01a84af030e))) (q (q (w 0x61c094886b036a 0x2f4018838112ae 0x255a05bc93d0e4e 0x15b45f741298252) (w 0xe040c380b70252 0xc40da84cb006a 0x2de49e8727017a 0x11f410386310819)) (q (w 0x13c0228d4f131a 0x37405987b100a2 0xd40da84cb016e 0xc405e8727127a) (w 0x14640598dac816f 0x7ec5ee87b10a22 0x12142478027008a 0xf3462c84050816)))) (q (q (q (w 0x11f427d866b1852 0x18ac6df4129931a 0x325c0db41b58426 0xc5c1e683fd036a) (w 0x12bc013806f0f62 0x2f401880b71672 0x19c02041b5927a 0x1b0c47a817b105e)) (q (w 0x2dc09481b5125a 0x24f439380bd0062 0xc421589728063 0x23d2018c93d016e) (w 0x13e401840b7973a 0x7543d84031927a 0x349c16d80bd93d2 0xccc6014129854a))) (q (q (w 0x1374094847d05ae 0x6940ce81a30e5e 0x3614393412981ba 0x6de282836e836b) (w 0x93454f89e90f61 0x6bc2c7872f0ea6 0x6d46c785770356 0x24f439382a50252)) (q (w 0x163c44288a68253 0x6dc49682930bda 0x21da0dac7b10166 0x28e42bb41b78b1e) (w 0x13c0228051036e 0xaac34680c2809f 0x1e9c304821f17ba 0x19b4606892d0ea6)))))) (q (q (q (q (q (w 0x15dc39785ed0b1e 0x69c0d68b1b114e 0x13e02781b5006a 0x75c14687e919e1) (w 0x13c6c7898d08fa 0x30e18982b8809f 0x25cc3fa86e5181e 0x230c3398187005e)) (q (w 0x2c6a027c94b009e 0x212a0d6c03102ea 0x6c40dac1790d36 0x13c11c81ad01f6) (w 0x24f401881291186 0x5d40da404f8e4e 0x9c57a807681f7 0x363c3f8866d0b1e))) (q (q (w 0x21ac496857702e2 0x1fb470e8d630ce6 0x30c39e8a010dee 0x229c0178973030e) (w 0x230c07d88c3181e 0x6ac4ce40fb9296 0x20ba094c5771b1e 0x104435806502e2)) (q (w 0x5ec41741719be2 0x229c0948170835b 0x2f2094c0fb1296 0x1cbc50a82d9153e) (w 0x3ec094819d0346 0xc4393893d009e 0x2634562847c809f 0x27ac1a7886b1be2)))) (q (q (q (w 0x252c39389e90f62 0x6740d2893d0062 0x7244a540bd8346 0x13c46e87270062) (w 0x4a62598c9681f7 0x36c3d883fb07fe 0x28ac0098c9b0c4e 0x9ec07d898d08fa)) (q (w 0x68c05e8a9f0632 0x1c9c49e81a5033a 0x5d43ba886a817b 0x237405e88c3030e) (w 0x9c6aa40bd809e 0x363c1cd87f1181a 0x1fd46b18673125a 0x230c50689611552))) (q (q (w 0x3ee45380ef030e 0x2f74645853b1991 0xc5c30483c907a2 0x163c282839b0b66) (w 0x15dc2f68d8f125a 0x4520b8c8a70ce6 0x6d61cd85050e62 0x3bc2f68d8f125a)) (q (w 0x5c43fa86f9114e 0x141464b41c981f6 0x36dc31141fb8966 0x7d42cd824900c2) (w 0x70c1df8d9503e6 0x6d202dc0ef00b6 0xc5a030c94b01de 0x1da20dac3d10a0a))))) (q (q (q (q (w 0x7ce26f84e108ba 0x1cb432385ff0a1e 0xe041ca85a90b5a 0x1c01c81b3036a) (w 0x255c1f0818712d6 0x3e40f940398b7a 0x192432385ff0a1e 0xe542d485ad0e5a)) (q (w 0xf840c3838116da 0x7ec3d840f98b7a 0x141459c41a98352 0x3e40d481b3004e) (w 0xbc4b9896b0072 0x1844ab87bb01de 0x1fb43f5897d0392 0x5c43fa87490df2))) (q (q (w 0xe6453894b01f6 0xe44b081c500b5 0x61c48c806112ae 0x1c8437c8749114e) (w 0x5c43f58a1f0fea 0xe64a581c901f6 0xe4496806b1805 0x252c0e488a701de)) (q (w 0x24f402788dd017a 0x134a01cc7270062 0xe405b404f8966 0x1c9c018894b005e) (w 0xe65998c348063 0x130417e86470bed 0x16e4e387bb1452 0x1864098e4b1819)))) (q (q (q (w 0x130425f83811c59 0x3e62b388c6817b 0x134207dc3cd062d 0x1e420b8c4b30196) (w 0x10fa0d4c6450c96 0x6a60d486d10c86 0x15c035843b06e1 0x45c0a284c50162)) (q (w 0x1b843ca811117ee 0x184473440578dee 0x30fc1e3800a8163 0x71629d8a98836b) (w 0x27a0e4c6bf1185 0x1afc455409f84ce 0x13bc4c18c9883e7 0x324a0fdc3b10e32))) (q (q (w 0x8e614f8d950956 0x6e41d88a1705c5 0x13ca124c5c30b82 0x125c47042d7836a) (w 0x40c07e84468633 0x1c06a410397de 0xd3e0558c668667 0x162c2f289b50b89)) (q (w 0x12ec583812e86df 0x31bc459412f9182 0xd245e5412f825e 0x128c0cd8d0086e3) (w 0x19f445485071166 0x4bc59d8b9b1212 0x20d20cdcb07116a 0xef41f943bf8a9e))))))))) (q (q (q (q (q (q (q (q (w 0x18d413f809c8817 0x11763a086ca8877 0xdb2233c29d0d6d 0x10ec31f44ab89ee) (w 0x2c5474188b28877 0x22fc461819b0cca 0x132e58388be8337 0x66e265819b1169)) (q (w 0x132e5818ac11071 0x1c5a27bc48f1981 0x2a6227dc27f1716 0xd9c07d8451072a) (w 0x27440e2450f895e 0x143c2af858d0efa 0x2a620e2c4f9095e 0x2cc268450f8752))) (q (q (w 0x1f6c287853b01f2 0xd9c4458de51176 0x2e842f6866b0b1e 0x13e40e288b10532) (w 0x19ac2e341c5895e 0x14463048c0c8a1f 0x11d404f45199236 0x18c02c86ce813f)) (q (w 0xef41da8dc288eb 0x7ce0cd81f28a37 0x2e2c7454577825e 0xba617488be8b1b) (w 0x5a22d4c68f025e 0x7142d488ab051a 0x157c2a783cd1d46 0x157e347812f117e)))) (q (q (q (w 0x1e642c28cbf1531 0x13ec2c684f70c7e 0x157a27bc55f0c0e 0x178c3d5458d9ba2) (w 0x164c6bd839f1116 0x4bc45f855f0c0e 0x163c45c45a98d1e 0x10e644584390bc6)) (q (w 0x171e2a784ff0259 0x5f46d080fd0fb5 0x2a64206847109ea 0x152427f8499036a) (w 0x12641108cbd0c6a 0xa3c2d484f70b8e 0x10e470f868b04fa 0x22fc2a7855f0c0e))) (q (q (w 0x10e62c6868f025e 0x13b427bc3b10b81 0x21422a7c4a10c8e 0x10e42afc17502c2) (w 0x4bc45f80231152 0x4bc45f82a30d1e 0x354221cc8c30d1e 0x3fc16f458d87ae)) (q (w 0x7ca2d4c66f055a 0x7ce21c88c10d7a 0x16b221cc6710aed 0x5941514227844e) (w 0x259421c88bf1ad6 0x22fc0e281f31162 0x3419941658872 0x133c2008526838b))))) (q (q (q (q (w 0xbb411a88068547 0xcce25b8108846b 0x1b3a00dc01b0721 0x16621c8c0df01ca) (w 0xb8a200c66d07a2 0x19b40ee884d04ca 0xa9417682be8873 0xbb405f8b7885db)) (q (w 0x2cc5bc40b98172 0x198c17982f517da 0xa942c7866d0172 0x774665821e8173) (w 0x338a05fc0b90b1e 0xbb633680bf054a 0x6ac2da823f0585 0x2fc17689cd0a4f))) (q (q (w 0xa942c7866d0172 0x34246bc8b6e8173 0x1d2c4b940bf835e 0x252a2bbc96f05db) (w 0x39042d945ad8d7a 0x293c30385410d56 0x77c43b80510872 0x2e4c152866d0802)) (q (w 0xde42d944398b1e 0x163c05f84390c0e 0x24b221cc0b9054a 0x24f22dac8a70bda) (w 0x16b44a445c78d7a 0x18c635e87b08b5b 0xde2321c6c111e5 0x16dc0198d790802)))) (q (q (q (w 0xa942c781ab0a4e 0x77c4e045278172 0x1996152858f0cda 0x2e6c34dc6bd1225) (w 0x19943d886a18f5a 0x163c05f84390172 0x29d400740bf854a 0xbd433184b11236)) (q (w 0x17341ec805105c6 0x1d4c665821f054a 0x189433680bf0b1e 0xc434d87ac8873) (w 0xde22e6c1df035e 0x1732332c5b715be 0x199425d86071736 0x2e421c85d503be))) (q (q (w 0x16cc33680bf0b1e 0x17540ef86651832 0x2fc05c858f0872 0x6bc33244398cda) (w 0x17442e781df06f6 0x19b405f80b90b1e 0x18b428284048b9b 0x34241cd837b0b66)) (q (w 0x2fc2e684390802 0x100a05fc0b90b1e 0x10a42a085cf0d42 0x6bc0d5837b083a) (w 0x12bc33180b90cca 0x19b42c782a5017e 0x19b41eb85988873 0xe94312800a87af)))))) (q (q (q (q (q (w 0x181c350454186f2 0x16cc0d7841d0806 0x87c52185410b6e 0x17542e781dd0a4e) (w 0x10e405c82a50cda 0x7762c780bf07ae 0xe940058a430a71 0x149c1bd81af0b6e)) (q (w 0x10e405c82a50cda 0x7741e9858f07ae 0x12d453840b9817e 0x2c1d2845a817f) (w 0xcb416141dd835e 0x2a7c52641ab8356 0x41c5b544038e5e 0x116e48d85b28873))) (q (q (w 0x251a293c4a30da1 0x1a0a29cc939002e 0x3022a0c53b0a86 0x2f6440940c18c2e) (w 0xb322ccc607181a 0x256a0e5c2cb0396 0x18c38786c9094e 0x150c3fe45cd80b2)) (q (w 0x8bc04145d58a76 0x8be1908a808107 0xf02095c5430255 0x14144e843c181a6) (w 0x12d625a86d28c2f 0x3ea316c5070c65 0x19bc61b40fb89fe 0x100e1a884028c67)))) (q (q (q (w 0x1902331c0231355 0x193c4bf46418bce 0x40e33581028ccb 0x182221c44b0885) (w 0x179409340618c0e 0x80e13b8202824f 0x922078c15901e1 0x17844af41598cde)) (q (w 0x176c4aa42499256 0xa0c6b6469b92be 0x75c26e834d0e5e 0x232c2f088d289bb) (w 0x286c0098d648d43 0x4e2c78ccb034a 0x236a35bc74b016d 0x1b3e00b86c98d7a))) (q (q (w 0x1b4643481750e95 0xa4630d829116c1 0x20241f786bb105a 0x191469c87a10dde) (w 0xbdc1a488f312ee 0x3bc00b86c10ac2 0x14461cb851085ef 0x21a433881750aed)) (q (w 0x174412b81e08aef 0x5e447a41e18c72 0x212a31cc017173a 0x2e7447a8179100a) (w 0x3dc00b89730946 0x3bc40246d391ba 0x25cc251816f1096 0x2374369886b002e))))) (q (q (q (q (w 0x1c3e2f1895e8da7 0x3592367c6cf0da5 0x1d2c4528717834a 0x350c17b81b91182) (w 0x128c00b86bd071a 0x1b3c35e80170da2 0x1af44b042f78da6 0x21ac29a85f28d9f)) (q (w 0x23d40bc81751096 0x128c00b86bd173a 0x23cc73886628be7 0x17cc4b98b9d002e) (w 0x11f217bc2f7002e 0xbdc00b869b0d7a 0x17a445245f38006 0x28c453d466392aa))) (q (q (w 0x13745718ad08da3 0x128c29a81a91186 0x17f4607801712e6 0x17cc24c828d0c7e) (w 0xc00b8d8f016e 0x7a44d640b785ee 0x2dc35e86c10946 0x1b0c47140b7802e)) (q (w 0x7a624484768353 0xbde70485e11d6d 0x163c70c81a51865 0x136411488dc8be7) (w 0x1b2426c82288da7 0x15da114c0170da6 0x8a400b8d430d7a 0x18e44254577816e)))) (q (q (q (w 0x8a42bb82970e3e 0x12ec2f98005016e 0x8a600380b7002e 0x15de44785ed11c5) (w 0x17ce49585ed1149 0x5c05b82290d7a 0xc11485b50006 0x1af44c64229816e)) (q (w 0x5c11485b59746 0xa114c0b70006 0x16d605b80170b6a 0x1e8c46e86f91a31) (w 0x16445384e1110a 0x1af449685ed0776 0x163c00184a309b2 0x16d411480b701da))) (q (q (w 0x72c0c2864c81db 0xa5c71d86c70d26 0x237446180ef0032 0x17b445388850026) (w 0x23d4496896b1232 0x5c26c8b9d0d7a 0x16f405b80030946 0x16d42c785930452)) (q (w 0x350c4d640ed81da 0x2e743a580131182 0x25cc2f9888511b6 0x8a42da858f01da) (w 0x2dc001801709b2 0xa4c35e82488027 0x5c05b801301db 0xa3423f40138006))))))) (q (q (q (q (q (q (w 0x11441cb8132816f 0x24c20c2c0fb0a1e 0x1b5a0e5c93f002e 0x45c031805901c2) (w 0x8a639782da81c3 0x23c4472801311cd 0x16ae06485aa8777 0x6bc0d283f903c1)) (q (w 0x333c2c7866b0b9e 0x2ddc4ae41e1981a 0x16d6017894087f3 0x15ac5cf45cf960e) (w 0x13b424683da8c73 0x193c20d85870a3a 0x173c1fc448d8cb2 0x87a1fcc17911d6))) (q (q (w 0x147632f82ab0c16 0x16542a6853f05ed 0x181c690863708d2 0xbde4fb828d0b96) (w 0x102a234c02f1149 0xfb43bd876108ea 0x236a205c4a5094e 0x2524077853f9736)) (q (w 0x26f41f581128a9b 0x128c6c887a30df2 0x26b21f5c92b1276 0xfac15b80c7024a) (w 0x257c6c887a30e92 0x2e6c52a88db12e6 0x24ec2518b3b1256 0x15344a488a512ce)))) (q (q (q (w 0x37ea063cb0718de 0x2cec49542b78bd6 0x1014224814c87d7 0x1a458389488893) (w 0x257a063c3eb018e 0x31e29f80c714aa 0x15743cb8649159d 0x27121f5c18f0a2a)) (q (w 0x260228ac9c70f76 0x1fd43f58749143e 0x26840d78db28a7f 0x15361cd81290f5a) (w 0x1576258853b19d1 0x25bc00987f11275 0x1ad44b94595818e 0x153427188c11332))) (q (q (w 0x3464377898312fa 0x3bc2ca80550092 0x25bc009893b0a0a 0x15361d88949018e) (w 0x2c0427186b912e5 0x19cc3f5821d12fa 0x16f41d8854d0d36 0x2524063896f01de)) (q (w 0x16561a488688a9b 0x3bc60180551701 0x1a6c009893b0a0a 0x173e063896f0b7a) (w 0xe6c2ae8dff0809 0x24ec282854d0b9e 0x2524063896f0026 0x173e0398d7e8a9b))))) (q (q (q (q (w 0x1936063801312dd 0x2a1232fc1a70411 0x6144a44693971a 0x1b1e24c85f28d6b) (w 0x157428280cd19a9 0x24ec1cd85110d8e 0x257c2f986630c9a 0x257c35a88a50bc6)) (q (w 0x229433185f30bc6 0x12942538dc2819b 0x28da288c4c5097e 0xd245ef45f3854a) (w 0x256c219840a8cc7 0x1dcc3ca8881098a 0x162c3dc87c1143e 0x10f43b04433870e))) (q (q (w 0x10f61c384c512b6 0xc8c35ac6bf11cd 0x1e343f08295057a 0x162c4a1843d0ec2) (w 0x26d41aa42958d02 0x18762f5861d076a 0x10cc16983850529 0x22d42f5894311fe)) (q (w 0xe1c30e858b07d6 0x115c5f385a4852b 0x2ed44408a8d0c8e 0x1eec38e877112b6) (w 0x1bd4299852d138e 0x239c08b8bb30de2 0x164c47f894918fe 0x22d403583870bd6)))) (q (q (q (w 0x2eca1c2c1e707d6 0x1ac1c383850a6a 0x61c14a894a870b 0x162c2f58e151792) (w 0xa561c38a8d077a 0x80c11186eb0109 0x14c420c8721184e 0x6442628b530042)) (q (w 0x1f0c3e084330f2a 0x22045468457052a 0x4ec03583870bd6 0x23fc4a18a551282) (w 0x2ad41f084bb0a1a 0x5e4473402180d6 0x2522010c021010b 0x22d42c980211086))) (q (q (w 0x2102010c1e707d6 0x251a010c021070a 0x1ac2f5867d0082 0x10c41fa40218042) (w 0x1f5c3ec872508ea 0xe8c26b413b8c46 0x22ac0e4812e8407 0x29a097c6710336)) (q (w 0x1cc64740a78512 0x72602a8c828337 0x197447d80271481 0x17343238a7e8447) (w 0xa2608b895b00c6 0x197a14ac12f05d1 0x8c00242e980e6 0xa54455812f117e)))))) (q (q (q (q (q (w 0x9061208b62800b 0x22fa0c9c1931821 0x157c14ac12f08be 0x14454812f117e) (w 0x7ce0f988c2800b 0x230a1c2c4931981 0xef609788bf077e 0xef40b280611069)) (q (w 0x17b4445828d070a 0xa5445882991742 0x14461812f117e 0x3ac643400583e6) (w 0x5960338c02825f 0x1d243f58e05145d 0xe20f9c0ef0fea 0xe6146832509f6))) (q (q (w 0x1aa214ac5db1281 0x2a7c00242998636 0x2af468285968637 0xef629e8cbe870b) (w 0x24fc05d84bd0529 0x1346ab82190c9e 0x19c419289ed13c2 0x2f2c0028529052b)) (q (w 0x353c4a583491562 0x233c0ba885f01ce 0x2abc00243bf8046 0x217c07382951296) (w 0x151401188cf02ea 0x217a14ac3bf125e 0x8c467817502c2 0x14d45e54295852a)))) (q (q (q (w 0x93e24c824e877f 0x62c13a807f0461 0x8c63dd860112a2 0xaca13ac2950b59) (w 0xfd614b8309136e 0x10c629e8549188d 0x10ce3398bf905a5 0x1222fc2750e45)) (q (w 0x844974325864a 0x1eb406588fc8043 0xf0438b8209008e 0xbc0d28a1b0506) (w 0x11644f48c2e897b 0xfec027450d953e 0x36c3d68c8b07fe 0x326c0e9862700e6))) (q (q (w 0x2e8c1468a2b0a1a 0x13642a6404f8d36 0x185c23543fb805e 0x8a4329828d0e2e) (w 0xfec46d82a5045e 0x9a21fdc02f12be 0xa340ae8b2f011a 0x186c359870d13d6)) (q (w 0x2ba457f8cdd0f46 0xb6406e8e5910d2 0x12e411789730e5e 0xee412484d9054a) (w 0x25542c583fb1256 0xffe017895f097a 0x118435c84a90275 0x1dcc27184e118ee))))) (q (q (q (q (w 0x1fcc10e897d1602 0xf433981c70fd6 0xee41ff88db01de 0x257c1fd892b0492) (w 0x4ee017891512ce 0x143210ec04f0ce5 0x353a1fdc1d903a6 0x3bc1fd8717009e)) (q (w 0xfee01784dd11b6 0x8742cd81f312e5 0x3bc0dc895f009e 0x12f41fd813b005e) (w 0x73c0ea850c809f 0xfec09d804f11b6 0x37c44d6404f805e 0x30ba09dc0cd06be))) (q (q (w 0x31c4b741f38196 0x2c7a09dc13b043b 0x2fd40f982c1006a 0xfee4a482a5020e) (w 0x2fa40f984f91179 0x12bc33783fb05be 0x236c152813b1292 0x12d434a800e8277)) (q (w 0x353c07389ac83e7 0x33409d83fb86be 0x4ee0bd882c819b 0x64a1ffc58f1995) (w 0x64e33583cd09fe 0x15ca230c58f0c15 0x1a3453244b98a32 0x163c10f84b90962)))) (q (q (q (w 0x11b42c7875308c2 0x150c10144619b72 0xa7e14f84668407 0x119e0b88d0b0f49) (w 0x12f64a4864d1275 0x137614b89f11c01 0x13866a68737022d 0x30a271c64b15a1)) (q (w 0x217a150c5fd0542 0x233c4208ab102da 0x277400b893c8a1b 0x14d472e45318cee) (w 0x5e40ba883d10b6 0x141c48e80170c9a 0x153659d892d0cfa 0x153459d8b07123d))) (q (q (w 0x157e1e584048a9b 0xba40cd85cf0c31 0x1264011828d19e2 0xb64349876c8337) (w 0xba6397866f185a 0x2e3419a82ef0561 0xbbe2558e7e8563 0x13fc24c84e91921)) (q (w 0xcd6011817905d2 0x33c2227c44f0c31 0xf3464844ab86d6 0x6f404e863c8b37) (w 0x16fc2a945ad8932 0x11da2a9c56b10fe 0x34aa2e6c3c70ad6 0x8c11f844f066a)))))))) (q (q (q (q (q (q (w 0x207c0128a52866b 0x8fc19a82b1035e 0x19bc01182ef0956 0x66c24c859b02f2) (w 0x30d42d641af89fe 0x166c0d7834d06a2 0x154a0d7c49909fe 0xac620d8425078e)) (q (w 0x171a058c2870161 0xbbe25e845f0026 0x154e0d783358046 0x4ae09581750ae9) (w 0x6bc20d841f0aa6 0x135c0128b388aa7 0xe74282800b0a76 0x171e1e483168b5b))) (q (q (w 0x2c6c31e836919d5 0x1c24c846d02ea 0xe742d685c70336 0x12642828c910a0a) (w 0x66e0d78553066a 0x6be4208013107d 0x8c1b4cd9719a9 0x4443ee8040873b)) (q (w 0x154e33987f50df2 0x16b6023804505b1 0x171e53d862509c9 0x1fc420283cb00ed) (w 0x8c2a985c70736 0x5d40bd85050932 0xab416a80c48797 0x108c3f4813506da)))) (q (q (q (w 0x1bc22c8215047e 0x131c20683770c32 0x32c42368d710736 0x33c43cc81ed08e2) (w 0x8c1e5828d16c2 0xe7428281790932 0x3592062c33502ea 0x84c11e809d03ae)) (q (w 0xa345b08cf10c32 0x2a543e341358046 0x7b62068077001a 0xf442e48ae50851) (w 0x186411e823f03da 0x35c428f84b102f2 0x4d40118a7b0cda 0x14ec0bd84250aba))) (q (q (w 0x30d209ac4990a0a 0x4d4678836b086e 0x14ec6b885210a3e 0x10ec1098618826b) (w 0x8c53d8135013a 0x3142ae84250932 0x3160cd845f066a 0x3fc198837b0809)) (q (w 0x18c43d64135820e 0x2c8c07c81b483db 0x85633784ff01fe 0x41c25a84f5001d) (w 0x7b216ac66f09fe 0x31416a8023042a 0x41c4e440c58336 0x7b627f8c4f0cc2))))) (q (q (q (q (w 0x30d416ac6111b79 0xcc61a6872f06a2 0x7b620d849903da 0x3fc16e841b0661) (w 0x16f40f6841d055a 0x257a0f6c66f0932 0x241a198c0230d9e 0x2c8c3308379008e)) (q (w 0xf344e580fb18c6 0x1264058872f0662 0x3fc20e433189fe 0x7b60f68331020e) (w 0x107c0f6812b0669 0x3160cd80c50836 0x4ae49586bd1259 0x120cdc0c50046))) (q (q (w 0x31cc00241ed97c6 0x12f402780cc8663 0xbc14a404f9292 0xa560128422819b) (w 0x2a19ac02f127d 0x2a4c260434d874a 0xd464688a930db2 0x90a1cec54b0d59)) (q (w 0x45c5d986f10a52 0xe961ca86828487 0xf2e0c78a010571 0x31a1e8c65d0801) (w 0x4d44e544018d7e 0x10de0e98e2a826b 0x80211fc23f0c31 0xb3a22cc1d304f6)))) (q (q (q (w 0xb1c00082cb053e 0xafe15f8004853f 0x225a260c33512a9 0x3242263c895070e) (w 0x14a425f40998132 0x14860778ca08a3f 0x2f5c0698757169d 0x171e5898a828aa7)) (q (w 0x239a010c021127d 0x10422e4c8e5002e 0x4c408a44118aa2 0x15464c28d148263) (w 0x238a2e7c0e7024a 0x2a2422c45db8a9a 0x116610981d304f6 0x11aa305ce8d1a99))) (q (q (w 0x29ec315825b0426 0x1002235c499029a 0x19f4280891f002e 0x24b44718c6f123a) (w 0x35c230ec54d1676 0x199c59046238a8a 0xc8e19180048cbf 0x3dc0bd8ab912f1)) (q (w 0x83c44c83b90ac2 0x227467684fd111a 0x3de453854d14aa 0xaec7388b071131) (w 0x3dc44b88a706be 0x83e48d84ce81ef 0x1a3633384af028d 0x44a349cba90009)))))) (q (q (q (q (q (w 0x39c0b2469580c6 0x226435e846882cb 0x11a607b88a3114e 0x13942b383a501f5) (w 0x12bc2a08ce91ae2 0x3a6c2948c20874b 0x2ac44528bcb000a 0xd241d28897077e)) (q (w 0x229c2348175109e 0x3dc45180c5111a 0x228a1d2c1791066 0x39c1d280f71a9e) (w 0x3dc45180c5111a 0x1da1d2c175109e 0xf1c648840d1b42 0x13fc1d2817b0ad6))) (q (q (w 0x34721d2c49908d2 0xad21dfc9cf1386 0x1b9432486471cb6 0xad63f689c70fea) (w 0x11a64fb850f08fd 0x229a068c0d10009 0x226401788a50d7e 0x3de58380f7111e)) (q (w 0x228a272c493144d 0x30322a0c0f717fa 0x11a475286071236 0x351c2f3858113ee) (w 0xaec40a80e71a8a 0xe94446889502f6 0x1af44528023025a 0x228c2a0888f114e)))) (q (q (q (w 0x38420c42bb81ee 0x4bc28885330a5a 0x115444f88911066 0x1fb437c89c702f2) (w 0x225423486730fea 0x17da1d2c023111a 0x23e43f682fd0f76 0xa5c33982b5098e)) (q (w 0x32f4002889b0b02 0x1a0c344853d13da 0x8c4468139074a 0x13fc44a86c1111e) (w 0x228c15d84f9112e 0xbc44c88a701ee 0x3dc4518565114a 0xaa6154800481ef))) (q (q (w 0x120cec19d0009 0xb0400242bb857a 0xb061708004857b 0x12170c3210009) (w 0xb1400242c38586 0x35615780d4858b 0x12065c0cb0009 0x68c00240d381a6)) (q (w 0xa9615280048347 0x12153c2a70009 0x694002431d863a 0x6c615781b0834b) (w 0x12190c32f0009 0x2a54002432d865a 0xe965aa8004865f 0x12234cb090009))))) (q (q (q (q (w 0x293c00244c7955a 0x159659b80048a83 0x1212ec25d0009 0x2efc002458196ba) (w 0x1a0e61680048bef 0x1235ccc810009 0x1d3400245d78bae 0x1b264d080048d8f)) (q (w 0x12367cbf30009 0x28b400246d3983e 0x1b664f680048daf 0x23ea375ccf50009) (w 0x355c002470d855e 0x5260a480048e2f 0x1238fc9e50009 0xabc06c47239916))) (q (q (w 0x1c961578dda81b3 0x378a210c4210009 0x14ac0024727855e 0x1cb64f380048a57) (w 0x12398ce230009 0x391c00247379696 0x1d3651180048e83 0xbfa3a9c80f0009)) (q (w 0x342400242ff855e 0x10e02180048eaf 0x1c4a1f3c3e70009 0x8bc0024713855e) (w 0x1d8615787e8845f 0x120cbc2af032d 0xeb400242198432 0xf061e08004875b)))) (q (q (w 0x12055c2af0155 0x4a4002417182e2 0x1da64f480048253 0x121a7c2af069d) (w 0x100c00240b98172 0x1db653180048807 0x120eec1dd0009 0xabc0e241ab8356)) (w 0x7860f08004838b 0x2f9c5f30009 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,66527433515093),(2,1474612),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,8120885333),(11,16979255381),(12,47832782790709),(13,11953868503918762827785),(16,8412679184485817327657),(17,16980123831),(23,2072663),(24,11073994836),(28,139101174407345),(29,139103590588585),(30,3837386685926659776550),(31,13208337187768711176199),(32,8121024520),(33,9335165016312028405812),(38,139103456428220),(39,9298122889584891101305),(41,74356280566225577106915463),(43,129660983916861619886694429),(45,1032518465439133596885661024309),(46,1139536614571647144),(47,126034243265919892595023877),(48,76473081517828225705246889),(52,463918595274367017),(54,139102986444974),(65,1207024624592855044),(66,117658280968256),(68,130302598054029),(71,389300641935207681905832873525591345864708),(75,972891332456005768),(76,981903479513071749),(77,999920077851189449),(78,131407076245678),(79,131402243891334),(80,1117015316825890936),(83,12483698833),(85,702644564997996597),(88,112713432309933),(90,1139531112919277652),(91,8412616123651780976745),(92,127008962437172),(93,9150611998933997396054),(94,102770059001129490444861493),(95,9335160511064878801074),(96,1139531665762689197),(97,1387177408263913501),(98,110513872101497),(99,16913473660),(101,117107988783156),(102,139102583791737),(103,8449599696438547423365),(104,118211795460148),(105,117107988668468),(106,702643465285042229),(108,116558702747701),(109,130857387475110),(112,1842126184121909303),(113,13134536697924534214661),(118,1135033563357323369),(120,119998505593084561550729220),(121,1265541735216627734),(122,2555893126203498307718973206216712),(123,1376296),(124,1108005919353659542),(125,127008023060676),(128,4685864846376405737503),(129,8523395679932774604932),(133,9335034403677772824780),(135,1062963875161890992),(144,389329884951174371177438964367626783047694),(145,1139536614571745481),(146,1396185707164639263),(147,10920936402533539455012),(148,972894630654926900),(149,138551887863880),(150,139102919524567),(151,153936527286279),(152,10331131554359178592278),(153,981902930092851401),(154,571993588077150698958384193668),(155,391847256468676661),(156,16980222145),(157,138551418126352),(159,4685864841978359046152),(160,564567459035597412695129890952),(163,1108003719927685321),(164,139103590129716),(165,139102516781257),(166,68916741666351189388239046),(172,59487334344221021694586083048166318178),(175,103366958029716177836752903),(176,66527433252895),(177,139102583947348),(178,4464580480334823677969),(180,9335020891778640822448),(181,103907540246550),(184,990910679572701236),(191,6247244621162532862840330510188548),(192,139102651064468),(193,8194856082979735404887902930714630),(194,127008962699465),(201,1071983719807115465),(203,76473007681314534593249333),(204,10773348923201055662084),(205,106115153993800),(206,95119098552372),(207,8486484173537817460935),(209,92919806599220),(210,125905424130100),(212,900825486979965000),(213,9335083923479846879284),(214,12953042960),(215,963886878959804444),(216,774711505958502453),(218,981902929958609095),(219,1040457421293019302),(222,118211393167543),(224,3726535066004918345736),(226,85771907293237),(228,28253954070),(229,1139536064413335652),(230,402911604467305548626650698080924291088388),(238,76473007717344430653481012),(240,589330793846625478553500041268),(244,1071978770998018190),(245,139102986289309),(246,959372835784204340),(247,9334917296341015314576),(249,9076770979996205940871),(252,76472970796833586428838076),(253,735403486688466248008510922790),(257,972894631258914949),(258,136902083149888),(261,1135012667737448512),(263,69219120722233432773116110),(264,1769972931565568044),(266,968386083561070739),(267,572004986129735688),(268,139102986395700),(269,32988905897992),(270,16912449656),(271,12483674284),(272,139103590269085),(273,567040921078029975302104744073),(274,116561185243166),(275,107598382910851808959635501),(276,9076667379610442629286),(279,869292596228595764),(280,8458074321168365905515481684746257),(281,15436456101),(282,12819341489),(283,900826039621460072),(284,4501446954581060010003),(287,1135037413527748797),(288,130302598029444),(289,76471494534826902380118024),(290,76472970778817538450620616),(291,626464155263061719433565732917),(292,9298194951023394496617),(294,1040435979809603719),(295,69521204585161854402699433),(296,8486529200182671515712),(297,9335020892324705124484),(300,4464580495730469937225),(302,1107986125392363572),(311,8228216230860037439622),(312,131405532577964),(314,117660697174102),(316,118210990489796),(321,106115355779241),(324,484618588364569441975596151147387133788200),(328,110513871790191),(329,1035937873914699881),(330,932327046280978566),(332,9335178530960208158913),(335,767554863178799545422083964932),(336,586821361353617379350236397597),(337,41542878107970445643222130851709100166),(338,12282388532),(339,12550823988),(340,12013690932),(344,9298267016869340323996),(346,1697912591500353589),(347,89464237222577361335427080),(349,103366039732276),(350,97867541938228),(351,103366039601204),(352,1107989974219931700),(353,846774597487591476),(354,103365100077108),(360,7181353014),(361,107598382910852910686052425),(362,69520909401230075711832237),(363,609132393755537921765214331030),(364,104465886920854),(368,106115557072948),(370,139103590383803),(371,1279072875667939357),(372,76170259604968678054133910),(373,9335115477815639122096),(374,138551351017593),(375,138552828133497),(376,1139528916714799236),(379,76473044552275886439604329),(380,11437553318590417379350),(381,9335034404227125969097),(383,1139546510780071989),(384,1130522268155822230),(387,1026935627428962436),(390,11806208975237974171677),(395,118760746303684),(396,139101979672721),(397,106115557081140),(398,139100906020916),(400,139100905775156),(401,106115556941876),(402,139101174472756),(403,66527433400361),(404,76473265944738765915865238),(405,819742003734659205),(406,139100905906228),(407,103366375276596),(408,1139548157161881652),(409,7933050311282644934790),(410,139103523487844),(422,1031444175261311109),(423,4624924244112600568734388795244597),(424,7221379687042859964890012430540854),(425,136903425572948),(426,13208364209916567396422),(427,105015642783903),(428,8523220018653901873302),(430,105015575683230),(432,47833118335029),(435,1040450275608510671),(436,1135026966690889849),(439,31133566426180850846867494),(440,572007735915634719),(441,8120770601),(442,9335115476717939228741),(443,125359158239381),(444,108311694327940),(445,109411205955716),(446,116008275722372),(447,124804368744580),(450,4464575970687882436639),(454,4685864852973475381279),(456,1787965338030366724),(457,972891882211803271),(460,126039851738175487900819497),(462,139104060145821),(466,103363288014900),(468,69219046926248289211367629),(469,954875284611965060),(470,139102986289204),(471,1026937276964839556),(477,1117010369560707136),(478,16980418779),(479,4611965271844411662365),(480,125908376657972),(481,7261909808262209505806627541467208),(482,131407143190700),(485,1878056573977665577),(488,1040447525889695879),(491,1040455773166428295),(492,963883583378350214),(493,1035941177416278150),(494,188022797295635),(495,1035945575865442438),(497,886396504000112933669085683750),(498,586846752337617685906125824068),(499,1139531663682142260),(500,999917878962077875),(501,454910296507981865),(502,886464203882927368394676707396),(503,153934379532305),(506,2398355982999265607709),(508,139103657238630),(509,9298028276055538466871),(511,127008962420909),(512,138555176247361),(513,1031430430359216180),(517,32704756601788517444756623521200286780203114971140),(520,1139537713076445341),(521,139102919516314),(522,17614360255194815450199064448174727207),(523,11363649248705133223965),(524,15053020595190753755202),(526,112709740839044),(528,135802303840308),(529,113809252466820),(531,10920940906132697063460),(532,120406322233476),(533,139102651064516),(534,118210990170247),(536,1139532216122589270),(537,36573991008493446672064585),(538,484582695638971730457588180224453869322289),(539,1108012517094187177),(540,1040449723704950919),(541,1062975969856962753),(542,6896289168210393001981410084438020),(543,37783433354946639397535773),(544,126035128835749417312296977),(545,1035940627458949294),(546,7969961830873688367239),(547,74357129233564148096352388),(548,68916926151808524284928198),(551,1135037413527888044),(552,127008291610825),(556,8523422688883806429353),(557,8707894651365021622478),(558,1337638912008699935),(559,14362288214),(560,571997517012227921815161610304),(561,130568047225458517709733902),(563,544758907139085347818329653312),(564,139100100599860),(565,76170813164935020925255881),(567,5387052824445386743863),(569,126456790040604),(570,1787969188669833225),(574,1035953267077488745),(575,1026930677478531177),(576,32039854998555396720312336),(579,657599221734514753),(582,75868581683011965159137485),(584,7969916788280344584325),(597,129755862540477),(598,314467903544966811121101479977),(602,1108005919353659527),(604,69823915673432424395046976),(606,138552828133500),(608,125358687879268),(609,1022632168259496368033604354070),(611,97868145918004),(612,544992733207896100),(613,37782141979272091363778589),(618,1139528367697477686),(621,65894058146376852752597022),(622,3800484176835083935785),(624,562979093835128840),(625,50583239548950),(626,139103120851149),(627,7896071221203576725568),(631,999917878962077846),(634,118211393167510),(635,13208765033582005379170),(637,139103590424753),(638,16711868629),(641,16711868617),(644,9187469457737461080260),(646,64684652612320069675294748),(647,127008962699471),(648,102762605791365006472323078),(649,8043708269824144621700),(650,15385052987366054633508),(651,126035128804232467466305562),(652,8523427206229543993549),(653,262474421489152474352848510994),(654,1031424931995697321),(655,186931808477266),(656,117658347823127),(657,139102651064453),(658,28412044404934394966654998),(659,4612077878327770497053),(661,9335183005420361007156),(664,139104932757630),(668,1139547059529613432),(671,113945095885355379520225302),(672,139100905914420),(678,16711688264),(679,7261711771709979369254528056352851),(680,170978957402134),(681,990910679572979845),(683,7674750854405274304647),(686,125908779966665),(687,7969930302377963323527),(690,74960337616120477553459252),(692,7084207323526202384505),(695,13134563722822712729673),(696,614083549412826601206813065336),(697,981897982156210240),(699,7379562412979373547584),(701,7932955736241568268311),(704,124807187562548),(710,8523368657784918950023),(712,15436906723),(714,9297870651718048931895),(715,206716307038249),(716,9335092958719869878472),(717,8523368657784785150085),(718,7121262937408895885366),(724,118209782268051),(725,990910679572783251),(726,104465886683271),(727,22885113960),(728,1076479072627450006),(730,139103657705574),(735,1108007568553976006),(739,30528771529030002421186568),(740,1139528367697559616),(741,1035953272043544681),(742,8781618567368733696142),(743,4685801787735151026207),(745,13208364209366676987945),(746,1117014217918627960),(747,8412688192242478899252),(749,136902620020800),(761,968374536339898420),(762,18791079953),(763,74961333785319406343454750),(764,11364333886019655467061),(765,13134545706772720951337),(769,32947139744644019507281964),(770,1639378441399271468),(773,4611924736697375571976),(777,1121518367436062918),(778,990910129817403588),(779,117112082899145),(780,1135037413527748780),(782,2039880),(783,314470321470415540720478142508),(784,1648378493358686254),(785,139103120826569),(789,131407076188334),(790,1121513419298078877),(792,657599221734547577),(793,7932955736241568268447),(796,120960776331471),(800,99136381775375726545518600),(801,1135012667737473145),(806,138546787311701),(815,1121516718235771078),(817,1396185707164614687),(818,1139548709937578153),(829,16712122569),(831,74357645706351824906617007),(833,968378385771446324),(834,12545173129390964834357),(835,8523395679381877997718),(838,1121514519011123401),(840,15975497418159247663142),(841,103366039478324),(842,153936527015941),(845,9298194966416557285481),(848,8486403093895547002934),(855,1139532215585603648),(858,963875881897402454),(859,16913006713),(860,139101979516980),(867,7969952817075350298676),(868,7969952822025367101492),(869,1396185707164516383),(870,136349978918928),(871,1139542110049198132),(872,1135037963283595461),(873,9335165015761937039412),(874,1823994134176776196),(875,139104999415860),(876,1139548159443738676),(877,15680038727219794739205),(878,3726634162791054237737),(879,1135043454063018049),(880,3514653),(881,1139536614974521517),(882,3547445),(883,136347764326487),(885,1031422181739896884),(886,3481873),(889,3449113),(891,3514649),(892,3547417),(894,3416349),(895,4683326650489069047411050351887272877389692945),(896,262470492037476332793191841836),(897,3547421),(898,3383583),(900,1040457422433992870),(901,3514655),(902,8449559153043764707381),(903,9298194909241751183401),(904,10810269458237556883522),(905,7084410015748688412725),(906,981897982156128310),(907,139102986281012),(910,3481897),(911,139102516387892),(912,3547433),(913,959376132037197876),(914,900819991636017205),(915,864795044049289269),(916,1819512527466643500),(917,1842030525603495980),(918,103364630306868),(919,106115691372716),(920,1031427681043161140),(921,7379265139667557081129),(923,1139531664957014068),(924,9187591007089449164841),(927,1387144423049437213),(928,9113723013288842002484),(930,11437445226701668032534),(932,3547447),(933,138551351042169),(934,9187509989583680249908),(937,8449563658843757813812),(939,1031448572971753524),(940,14610298719827592028177),(941,567041827846181653771925487748),(942,968361341193584766),(943,16980295806),(944,8744783608421733941301),(946,105557411479580),(948,117110606028852),(949,1139536614974398665),(950,9076662876008936013876),(952,3481929),(953,3514697),(954,30240126828575),(956,8449626720235536687237),(957,14610298737421724516418),(961,1026900988382969956),(962,900800198816596040),(963,8523395679932775022793),(965,954843394345042004),(970,3514709),(973,188022595969055),(974,15839076497),(975,1040457422299799716),(976,3514711),(978,864771401797632064),(979,1108012517094449353),(980,139103590449316),(982,1134987379439861884),(984,80273342496894),(985,963850593599782998),(986,819735405523927094),(987,1035908187637710950),(989,3416421),(990,2535603289261842429467073706270749),(991,3481957),(994,31133566412661804285370376),(996,3449191),(1000,35737819324447),(1001,269902968788186869195566759980),(1007,1139531116745236680),(1008,1860053722890649650),(1011,1139527817203187846),(1015,1139529467276443796),(1016,125908377215112),(1019,16711139430),(1021,3416445),(1022,1117012568181407864),(1023,79173293252617),(1025,3383679),(1026,562996688168656918),(1033,139103724937380),(1053,9076798002144061571207),(1060,1139547610292060360),(1067,129756265054383),(1083,1040455772025577638),(1086,105561505865792),(1087,120960709157065),(1088,12101519022650443767849),(1091,131404123218092),(1118,9076770979996205637767),(1123,9076798003793396162710),(1143,16710942774),(1147,38387195094807876370505757),(1153,122609909473438),(1161,1116972980930379896),(1163,1026930674659663941),(1165,1031444175731146949),(1186,454914145604149256),(1197,1531279404348096585),(1204,262463237744594295481530769412),(1212,423386198426435592),(1213,169328817659957),(1214,3383639),(1217,3383607),(1219,34088551882774),(1221,1396151622304178207),(1222,1026930674659958889),(1223,100066162040855),(1224,11437553313092724973609),(1230,1040437629076996246),(1231,7969952822025367224453),(1233,1387144422915194909),(1236,139104798736604),(1238,138546787123230),(1239,163281503690788),(1240,136350113136704),(1241,136347495432222),(1244,274854729019115366590001463342),(1245,122060556402889),(1247,15839125671),(1249,2548021),(1251,3416405),(1260,27917885457),(1262,136905774579798),(1263,16711876791),(1264,139103590645948),(1273,8412616104406569263134),(1280,3416373),(1281,139102986543292),(1282,139101979771037),(1284,1535763210618421277),(1285,32989040254998),(1287,2924885),(1289,423386197755600918),(1294,8412616117600708796470),(1295,3383655),(1296,139104194699472),(1298,1391645272152686604),(1300,1878047778421571637),(1305,139102180974761),(1308,106114214838408),(1310,11437553318590417354790),(1314,136905708183753),(1320,116011228913830),(1322,2040039),(1323,12581147876616525348872),(1324,129756332417199),(1325,1396149973036736550),(1327,4464580486932766097461),(1328,1139547607807819828),(1333,8412670170691841892436),(1334,11437553318590417379366),(1335,186923621195844),(1337,8412616123095850721344),(1338,125909249663172),(1341,1135037963283595468),(1342,423386199433068552),(1346,106115489980583),(1349,1135037963283333292),(1353,8412616117598292582454),(1355,1117002668415320073),(1361,572004985123282975),(1362,139103590695076),(1363,15385039467770274086965),(1368,69822679785503),(1373,76472675203010463797780521),(1374,11437445230550092947487),(1375,279253416017051656),(1379,71637267500358471861739718),(1381,47834460635191),(1384,50583239802902),(1385,414377900465373192),(1389,1139532214645030940),(1393,106115086606359),(1395,8523260544995784310824),(1397,1108007568553975958),(1401,972895731307806868),(1402,1108012517093875847),(1404,138546787590209),(1405,292764214899236872),(1406,10920940906132697063462),(1409,1531292598621872157),(1410,954848893044170884),(1411,2040023),(1416,2150128559605231334346751075393563),(1418,16712122581),(1419,105565935476894),(1424,1108005919353659590),(1425,972895730301067411),(1426,9150553435095270719608),(1428,1116958684661604383),(1430,109960826789897),(1432,102767107283366575700852800),(1434,9076694401208206639236),(1436,118760746287240),(1437,2040009),(1439,13208620918393929523298),(1440,31435797935126602009722888),(1442,10478165015064549253149),(1443,3800484190580992712726),(1444,1107986125592780823),(1446,2056441),(1451,1035937873579024425),(1452,139105000005820),(1453,1135023662853726292),(1456,15973556400),(1458,47189744013587044282383003897085272081),(1459,986407080079966358),(1460,100063947726902),(1464,1108016912255041711),(1465,15973605552),(1469,1139540463466283172),(1472,118760746303624),(1475,116558702747783),(1477,139101174472878),(1480,9224480048822248685746),(1482,1130533264211607716),(1485,2039991),(1486,16912425025),(1487,122060556402895),(1489,9298185943824139755625),(1496,154487558414404),(1497,50583239688200),(1500,139101979844796),(1504,4464580466589988864008),(1507,18790735891),(1508,107598235323386772274356229),(1512,108202698242201285109932073),(1513,954875284611965077),(1518,119860593524862),(1520,18791604246),(1522,981901280825409620),(1527,8523395679932774531204),(1530,9298127387684947132540),(1537,66527432982536),(1538,13134568226422474448964),(1541,37480722217145821701881900),(1542,129757876101316),(1546,3991983132392807325053001755931206494487461892),(1547,12101532530700077023273),(1548,108312969494662),(1549,18791079977),(1554,1026940575633997924),(1560,10367538570177045381128),(1562,12953534641),(1566,1396146124410372127),(1572,869298094457880751),(1574,614085362838499057492575682680),(1575,7969961829224622252167),(1579,121509256437845),(1581,571987391796207624),(1585,8523368657784785150088),(1591,2040021),(1594,609133602681357536392912289938),(1596,8412697195593711812805),(1597,564566552341255224669725327508),(1606,1031442526463664276),(1614,2941209),(1619,1396161518579933215),(1620,1067478469435760772),(1622,12101960372664677203976),(1624,72241804197143180798927044),(1626,139104060407869),(1627,1035950524204638342),(1630,139105000005852),(1640,9076770979996407218326),(1641,1531279404817883209),(1644,37480722203628425615786021),(1645,56826646987983072070380302455825514500),(1646,272378244514564324466885181462),(1647,139104932896988),(1654,16711852215),(1655,139104060350652),(1656,15839338672),(1669,990910679573217413),(1670,50583239688214),(1674,153936527171606),(1678,1387177408398270493),(1684,8117540287063193264261),(1685,122060556394697),(1688,74357461301979076927676551),(1692,1860038328989499447),(1693,76473671809139382561579140),(1694,1139541011276013700),(1695,69521204585161854402232454),(1697,4685864854622742945823),(1698,153936527015953),(1699,18858582120),(1700,1139528917520589001),(1702,1387177408264028189),(1703,8121024534),(1709,31133566520765789206003734),(1710,972891332455989384),(1711,1040450275608436869),(1712,8449581680390569533588),(1713,206716306792489),(1720,122060556378313),(1722,107598235323386772274618404),(1724,8449626715836416032917),(1726,66527366029334),(1728,18790817809),(1730,10134429800),(1732,954875284611965093),(1733,16980222128),(1735,1026913082473914473),(1744,999917878961578119),(1748,2576128491667288936085707345477676),(1749,169328817692725),(1750,1022438075987951764),(1752,8486529194685113376822),(1757,8412679160296561352741),(1759,130855843766437),(1762,136905774579814),(1765,1139547059999326328),(1767,1139536613766340777),(1768,139103590490288),(1769,1387164214124494889),(1771,139104060407987),(1772,900806791724982325),(1775,549710667369995835210221011076),(1781,1540300897388216351),(1783,1697907642758242340),(1790,139103590645956),(1793,3800308532600386011144),(1796,1035947774888738918),(1797,12952256540),(1802,13134550211474074664996),(1805,122060556402769),(1807,12483698857),(1808,106115086336030),(1813,1108012517094187174),(1820,9150337241971252297848),(1821,93997893635188841955999766),(1826,135805055565988),(1832,1116998269227999352),(1833,136347831435329),(1834,32988905898006),(1835,136352327770232),(1839,139103590645924),(1840,414379000178819127),(1841,136352394838044),(1842,9150454324015550668885),(1843,16711139400),(1844,129756131041456),(1848,69824827531295),(1852,136350113136656),(1861,1139536613296578748),(1862,20736819208),(1869,139103590490305),(1874,5131974576753941799110387325239336),(1880,136352394838046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756114 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12111c2af0445 0x13c002446788ce 0xe601c8004809f 0x123adc2af0eb5) (w 0x154c00243ff87fe 0xabe1578458800b 0x24e222cc45f128d 0x62415c435386a6)) (q (w 0xb344c889688aa7 0x62452d8343052e 0x173c42f4189831a 0x25246a6884102da) (w 0x153433b894b05fe 0x6360f382971b76 0x252449f82ff0ced 0x5b44208d4d1ba6))) (q (q (w 0x1c644c18c3d10be 0x79c14b854d024e 0x63452a89410386 0xb4c5078cd282db) (w 0x1aa435585fd0a52 0x5d4558885e831b 0x1c740c4812685ff 0x5b439a873b1306)) (q (w 0x250447f89430386 0xbfc4ee416d94aa 0xbfe17f894a8313 0x136e007800b09b5) (w 0x173e42e801710bd 0x1dde1a980171281 0x83a3bec4ff18c5 0x24a2107c4f9095e)))) (q (q (q (w 0x15ac2ea477f9836 0x142443e88f08f03 0x12bc6a488f3072a 0x1e3e25786168f13) (w 0x244a3c8cced12e1 0x12bc62780c51a16 0x852062cced09fe 0x25c2062c0c50f1e)) (q (w 0x14245ce87998dbe 0x8546a483950f12 0x2be23d1c0c5095e 0x1b0c06287891a92) (w 0x14243cc80c50f12 0x12bc6a483950f12 0x159c4dd40c5818a 0x19bc0a384ff0016))) (q (q (w 0x1eb2062c0c5095e 0x244c35e825384a6 0x313c06287b10a06 0x3163d184ff095e) (w 0x421cacb6911b5 0x35427a84ef0546 0x13fc3278d0b0156 0xb5a151c78f095e)) (q (w 0x13fc0f9810901f2 0x13d45b3800e85af 0x35c2284c3cf09fe 0xde4275c50909d6) (w 0x13fc16b8d0b099e 0x14263c780c5095e 0x442b382a3118d 0x340b880b309ea))))) (q (q (q (q (w 0x35c2151c78f09fe 0xa8e15185090ada 0x15a2275c78f09d5 0x13ac48987b102f2) (w 0x32427f8d290cce 0x5bc16b44eb8546 0x12bc15180c909d6 0x13fc268878f018a)) (q (w 0x3a3468e40c5895e 0x2e0442580550193 0x2f845c042a38d7a 0x25cc09287470dee) (w 0xefa151c2a310d2 0xa8c1ca43bf8692 0x219c1df896e8547 0xa8c46c884712e2))) (q (q (w 0xefe1468cf08547 0x1d415f823f02fa 0x3f415183e91702 0x6d4346856b01ba) (w 0x2cc64684ff0a8e 0x85429d801109ea 0x1b1c06285450a86 0x1a3406e80fd0546)) (q (w 0x13fc2a38215036a 0x150c29d801109ea 0x257a07ec0c50a8a 0x368414a42a38d7e) (w 0x2e0214ac4cd080e 0x13d407e8109008a 0x51c33784ff078e 0x267c21144cd895e)))) (q (q (q (w 0x10b41e384af052a 0x3f406284ff099a 0x175207ec56b0932 0x150c28180fd06d2) (w 0x31606285450a76 0x6d207ec4c510b9 0x2f4214ac53d0a92 0xb2650f82c90c92)) (q (w 0x195433082a905ad 0x148c69e842a85af 0x19321b4c0c519de 0x1684514442d802e) (w 0x4446a78e550de2 0x2cc3f7874a899b 0x12bc41d8aeb088e 0x2954478866b09f2))) (q (q (w 0x13ac291874a89d7 0x13ae47a8a5511e2 0xe04284c42b0415 0x358c3f9877307e6) (w 0x238c447857700d6 0x295447888f5018a 0x13e406e84f30762 0x23c22b4c66b095e)) (q (w 0x142647a8a550a12 0x1af43898cef11e5 0x206c1718b1702ee 0xfcc1bd8067055a) (w 0x14241c083a31952 0x179c33987f30ee6 0x15a40eb846111d2 0x13cc2c688c50762)))))) (q (q (q (q (q (w 0x238c33580dd01ce 0x15cc2b68855018a 0x12bc27c83670ace 0xab652a88f111ea) (w 0xab452a8d4f11e1 0x179c25c88e8855b 0xab41d1ca5511e2 0xd9c06288e30ace)) (q (w 0x1632156c4af09f2 0xe8c15684671b0a 0xd9c2b385730a86 0x31447184af09f2) (w 0xab62758a5511e2 0x1af417a8cbd11e5 0x13a428e82e306b6 0x19ac2c78709086e))) (q (q (w 0x23d42b68a5511e2 0xbd60f38ae7118a 0xbf4389857b0999 0x104430686ad1bae) (w 0xbd4474874b1466 0x2ac457388c50926 0x21542b585670ae6 0xab447288f50ada)) (q (w 0xbd60f38a5511e2 0x23c417a85490e95 0x159c2b988f514aa 0x152410542f58ad6) (w 0x15cc47a8a5511e2 0xeb2105c56b0ace 0x1af44798d8b04fa 0x295447882f50416)))) (q (q (q (w 0x15ac2b3857311ea 0x186c140863a8417 0x191435d83ad0c1a 0x200c24a82cb024a) (w 0x1fac357881b0e92 0x19cc47983ef0fea 0xd2407386bd1a8e 0x61447442cb91ea)) (q (w 0x295447885e90aee 0xf443d242f5911e 0x13fc2cd8b23026a 0x362c479435b879a) (w 0x6e45e086bd04d6 0xe8e52a88f110ee 0x34540c380e50399 0xe041c486090b76))) (q (q (w 0xec432083f311d2 0xf5c3d280af0746 0x1c8437c85bd11be 0x19cc3f987730fea) (w 0xd6c471806b11ea 0xbd416588c50926 0x15b442a85670ae6 0xab447285550ad6)) (q (w 0x82c4478a5511e2 0x17f435786a6815f 0x29cc35e85a511e6 0x195c2c4858f11d2) (w 0x23c433987ed0f76 0x37c0e6438994aa 0x16ec68a818701ca 0xfcc47483810c12))))) (q (q (q (q (w 0x2bc1d880150c82 0x1be42de88df0746 0x1fcc3b987f50e42 0xe24471806b0ce6) (w 0xb2c462849306b6 0x15b442a85670ae6 0xbd452a88f10aaa 0x15ac47a820b111e)) (q (w 0xaf2057c2ad11ca 0x25c2b9420b8caa 0x147c6954097836a 0x13bc06e82cd0c96) (w 0x23d436588550ada 0x1fd43a484ff0386 0x239433987ed138e 0x34aa156c5e3018a))) (q (q (w 0x191c42a851f0ada 0xec429f8bd101ce 0x1fac4e38a1f055a 0x31447286730fda) (w 0x211a156c5e30386 0x271c34241af835e 0xe5c53a42cb9402 0x21041ce894885eb)) (q (w 0xd6e17e83090616 0xeba1c4cb3b123d 0x9d44a343978886 0x233c44c816d073b) (w 0x5b42a6845882db 0xe8e1cd831682db 0x440fe846d0c79 0x9c11e80d50362)))) (q (q (q (w 0x194c72285b31ac2 0x157424c839b0ca2 0x1da1e8c7f10a86 0x88c0bd8d61004a) (w 0x93e3f8839b049e 0x1e7c3d380270a25 0x93c35b44118b1e 0x150c2a283d10822)) (q (w 0xf461d187f10aba 0x1cc01282231ac1 0x3141e842238736 0x6c40fe8b6087a3) (w 0xff4111846d1b7e 0xe8c1cd8d3f07be 0xf242ea41fd818a 0x7f61e883a303fa))) (q (q (w 0x1ea44b7824f1cad 0xf441cd81fd0f3e 0x1fc20fecb3b018a 0x1c0e2875b00de) (w 0x1de406a41fd83fa 0x133c26b865d0966 0x3a0fec39b03fa 0xdf417a806f1aba)) (q (w 0x16ac32e84b10e1a 0x7f41cd84cf019e 0x3c242855e819f 0x7f42a380ce8447) (w 0x4a41bd8316819f 0xe4a094c39b019e 0x1b220fec223091e 0x4a2111c7570cba))))))) (q (q (q (q (q (q (w 0x33c111839b03fa 0x263c29088ce819f 0x14142ae80ce8253 0x7f6017845e819f) (w 0xaf2028c05100a5 0x90405640538196 0x90652c85408447 0x782127c02f128d)) (q (w 0x12d41ed42f58172 0xc5e33385010cbe 0x2f64d1864b0179 0x13b42c3848d033d) (w 0x158c20c419f8cb2 0x109418b437d8ab6 0xe0c388431794aa 0x131400f8199094a))) (q (q (w 0x1fb44e38def097e 0x6661168226803f 0x3982113c3210d59 0x8b621685350946) (w 0x5a21cdc5491405 0x363c23e828d079a 0x3a6c2818971018a 0x25c443580e71a9e)) (q (w 0xe8e3af81750a06 0xd521e4c01704e9 0x15e427643d18f92 0x1aa4356864f0cb2) (w 0x33c41b58bb887b7 0xbea1fec0fb0c1a 0x2b1a17dc4ff025a 0x13fc17d8483078e)))) (q (q (q (w 0x241954411818a 0x260c09280fc8013 0x43437886ef138e 0x1014206838100aa) (w 0x1dc20640438086 0x3425b81470086 0x14a400482f10822 0x21fc0bd817501ba)) (q (w 0xbec1e3848309ea 0x3141d182c70c1a 0x1a8c14c400d89fe 0xf1c241887f07b6) (w 0x1ab2021c00d09fe 0x10c17d85490956 0x10e066800d801a 0x34021854d0a71))) (q (q (w 0x34127404387c2 0x151436c864f0cf2 0x3406680430a0a 0x51e1468b6081fb) (w 0x10c2a2809b08e2 0x14142ae81968137 0x2e2c13087608533 0x51c2ba86890d56)) (q (w 0x35c40ba83bf051a 0x1514006809b0532 0x5b2021c0fd0086 0x341d182c7005e) (w 0x5aa006c04301fa 0x10e0ba82c70252 0x2e7c2a2856b13c2 0x10c355409b8a8a))))) (q (q (q (q (w 0x26c1228659095e 0x10e2a2841b001a 0x93c02184f90199 0x10e021850709f2) (w 0x25c204dcb0712a5 0xbfa066ceb11562 0x24f207ec017160e 0x2c1c49780431546)) (q (w 0x894066804301fa 0x3f602180cd01fa 0x24f20a3c0430449 0x1d240a3816b824a) (w 0x3f42f386730fea 0x204c49941478086 0x5843ba85e1030e 0x10c0a3893101fa))) (q (q (w 0x373a0a3c043044a 0x17b4752816d8912 0x5d440880670082 0x10c006859302f6) (w 0x4bc21e429981fa 0x1be44e387bb0b4a 0x1fd43f682b5032a 0x27cc1c386730992)) (q (w 0xa640ba886510c2 0x3f40a3800d08aa 0x2dc3128b72825f 0x3a940b681478b96) (w 0x10c00685ed0bce 0x3f4097816101fa 0x10c0ba87248087 0x3762021c00d058e)))) (q (q (q (w 0x362a07ec175001a 0xabc03640b7816e 0x179c612853d00db 0x17b407b828d1b16) (w 0x34030804301fa 0x17b407b828d1b16 0xef4704406181fa 0xa346c580610b96)) (q (w 0x3dc2f08043001a 0xcd2030c0fd0bda 0x2dc63c412f8076 0x10ac27c812d032e) (w 0x179c07b8061025e 0x3f4021800d0bda 0x257433280f680c3 0x3042ee85eb0d4e))) (q (q (w 0x65c3fe89531952 0x148c27c84fd025a 0x382205bc5450856 0x2572060c7fd14aa) (w 0x30429e831700da 0x10c07e80610bba 0x3dc1468d8b001a 0x18407e809b0bd6)) (q (w 0x362c1a683aa80db 0x1a9c27d8dfd0d12 0x1b458386071b96 0x10c07e8061016e) (w 0x14f4060406d801a 0x3dc02e85e50a92 0x173c551818880bb 0x31bc0ba86770a62)))))) (q (q (q (q (q (w 0x184036824f00da 0x1b601782fe80c3 0x33205bc5670ff9 0x25ea036c06d160e) (w 0x152430686ad05fa 0x18433987f50dca 0x5ac42e40cd80da 0x169205acbe5016a)) (q (w 0x216c4308387056a 0x253a07ec7ed0f76 0x3f2097c9250ade 0x1ab44f085fd02c2) (w 0x1b944bd82fd001a 0x1b403086730fea 0x14f40b084da81fb 0x1b4030804301fa))) (q (q (w 0x1d2406680b502ea 0x18402186730fea 0x4e4122406180da 0x12bc27c812d032e) (w 0x1b4030802f04ea 0x29aa021c043001a 0x24742f680f70ea6 0x351c0bd813080c3)) (q (w 0x58c583893900c2 0x1860068043064a 0x18603080e70449 0x914283802f0739) (w 0x341b4860d13c2 0x1b6432c832519de 0x18603080430a8a 0x193c2b58367033d)))) (q (q (q (w 0xe1c121406d8cb2 0xc0205ac9531252 0x441bd844704de 0x1b430681f30016) (w 0x1b64356864f0cb2 0x10c192800d058e 0x3362bc806d825a 0x2c00881091bbd)) (q (w 0xc9415f40fd801e 0x2d6436941098552 0x4c619284f10c9e 0x16c4098828d0c79) (w 0x10c25b81090166 0x152406680fd0912 0xb1c006812d00da 0xf541f482be8167))) (q (q (w 0xc9405980d70846 0x152c03084bb0086 0x1b42a480cd01fa 0x2ce163800d025a) (w 0x242d880390c79 0x33407e84890166 0x4b4021800d058e 0x260ba806d0a92)) (q (w 0xf9c03c8a85040d 0x1a2c11786930506 0x1cdc36c8b870cb6 0xc940bc817b0b06) (w 0x3403080430976 0xc9405a40398012 0x3dc583892900d6 0x1b42c189e080db))))) (q (q (q (q (w 0x340048061064a 0x172036c0430072 0x17ac04d895d0a1e 0x1b449480f70bca) (w 0x1760068b070072 0x8da004c5830011 0x24356860708fe 0xc94006803900ba)) (q (w 0x1ac70140098086 0x1d344a580f70692 0x29544a0800d123e 0x5d42e782c70252) (w 0x5c02183c90a72 0xe600480610976 0x61c41280671681 0x63432d82bb02f6))) (q (q (w 0xe40e583870bba 0x29544a081750252 0x241e4891f0a72 0xc9403084bb002e) (w 0x26163800d0086 0x1ddc006c5dd0319 0x24bc5a68a550ce2 0x31bc0e58c6f005e)) (q (w 0xe401784588073 0x1760fe85388073 0x256c03185330815 0x1dcc3ca811719a6) (w 0x1ee43e086f9143e 0xe1c2c585dd0f86 0x387c4df820080c3 0xb4c6ba85fd030e)))) (q (q (q (w 0x24bc2ee858b00c2 0x452a8c6f1282 0x150422c8943058e 0xc74017893f1082) (w 0x23c201cc0390642 0x251a036c5c918de 0x2092059c02f18de 0x16c37885f502e6)) (q (w 0x17741c387d110be 0x13145048840816b 0xe1c05a85290a96 0x29543bb802f125e) (w 0x1b405981cb0a72 0x117c01c82970012 0x15140fc4039805e 0x2954034877680db))) (q (q (w 0x3dc05985390042 0x2ce0fe80218072 0x3da012c02515e5 0x177416940b58e62) (w 0x233400988ce819b 0x2ec52a87768027 0x72c0f385df0bd2 0x35e3038b7a8177)) (q (w 0x13740e58b3b1091 0x10c4244824081fb 0x35e30380d719be 0x42635282410861) (w 0x32dc00383af0725 0x1a9c2c3860d158e 0x19d4327849914aa 0x1a4420741318a16)))))))) (q (q (q (q (q (q (q (w 0x18f41bb87cf04d6 0xec423682c30b8a 0x4c421884490212 0x142c24c86750caa) (w 0x8405d858b123e 0x250407e80d70396 0xe2205dc67114aa 0x9c2010c6710042)) (q (w 0x9041198a2105ca 0x10c407e80bb0912 0x843038cdf0a8a 0x70c00488e7067a) (w 0x864a58a551282 0x1bdc2fa879d1049 0x1d341ad897b0e7a 0xf8401c86070076))) (q (q (w 0x239c01080f70c3a 0x2e6c46740218012 0xb2c3f640218042 0xee10480f68073) (w 0x3da05dc28d01ed 0x1cbc34140d7834a 0xe2f1800281fb 0xada060c3a90181)) (q (w 0x3da084c18f135e 0x183c11341319472 0x126451041398a96 0xca430d84f682c7) (w 0x162c2a4860d0c76 0x318c27a896117ba 0x13fc096817d014e 0xc7419089570932)))) (q (q (q (w 0x5b624387a482d7 0x62601180090f69 0x1eca0c6c02f0f59 0x5b20c6c18d04a6) (w 0x1ff20b6c7ad0312 0x634085816d160e 0x108c20e87ad0852 0x5b601780208217)) (q (w 0x17320c4cb030859 0x106c28c418d8906 0x65e1528228832b 0x5a20cfc5ef0c05) (w 0x17c44dc4169818a 0x72e2f787d2834b 0x9020f9c4cb0859 0xa1407b41f98d4a))) (q (q (w 0x6760ce80f683fb 0x3da104c27b01ed 0xa3c07b42258516 0x8a613e80f6844f) (w 0x3da03ac07501ed 0x68c07b406f80de 0x73e0e780f68347 0x3da0e8c1d101ed)) (q (w 0x76407b41d383a6 0x75e0eb80f683b3 0x3da0d0c1a101ed 0x1cc07b41a7834e) (w 0x7560ea80f680e7 0x3da100c20101ed 0x81c07b41ff83fe 0x78e0f381e281ef))))) (q (q (q (q (w 0x6c20d9c1e70365 0x79c03b41b183ce 0x79e318810a80ef 0x35c2db42079226) (w 0x79c5838912845f 0x8de36189128467 0x134c120c6530ce9 0x35606a820706f2)) (q (w 0x904316425382f2 0x1e9411b837901aa 0x81a06ac10b04a6 0x1ed206ac0d50a0e) (w 0x15341dc8b9b1596 0x3543c582330f66 0x4da06aca550f6e 0xc2c11987b308de))) (q (q (w 0x2e6c3da410b8216 0x3543d2810b026f 0xdba06ac1e71226 0x1a409b410b9692) (w 0x29543db8b3b0f0a 0x81e0778b46826f 0x8bc5cd87830f6a 0xde459d8785026e)) (q (w 0x29543db80d506fe 0x2a2c11e820081ab 0x4de30d81b90c6e 0x244c06a8c6f0f15) (w 0x35458387b281ab 0x79e0f380d59226 0x8ce063804f12dd 0x92211bc1d703fd)))) (q (q (q (w 0xbb211ecba3036e 0x178c03780f70176 0x190a0dbc1b712be 0x75c07b82418176) (w 0x1a6c2f4806f12e6 0x77c387425392aa 0xf3c25e41df83aa 0x77c12980cf036e)) (q (w 0x7f40d081fe836f 0x144397864284a7 0x38ac129821f0556 0x19b42c7804912e6) (w 0x2e8c124823d0bda 0x1460ef81b71256 0x94c10f82ab05bd 0x6de336858f1c56))) (q (q (w 0x2fd40d3824103fd 0x8020dbc973036e 0x9c01485bb0c5e 0x68410041df97ea) (w 0x79a0d0c0bb133a 0x1ada013c0270b52 0xf640db81df0342 0x19b42c785d108da)) (q (w 0x2e8c124823d0bda 0x66c35b41a19256 0x1df20d0c1a107c2 0x1440d041b78932) (w 0x6865a2884680a3 0x77e4b1854d11d9 0x7f60fe8229043d 0x1ff205bc56b016d)))))) (q (q (q (q (q (w 0x18fc4b7860d0826 0x140431c41ff8d7e 0x18241d085ba847b 0x94e25786148483) (w 0x2d5c31f80bb0351 0x24ac24981950c12 0x94c20f891f005e 0x6a628285430742)) (q (w 0x23ac137c0bb0c7d 0x18242da82490d86 0x94c20f8493032a 0x178428285430742) (w 0x6520d4c1a90bda 0x89c31f4249883e 0x1bdc138c5f51056 0x23c418582b90e7a))) (q (q (w 0x1a9c4b7826f0926 0x61c06b845b0cae 0x179424982410c12 0x6a4494824912ba) (w 0x14142a1841f0836 0x182413741a98a0e 0x7b404342418926 0x21a016c02d0362)) (q (w 0x16e46d6802b02f2 0x32742e0402b805a 0x16e430d85890bea 0xac143823b0c76) (w 0x6a4415849308a6 0x90403488d90772 0x251c4ae85051252 0x141c2a183a104a6)))) (q (q (q (w 0x1e62015c17b0c12 0xe841298947005e 0x141c01588f10a86 0xb612f85d88057) (w 0x792015c2490055 0x342c0554087917a 0x6a61d38af28157 0x35659a844501a9)) (q (w 0x92024c04919a1 0x11402440258052 0x1260eb80f6808b 0x8020f2c3031b55) (w 0x1020f6c2db046a 0x1194087423580ca 0xc6c0e78196821f 0xfb466c423b85c2))) (q (q (w 0x9262c580cd1c2a 0x4c201cc0390ce5 0xea12fc06f03aa 0x744023821f033a) (w 0x9be0ce8200843f 0xbac4f08e8b0b31 0x38aa13ac4fb0c0e 0x440f3427b83a6)) (q (w 0x14f4005c00b001e 0x362c6c4400f8a92 0x195c0fe85b3154a 0x181c4f08cbd05e6) (w 0x166414986728023 0xc7417e82cb0fda 0x122431f81fd05ca 0x24f40088529001e))))) (q (q (q (q (w 0x5f213ec6070d82 0x88427a80990eba 0x89c114809d0c56 0x6146e8812d1442) (w 0x117c13e84ff0932 0x9f6360835f005e 0xa0e36083731259 0x2a40be427d84fa)) (q (w 0x13d420680990eba 0x96c04e862b0442 0x6146e8812d1442 0x117c13e84ff0932) (w 0x266360835f005e 0x271c3dd805b0511 0x19cc3fa87ed0df2 0x962110c6c11232))) (q (q (w 0xa0c110427d8a52 0x263448b895704fa 0x18f2110c6c1125a 0x36c2c4863707ca) (w 0x74c313827b0452 0x18d4114809c84fb 0x287c0b542839cd2 0x1fac06e80550732)) (q (w 0x19cc6be80410fda 0x2f741cd860d0506 0xd7c695887f0ada 0x88427f812d0932) (w 0x11f4017845f127a 0x1b0404c895712c2 0x3c6c284f482d7 0x264110847d02d6)))) (q (q (q (w 0xbc22f86c1127a 0x189c2b681ee82d7 0x2a4356863509ca 0x2b1c31f814d0892) (w 0x12640b583cd036e 0x24f404c822109fe 0xbc22f835f0d82 0xfe323803e8133)) (q (w 0x7c25f85111a2a 0x2401188cc82d7 0xe0452f41ef91ca 0x8864f085f905fa) (w 0x12941f681991815 0x162c55380cd098a 0x8844748a731662 0x271c3dd8a1f0ee6))) (q (q (w 0x1fb43f587f30dca 0x237c34786730fea 0x420ccc8e30bc2 0xa1604c88e3064e) (w 0x375c21780bf0ae5 0x17f411586051352 0x3840668d750faa 0x1fd43f686f90f76)) (q (w 0x237c34788c50ce6 0x19fa070c58b0bc2 0x15cc30683270452 0x38433782a5017e) (w 0x2640f7802f08be 0x33205fc3ad0bc2 0xfdc2fe876f0f76 0x206c34480670d4e))))))) (q (q (q (q (q (q (w 0x11e4249849f0ae6 0x178404c81ef017e 0x18d42fe8432817f 0x29cc05f84890c52) (w 0xeb4142859111d2 0x238c47585e10332 0x2a9a05fc09903de 0xd4446885fd196a)) (q (w 0x1b944e387bb0442 0x232c33987f50fda 0x19041d881e881c3 0x1dcc1b6806704c6) (w 0x3340bd87c11032 0x1c542fe856b0c52 0x27841cd86ad11a2 0xeb4192868904fe))) (q (q (w 0x1a8446980e10db2 0x2fc00480231196 0x2640f7802f08be 0x7e42c08aa4817f) (w 0x334c0b540cd81ae 0xc3c37c89c7143e 0xe43fa87ed0fd6 0x144201cc5e10ce6)) (q (w 0x287c08984bf007e 0x1fb43f586f9138e 0x178403585970fea 0x33412c88e8807f) (w 0x2b6c2f08039007e 0x237c47688e311d6 0x1154294809903de 0xe605f800f0912)))) (q (q (q (w 0xb2c669830f003d 0x7e33987ed138e 0x1a7c089c10f09d9 0x160c006864f0cb2) (w 0x7c19280cd11a2 0x234c41b803f0176 0xb4400088cb0d42 0x122401c80090046)) (q (w 0x152c00784550ad6 0xbc22f80bf0a52 0x6c2006c09903de 0x204c60686e3006a) (w 0x7e30380110b1e 0x23a453985e7048d 0x7bc471800d003e 0x181c17a40398132))) (q (q (w 0x179c193827c807f 0x189c01f88e914e6 0x7bc4718039075a 0x117c006866b0132) (w 0xb423b4039805e 0x1c542b5848907a6 0x195c34486270736 0x38436c83ad064a)) (q (w 0x240118275143a 0x19ac04c81ef0072 0xb6017845f001a 0x23a466985e70b5d) (w 0x234201cc52911c6 0x8c0a388cb04b2 0x3c2cc80390012 0x7bc006802d0a52))))) (q (q (q (q (w 0x178c55d400d8132 0x183424c88eb0506 0x21fc2b9812311d2 0xbc22f84ff025a) (w 0x34aa016c099001a 0x9940ac4039815e 0x18ec50f80dd0c36 0x231414087eb1a9e)) (q (w 0xc84156817d0ce6 0xa0c016858b075a 0x23a401c825111d6 0x15cc1cd860d0246) (w 0x15b443f812d0132 0xbc22f84ff1a56 0x8d2016c00d0932 0x183440c82831b62))) (q (q (w 0x3a6c17d817b07fa 0x21fc01680090046 0x3424c802f08be 0x25c62b8278805b) (w 0x152427f812d03de 0xbc22f800d052a 0x64a01cc02d0132 0x353a01fc56b0c4a)) (q (w 0x240118e9b1b62 0x13d406e803f0072 0x117c006802d001e 0x114056400d805e) (w 0x96c2eb817d03ce 0x18d404e82670e4e 0x11344d4856d029e 0x914654830709ca)))) (q (q (q (w 0x12bc1b486391236 0x148c06285450302 0x3427c812d0856 0xc62016c02f08be) (w 0x1a2c122817d014e 0x1b40a78ca90d4e 0xc1c2c3856d0302 0x12bc01683671236)) (q (w 0x10ac29180c5025a 0x117c006854509f2 0xbdc020402d805e 0x232c0bd881900ce) (w 0x24011800d018a 0xe6017845f005a 0xd9c48d8a1d0081 0x232c40c80670072))) (q (q (w 0xb4004802302f6 0x13e4062842b025a 0xbc22f800d095e 0xb60718cda801b) (w 0x21a201cc00d0d6d 0x1b64af88db070a 0x25e4af806911b5 0x80204cc3a500f1)) (q (w 0x122400540a7843e 0x2fe00680ec815f 0x24f2070c00d05dd 0x4aa071c00d16b6) (w 0x341ca40ed801a 0x1af40b0886a8247 0x25cc2ca806c8257 0x1be42fa813a80db)))))) (q (q (q (q (q (w 0xe400686730fea 0x6b209dc0bf01da 0x4ec35e80390bea 0x2fc33987f50df2) (w 0x67439740bf81da 0x2ec11d836d065e 0xd7c55889ac8277 0x51e00689730072)) (q (w 0x12402880550081 0x2ec0a388db03ae 0xdcc00680bf0072 0x19c270404181da) (w 0x5e40bd884b105e 0x3b401c8123052e 0x86a028c0410d7a 0x15442581870626))) (q (q (w 0x75c09881790402 0x2fc01c80bb00a2 0x3b41b980410d7a 0x80406b8ba28083) (w 0x316c6a281b91a8e 0x262028c06701ce 0xa9411d80490872 0x5ec416805111b6)) (q (w 0x13c0ba866b10d2 0x2fc076800d12e6 0x12602080390176 0x80401481d900f1) (w 0x163c06b822f0076 0x75c13781968053 0x26340b288dd0cda 0x21ac0bd882f0052)))) (q (q (q (w 0x2ec02486bd02ea 0xe402080bf01da 0xa41b980ec8053 0x25cc55888688053) (w 0x1261898a0a8083 0x1af4435884b01ce 0x48c0ba81790082 0xa41f0800d0336)) (q (w 0xfec09140418072 0xa41f0800d0336 0x48c0ba812b0072 0xe401483e10336) (w 0xaec130831a80a3 0x90406b82d70402 0x5d41f0819b0d36 0x2ec31e804101c2))) (q (q (w 0x3401484990072 0x3914043407980a2 0x8041c084a104c2 0x14d406b8d0d15a2) (w 0x21ac425847d01ce 0x5d427f80790d7a 0x66c09180e301c2 0x18f40bc804107c2)) (q (w 0xa424c80390176 0xf34563407980a2 0x2ec6788079030a 0x38427f84990072) (w 0x178c02840798052 0x5d403686bd12c2 0xf84006819b0246 0x14603c80390052))))) (q (q (q (q (w 0x1dc18d858115e9 0x2c40bd86270366 0x6dc01f81330da2 0x166c335818501f6) (w 0x13fc03c805108a2 0xa400680e10932 0x1da201fc0390082 0x98403981e70636)) (q (w 0xc4100803b008e 0x1af424c80bb0c7a 0x10401c800d009e 0xa401f80c50976) (w 0x5ec3ff8c02808f 0x48c4ab80ef0bd2 0x33c119819b0d7a 0xfc062845f008e))) (q (q (w 0xe401483e10082 0x674197400d801a 0x75408385f28053 0xa619680288073) (w 0x2f201fc4e711c9 0x1d401d4041938e 0x74c07b4047844a 0x13a4248404f8452)) (q (w 0xe040c387a880a3 0x2a9c51482b912a6 0x6543fe406d9402 0x1de2f589530a1e) (w 0x1e60c0814f06d1 0x25c458389390dbe 0x28a43a84087960e 0x9dc22983650702)))) (q (q (q (w 0x5dc17e882b02a2 0xd04502860d0926 0x4b431c88670ffa 0xdd4514409982de) (w 0x45c10d86f1030e 0x254c4f0860705fa 0x13fc494806b07d6 0x7f46c540998132)) (q (w 0x18e43fe8a05063e 0x17d436640bd825a 0x19ac13d81ea817f 0xbf42ee804d12ba) (w 0x2fc378806d00b6 0x24a40088953070e 0x12ec04c80bd09fe 0x2c1c0438529009b))) (q (q (w 0x254a02dcb070dbe 0x25c2043c92907d6 0x1c4a02dcb0700b6 0x21c49c4099962e) (w 0x78c2918491003e 0xb6c08384e9164a 0x18346eb89a905ba 0x7c41b2401f816e)) (q (w 0x1bdc3a782b9021a 0x1d0c3a389831402 0x7c46c812501ce 0x1c9c1a0857d02fa) (w 0xc24433839b0132 0x211c3cc80b712e2 0x362a00fc35f0ada 0x1e6400f817d044e))))))))) (q (q (q (q (q (q (q (q (w 0x7e1af856d016e 0x1bc44a98a010081 0x14d43bf83eb12de 0x13e427f89391252) (w 0x106583805b108e 0x139409686390015 0x10404cc799010f 0x14a4583805b003e)) (q (w 0x16c00f80988083 0x289204cc529160e 0x92c056818300f6 0x1ee184815b011a) (w 0xd9403d811903fd 0x1c1c3a883410ac6 0x20ac113849f00aa 0x1645e386d50bea))) (q (q (w 0x18c1c8877b08aa 0x1b43788111022e 0x258c488830912de 0x219c1c8880d0d8a) (w 0x45c415806302e6 0x1bc44a981110bea 0x14d44b7806d0022 0x24e4494852d0a66)) (q (w 0x10404c84f909fe 0x16c42383091222 0x1342020c529160e 0xc442a940598156) (w 0x1ee1048c4880b7 0x1494500813d0565 0x49407383490e86 0x19ac698408d852e)))) (q (q (q (w 0x2401188d88133 0x159c2b5820e8047 0x1640e28dde8157 0x1662578d0b09a2) (w 0x14d449c84f90c72 0x8c4b78529108e 0x23c40bc804111e2 0x94a070c3e10082)) (q (w 0x14d449c863f0896 0x8c4b78529108e 0x124c02088f10176 0x23c40bc80e1016e) (w 0x399449c40e18082 0x38e011896f018a 0x254c0c782a10875 0x257402c80ab0afe))) (q (q (w 0x18e4423802312de 0x13e402c40ed89f2 0x1f41c586da80b3 0x43406f80e5039a) (w 0x30c378871b0e76 0x1dc4a9818f0796 0x15542b380ab011a 0x20ac07685bd00b2)) (q (w 0x5ec31c886712e2 0xc4c49c84f902ea 0x244429488470a6a 0x384035802312de) (w 0x10447880e31252 0x2c1c02088f102f2 0x129c252851a8083 0x5543ac80a480b3))))) (q (q (q (q (w 0x19403e810d0722 0x3e40054077823a 0x322046c4ff09ea 0x4944d940a581ce) (w 0xa5c6a687351306 0x25c4478802312de 0xea064c8f11cc6 0x18fa012c1a7004a)) (q (w 0x175470d40df8c22 0x168c2cf810f07e2 0x1dc415c869d0bfa 0x1bc437a8a010ff6) (w 0xec4012810d12a6 0x2bac2df8c4d01ba 0x19bc49480bb0082 0x23640bc88470626))) (q (q (w 0x12bc011896f0192 0x23c40bd8a9709f2 0xedc23d8462804b 0x55c03f8b1102fe) (w 0x50c0a286b30696 0x1bf4500805f0dfe 0x43437886f90de6 0x37c174405f8626)) (q (w 0x10bc4a9805f01ba 0x1e0405b857f0156 0x20ac54b80250aaa 0x1040ba817b10ce) (w 0x24a405d891112c6 0x32446c8179108e 0x23c4011896f0d02 0x24e416589d8804b)))) (q (q (q (w 0xc4c4948041004a 0x8c4b78179108e 0x25c4478817b1056 0x25c4340843e804b) (w 0x8c4b788d9052e 0x211c2fe80c51272 0x9405d8cf102f2 0x306459c405f91e2)) (q (w 0x1fe0f380730076 0x3fc058c0b105d1 0x17c12f807f042a 0x2ec01284ff02f2) (w 0x211a012c8f10046 0x5d44338179014a 0x2364478802312de 0x23a02fc02500d6))) (q (q (w 0x67c0e5834b0ac6 0x1a7408f807d0102 0x50c0a2805b03ca 0x1bf450087fb0e0a) (w 0xc4c08686f10dde 0x1e04055405b8d02 0x164c02d80dd15d6 0x25bc48889630082)) (q (w 0x19bc012806b0046 0x20ac0ba886700be 0x23c40bc884702f6 0x514051807680bf) (w 0x1bb437b86e10286 0x424061873b0e7a 0x1de189806b031e 0x1dc4a9805f12e1)))))) (q (q (q (q (q (w 0x219c0bc882b108e 0x258c020817502f6 0x23c4011896f1222 0x1dfa02fc929004a) (w 0xc4c03bc2cb0de2 0x23c4011896f0082 0x398c012805f1272 0x270c3a2405f91e2)) (q (w 0x16a03ec0e71a3a 0x23441580dd00ca 0x10421d860902f6 0x164c24c891112c6) (w 0x1f446c81bd0cde 0x5d4433818512ba 0x23c4011896f004a 0x257202dc97100be))) (q (q (w 0x29403e805518c6 0x187c00e8c1480fb 0x762fd85df0b16 0x166c0a68b250161) (w 0x17fc00e895d079a 0x104340869d0c02 0x13fc062891112c6 0x25bc42383130932)) (q (w 0x23644b889530046 0x68408e811b00fa 0x1b844008143028a 0x1cf43728a1f0f7e) (w 0x63c06187350e76 0x211c189805b12a6 0x94011896f0082 0x5d4433849909fe)))) (q (q (q (w 0x23c40bc805f11e2 0xd3c00f84f0803b 0x12bc27c85230a8a 0x21a012c01d1272) (w 0x16e27c85450156 0x372c378848904e1 0x16c49c801100da 0x7202fc9290c0e)) (q (w 0x1f64b8806d8d7e 0x211c184805f0f31 0x151469d405f803a 0x24e401285230856) (w 0x20c2ee8c04804b 0x11d411b86e912ba 0x89c46c829b030e 0x1cfc4d182b9028a))) (q (q (w 0x15454b806300ce 0x2ecc37287030f7e 0x334c1c387970f26 0x18e18489291222) (w 0x9403ec07d12dd 0x211c02f895300c6 0x42012c01d0082 0x743cc854b00f2)) (q (w 0x2ec405f4011804a 0x10403c8939070e 0x9400889530f32 0x24e2008c929003a) (w 0x7c043402580ee 0x1f427c801d0a8a 0x1044238309004a 0x25c2008c011003a))))) (q (q (q (q (w 0x152c03c8939009a 0x743cc8011003a 0x16ec24d80888023 0xe7c0d38037081e) (w 0x1974626402580e6 0x372c046801f0ed6 0x7433781bd164a 0x13fc012801109fe)) (q (w 0x9600880c501b2 0x9ac46c833d07e9 0x744238dd1004a 0x5a2012c01112e2) (w 0x13fc0968d8b036a 0x34ac14a8448806f 0x89c0be856d0083 0xd7c24c8025006e))) (q (q (w 0x4427f80c5003a 0x152c05e402580fa 0x1b7c012801109fe 0x2362012c01d12e2) (w 0x96c47b809d037a 0x37440c28a2112ba 0x12644238025003a 0x1a1a02fc01112e2)) (q (w 0x6e406e83cd0ada 0x29b417c895d10ce 0x24e400e84ad1316 0x18e0128011018a) (w 0x6f46e5801f1a55 0x1cd44c1806311b2 0x25c402f8953082e 0x7442380250022)))) (q (q (q (w 0x7c036896e803f 0x152c026401f92e2 0x25c40628939003a 0x25c436f8011003e) (w 0x295c2624011803a 0x12fc02c8c16803b 0x1bc437a89c70ee2 0x2a00ec06b003a)) (q (w 0x7e2b580ab0a86 0x2112008cb070021 0x964a683f90382 0xae060802b0ff9) (w 0x13600886e7128d 0x188410682550241 0x1aec07886fb0fb2 0x202c34a879b07ba))) (q (q (w 0x1d24377870b0f42 0x4941d98d390e8e 0x3a408080490692 0x284a024c5610d02) (w 0x219c07483131652 0x25bc00889471362 0x23c202cc8f10046 0x164423805f82f2)) (q (w 0x164729804c80b3 0x1663118538809b 0x18e2ac811f0a2d 0x1b647886bf0dcd) (w 0x17a039c5450a71 0x3bc469405f8d7e 0x844a4407794aa 0x1fe399896080fb))))))) (q (q (q (q (q (q (w 0x217a040c9dd0cf5 0x1cd44c1812502ea 0x44473894b12f6 0x20c189850c8107) (w 0x239c4a5807d119e 0x1345cd804d0022 0x134008807d0d7e 0x5b2041c0111296)) (q (w 0x7ba044c04d0022 0x28e02680c718de 0x29600c83131c15 0x295449983b90202) (w 0x24f4026854d0106 0x19f42838b9b119a 0x31bc47240ab809a 0x28e02680a30156))) (q (q (w 0x16742168d430149 0x2960268b9b0106 0xbf41b68337130d 0x5d44c788dd0032) (w 0x13405d80a51736 0x149c3b240a58106 0x20c21688c5052e 0x2ac6a188f48157)) (q (w 0x28c0528083118a 0x20a051c04d1736 0x66051830b0032 0x134008816d018d) (w 0x22420040198032 0x6402688dd0146 0x234a00cc04d1736 0x13452a88eb0086)))) (q (q (q (w 0x1a463784d48087 0x20c02680110086 0x182c70540118032 0x234c03b82970092) (w 0x4404b806b11d6 0x640268a550106 0x25e42b08e208023 0x2b8c03483b900d6)) (q (w 0x1a446280830032 0x4604180190022 0x134008854d0409 0x9463788488023) (w 0x4403583e10546 0x960268a550032 0x10e2168c6f1199 0x13401280690d7e))) (q (q (w 0x9600c80110106 0x10b46378b3b1239 0x4401286bf0093 0x132008c04d0106) (w 0x2372012c0110fee 0x64041802500d2 0x4447a40198022 0x4602680190a9a)) (q (w 0x4459d83611195 0x46041804d0032 0x2a00cc56112f1 0x2e6c0264025892e) (w 0x5c0f740118022 0x1360b7886a802f 0x1de202839307bd 0x802008c00d0021))))) (q (q (q (q (w 0x20e0dc882f044e 0x22627c8545010d 0x79a04bc493015d 0x15ac08940a387ae) (w 0x2112052c00b047e 0x18ca055c95f07f2 0x10b448e40af86ae 0x2ec31e40b1923e)) (q (w 0x414337808c817b 0x30612d809c817f 0x13f44b740c3837a 0x34c0d440c9801a) (w 0x16e02d80c881b3 0x32600880d71cbd 0x344b7805b049d 0xb92070c0c701bf))) (q (q (w 0x5b2071c011063a 0x16e07080df00b6 0x32b206fc00d11e1 0xb2206dc0db08f2) (w 0x344b840e19306 0x12a4297806281cb 0x14e154805280c7 0x14a06cc01101b1)) (q (w 0x38e410040538022 0x14c05d83c10076 0x14e478801101ae 0x3b60068e5300b5) (w 0x7a029c00d00a6 0x7e27c8aeb01f2 0x1ac0ba8c5b10cd 0x24a435f88f10386)))) (q (q (q (w 0x33c029805b12e2 0x1c8c59040f1801a 0x175401584d1096a 0x3c44ae866b06ce) (w 0x344a384af09f2 0xd2409f402b8022 0x16c35f89b301e3 0x24a4029802b00d6)) (q (w 0x344b8800d019e 0x3fc08381e68057 0x19bc27c801f01b2 0x3401588d9128e) (w 0x5d410b8866803f 0xee4029806b00b7 0x25740678929003e 0x236407688f10172))) (q (q (w 0x25c4008802b001a 0x130a00fcc6f001a 0xe940f3402b9306 0x14e00883230e5a) (w 0xec029806f1af1 0xc8c05d82c50b02 0x14e00880d7003e 0x33e08884e301e5)) (q (w 0x24e203ec42d00f9 0x122406640d9801a 0x32600880c9001e 0xaf2066c0110575) (w 0x4416040ed8022 0x3de00882be81e7 0xb0a07cc01105c1 0x4416241018022)))))) (q (q (q (q (q (w 0x32e00880ca8213 0xa92069c01101a5 0x44153410f8022 0x466008831c8227) (w 0xcb208dc0110641 0x4418d411d8022 0x4860088468823f 0x1502091c011098d)) (q (w 0x442b241258022 0x4ce008825c8257 0xcc209ec0110bed 0x4435c413f8022) (w 0x51e00885d6828b 0x1b3a0a7c0110d91 0x4434941518022 0x55e00886ea82ab))) (q (q (w 0x5220acc0110e2d 0x4438f41498022 0x5860088a6082b7 0x14aa0b2c0110841) (w 0x4436b41698022 0x5de008874082d7 0xeb20bfc0110431 0x4406841838022)) (q (w 0x5c6008817081a3 0x100a0c2c0110ed1 0x443b6418f8022 0x65600881dc8327) (w 0x2e20cbc0110355 0x440f040b98022 0x66e00883fe8333 0xb5a002c0110009)))) (q (q (q (w 0x44105419d8022 0x35e00880d6833f 0x4e207ec01101f9 0x440d141398022) (w 0x2d600880b48343 0x29a014c0110051 0x4409d40a78022 0xe600880388277)) (q (w 0x382008c0110475 0xf140cc40e18386 0x25ba0ccc01f0336 0x32658380c9001a) (w 0x66e58380e50d7e 0x58c6e88121110d 0x14cc30f412181c6 0x144413985c30a5a))) (q (q (w 0xed40fb8649053a 0x38438e80eb147a 0x2afc4e38983143e 0x179437886ef0dea) (w 0x484494877f00d6 0x258c4b78149108e 0x7c0e1800d1272 0x38619e8b070002)) (q (w 0x25bc30380e30331 0x2c1c070800d12ba 0x66c35f8b0701ca 0x14e2070cb0701ca) (w 0x3ae00f84bd02da 0x35c00f81770ced 0x3435f80ea8243 0x2cec4b840eb81c2))))) (q (q (q (q (w 0x5b4090897082db 0x3bc71d82ce82db 0x66419d804c8333 0x25ac0e1822d1096) (w 0x19ec040893d1b8a 0x5b400f859312e2 0x295403f894a809b 0x3ac0b6804d12e2)) (q (w 0x13600080e1001a 0x2061f7817b1055 0x211c29a83711365 0x23c4004896f02f2) (w 0x7c0068939009a 0x2c1c0068971160e 0x3ae59d812081c3 0xe343b28535019d))) (q (q (w 0x1f407780eb0386 0x23941dd88e70946 0x14d456940cf803e 0x6bc251812180aa) (w 0x251c49c80ef0076 0x35c07580bb00a6 0x5b600f8009097a 0x24e4251838d1d61)) (q (w 0x341f0854d128e 0x1a44944199803e 0x117442f419b928e 0x1a40c38175024e) (w 0x66c33b854d02ee 0x33c0b681c30332 0x134070800d003e 0x23ac52a83ba819f)))) (q (q (q (w 0xec09081ae824f 0x7c06b80bb00a6 0x20aa01dc9470946 0x20241f786bb0522) (w 0x37ac69c87a10dde 0x26cc07783490ac2 0x251c07784a30076 0x12f434083e10a9a)) (q (w 0x7c1a981270012 0x5e40d7403b801a 0xd4c4a3892903e6 0x158453e4053803e) (w 0x1ac07788630243 0x29542a6894102ea 0x49c01d816d00a6 0x3400f80cf06a6))) (q (q (w 0x25c201dc04d01c2 0x23d40b680690a9a 0x13401d894b001a 0x1fdc4b8404d81c2) (w 0xee006803b009a 0xec583800d11b1 0x214c0948120809b 0x23142a6817500d6)) (q (w 0x236c46c80eb0d7e 0x13426a88cf0026 0x237401d801f119a 0x2c1c4ae40138076) (w 0x12f403e85388077 0x13440281ae809b 0x7b2029c9470946 0x2a940928651039e)))))))) (q (q (q (q (q (q (w 0x35c087801f1276 0x13203ec013016a 0x7c03e80c9001a 0x136075800d1ca6) (w 0x2ec08f81cf0401 0x4458380de80fb 0x13400980b50cde 0x3ac03e83ba8193)) (q (w 0x4c05a80d7003e 0x24e2026c0c9009a 0x4c337800d0cee 0x30c46c0407d803e) (w 0x30c6e840b580ca 0x30e00980b902c6 0x18a40ca8b2505c5 0x195c344815104ca))) (q (q (w 0x43c65e89e10306 0x2c42064c0130cde 0x13140a184550706 0xd8c0648529001e) (w 0x9dc415849f0c76 0xb44135826d04e6 0x181c48882c709b2 0x271c37e8929108e)) (q (w 0x1f40a4877f0de2 0x1f602680130186 0x404064cbd31729 0xbf40c3839b16b2) (w 0xd0403e8365084e 0x1794303810f003e 0x1c7405c895d1252 0x1dfc37b87550dea)))) (q (q (q (w 0x1f602680130186 0x33e02682771cf1 0x65c09f839b0191 0x61c0578213023a) (w 0x33c57e84270372 0x1bd438e807d10ce 0x38c494877f0bca 0x25744b786070186)) (q (w 0x2e4087801f001a 0x1afc072804d0026 0x2b4245802480fb 0x3403e8970804b) (w 0xc4b8407d960e 0x13400980b912c2 0x362001c01f01b2 0x17425e40ad803e))) (q (q (w 0x17635f807d003e 0x1f402e800308b1 0xfa001c0131736 0xfe47588f10bc6) (w 0x7432387cd07c5 0x2b4c2f280571a1a 0x2d8459689290efe 0x2574026859302f6)) (q (w 0x25bc29a80130172 0x211c00188f10046 0x55c17e8b7104ae 0x2c940dc812b03c6) (w 0x3cc16d80dd020e 0x23c44a3818f0cde 0xb1c16880ad001a 0x13400980b9021e))))) (q (q (q (q (w 0x5e4029401d8006 0x3449c886701d2 0x7c00e84d90776 0x7c01f40538006) (w 0xc02680130172 0x14a001c01d09b2 0x4c5cd800302ea 0x6140aa81e68007)) (q (w 0x32c06981e68027 0x34c0d080ec803b 0x32c07f8192803f 0x43c01c801f03ce) (w 0x684084401f8cde 0x1bc0e88130807f 0xe40088012809b 0xfa009c10f0cde))) (q (q (w 0xfe0c281e701a6 0x14e03781d90261 0x15e1c78a6f1791 0x17618a83050e55) (w 0x14c02683970811 0x2ec003806f079e 0x177412440078006 0x88a026ca1f0ee2)) (q (w 0x1c31f81a1013e 0x1d424e80470c7a 0x14cc02640078176 0x2ecc37786f50a5a) (w 0x14e0e18c5a808f 0x3372037c1230365 0x162c2ee8d5b026e 0x130203ac0030772)))) (q (q (q (w 0x1264020407d8006 0x106001808909fe 0x7f42b5800f02fd 0x2d2020c0370082) (w 0x3404d409f84ee 0x1f204dc003127e 0x1f635f809b09b2 0x21846378e711261)) (q (w 0x26c03e88e902ea 0x1f6001800d12a6 0x49400786a510ad 0x51411e800a8137) (w 0x2e28183170a96 0x26e09282810135 0x2f2056c1fb0f89 0xd741b640af8932))) (q (q (w 0x51c63a40b581f2 0x2fa05cc003095e 0x75c5c840bd89ca 0x12dc07f85a902d2) (w 0xe4014815503ce 0xa6001810f0cde 0x4d4591865d0145 0x126427f8d5f079a)) (q (w 0x2fe00e87e68147 0x74685853b18f5 0x15b404c810306ce 0x26600184f9095e) (w 0x2544d480450049 0x113400e817d0452 0x9143ef81251952 0x148c21581810a8a)))))) (q (q (q (w 0x12bc27c80d106d2 0x256a061c0030082 0x1bbc4e38983194e 0x30c49c81110de2) (w 0x24a4004815301ce 0x30e10e8b070082 0x1045838173152d 0x191c22b84348193)) (q (w 0xd944ad83f707e6 0x271c3dd87710eaa 0x1bd437b82fd0a5a 0x45c1218bb30de2) (w 0x211c49c83870192 0x219c2b6816f0112 0x2c1c02089290186 0x32e1638001043a))) (q (w 0x46c50280b71a55 0x2c1427740cf8a96 0x6740da80f702aa 0x4b4062839b016e) (w 0x87428180cf09fe 0x1af 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,229),(2,120960776315013),(3,532378297377613492784093863976),(4,16980123703),(5,139104932782237),(6,121),(7,16980353230),(8,1107991623890296872),(9,968391030826524712),(11,139102448705600),(12,4685864846374794870792),(13,11953868503918762827785),(14,14295408774),(15,968391030759415848),(16,139104932773974),(17,139104865493112),(18,8043573129395905331336),(19,7932924201697455186054),(20,1139528915842687016),(21,124825649627337668176429078),(22,32522225002338045732422784296418543331418613235753),(23,2072663),(24,11073994836),(27,139102650966192),(28,118209782013992),(29,126458266583142),(30,3837386685926659776550),(31,117110605922344),(32,139102650966056),(33,1121496371095593014),(34,9076770979996406718599),(35,484608782144042154171294328673996567191560),(36,136897519870024),(38,4739470560311071894183767569671624781009027138),(39,127005338173480),(40,552186547448562092710214901893),(41,4685936895723166752776),(43,107606942200102011332272133),(44,9335169516064774627448),(45,74960521831342589931470856),(46,15089999660526044823581),(47,1116979027774513272),(48,883921228384465493431780130845),(49,15385147557460805148701),(52,463918595274367017),(54,1116998269227958359),(55,8412517029064869969961),(57,1139547059999391864),(58,5111603006147615921457261021822998),(59,69521204585165703364550852),(60,139102651064477),(61,869298094457872424),(62,1040484),(63,8486403063106939314217),(64,10331293680095862267926),(65,738659610805985296),(66,117658280968256),(67,1139532766281138391),(68,139103120842965),(70,1108003719524982934),(71,389300641935207681905832873525591345864708),(75,1786065),(76,1040449725718397087),(77,139103053521041),(78,131407076245678),(79,468410098126209041),(80,1117015316825890936),(81,127008023060663),(82,41875671904553900648658445291492974768),(83,837766298721116200),(85,126452159528988),(86,3311962868617140189177299075061215906807201800),(87,130855374168104),(88,963886881912619080),(89,1139536064412196919),(90,869294795453210782),(91,1117015317564457080),(92,609133602681357538043387887774),(93,12953460776),(94,76472749417889752843477151),(95,139102516748422),(96,131407076245681),(97,532351698020795048701515333663),(98,14430150857),(99,16913473660),(100,9335020862636145573897),(101,4361025110186463881562341490745384),(102,12617924772),(103,9335169512215611154552),(104,14430150813),(105,14295408773),(106,4990007617582904150088096790118520),(107,64987179242180745488203896),(109,812160605380813636410018398216),(114,2031742),(118,11946721428),(120,572004985123102728),(122,2555893126203498307718973206216712),(124,12953559213),(125,127008023060676),(126,968380035039068310),(128,103366039732372),(133,40877472992081418899501208165541027863),(135,1499315),(137,1532083),(140,16980091067),(141,16980091037),(143,12953559214),(146,16980091054),(147,963886881375567936),(148,117659959279639),(150,139102919524567),(151,13135108711154585501781),(153,135252212572310),(156,16979959965),(157,135252883726376),(158,9150553440590747844638),(160,564567459035597412695129890952),(163,1026939476592099475),(165,139102516781257),(166,68916741666351189388239046),(167,972894631594893445),(170,12617924741),(172,16980345005),(173,16980287645),(175,103366958029716177836752903),(176,139104932593728),(178,16577429668),(181,16980590749),(184,120960776315027),(192,139102651064468),(193,16980345006),(196,186922815889437),(198,1071974922707345550),(207,16577233044),(210,33551455035463848864268334),(217,1026915284114505769),(218,981902929958609095),(219,127008023060616),(222,118211393167543),(228,28253954070),(233,127005338427432),(235,127005875298344),(239,65977878904896),(243,9798992004),(246,74355911599816155940028456),(257,972894631258914949),(259,3800484190580992712759),(264,1769972931565568044),(270,16912449656),(276,11879702568),(280,8458074321168365905515481684746257),(284,4501446954581060010003),(289,76471494534826902380118024),(290,76472970778817538450620616),(294,1040435979809603719),(297,120960709206212),(303,905329640255578152),(318,609136321251318695775034703912),(330,1139532216189657287),(335,767554863178799545422083964932),(344,9298267016869340323996),(360,7181353014),(362,69520909401230075711832237),(364,104465886920854),(371,1279072875667939357),(387,1026935627428962436),(390,11806208975237974171677),(395,136903896260808),(409,7933050311282644934790),(425,116556286443604),(426,13208364209916567396422),(428,8523220018653901873302),(435,1040450275608510671),(436,139102651064508),(439,31133566426180850846867494),(440,572007735915634719),(446,123315119551120690450546719),(461,16980222140),(471,1026937276964839556),(481,7261909808262209505806627541467208),(488,15532653963203970900038),(500,999917878962077875),(503,153934379532305),(522,17614360255194815450199064448174727207),(533,139102651064516),(544,126035128835749417312296977),(551,1135037413527888044),(565,76170813164935020925255881),(569,126456790040604),(576,32039854998555396720312336),(618,1139528367697477686),(626,139103120851149),(631,999917878962077846),(634,118211393167510),(638,16711868629),(641,16711868617),(650,15385052987366054633508),(657,139102651064453),(668,1139547059529613432),(678,16711688264),(679,7261711771709979369254528056352851),(680,170978957402134),(683,7674750854405274304647),(696,614083549412826601206813065336),(726,104465886683271),(739,30528771529030002421186568),(745,13208364209366676987945),(746,1117014217918627960),(749,136902620020800),(777,1121518367436062918),(779,117112082899145),(780,1135037413527748780),(817,1396185707164614687),(858,963875881897402454),(869,1396185707164516383),(872,1135037963283595461),(874,1823994134176776196),(878,3726634162791054237737),(879,1135043454063018049),(889,3449113),(891,3514649),(894,3416349),(895,4683326650489069047411050351887272877389692945),(896,262470492037476332793191841836),(898,3383583),(916,1819512527466643500),(917,1842030525603495980),(924,9187591007089449164841),(932,3547447),(952,3481929),(959,1261144248528338985),(960,9150589484787306242168),(963,8523395679932775022793),(968,117110270312568),(976,3514711),(989,3416421),(990,2535603289261842429467073706270749),(1008,1860053722890649650),(1025,3383679),(1088,12101519022650443767849),(1143,16710942774),(1153,122609909473438),(1163,1026930674659663941),(1186,454914145604149256),(1197,1531279404348096585),(1214,3383639),(1217,3383607),(1223,100066162040855),(1236,139104798736604),(1251,3416405),(1263,16711876791),(1295,3383655),(1314,136905708183753),(1320,116011228913830),(1322,2040039),(1341,1135037963283595468),(1349,1135037963283333292),(1353,8412616117598292582454),(1355,1117002668415320073),(1374,11437445230550092947487),(1379,71637267500358471861739718),(1405,292764214899236872),(1406,10920940906132697063462),(1411,2040023),(1418,16712122581),(1426,9150553435095270719608),(1430,109960826789897),(1436,118760746287240),(1437,2040009),(1439,13208620918393929523298),(1443,3800484190580992712726),(1458,47189744013587044282383003897085272081),(1485,2039991),(1497,50583239688200),(1527,8523395679932774531204),(1538,13134568226422474448964),(1562,12953534641),(1591,2040021),(1620,1067478469435760772),(1624,72241804197143180798927044),(1656,15839338672),(1669,990910679573217413),(1670,50583239688214),(1685,122060556394697),(1692,1860038328989499447),(1711,1040450275608436869),(1720,122060556378313),(1744,999917878961578119),(1748,2576128491667288936085707345477676),(1802,13134550211474074664996),(1832,1116998269227999352),(1843,16711139400),(1848,69824827531295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756114 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x35c0928281006d 0xb1c28180cf02fa 0x33206bc21d0012 0x196c0aa80d98366) (w 0xc08d813902d6 0x254140802481bf 0x740be89a9008a 0x9140928ca9089a)) (q (w 0x148c21581810a8a 0xc09684af06d2 0x24742a88abc804b 0x116073833d06a6) (w 0x2aa012c4f90049 0x20f452a806b00a6 0x9cc1864053908e 0x1d5402b812f053e))) (q (q (w 0x1bdc4e387bb1306 0x14c08886f10dde 0x39c06b8025008a 0x32c06f800902a6) (w 0x116001821d067a 0x59c09286290319 0x15c427a83e902aa 0x34ac272800f052a)) (q (w 0x140c27f88670ada 0x1840234053843a 0xe1c4318047822e 0x216c52a885d00d6) (w 0x219c4188865004a 0x2b457e4057843a 0x1ac0b9882304ee 0xd4c48e85010386)))) (q (q (q (w 0x120204ac56d1272 0x22041b2845704ee 0xbf4296853307e6 0x90c5d987710eaa) (w 0x1ac1c386f50dee 0x258c49488470efe 0x20840e1809e8157 0x14a459689451246)) (q (w 0x2954280808702e6 0x15b404480950156 0x37c022805300ae 0x2403e833d0196) (w 0xb1c000800d043a 0x15e0b088f0808b 0x3410e8009008a 0x14cc030804c8013))) (q (q (w 0x257437786f50a5a 0x37413e81111a1a 0x24e40998847070e 0xa400f81250236) (w 0x244449488d90cde 0x87403e8b070082 0x4cc0c1401f86be 0x3e33784f5001e)) (q (w 0x101c01a80330201 0x4b424c839b036a 0x14405b403389fe 0x1c4019809b1a56) (w 0x33c0be800f164a 0x43c10e850309fe 0x3c2b680bc801f 0x87428184ff11b2))))) (q (q (q (q (w 0xe1c0358242801f 0x46c00589391252 0xd04055400b80f2 0x1f448888671272) (w 0x1ac54980468067 0x446588cd106e 0x295428089df11a6 0x1f400580250066)) (q (w 0xd7c007801f043a 0xed4380400b8006 0xd640c583f312ba 0xce409285150ee2) (w 0x1bd42968533067e 0x2ecc05582430de2 0x43c0828387022e 0x2364423893900d6))) (q (q (w 0x9603e89111252 0x14a40358a931765 0x277c04388cb119a 0x5bc04480250a02) (w 0x7c007800b0ada 0x2e001821d06be 0x8742818023001d 0x15c5838022801f)) (q (w 0x87400482d10016 0x844a34009801a 0x257405481b68017 0x33c2ef815302fa) (w 0x8c0208053006e 0x18f200fc21d160e 0x8a431381d301b6 0x1bd429487710306)))) (q (q (q (w 0x24e41c381171766 0x257443380990192 0x24a42f585dd0186 0x87401188f1003e) (w 0x9c0f6401f960e 0x2574092804f03ae 0x17ac2ee80290072 0x2364494810f0cde)) (q (w 0x24583801f001e 0x3403e821d0016 0x2fbc6d083328013 0xf4437f400b8f0e) (w 0xec41e6855512ba 0x18645638d2b085e 0x33c430d882b089e 0x2ec0578007016a))) (q (q (w 0x258c16380010d1e 0x211c29a849909fe 0xd24062893902f2 0x3e001817510ce) (w 0x2af43a386f70101 0x7e0ba886701ce 0x155441586f30dfd 0x86217817b021a)) (q (w 0x6dc0a680550016 0x7c01d8d5f079a 0x14d40738349001e 0x5e40ba884710ce) (w 0x126449c86bf11e2 0xb1c00080c509fe 0x22007c00312c6 0x200c35d401f8d7e)))))) (q (q (q (q (q (w 0x161c377861b0aaa 0x32a4183810d0c76 0xc27c8253000a 0x71c34c8b64804b) (w 0x1bf43dd802b0b4e 0x61c08686f10dde 0x18a42c5811f019a 0x18ec4ae86550c36)) (q (w 0x161422a83670172 0x14a42ea8781089e 0x5ec4158a97004a 0x1a0434784af09f2) (w 0x2ec05a89630002 0x211c1a480e7058e 0xc0ba886702f2 0xa629a8370804f))) (q (q (w 0x219c42380271272 0x692013c17502f2 0x301435d80930122 0x1eec382880302ba) (w 0x161c37886ef0aaa 0x342c1c08307021a 0x14dc297869704a6 0x403e86810a52)) (q (w 0x12bc1a480e7058e 0x2d92019c00309f2 0x158c1be81bb00ba 0x11044c186ff0d96) (w 0x1bc437786f30dfa 0x1ac1638001021a 0x20ac019834901ce 0x258c068817b108e)))) (q (q (q (w 0x24a403e802700d6 0x192c4ad403390ce 0x1bbc4e389830cc6 0x39c03581150de2) (w 0x9c43380331272 0x3c494801f11e2 0x5d4006807d0012 0x2c1c006801f11e2)) (q (w 0x3402f8008801f 0x2bc03d809c804f 0x28c33781bd0022 0x4cc14382d48023) (w 0x126433780fd011a 0xb9c10840338146 0xf0c0df87e10ece 0x1ac42b185c30a9e))) (q (q (w 0xb6a01aca1f0aaa 0x23c19b86b3167e 0x1bf43828a1f006a 0xfbc00a86f10dde) (w 0x20ac01980dd164a 0x44158817b0f7a 0x14d42c586bf11e2 0x13fc051893912ba)) (q (w 0x1a0434783e1018a 0x211c337810f1222 0x24e429a8944802b 0x14ec0524033908e) (w 0x34c002820306d6 0x13e40a380d502aa 0x5ec54b8033095e 0x5449486bf11e2))))) (q (q (q (q (w 0x219c087866f004e 0x1a3c006807d11b2 0xc00782d10012 0x4f47284015960e) (w 0x3c00a8b0702a6 0x1bfa007c009001a 0x112c2aa8b390392 0x14d44158587085e)) (q (w 0x24e4003844f0c32 0x31427f849919e2 0x219c48889630d1e 0x1e00180bb108e) (w 0x2a5c01985d50049 0x177401d862502f6 0x2d454580071252 0x39c340868f0176))) (q (q (w 0x236435f88f10692 0x82003c00310ce 0xebc02a800b0a6a 0x357c0db80fb1272) (w 0x24a401d80c509fe 0x23c400385eb0bbe 0x236407383490d7e 0x211c433891112c6)) (q (w 0x2a5c01940078006 0x5ec00880131252 0x24a4051803a8017 0x23c400585eb0bbe) (w 0x3942003c0070d7e 0x34013800702ea 0x2c1c007807d0012 0x1c00f8084800f)))) (q (q (q (w 0x3e0ba86b48017 0x19f42838029125d 0x2e6c467800910be 0x2c420800d128e) (w 0x1c004800f000e 0x26017821c800f 0x2e003800d0d7e 0x113c30c89031ae1)) (q (w 0x3e00184990c7e 0x3c078817b152d 0x1a3c26c82c7016a 0x39c449c80bb0012) (w 0xfa008c17510ce 0x5d412f800f01f2 0xee402d400f8176 0x25740078929152e))) (q (q (w 0x23640bd813b0cda 0x219c73889390022 0x1a3c00588f102ea 0x1c26c800d0012) (w 0x7d400d8e148013 0x1ca43b186d50322 0x22c2ab400f8e56 0x16400280a102fa)) (q (w 0x1264282814b017e 0x60c0ac815b1252 0xc03985390166 0x236426c835f0dbe) (w 0x362008c007001a 0xa1c1b58113000a 0x3c2009c003186a 0x1c0bd882b00ca))))))) (q (q (q (q (q (q (w 0x44478886711b2 0x23c40ba800d0012 0x3b2008c00d0022 0xd5200ac00300de) (w 0x186c2ff85c3082a 0x12c1c08269180a 0x1eec0318a1f099e 0x1bbc52882d90462)) (q (w 0x76c2c585df0de2 0x93408f895d07de 0x1400981e706da 0x3a4087896302e2) (w 0x1aec30d8a7a800b 0x200c011896f0d02 0x137c25086170932 0x20ac1f786ef12fa))) (q (q (w 0x24e4074856102f6 0x219c004806d1ce2 0x4e001800d000e 0xd142d681410009) (w 0x5400e8013066e 0x1f424c8505029e 0x39c449c802312de 0x16c1d88179108e)) (q (w 0x25f426f84a100ca 0x5ec41583ef0dde 0x24008810f00da 0x3443380e90ac2) (w 0xb2002c003000e 0x1449483b30882 0x18c4be84df0c8e 0x16c37886ef0f76)))) (q (q (q (w 0x5ec415806507de 0x8c0bc896f108e 0x219c2b080e900da 0x258c004800700fa) (w 0x1a002c00d1222 0x5d447886df005e 0x122002c00d000a 0x136402180c70166)) (q (w 0x232a004c0031736 0x2e6c47788cd168e 0x239405d80748023 0x11cc475401386a6) (w 0x1e340098b470312 0x2d1c43140139a72 0xd24009401590ba 0x1afc2ed80150ac2))) (q (q (w 0x295403e898f0022 0x19f42838b3b0ce2 0x14004868f1736 0x81c4624011800e) (w 0x2c2ed812711ca 0x2e6c283801102ea 0x136403e8b3b0cfa 0x1352005c005000e)) (q (w 0x12008c0030166 0x24003401398de 0x3046784009800a 0x106c03b844b0da2) (w 0x24347801588d6 0x1c26c850b0932 0xc009800514aa 0x31c00880b08013))))) (q (q (q (q (w 0x136400980090d7e 0x3a004c005000e 0xd0c3258da902be 0xb340c585ff068e) (w 0x1e8470a8c05059e 0x1f3438c87b90e92 0x174c01583810f9e 0x1a0411c861b1962)) (q (w 0x177c0e180ef14f6 0x231430b80c70b16 0x77c329805711d6 0xf8424c8a450a9a) (w 0x295400384d900fa 0x24000800b0ce2 0xc00285070976 0x5d40788862801f))) (q (q (w 0x1ac52a806911d6 0x263c00c88528023 0x231446983b902ea 0x3c2ed806b0022) (w 0x2c0028a55000e 0x126400a400f8012 0x460018a550a16 0x19c403486dd06a5)) (q (w 0x442ed807d0016 0x2426c800f002e 0x4a2005c007000a 0x23344698b4702ea) (w 0x442ed800b118a 0x1f4004800f002e 0x1452a800709b2 0x394002c0051736)))) (q (q (q (w 0x1403380f4800f 0x46411480a68013 0x67c0b2801d024a 0x1400389730cee) (w 0x3e73380068017 0x240414011800a 0x442ee83b9007a 0x427e894b01de)) (q (w 0x255c0038a5512c2 0x24f4018800b11ba 0x255a000c003000a 0x252a004c0050006) (w 0x29544b08b07040e 0x1446e8009000a 0x2e6c00380010022 0x343c84001800e))) (q (q (w 0x25c439c8b148017 0x4449e88dd001a 0x24f2006c0050002 0x2e002800d0016) (w 0x171a006c9df11b9 0x13bc29484a101ba 0x25c28085870c26 0x2c0358503062e)) (q (w 0x2bec43540118002 0xdbc1d880110ada 0x277c03588dd0386 0x1404281892d122e) (w 0x1452a896112ae 0x23d4001800b0002 0x144a58005000e 0x4e59d80068023)))))) (q (q (q (w 0x2400782070015 0x29544b080050022 0x32007c005000e 0x3600280070a16) (w 0x19a45a383b90215 0x23744968917021e 0xc002800b0002 0x1c004800d0017)) (q (w 0x29544b08011001e 0x252a004c005000e 0x4c03f8005160e 0x14000800714aa) (w 0x3652a80068003 0x2e4ab800b12c1 0x252a007cb07000d 0x42a683e10016))) (q (w 0xc002800d000e 0xf0012 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h10 h12 h28 h44 h58 h59 h64 h80 h81 h92 h112 h116 h120 h122 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756114 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1037 u92 92) u116 116),Z1855,Z2771⟩,⟨⟨Z262,Z4003,Z262,Z262⟩,(R u120 Z1218 120),(R (R Z2035 u48 48) u56 56),(R u57 Z3106 57)⟩,⟨⟨Z555,Z4084,Z555,Z555⟩,Z1506,(R u112 Z2255 112),Z3456⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,(R u112 Z2472 112),Z3670⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3906,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1076,(R u101 Z1892 101),(R Z2829 u56 56)⟩,⟨⟨Z365,Z4029,Z365,Z365⟩,(R u57 Z1254 57),Z2064,Z3193⟩,⟨⟨(R Z643 u5 5),Z4106,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1537,(R u101 Z2317 101),Z3515⟩,⟨Z922,Z1755,Z2557,Z3722⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),Z1931,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1338 u92 92) u122 122),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u64 Z3271 64)⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4126,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,Z1563,Z2365,Z3572⟩,⟨Z944,Z1785,(R Z2615 u59 59),Z3782⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3973,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1168 85),(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨⟨(R u12 Z515 12),Z4066,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1392 u92 92),(R (R Z2194 u44 44) u59 59),Z3337⟩,⟨⟨(R u80 Z751 80),(R Z4153 u127 127),(R u80 Z751 80),(R u80 Z751 80)⟩,(R u64 Z1610 64),Z2401,Z3639⟩,⟨(R Z983 u81 81),Z1818,Z2655,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1041 u92 92) u116 116),(R Z1867 u116 116),(R u120 Z2791 120)⟩,⟨⟨(R Z297 u69 69),(R Z4015 u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u120 Z1224 120),(R u120 (R u112 Z2045 112) 120),(R u121 Z3137 121)⟩,⟨⟨(R Z559 u76 76),Z4090,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1512,Z2263,Z3463⟩,⟨Z894,Z1727,Z2488,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3913,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1082 21),(R u101 Z1898 101),(R u120 Z2842 120)⟩,⟨⟨(R u80 Z396 80),Z4034,(R u80 Z396 80),(R u80 Z396 80)⟩,(R u121 Z1271 121),(R u57 Z2076 57),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z656,Z4111,Z656,Z656⟩,Z1542,Z2329,Z3524⟩,⟨Z926,Z1759,(R Z2565 u58 58),Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R u57 Z2927 57)⟩,⟨⟨Z492,Z4052,Z492,Z492⟩,(R (R Z1363 u28 28) u59 59),Z2156,Z3317⟩,⟨⟨(R u80 Z701 80),Z4131,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1572,(R u112 Z2369 112),Z3579⟩,⟨Z957,Z1797,Z2632,Z3787⟩⟩,⟨⟨⟨Z160,Z3979,Z160,Z160⟩,Z1180,(R u101 Z1987 101),(R u121 Z3029 121)⟩,⟨⟨(R u12 Z519 12),Z4071,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u21 Z1458 21),Z2214,Z3375⟩,⟨⟨Z763,Z4159,Z763,Z763⟩,(R u80 Z1640 80),(R u112 Z2412 112),Z3645⟩,⟨Z990,Z1828,Z2662,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3897,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1874 37),(R u120 Z2795 120)⟩,⟨⟨Z308,Z4020,Z308,Z308⟩,(R u120 Z1228 120),Z2050,(R u64 Z3160 64)⟩,⟨⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z4097,(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1518,(R u37 Z2278 37),Z3491⟩,⟨Z899,Z1734,(R Z2537 u81 81),Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3940,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1102,(R u37 Z1906 37),(R u120 Z2895 120)⟩,⟨⟨(R u1 Z421 1),Z4038,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2096 121),(R u64 Z3219 64)⟩,⟨⟨(R Z665 u69 69),Z4116,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1546,Z2346,Z3559⟩,⟨(R Z930 u81 81),Z1765,Z2577,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3964,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R u121 Z2936 121)⟩,⟨⟨Z504,Z4057,Z504,Z504⟩,(R Z1367 u59 59),(R Z2166 u122 122),Z3322⟩,⟨⟨(R u80 Z711 80),Z4143,(R u80 Z711 80),(R u80 Z711 80)⟩,Z1584,Z2375,Z3615⟩,⟨Z968,Z1801,(R Z2642 u116 116),Z3810⟩⟩,⟨⟨⟨Z180,Z3985,Z180,Z180⟩,Z1190,(R u101 Z1998 101),Z3052⟩,⟨⟨Z525,Z4076,Z525,Z525⟩,(R u85 Z1481 85),Z2219,Z3433⟩,⟨⟨(R u80 Z811 80),(R Z4166 u127 127),(R u80 Z811 80),(R u80 Z811 80)⟩,(R u37 (R u1 Z1666 1) 37),Z2421,Z3656⟩,⟨Z1001,Z1841,(R u37 (R u21 Z2716 21) 37),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3902,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R u37 (R Z1888 u5 5) 37),Z2804⟩,⟨⟨Z335,Z4024,Z335,Z335⟩,(R u57 Z1242 57),(R u120 (R u112 Z2054 112) 120),(R u64 Z3173 64)⟩,⟨⟨Z618,(R Z4101 u127 127),Z618,Z618⟩,Z1527,(R u101 Z2304 101),Z3508⟩,⟨Z906,Z1751,Z2547,Z3716⟩⟩,⟨⟨⟨Z88,Z3946,Z88,Z88⟩,(R u85 Z1107 85),(R u37 Z1911 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u65 Z441 65),Z4043,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2112,Z3231⟩,⟨⟨(R Z670 u69 69),Z4121,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1557,(R Z2353 u48 48),Z3566⟩,⟨Z936,Z1773,(R Z2592 u122 122),Z3775⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3968,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1157 85),(R u37 Z1960 37),(R u121 Z2940 121)⟩,⟨⟨(R Z508 u76 76),Z4062,(R Z508 u76 76),(R Z508 u76 76)⟩,(R Z1388 u92 92),Z2170,Z3328⟩,⟨⟨(R Z747 u16 16),Z4148,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1596,Z2395,Z3620⟩,⟨Z972,Z1813,Z2646,Z3821⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3993,(R Z189 u76 76),(R Z189 u76 76)⟩,(R Z1206 u56 56),Z2011,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z532,Z4080,Z532,Z532⟩,(R u85 Z1493 85),(R u112 Z2250 112),Z3439⟩,⟨(R u112 (R u80 Z819 80) 112),(R u101 (R u65 Z1692 65) 101),(R u112 (R u80 Z2465 80) 112),Z3663⟩,⟨(R Z1015 u28 28),Z1845,(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1038 u116 116),Z1857,(R Z2776 u56 56)⟩,⟨⟨(R Z270 u5 5),Z4006,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1219,(R u112 Z2042 112),(R u57 Z3111 57)⟩,⟨⟨Z556,Z4087,Z556,Z556⟩,Z1507,Z2257,Z3458⟩,⟨(R u21 (R u1 Z847 1) 21),Z1723,(R u112 (R u80 Z2474 80) 112),Z3672⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3907,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1079 21),(R u101 Z1894 101),(R Z2830 u56 56)⟩,⟨⟨Z369,Z4031,Z369,Z369⟩,Z1256,(R u57 Z2067 57),Z3194⟩,⟨⟨(R Z644 u5 5),Z4107,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1538,(R u101 Z2320 101),Z3517⟩,⟨Z923,Z1756,Z2560,Z3724⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3953,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1128,(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z450 65),(R Z4049 u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1339 u122 122),(R (R Z2142 u10 10) u58 58),(R u64 Z3277 64)⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4127,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,Z1566,(R u112 Z2366 112),Z3574⟩,⟨Z945,Z1787,(R Z2616 u59 59),Z3783⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3974,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1169 85),Z1983,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z516 12),Z4067,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1393,(R (R Z2195 u44 44) u59 59),Z3338⟩,⟨⟨(R u80 Z752 80),Z4156,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u64 Z1621 64),Z2402,Z3641⟩,⟨(R Z985 u81 81),Z1819,Z2656,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1046 21),(R Z1868 u116 116),(R u120 Z2792 120)⟩,⟨⟨(R Z298 u69 69),Z4017,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1225,(R u120 Z2047 120),(R u121 Z3138 121)⟩,⟨⟨(R Z560 u76 76),Z4091,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1513,(R u112 Z2266 112),Z3465⟩,⟨Z896,Z1728,(R u57 Z2490 57),Z3694⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3915,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1083 21),(R u101 Z1901 101),(R Z2858 u127 127)⟩,⟨⟨(R u80 Z397 80),Z4035,(R u80 Z397 80),(R u80 Z397 80)⟩,(R u121 Z1274 121),(R u57 Z2080 57),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z657,Z4112,Z657,Z657⟩,Z1543,Z2335,Z3525⟩,⟨Z927,Z1760,(R Z2566 u58 58),Z3749⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3960 u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1132 21),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨Z495,Z4053,Z495,Z495⟩,(R (R Z1364 u28 28) u59 59),Z2158,Z3318⟩,⟨⟨Z703,(R Z4132 u127 127),Z703,Z703⟩,Z1573,(R u112 Z2371 112),Z3603⟩,⟨Z959,Z1798,Z2637,Z3789⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z3980 u127 127),(R u12 Z161 12),(R u12 Z161 12)⟩,Z1182,(R u101 Z1995 101),(R u121 Z3039 121)⟩,⟨⟨(R u12 Z520 12),Z4072,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u21 Z1464 21),Z2215,Z3380⟩,⟨⟨Z776,(R Z4160 u127 127),Z776,Z776⟩,(R u80 Z1646 80),(R u112 Z2413 112),Z3651⟩,⟨Z992,Z1834,Z2663,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3898,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1060 85),(R u37 Z1878 37),Z2796⟩,⟨⟨Z309,Z4021,Z309,Z309⟩,Z1229,(R u120 (R u112 Z2051 112) 120),(R u64 Z3162 64)⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4098,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,Z1519,(R u37 Z2284 37),Z3495⟩,⟨Z901,Z1735,Z2541,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u37 Z1907 37),(R u120 Z2901 120)⟩,⟨⟨(R u65 Z434 65),Z4039,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u121 Z2100 121),(R u64 Z3220 64)⟩,⟨⟨(R Z666 u69 69),Z4117,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1547,Z2347,Z3560⟩,⟨(R Z932 u81 81),Z1770,(R (R Z2588 u116 116) u122 122),Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3965,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),Z1957,(R u121 Z2937 121)⟩,⟨⟨Z505,Z4058,Z505,Z505⟩,Z1379,(R Z2167 u122 122),Z3323⟩,⟨⟨Z724,Z4145,Z724,Z724⟩,Z1585,Z2380,Z3616⟩,⟨Z969,Z1808,(R Z2643 u116 116),Z3816⟩⟩,⟨⟨⟨Z183,Z3987,Z183,Z183⟩,Z1193,(R u101 Z1999 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z528,Z4077,Z528,Z528⟩,(R u85 Z1482 85),Z2220,Z3434⟩,⟨⟨(R u112 (R u80 Z812 80) 112),(R Z4167 u127 127),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,(R u37 (R u1 Z1672 1) 37),Z2426,Z3658⟩,⟨(R Z1011 u28 28),(R Z1842 u44 44),(R u37 (R u21 Z2719 21) 37),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3903,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R u101 Z1889 101),Z2806⟩,⟨⟨Z346,Z4026,Z346,Z346⟩,(R u57 Z1245 57),(R u112 Z2055 112),Z3178⟩,⟨⟨Z619,(R Z4102 u127 127),Z619,Z619⟩,Z1530,(R u101 Z2310 101),Z3509⟩,⟨Z908,Z1752,Z2548,Z3718⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3947,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),(R u37 Z1912 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1331,Z2117,(R Z3237 u59 59)⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,Z1559,(R u112 Z2356 112),Z3568⟩,⟨Z941,Z1774,(R (R Z2593 u116 116) u122 122),Z3776⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3969,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1159 85),(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨⟨(R Z511 u76 76),Z4063,(R Z511 u76 76),(R Z511 u76 76)⟩,(R Z1389 u92 92),Z2188,Z3330⟩,⟨⟨(R Z748 u16 16),Z4149,(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1603 u127 127),Z2398,Z3632⟩,⟨Z979,Z1814,Z2649,Z3823⟩⟩,⟨⟨⟨Z247,Z3995,Z247,Z247⟩,Z1213,Z2018,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z550,Z4081,Z550,Z550⟩,Z1496,Z2251,Z3445⟩,⟨(R u112 (R u80 Z823 80) 112),(R u101 (R u65 Z1698 65) 101),(R u112 Z2466 112),Z3665⟩,⟨Z1018,Z1848,(R u101 (R u85 Z2745 85) 101),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1039 u92 92) u116 116),(R Z1865 u116 116),(R Z2777 u56 56)⟩,⟨⟨(R Z271 u5 5),Z4011,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u120 Z1221 120),(R u120 Z2043 120),(R u57 Z3112 57)⟩,⟨⟨Z557,Z4088,Z557,Z557⟩,Z1510,(R u112 Z2260 112),Z3460⟩,⟨(R u21 (R u1 Z849 1) 21),Z1724,(R u112 (R u80 Z2476 80) 112),Z3688⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3908,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u101 Z1895 101),(R u120 Z2838 120)⟩,⟨⟨(R Z378 u16 16),Z4032,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u121 Z1265 121),(R u57 Z2070 57),Z3204⟩,⟨⟨Z645,Z4108,Z645,Z645⟩,Z1539,(R u101 Z2322 101),Z3519⟩,⟨Z924,Z1757,(R Z2562 u58 58),Z3735⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨⟨Z455,Z4050,Z455,Z455⟩,(R (R Z1340 u92 92) u122 122),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u64 (R (R Z3285 u48 48) u56 56) 64)⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4128,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,Z1569,(R u112 Z2367 112),Z3577⟩,⟨Z946,Z1788,(R Z2618 u59 59),Z3784⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3975,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R u121 Z3027 121)⟩,⟨⟨(R u12 Z517 12),Z4068,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1447,(R Z2196 u59 59),Z3339⟩,⟨⟨(R u80 Z753 80),Z4157,(R u80 Z753 80),(R u80 Z753 80)⟩,(R (R Z1627 u16 16) u28 28),(R Z2406 u48 48),Z3642⟩,⟨(R Z988 u81 81),Z1821,Z2657,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3889,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1050 21),(R Z1869 u116 116),(R u120 Z2793 120)⟩,⟨⟨Z300,Z4018,Z300,Z300⟩,(R u120 Z1226 120),(R u112 Z2048 112),(R u121 Z3150 121)⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),Z4092,(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,Z1514,(R Z2273 u76 76),Z3467⟩,⟨Z897,Z1729,Z2511,Z3707⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3916,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2888 120)⟩,⟨⟨Z402,Z4036,Z402,Z402⟩,(R u121 Z1277 121),(R u57 Z2083 57),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z660,(R Z4113 u127 127),Z660,Z660⟩,Z1544,Z2336,Z3528⟩,⟨Z928,Z1761,(R Z2567 u58 58),Z3750⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3961,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z502,Z4054,Z502,Z502⟩,(R (R Z1365 u28 28) u59 59),Z2161,Z3319⟩,⟨⟨Z704,Z4141,Z704,Z704⟩,Z1580,Z2372,Z3613⟩,⟨Z962,Z1799,Z2639,Z3791⟩⟩,⟨⟨⟨Z174,Z3981,Z174,Z174⟩,Z1187,(R u101 Z1996 101),(R u121 Z3040 121)⟩,⟨⟨(R u12 Z521 12),Z4073,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u85 Z1475 85),Z2217,Z3395⟩,⟨⟨(R u80 Z806 80),(R Z4161 u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,(R (R Z1654 u92 92) u128 128),(R u112 Z2415 112),Z3652⟩,⟨Z993,(R Z1839 u44 44),Z2667,Z3859⟩⟩⟩,⟨⟨⟨⟨Z35,Z3900,Z35,Z35⟩,(R u85 Z1062 85),(R u37 Z1879 37),Z2797⟩,⟨⟨Z332,Z4022,Z332,Z332⟩,Z1235,(R u112 Z2052 112),Z3166⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4099,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1520,(R u37 Z2287 37),Z3500⟩,⟨Z903,Z1749,Z2544,Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u37 Z1908 37),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u121 Z2102 121),(R u64 Z3221 64)⟩,⟨⟨(R Z668 u69 69),Z4118,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1551,Z2348,Z3563⟩,⟨(R Z933 u81 81),Z1771,(R (R Z2589 u116 116) u122 122),Z3773⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,(R u21 Z1145 21),Z1958,(R u121 Z2938 121)⟩,⟨⟨(R Z506 u76 76),Z4059,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1384,(R Z2168 u122 122),Z3325⟩,⟨⟨Z735,Z4146,Z735,Z735⟩,Z1587,Z2382,Z3618⟩,⟨Z970,Z1809,(R Z2644 u116 116),Z3817⟩⟩,⟨⟨⟨Z186,Z3989,Z186,Z186⟩,Z1194,(R u101 Z2000 101),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z530,(R Z4078 u127 127),Z530,Z530⟩,(R u85 Z1488 85),Z2221,Z3436⟩,⟨(R u112 (R u80 Z813 80) 112),(R u37 (R u1 Z1677 1) 37),(R Z2434 u127 127),Z3660⟩,⟨(R Z1013 u28 28),(R Z1843 u44 44),(R u37 (R u21 Z2720 21) 37),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3904,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1073 85),(R u101 Z1890 101),Z2823⟩,⟨⟨(R Z349 u69 69),Z4027,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1248 57),(R u120 Z2056 120),(R Z3183 u58 58)⟩,⟨⟨Z621,Z4103,Z621,Z621⟩,Z1533,(R u101 Z2311 101),Z3512⟩,⟨Z920,Z1753,Z2551,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3949,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4045,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2138 u44 44) u58 58),(R u64 Z3265 64)⟩,⟨⟨Z681,(R Z4123 u127 127),Z681,Z681⟩,Z1560,(R u112 Z2358 112),Z3569⟩,⟨Z942,Z1775,Z2594,Z3778⟩⟩,⟨⟨⟨Z153,Z3970,Z153,Z153⟩,(R u85 Z1166 85),(R u37 Z1969 37),(R u121 Z2942 121)⟩,⟨⟨Z512,(R Z4064 u127 127),Z512,Z512⟩,(R Z1390 u92 92),(R (R Z2191 u44 44) u59 59),Z3331⟩,⟨⟨(R Z749 u16 16),Z4151,(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z1605 u127 127),Z2399,Z3635⟩,⟨Z980,Z1815,Z2650,Z3825⟩⟩,⟨⟨⟨Z258,Z3997,Z258,Z258⟩,(R u120 Z1215 120),Z2024,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z551,Z4082,Z551,Z551⟩,Z1500,Z2252,Z3452⟩,⟨(R u80 (R Z824 u76 76) 80),(R u101 (R u65 Z1703 65) 101),(R u112 (R u80 Z2468 80) 112),Z3666⟩,⟨Z1027,Z1851,Z2753,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1040 u92 92) u116 116),Z1866,(R u120 Z2790 120)⟩,⟨⟨(R Z294 u69 69),Z4013,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u120 Z1223 120),Z2044,(R u57 Z3124 57)⟩,⟨⟨Z558,Z4089,Z558,Z558⟩,Z1511,(R u112 Z2261 112),Z3462⟩,⟨Z883,Z1726,(R (R u112 Z2482 112) u128 128),Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3912,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u101 Z1896 101),(R u120 Z2839 120)⟩,⟨⟨(R Z379 u16 16),(R Z4033 u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u121 Z1268 121),(R u57 Z2074 57),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z648,Z4109,Z648,Z648⟩,Z1541,Z2325,Z3521⟩,⟨Z925,Z1758,(R Z2563 u58 58),Z3742⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3958,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨⟨Z491,Z4051,Z491,Z491⟩,Z1341,Z2148,(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨(R u80 Z700 80),Z4130,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1571,(R u112 Z2368 112),Z3578⟩,⟨Z954,Z1796,(R Z2619 u59 59),Z3786⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3978,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1171 85),(R u101 Z1986 101),(R u121 Z3028 121)⟩,⟨⟨(R u12 Z518 12),Z4069,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u21 Z1452 21),Z2205,Z3341⟩,⟨⟨(R u80 Z755 80),Z4158,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u80 Z1635 80),(R u112 Z2409 112),Z3644⟩,⟨Z989,Z1822,Z2661,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3891,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1057 21),(R Z1870 u116 116),(R u120 Z2794 120)⟩,⟨⟨Z305,Z4019,Z305,Z305⟩,(R u120 Z1227 120),(R u120 Z2049 120),Z3158⟩,⟨⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),Z4093,(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44)⟩,Z1517,Z2276,Z3488⟩,⟨Z898,Z1732,(R u121 Z2516 121),Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3917 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1086 21),Z1905,(R u120 Z2889 120)⟩,⟨⟨Z406,Z4037,Z406,Z406⟩,Z1288,(R u121 Z2093 121),(R u64 Z3214 64)⟩,⟨⟨Z663,Z4114,Z663,Z663⟩,Z1545,Z2339,Z3545⟩,⟨Z929,Z1763,Z2573,Z3752⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3963,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u121 Z2935 121)⟩,⟨⟨Z503,Z4055,Z503,Z503⟩,(R (R Z1366 u28 28) u59 59),(R Z2164 u122 122),Z3321⟩,⟨⟨(R u80 Z709 80),Z4142,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1582,Z2374,Z3614⟩,⟨Z967,Z1800,(R Z2641 u116 116),Z3792⟩⟩,⟨⟨⟨Z177,Z3983,Z177,Z177⟩,Z1188,(R u101 Z1997 101),(R u121 Z3041 121)⟩,⟨⟨(R u12 Z522 12),Z4074,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u85 Z1478 85),Z2218,Z3432⟩,⟨⟨(R u112 (R u80 Z807 80) 112),Z4165,(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,Z1659,(R u112 Z2417 112),Z3653⟩,⟨Z996,(R Z1840 u44 44),(R u37 (R u21 Z2710 21) 37),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3901,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1064 85),(R u37 Z1885 37),Z2799⟩,⟨⟨Z333,Z4023,Z333,Z333⟩,(R u57 Z1239 57),(R u120 Z2053 120),(R u64 Z3172 64)⟩,⟨⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),Z4100,(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1524,Z2299,Z3506⟩,⟨Z904,Z1750,Z2545,Z3715⟩⟩,⟨⟨⟨Z87,Z3945,Z87,Z87⟩,(R u85 Z1106 85),(R u37 Z1910 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4042,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1313 u10 10) u58 58),(R u121 Z2106 121),Z3227⟩,⟨⟨(R Z669 u69 69),Z4119,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1553,Z2349,Z3564⟩,⟨(R Z934 u81 81),Z1772,(R (R Z2591 u116 116) u122 122),Z3774⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3967,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1156 85),(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨⟨(R Z507 u76 76),Z4060,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1387,(R Z2169 u122 122),Z3327⟩,⟨⟨Z738,(R Z4147 u127 127),Z738,Z738⟩,Z1591,Z2394,Z3619⟩,⟨Z971,Z1811,(R Z2645 u116 116),Z3820⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3990,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1199,Z2009,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z531,Z4079,Z531,Z531⟩,(R u85 Z1490 85),Z2222,Z3437⟩,⟨(R u112 (R u80 Z818 80) 112),(R u37 (R u1 Z1678 1) 37),(R u112 Z2462 112),Z3661⟩,⟨(R Z1014 u28 28),(R Z1844 u44 44),(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3905,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1891 101),Z2824⟩,⟨⟨(R Z352 u69 69),Z4028,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1251 57),(R u120 (R u112 Z2057 112) 120),Z3192⟩,⟨⟨Z622,Z4104,Z622,Z622⟩,Z1536,(R u101 Z2316 101),Z3514⟩,⟨Z921,Z1754,Z2554,Z3721⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),(R u37 Z1915 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4047,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1337 u92 92) u122 122),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u64 Z3268 64)⟩,⟨⟨Z691,Z4125,Z691,Z691⟩,Z1562,Z2361,Z3570⟩,⟨Z943,Z1782,Z2604,Z3780⟩⟩,⟨⟨⟨Z154,Z3971,Z154,Z154⟩,(R u85 Z1167 85),(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z513 12),Z4065,(R u12 Z513 12),(R u12 Z513 12)⟩,(R Z1391 u92 92),(R (R Z2193 u44 44) u59 59),Z3334⟩,⟨⟨Z750,Z4152,Z750,Z750⟩,Z1606,Z2400,Z3637⟩,⟨Z982,Z1817,Z2651,Z3830⟩⟩,⟨⟨⟨Z261,Z4001,Z261,Z261⟩,(R u120 Z1217 120),(R (R Z2032 u48 48) u56 56),Z3105⟩,⟨⟨Z554,Z4083,Z554,Z554⟩,Z1501,(R u112 Z2254 112),Z3454⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R u112 (R u80 Z2470 80) 112),Z3668⟩,⟨(R Z1036 u92 92),Z1853,Z2770,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
