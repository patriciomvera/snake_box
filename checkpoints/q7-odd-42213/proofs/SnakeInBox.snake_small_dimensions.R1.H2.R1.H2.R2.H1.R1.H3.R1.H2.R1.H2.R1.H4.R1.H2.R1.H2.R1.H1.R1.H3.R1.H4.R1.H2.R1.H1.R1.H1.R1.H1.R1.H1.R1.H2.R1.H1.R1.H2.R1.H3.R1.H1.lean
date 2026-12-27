import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2690088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125357211287616) (lf 57349) (lf 57349)) (lf 11879686309) (lf 1053962173398220994) (lf 62129856946225)) (node (lf 112711552868493) (lf 92484965266054652776169490) (lf 132506252353681) (lf 3211543)) (node (lf 6241394709) (lf 4362592315) (lf 761933) (lf 3309935)) (node (lf 1368103) (lf 97926681115943859833552900) (lf 61029808136231) (lf 1597475))) (node (node (node (lf 2483101701) (lf 1925315) (lf 2483101701) (lf 2483101701)) (lf 4058562945784431820814) (lf 14832738445) (lf 811091)) (node (lf 7674638247921714299016) (lf 1098981675319574676) (lf 50583239802948) (lf 3195179)) (node (lf 35736342749201) (lf 106115691372703) (lf 6376054815) (lf 117657408552976)) (node (lf 127004935774343) (lf 56630687883271) (lf 132506789404873) (lf 1925155))) (node (node (node (lf 2617434119) (lf 1925204) (lf 2617434119) (lf 2617434119)) (lf 26941055115281) (lf 13893165199) (lf 16577781975)) (node (lf 46732801122323) (lf 1107989974220161190) (lf 135254830145746) (lf 3293509)) (node (lf 1008911880453079184) (lf 106115691323553) (lf 53332622934048) (lf 14362542166)) (node (lf 26391030824968) (lf 44535120453701) (lf 2056427) (lf 11275165736))) (node (node (node (lf 9740205138888510980100) (lf 15435915366) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106114751766673) (lf 101553901283135817486237712) (lf 141303419248833)) (node (lf 10256777031044682629126) (lf 4094124085) (lf 1810525) (lf 3227987)) (node (lf 55528894341157) (lf 811075) (lf 59930162520133) (lf 117658348077086)) (node (lf 1433773) (lf 1044945627757707400) (lf 1957999) (lf 105565330604086)))) (node (node (node (node (lf 1106053) (lf 131954281152576) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 7315529805) (lf 62129655382064)) (node (lf 113810124955783) (lf 12550856883) (lf 8855446076609906966672) (lf 3326231)) (node (lf 34636831121435) (lf 4362592287) (lf 14832845004) (lf 3219847)) (node (lf 56628540153895) (lf 125907840311429) (lf 60480052314150) (lf 13423108168))) (node (node (node (lf 4630814725) (lf 117661166649416) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 7449747535) (lf 2023669)) (node (lf 1204243) (lf 1499191) (lf 50583239688212) (lf 3326251)) (node (lf 6510092321) (lf 864796144299327662) (lf 123710025162959) (lf 15771762704)) (node (lf 6715398561535624495238) (lf 118211393167559) (lf 132506789388457) (lf 16107462768))) (node (node (node (lf 11208302727) (lf 126458199326806) (lf 11208302727) (lf 11208302727)) (lf 62126769446953) (lf 8781650092566125265038) (lf 138004414546106)) (node (lf 46732801122309) (lf 4228341811) (lf 1794139) (lf 3227975)) (node (lf 417827) (lf 141300197728433) (lf 123709890896033) (lf 1245291)) (node (lf 128104984289447) (lf 43985364631620) (lf 62129722662957) (lf 105565196386356))) (node (node (node (lf 110511187370119) (lf 16108052592) (lf 110511187370119) (lf 110511187370119)) (lf 132503030800529) (lf 114912858284177) (lf 3162371)) (node (lf 10268868744) (lf 4362575917) (lf 6241869909) (lf 3318163)) (node (lf 88255274414894044026257412) (lf 1859779) (lf 59380406698020) (lf 10604077086)) (node (lf 1532079) (lf 876623) (lf 7584211023) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 7315496973) (lf 141303419314385)) (node (lf 1187857) (lf 32988906012708) (lf 5704933395) (lf 3260709)) (node (lf 855771900802187406) (lf 34638307647519) (lf 53332690034719) (lf 10939924496)) (node (lf 88858040197222780681601030) (lf 1630279) (lf 9076870068535266394278) (lf 14362632278))) (node (node (node (lf 10000375941) (lf 13422649416) (lf 10000375941) (lf 10000375941)) (lf 16040583343) (lf 7449731087) (lf 2023651)) (node (lf 5570224147) (lf 34088551858198) (lf 52232641372183) (lf 3309875)) (node (lf 123705863954585) (lf 35738356260913) (lf 122609976598687) (lf 1335448)) (node (lf 1384489) (lf 127007083520135) (lf 1080992019110232232) (lf 11274838056))) (node (node (node (lf 13356032135) (lf 125359358771296) (lf 13356032135) (lf 13356032135)) (lf 91882494582086001678942224) (lf 53331750412305) (lf 753724)) (node (lf 30238650327059) (lf 12685107355) (lf 423388948615282714) (lf 3195211)) (node (lf 1466531) (lf 1153027620231151776) (lf 9445746397716005126304) (lf 10940039198)) (node (lf 1044928033423917192) (lf 114912455614661) (lf 7315693645) (lf 12080283700))) (node (node (lf 92919001325701) (lf 8855234388183685070992) (lf 123709085556937) (lf 3252619)) (node (lf 120409073901723) (lf 4094074925) (lf 6510321749) (lf 3309923)) (node (lf 125906229469349) (lf 42336097181701) (lf 9003074085041039229092) (lf 11275624488)) (node (lf 1053944579064430754) (lf 1679555) (lf 110620845065368920025317422) (lf 12214689846)))) (node (node (node (node (lf 1597587) (lf 15302418532) (lf 1597587) (lf 1597587)) (lf 3154436111) (lf 14027432077) (lf 8892402629997261095088)) (node (lf 114910844559497) (lf 99517816152213) (lf 14698602707) (lf 3227943)) (node (lf 999903581552459918) (lf 96111964126363120197550110) (lf 6510338079) (lf 105562780467216)) (node (lf 96218610196615) (lf 56630687899719) (lf 9076870067985174806694) (lf 15302156388))) (node (node (node (lf 13221798021) (lf 15033172052) (lf 13221798021) (lf 13221798021)) (lf 35737416622121) (lf 16040730831) (lf 1859763)) (node (lf 945853788618653843) (lf 1107989974220161190) (lf 51682885550102) (lf 3309887)) (node (lf 106113677861009) (lf 35738289143840) (lf 1843297) (lf 12886147136)) (node (lf 26391030841380) (lf 7896134315035445444742) (lf 876643) (lf 117659019165736))) (node (node (node (lf 40133315338247) (lf 131956428636256) (lf 40133315338247) (lf 40133315338247)) (lf 106114751783057) (lf 62128917192777) (lf 901214)) (node (lf 47830836371463) (lf 16845856923) (lf 14967070931) (lf 3178833)) (node (lf 55528357437477) (lf 1597507) (lf 6913040483) (lf 105563719991326)) (node (lf 483373) (lf 128106595147913) (lf 132507057823917) (lf 126455917625396))) (node (node (lf 110511187435657) (lf 3959857203) (lf 123709085556881) (lf 3326211)) (node (lf 6241394715) (lf 106115557138605) (lf 794717) (lf 3342701)) (node (lf 125906229436549) (lf 55531042086981) (lf 9003074085041038983332) (lf 12215148598)) (node (lf 7315267629) (lf 1794255) (lf 1080995317913600174) (lf 109964048269376))))) (node (node (node (node (node (lf 155655) (lf 126456722931776) (lf 155655) (lf 155655)) (lf 12685025453) (lf 1679437) (lf 62129789829200)) (node (lf 112161729912964) (lf 12282405043) (lf 8855446076609906966728) (lf 3227927)) (node (lf 6241624097) (lf 35738356211743) (lf 123160135155916) (lf 3342703)) (node (lf 30239724216359) (lf 125907840344261) (lf 60480052543558) (lf 1335363))) (node (node (node (lf 4630585349) (lf 16107044931) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 1695823) (lf 811059)) (node (lf 7674638256168252850316) (lf 1098977826827436180) (lf 50583239802900) (lf 3244331)) (node (lf 53330676293663) (lf 106115691307167) (lf 6375989279) (lf 123154966773776)) (node (lf 100617059360903) (lf 98530627489893313900199942) (lf 132506789404841) (lf 1335403))) (node (node (node (lf 4764917767) (lf 16107044948) (lf 4764917767) (lf 4764917767)) (lf 62125695672361) (lf 16040845519) (lf 16577781943)) (node (lf 3556941829) (lf 1531963) (lf 135254360342726) (lf 3342661)) (node (lf 1335331) (lf 141300197744817) (lf 53332622835744) (lf 15033630816)) (node (lf 97318121824421) (lf 40136939708425) (lf 1941613) (lf 15771959336))) (node (node (node (lf 84122371432583) (lf 15772467302) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607917) (lf 101553901350691461298487312) (lf 17248944352)) (node (lf 87971199090824) (lf 499771) (lf 53332555817045) (lf 3277139)) (node (lf 55528894275589) (lf 1614019) (lf 59930162520101) (lf 123155906297886)) (node (lf 1417379) (lf 1044949476249747592) (lf 7584211047) (lf 13087719478)))) (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 6241755205) (lf 132507192107217)) (node (lf 783713206245908614) (lf 12282388627) (lf 1728595) (lf 3178789)) (node (lf 52229017165847) (lf 34638576148511) (lf 15034196172) (lf 10201726992)) (node (lf 56627600613383) (lf 918844288368394372) (lf 131407277777063) (lf 688163))) (node (node (node (lf 10000343173) (lf 123158724870216) (lf 10000343173) (lf 10000343173)) (lf 11745419407) (lf 6375989319) (lf 2007267)) (node (lf 1543675923) (lf 34638307680279) (lf 1761367) (lf 3178801)) (node (lf 53330676293649) (lf 864796144299262110) (lf 123710025162911) (lf 131951059927056)) (node (lf 8486322024707362447522) (lf 127007486189767) (lf 128108474212521) (lf 98967321215016))) (node (node (node (lf 13355786375) (lf 14362173526) (lf 13355786375) (lf 13355786375)) (lf 62125695639569) (lf 1712209) (lf 7315628093)) (node (lf 99516071190675) (lf 279256166205636634) (lf 6376104027) (lf 3293511)) (node (lf 811043) (lf 141300197630113) (lf 1153045214564942032) (lf 1925272)) (node (lf 128104984289445) (lf 40136872591368) (lf 7584194637) (lf 12080144436))) (node (node (lf 110512261111943) (lf 132504104607889) (lf 132506252353743) (lf 3187075)) (node (lf 10738671752) (lf 4362575917) (lf 6241869909) (lf 3162467)) (node (lf 99517413531813) (lf 1613893) (lf 55531914428452) (lf 15771877406)) (node (lf 1925295) (lf 876635) (lf 7584210991) (lf 123157516910646)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 14027432133) (lf 141303419314353)) (node (lf 2951623176328392572936) (lf 32988906012692) (lf 6107619411) (lf 3309861)) (node (lf 999887088878043278) (lf 4228309039) (lf 6510338135) (lf 92368640737296)) (node (lf 88859811084653856798556166) (lf 47834058006599) (lf 8781695141208057757862) (lf 15033172003))) (node (node (node (lf 13221601413) (lf 15772221512) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 4058707078566841466894) (lf 2023635)) (node (lf 10403094675) (lf 30239925518358) (lf 51682885648454) (lf 3326259)) (node (lf 106113677910161) (lf 35738356260897) (lf 1008928926708973774) (lf 11275534376)) (node (lf 26940786663461) (lf 127008023109831) (lf 1925227) (lf 13087604776))) (node (node (node (lf 891803995215036551) (lf 126458870415456) (lf 891803995215036551) (lf 891803995215036551)) (lf 91882494649641645491191824) (lf 53331750395977) (lf 7248511036)) (node (lf 47830836371475) (lf 12819325083) (lf 14967087323) (lf 3244363)) (node (lf 1859747) (lf 9445602264933595480224) (lf 1153045214564843680) (lf 92369580261406)) (node (lf 1044931881915957384) (lf 128106595147973) (lf 7315693613) (lf 117659824472116))) (node (node (lf 110511187370117) (lf 8855301943827497320592) (lf 132505178579145) (lf 3260675)) (node (lf 119859250946194) (lf 499765) (lf 6510321749) (lf 3342691)) (node (lf 99517413499013) (lf 55531042054213) (lf 8707908163813707907236) (lf 12080021539)) (node (lf 1417261) (lf 1794253) (lf 132507192058063) (lf 15772074038)))) (node (node (node (node (lf 873787397950718084) (lf 15436636262) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 14832738501) (lf 9445818464107209818288)) (node (lf 114910844690577) (lf 134702322458773) (lf 14430134419) (lf 3309863)) (node (lf 1318945) (lf 106115691405495) (lf 6376087639) (lf 13087408144)) (node (lf 127005338443943) (lf 47833655336967) (lf 132506789404901) (lf 15435874339))) (node (node (node (lf 1105927) (lf 15301640276) (lf 1105927) (lf 1105927)) (lf 26941189333009) (lf 14027448463) (lf 1728691)) (node (lf 1220629) (lf 135252682399922) (lf 122609976631495) (lf 3350935)) (node (lf 123705863905425) (lf 35738289045536) (lf 53332690051153) (lf 1597592)) (node (lf 216195324652584968) (lf 8486430125394151096454) (lf 1941739) (lf 123156577386536))) (node (node (node (lf 40134925950983) (lf 126459138850916) (lf 40134925950983) (lf 40134925950983)) (lf 132504104607919) (lf 53331750363153) (lf 901182)) (node (lf 47832447049751) (lf 1548349) (lf 14967070875) (lf 3211601)) (node (lf 29139809902597) (lf 565315) (lf 106993846205060452603936802) (lf 13087522846)) (node (lf 876591) (lf 1044949476249747652) (lf 132507057627309) (lf 12080472116))) (node (node (lf 110512261177481) (lf 3557187603) (lf 132506252353737) (lf 3350935)) (node (lf 4093861909) (lf 105565801365676) (lf 6241820749) (lf 3211631)) (node (lf 6641602578041397330052) (lf 46734412128261) (lf 1892455) (lf 12885426211)) (node (lf 4094009381) (lf 1925327) (lf 1076488969238724782) (lf 12885590080))))) (node (node (node (node (node (lf 286727) (lf 12885778496) (lf 286727) (lf 286727)) (lf 11879686285) (lf 5436448837) (lf 62129789829168)) (node (lf 87420906365063) (lf 12550840499) (lf 8265082710607389065360) (lf 3277079)) (node (lf 6241624085) (lf 4362592311) (lf 15034196186) (lf 3252619)) (node (lf 56628003282983) (lf 112713432342661) (lf 60480052543526) (lf 1597603))) (node (node (node (lf 2483200005) (lf 16107724912) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 5436465223) (lf 679987)) (node (lf 7674638256168252850312) (lf 9002857884217955877012) (lf 46734747664404) (lf 3260715)) (node (lf 4362346513) (lf 105015911309471) (lf 105784551419033653416149022) (lf 126453501706256)) (node (lf 127005875364007) (lf 98531217785703672605851654) (lf 128108608430249) (lf 1925283))) (node (node (node (lf 4765048839) (lf 123159664394326) (lf 4765048839) (lf 4765048839)) (lf 62126769446957) (lf 14966972559) (lf 16577650871)) (node (lf 5704425477) (lf 4228358203) (lf 135254830145734) (lf 3162439)) (node (lf 303139) (lf 141300197744801) (lf 53332488618016) (lf 15302066276)) (node (lf 92919941079177) (lf 44535120453641) (lf 7584194661) (lf 131952670539816))) (node (node (node (lf 110510650499207) (lf 131956831289446) (lf 110510650499207) (lf 110510650499207)) (lf 106114751733905) (lf 123709085573321) (lf 17248944320)) (node (lf 87971199090824) (lf 4362575925) (lf 6510321755) (lf 3293523)) (node (lf 88253503491431971867082756) (lf 1630403) (lf 59930162274341) (lf 125354929586206)) (node (lf 1532077) (lf 1044949476249731208) (lf 62129856897103) (lf 109963377180726)))) (node (node (node (node (lf 1335429) (lf 688195) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 7315497029) (lf 141303419363561)) (node (lf 927837190414786694) (lf 1482805) (lf 5839167571) (lf 3195173)) (node (lf 34636696870935) (lf 4228341815) (lf 1826911) (lf 86871082516496)) (node (lf 56628540203047) (lf 1026930679425286276) (lf 128108608413863) (lf 1335380))) (node (node (node (lf 11074084997) (lf 125357748158536) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 7449731143) (lf 2007251)) (node (lf 3422724115) (lf 34638307581975) (lf 52232641470487) (lf 3211569)) (node (lf 88521357598865) (lf 860289795624386718) (lf 123710025097375) (lf 10604445726)) (node (lf 8486285992611741450374) (lf 127008023060679) (lf 132506789159081) (lf 100066832859176))) (node (node (node (lf 11208351879) (lf 15772336214) (lf 11208351879) (lf 11208351879)) (lf 62126769446929) (lf 53331750412361) (lf 884828)) (node (lf 99516071190661) (lf 12819341499) (lf 6241869907) (lf 3342663)) (node (lf 1351843) (lf 869299194305052832) (lf 1013431976714698912) (lf 16107372656)) (node (lf 792726454291169416) (lf 43985364631560) (lf 7584194605) (lf 13087703092))) (node (node (lf 84122371432581) (lf 7084346957107568115856) (lf 123709085573265) (lf 3195139)) (node (lf 87971199090824) (lf 532541) (lf 761947) (lf 3195235)) (node (lf 125905692598437) (lf 46734412161093) (lf 59380406452260) (lf 131951999451166)) (node (lf 1532067) (lf 12175328519692063703106) (lf 7449927759) (lf 125356540198966)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 14832771277) (lf 9445818464107210014928)) (node (lf 2951695242168969052172) (lf 29140413874196) (lf 5839151123) (lf 3326245)) (node (lf 999903581619609754) (lf 4228309023) (lf 53332690001951) (lf 98965710602256)) (node (lf 88859811120685952352403462) (lf 56630151028807) (lf 9076843046387410583718) (lf 15033720928))) (node (node (node (lf 11074183301) (lf 131954818023496) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715618958) (lf 14027448519) (lf 2023603)) (node (lf 12013707411) (lf 34088551759894) (lf 51682885648406) (lf 3211583)) (node (lf 123705863954577) (lf 35738356162593) (lf 1008928926708908190) (lf 12080840756)) (node (lf 22542605918217) (lf 127007486173319) (lf 893035) (lf 109962437656616))) (node (node (node (lf 1122313) (lf 15033262176) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 62127843418185) (lf 7248511036)) (node (lf 47832446984211) (lf 16845889723) (lf 14832853203) (lf 3293515)) (node (lf 1351717) (lf 1153027620231053472) (lf 1153045214430625952) (lf 98966650126366)) (node (lf 1044931881915941000) (lf 110514274869385) (lf 110016382146554406048989228) (lf 123157382692916))) (node (node (lf 110512261111941) (lf 1466419) (lf 114912724066449) (lf 3293443)) (node (lf 2214813717) (lf 499757) (lf 6510321741) (lf 3178861)) (node (lf 125906229502117) (lf 46734143692805) (lf 9003056068993060733092) (lf 12080930868)) (node (lf 3288703013) (lf 1925325) (lf 132507192058031) (lf 131953610063926)))) (node (node (node (node (lf 1089541) (lf 1925187) (lf 1089541) (lf 1089541)) (lf 4228243471) (lf 15906480325) (lf 9445818464106941382832)) (node (lf 6493974569610265067656) (lf 846776247694688404) (lf 51132995624981) (lf 3326247)) (node (lf 4362346527) (lf 106115691405471) (lf 6376087583) (lf 109960827043856)) (node (lf 100616656707719) (lf 56629748359175) (lf 128108608659657) (lf 15436374118))) (node (node (node (lf 1543577607) (lf 15435874388) (lf 1543577607) (lf 1543577607)) (lf 62125695688745) (lf 14966972615) (lf 9224480056518695862450)) (node (lf 3556941843) (lf 135252212596902) (lf 1108007568553951430) (lf 3178821)) (node (lf 123708011454617) (lf 35738154827808) (lf 53332690051105) (lf 13423018056)) (node (lf 22542538801160) (lf 8486466157489704943750) (lf 1958123) (lf 125355600674856))) (node (node (node (lf 40134925950981) (lf 15301697636) (lf 40134925950981) (lf 40134925950981)) (lf 106114751766697) (lf 62127843385361) (lf 770110)) (node (lf 47832446984199) (lf 4362575931) (lf 16846119067) (lf 3293521)) (node (lf 55528894308389) (lf 581699) (lf 15504023779) (lf 109961766567966)) (node (lf 876603) (lf 936859236700815496) (lf 1080994218401956012) (lf 15772057652))) (node (node (lf 110512261243017) (lf 3959873587) (lf 123709085524113) (lf 3178761)) (node (lf 6241345557) (lf 103916332548268) (lf 6241820749) (lf 3244399)) (node (lf 8412490009117514285188) (lf 55531042021381) (lf 61029808365639) (lf 12886237248)) (node (lf 7315234853) (lf 1794243) (lf 1974385) (lf 117660629778496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772155968) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 6241787981) (lf 62129789599792)) (node (lf 96217938927759) (lf 12148170899) (lf 8855378520966094717072) (lf 3293463)) (node (lf 1302559) (lf 4362592303) (lf 123160135155916) (lf 3187075)) (node (lf 30239321546759) (lf 125907571875973) (lf 56631426072614) (lf 13422362659))) (node (node (node (lf 4630683653) (lf 13422461000) (lf 4630683653) (lf 4630683653)) (lf 16040468655) (lf 6376005711) (lf 6577340466)) (node (lf 7674638256168252833928) (lf 1098981675319459988) (lf 414377900465750036) (lf 3309867)) (node (lf 6509830161) (lf 105015642808479) (lf 123710025195735) (lf 9664552976)) (node (lf 127005875298439) (lf 98531217821735768159698950) (lf 132506789388489) (lf 16107044899))) (node (node (node (lf 9597689991) (lf 125358687682646) (lf 9597689991) (lf 9597689991)) (lf 35737416572945) (lf 16040714383) (lf 16846119099)) (node (lf 5704687637) (lf 4094124083) (lf 1108007568553951430) (lf 3211591)) (node (lf 319523) (lf 106115557105825) (lf 141302345474257) (lf 15436284006)) (node (lf 97318121824393) (lf 44535120437257) (lf 62129722662989) (lf 100067638165556))) (node (node (node (lf 92919001325703) (lf 16107044971) (lf 92919001325703) (lf 92919001325703)) (lf 132504104607913) (lf 132505178595529) (lf 17248813248)) (node (lf 10738671764) (lf 4362575925) (lf 6510321755) (lf 3211615)) (node (lf 88255274378863047984037892) (lf 1728707) (lf 59380406698052) (lf 126454441230366)) (node (lf 1925293) (lf 745549) (lf 62129856897071) (lf 12214501430)))) (node (node (node (node (lf 1597573) (lf 1597524) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 7315628109) (lf 132507191877809)) (node (lf 927837191354310790) (lf 33538661720085) (lf 6107603027) (lf 3227941)) (node (lf 52228882882575) (lf 4228341791) (lf 6510338139) (lf 9663963152)) (node (lf 56628540137479) (lf 1026932878448541828) (lf 9076870068535266394310) (lf 14362001443))) (node (node (node (lf 13221568645) (lf 126457259802696) (lf 13221568645) (lf 13221568645)) (lf 12819226767) (lf 7449862223) (lf 2007219)) (node (lf 3422740499) (lf 34088551858214) (lf 47834326425623) (lf 3277107)) (node (lf 106113677910169) (lf 1581121) (lf 122610245099679) (lf 1245219)) (node (lf 8486322024707295297670) (lf 118210990497927) (lf 1080992019110461640) (lf 105564391079976))) (node (node (node (lf 13355835527) (lf 131955757547606) (lf 13355835527) (lf 13355835527)) (lf 91880723694654925561987088) (lf 62127843434569) (lf 884796)) (node (lf 98966046916740) (lf 12685107379) (lf 6376087635) (lf 3162443)) (node (lf 1368227) (lf 1153027620231151792) (lf 1153045214564941984) (lf 10603487262)) (node (lf 1044931881915957412) (lf 43985364615176) (lf 62129722466349) (lf 109963242962996))) (node (node (lf 110510650499205) (lf 8855301943827497320616) (lf 132505178595473) (lf 3227907)) (node (lf 3959676955) (lf 4094074925) (lf 53332555767885) (lf 3228003)) (node (lf 99517145063557) (lf 55530505183301) (lf 9003074085041039229124) (lf 11274616867)) (node (lf 1925307) (lf 1695949) (lf 7449927727) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 15301640259) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 15906513101) (lf 9445818464107210014896)) (node (lf 114908697059465) (lf 32988905898004) (lf 102157552558725185994768402) (lf 3211559)) (node (lf 999903581619609742) (lf 4228243487) (lf 6510338127) (lf 100065222246416)) (node (lf 100617059377319) (lf 43435608825863) (lf 9076870068535266164902) (lf 15301640227))) (node (node (node (lf 13221666949) (lf 14362001492) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 14966989007) (lf 1859795)) (node (lf 14161191059) (lf 104465887019174) (lf 47834259308566) (lf 3277119)) (node (lf 123708011454623) (lf 35738289143856) (lf 1004422578034032798) (lf 12215058486)) (node (lf 26940786663433) (lf 127008023044231) (lf 909419) (lf 11274977320))) (node (node (node (lf 22541129293831) (lf 15772418144) (lf 22541129293831) (lf 22541129293831)) (lf 132503030849705) (lf 53331750395921) (lf 7449862207)) (node (lf 30238650327047) (lf 12550824091) (lf 14832853147) (lf 3342667)) (node (lf 29140078370853) (lf 1153027620096835744) (lf 1859683) (lf 100066161770526)) (node (lf 385069) (lf 128107132035271) (lf 132507057823949) (lf 125356405981236))) (node (node (lf 92919001391241) (lf 3691421747) (lf 132506252353741) (lf 3318163)) (node (lf 4093911067) (lf 106115557187765) (lf 6510321741) (lf 3309933)) (node (lf 125905692565637) (lf 55530236715013) (lf 9003074083391570215076) (lf 12214255651)) (node (lf 4094042157) (lf 1695939) (lf 1080995317913796814) (lf 13087801408)))) (node (node (node (node (lf 1409359877) (lf 1597547) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 13758931085) (lf 9445818463007429755056)) (node (lf 7674566190327676371080) (lf 1098981675319574692) (lf 51132995510293) (lf 3162411)) (node (lf 6509830175) (lf 106115691372719) (lf 6376054863) (lf 9664364560)) (node (lf 127005875314855) (lf 56630687948871) (lf 128108608659625) (lf 876579))) (node (node (node (lf 4764803079) (lf 876628) (lf 4764803079) (lf 4764803079)) (lf 35737416605737) (lf 16040714439) (lf 16443547829)) (node (lf 5704425491) (lf 135252682399910) (lf 122060220809414) (lf 3227973)) (node (lf 123708011454609) (lf 106115691421873) (lf 53332622934096) (lf 1245268)) (node (lf 26391030841352) (lf 1646665) (lf 1925347) (lf 126455112319016))) (node (node (node (lf 40134926016521) (lf 15772450916) (lf 40134926016521) (lf 40134926016521)) (lf 132503030833321) (lf 62128917192721) (lf 7382745150)) (node (lf 10256632915856606773254) (lf 4094124085) (lf 9224371956933029675162) (lf 3342673)) (node (lf 55528088969221) (lf 680003) (lf 1876069) (lf 10603888670)) (node (lf 10994736881380318609442) (lf 8560226109437932765320) (lf 1067481769849749676) (lf 131953475846196))) (node (node (lf 7379454313395251101828) (lf 3691405331) (lf 132505178546321) (lf 3162391)) (node (lf 4093911061) (lf 1564735) (lf 761941) (lf 3285391)) (node (lf 8412526040113556504708) (lf 97926681079912863791333380) (lf 61029808365607) (lf 548899)) (node (lf 7315365933) (lf 1925339) (lf 62129856946257) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ae08e83030671 0xafa436c3990965 0xa9a15bc2b70c6a 0xaea14ec29d0c5e) (w 0xc5432e42a78506 0x21be24684b4857f 0x15e2438c519057d 0xaba2b9c5730c56)) (q (w 0x59c0ef83130306 0x19ac338868b0d46 0x15e600386690cde 0x21ce31a86390b21) (w 0xac243ac5e30cb5 0x1234251487784ee 0x123406d84b690f3 0x12fc31984c490f7))) (q (q (w 0x131629483a9097f 0x21f6145828901e5 0x7c243fc13101d5 0x3aa18ec31d0646) (w 0x15642c14881825e 0x221638486d09107 0x221e09e812f0ec5 0x1d62444c7ff01d6)) (q (w 0x3ac444813d0262 0x222e310856a9113 0xaea446c3ad0b29 0xeb4261488f8c8a) (w 0x224e00f82949123 0x7c244ac52b0981 0x5340b5817110be 0x22661d784be912f)))) (q (q (q (w 0x37a44dc3050cb9 0x18d4150489d8d02 0x1a0634080e0913f 0xa52450c25d03e1) (w 0x86415748a384ee 0x99c1ab4219843a 0x229623d8554843b 0x1b5233bc6770d0d)) (q (w 0x77c1f686a70dd2 0x229e14382a08d0f 0x6a218c4310cb1 0x19ec35448a9875e) (w 0x67415b46a983be 0x15aa456c3211157 0x1c1434148af8c46 0xf8420983e28d07))) (q (q (w 0x1a2633d86889163 0x14d2459c20103e1 0xa2c00d44db89b6 0x22de0cb82b6916b) (w 0x22e63ea813d0f91 0x1fea454c3651151 0x1ff245dc839027a 0x75245ec845027a)) (q (w 0x18ec26148bf84ce 0x230e09e87949183 0x23160a6814f03a1 0x12fa463c5271131) (w 0x18ec15e48c98a56 0x2cc08848cb8c66 0x233e09780e2919b 0x74a353c6a703bd))))) (q (q (q (q (w 0x1872468c5a50342 0x22d415e48d38cc2 0x22d60cf86430762 0x10f4269841b0801) (w 0x75246ac5530aaa 0x6a46bc25d02d6 0xaf23adc7510eb6 0x5443bc88d98c8a)) (q (w 0x99c0e948db829e 0xc1419c48dd8b5a 0x238627c865091bf 0x3b2471c07901c9) (w 0x1e407548e580aa 0x23a6270865091cf 0xaba475c50d1135 0x88c1a648ed860a))) (q (q (w 0x191c31e48ef8452 0x23ce28984b291e3 0x23d61f688850df5 0x5540dc48f78be2) (w 0x23ee289889a91f3 0x48c47ec3090675 0x240602f870a91ff 0x1a8c481c7050cdd)) (q (w 0x82c2ee4905800e 0x1b4a483c56f0aea 0x240e1f680071206 0x1b4a484c2770521) (w 0xb6c150490b8e0a 0x243e31182ae921b 0x15aa488c277055d 0xb4c194491382ba)))) (q (q (q (w 0x19e248ac1170226 0x18842b346798cf6 0x7c248bc4a10cf7 0xa8c1508325040e) (w 0x194248cc283054e 0xbb419b491b85da 0x247e03783e4923b 0x6e2490c1290a81)) (q (w 0xa240f8492382ba 0x24862788920924b 0x13cc493c0c70945 0x24ae0ae856c9253) (w 0x24b640083730ff1 0x24be3f685c50fe9 0xa4a498c48d0965 0x1734327493385ce))) (q (q (w 0x24de27c8540926b 0x150a49cc6010c9d 0xbcc327493b88be 0x24fe1b984a0927b) (w 0x19be338866f000d 0xd3a338c2f30ca1 0x128a4a0c2290446 0x177a4a1c2950c4a)) (q (w 0x177e30b861d082e 0x1d824a2c3730795 0x23c24a3c5130a32 0xdcc3eb48f18932) (w 0x1aa438149498f9e 0x1fb41b987e49297 0x253e206864c929b 0x53c0d289250575)))))) (q (q (q (q (q (w 0x254605d84a8924b 0x1f724a9c283053d 0x66c0f849558506 0x256617f865a92af) (w 0x11641e6495b869a 0xdf41ba882c92bb 0x241648281de92bf 0x254a4b0c5c30c99)) (q (w 0x11641e4496382ea 0x1a8e35181de92cb 0x7c2369c6d307d9 0x924491496785ee) (w 0x25a610382a09247 0x1c724b5c4f30a7d 0x15024b6c45908be 0x19a4003496f89e6))) (q (q (w 0x13cc43c46698cd6 0x25c627984a28cd7 0x15024b9c48d11e5 0xc044a549758a1a) (w 0x196432e821f0be2 0x25de05980f29297 0x15024bcc3150ed9 0x1714326497b8a26)) (q (w 0x25fe27c864c92fb 0x19724c0c50d0981 0xbb446f49838a32 0x261609680ea91bf) (w 0xa4a4c3c0bb01cd 0x262e1798989818e 0x15024c6c11b01cd 0x146427c898f823e)))) (q (q (q (w 0xb6416b863c9323 0x1734178864e85af 0xfb444286e685b3 0x2216115808c8dcf) (w 0x15024c9c07d01d9 0xbe44b349958246 0x7840f482fa92cf 0x2666295854c932f)) (q (w 0x266e2ba841d0ae1 0x19724cec4350a99 0x19424cfc5210612 0x268e17989a189fe) (w 0x269614a86230ad1 0x160a4d3c22b011d 0x259a4d4c4b70c42 0x26ae1aa835104b2))) (q (q (w 0x128a4d6c4ff10f1 0x178c32c49af89fe 0x7840f2832a9363 0x126429384bc9367) (w 0x191424d84c2936b 0xdcc44584a4936f 0x186c2c5861e9373 0x26ee2f185888b17)) (q (w 0xa7a4dec5590b09 0x26fe0f2828502fa 0xa724e0c0510579 0x14242a549c382aa) (w 0x271e21f85f8938b 0x27262f685ef0d0d 0x152a4e5c6210b0d 0x15742c849cd89c2))))) (q (q (q (q (w 0x274611481ac939f 0x274e31d88cb0576 0x27424eac04901d5 0x130c15e82bb1382) (w 0x3b401682a293a3 0x148415f49d7819a 0x276e2f1858293b3 0x154a4eec5e30c09)) (q (w 0x98c18e49df8a1a 0x154a4f0c35106ae 0x236c4e849e38a56 0x11ac294855293a3) (w 0x279e2e2864e93cb 0x19724f4c3910b31 0x163415e49eb85fe 0xac07349ed8986))) (q (q (w 0x88c1aa49ef81d6 0xbe44b3831d13e3 0xd5c130831c93e7 0x21c11a49f586a2) (w 0x259c4f9831d04b2 0x7c2043c9f505f2 0xd5c18d831f04c6 0x272c25b423586a2)) (q (w 0x27de1cc84b893e7 0xf724fcc31b03e1 0xb414e49fb86d6 0x2ec4e1402b8056) (w 0x27f6290865c9387 0x22ca4ffc5e30b09 0x2ec4d748b3844a 0x280e02585949403)))) (q (q (q (w 0x28163158639053d 0xa8a503c45d079d 0x1a504c62b0c72 0x19042ca46798cf2) (w 0x28362ae859b1417 0xd42507c05f079d 0x96c4b34a1185fe 0x28560d382bc9427)) (q (w 0xd5c1aa831f12cd 0x2866290875e942f 0xcaa50dc0850149 0x5e41514a1d859a) (w 0x8a415e4a1f8c7e 0x181a510c283054e 0xa9a511c45d0bc6 0x288450e4a258c86))) (q (q (w 0xec41f14a1d854e 0x25a64b482a2944f 0x604514c2ff056d 0x28b61cc88029457) (w 0xc9c15b822b022d 0x28c611182b6945f 0x161a519c45d0c11 0x28de1cc8a358ab2)) (q (w 0xa8451089191439 0xb6c4d049198506 0x28e63308234943b 0x28ee23d85a107c5) (w 0x28f609b831d06a9 0x236a51fc45d0e15 0x14342a748db8552 0x290e06389ae9483))))))) (q (q (q (q (q (q (w 0x7a60f081e905f9 0xd52522c55d0b1d 0x1662518c31f1462 0xc8415b4a478bc2) (w 0x28ee1d88a3a9493 0xdfc1f6890b0d7d 0x292e2e285cb1217 0x284e50b8a130469)) (q (w 0x285e17c826306ad 0x22124d3c04d134d 0x53c0d54885809a 0x19262e086488357) (w 0x17da2fdc5bd0bf5 0xd941de45f78b7a 0xeee1b283ba877b 0xe3a1dcc3650771))) (q (q (w 0xd8c1c5438f86c6 0xe361b1838c8717 0x6ba0d4c14f0351 0x53c0d641af829e) (w 0x17e62de85f8835b 0x5f22eec5bb0bb9 0x5340bd417d829a 0x5fe0a6817e82f7)) (q (w 0x271a459c14d1165 0x16d42ea49c78b7a 0x6460a381908bab 0x64a0cac1470329) (w 0x5241404193828e 0x125e1af84968503 0xdfa1c0c35b0701 0xd741d1437f86b6)))) (q (q (q (w 0xe9e1ae83a68747 0x5921d2c35d0749 0x16dc2f84165828a 0x156e2dc855a8be3) (w 0x5a20b3c14502cd 0x1ac4684169828a 0x23561b188d491a3 0x26fa492c6431249)) (q (w 0x4cc4fa49bf83da 0x274e31989d293eb 0x10c245ac3651169 0x19044f644318a3e) (w 0x292e2da8a4a93db 0x21a4e4c5b71391 0xaa44e840878266 0x15e60a2857893a3))) (q (q (w 0x1a33ac675000d 0x19cc003466d8cda 0x19ce34f81de800f 0x77a34fc6a103bd) (w 0x1abc14041df8d4a 0x1a9635882808d43 0xfb2140c6b30501 0x1b441f646af8d9e)) (q (w 0x1ace36a83ec8d63 0x125a1f6c6d707d9 0x1b8424b46cf8dca 0x125e37184968da3) (w 0x156a36ac6ef0ab5 0x1bb42ad46d78de6 0x1b8e378855a8dc3 0x19fa2adc6eb0ab5))))) (q (q (q (q (w 0x1c1c362467f8e0e 0x19ce38386728d8b 0x156a357c7070d5d 0x1c24346455b8e0e) (w 0x19b6384866c8d1b 0x1ac234fc7090d3d 0x1c2437046b18e12 0x1a3e382868e8dc3)) (q (w 0x1afa34cc7050d31 0x1c1436446bf8e0a 0x1b4638286d08d93 0x1a4236ac7050da9) (w 0x1bfc00346918dfe 0x77e37f81de800f 0x1b2a360c6e90d81 0x1ba436e46cb8dd2))) (q (q (w 0x19d637486748dbb 0x1b3a359c6e90d65 0x1aec34a46cf8dd2 0x1a7635d869c8d2b) (w 0x6a140c6bb0501 0xfdc00d46bb9042 0xd9e1b3801a87ef 0x6a1b1c3630035)) (q (w 0x207c00d46e58f02 0xd661ac801a8dd3 0x6a1b2c3650035 0xfc400d436986d2) (w 0xff61fe801a87e3 0x6a375c7b30035 0x202c00d46ed9032 0x1bc6407801a8ddf)))) (q (q (q (w 0x6a379c7f70035 0x204c00d46ff904a 0x1c1e3f1801a8e0b 0x6a384c81b0035) (w 0x205400d473b8e76 0x1ece3e6801a8f03 0x100200dc71b0035 0x1e1420040198032)) (q (w 0x3e00784008e37 0x1c6a00ac0150801 0x1e9435d44018f4a 0x1b960a186e48d77) (w 0xd62374c7a30dd1 0x54c1b443598f06 0x1b5e0a586d686d3 0x156a371c14b0dc5))) (q (q (w 0x52c370455b8296 0x1b560a586d48dc3 0x1bb2375c7710dd5 0x1e2437746ed8f32) (w 0x1bc63c686f08ddf 0x1bfa379c77d0de5 0x1e4438246ff8f52 0x1c1e3bc87068e0b)) (q (w 0x1cea384c79d0e11 0x1e543c0471b8e62 0x1df63ba87b28e77 0xada00dc7110035) (w 0xd6c5254711924a 0x1e1632289d08f03 0x15da3cec15d1349 0xa423d9c6550b86)))))) (q (q (q (q (q (w 0x28ea3e6c15d115e 0x9e448247e380d2 0xa4c0ad87f784f6 0xb40be480b852e) (w 0xf92407c2a312d2 0x204e2d3847b070e 0x67c40ac6430b29 0x206e11282729033)) (q (w 0x23440e8820102fd 0xa4a40fc1a10b4a 0xa1c151482184ee 0xc2419c482582e2) (w 0x2346172833c915f 0xf8a492c5c51465 0x22ba4d2c47b0b5a 0x103434349d185ca))) (q (q (w 0x15a42b585b503f2 0x1f3c1cc87d89477 0x12541cd866e9497 0x1f62526c4b50972) (w 0xd9a527c7df0bc6 0x21aa528c8cb033a 0x67c2c8486b85da 0x96413089f894a7)) (q (w 0xa7a4fcc35706a2 0x26fc1428a55806a 0x12442478902937f 0x295e0aa856a9207) (w 0x128405d8621053a 0x62c4824a598952 0x26fc1504a5b830a 0x9640f849bf850a)))) (q (q (q (w 0xbfc1a6425984c2 0x178c0c4858494bb 0x143c32e4a5f8ab2 0x298e0c489bc94c3) (w 0x29962da85b70c09 0x299e0a381450371 0x1662534c49b0171 0x9fc1584a6b875a)) (q (w 0xa0c19082ba94db 0x143c2a04a6f8c8a 0xac2539c4e314e3 0x15843134a758c4a) (w 0x29c62738a7094ef 0x197253cc20102f9 0x29f62608a7b8a1a 0x156453fc1890b0d))) (q (q (w 0xc5428c865e9503 0x2a162ac89da9507 0x286a543c1870565 0xc3c32e4a1b80ca) (w 0x16d42db86029513 0x52c2b487969517 0x16d43274a8d828a 0x2a464f3883a951f)) (q (w 0x1942549c531097d 0x17343264a9585c6 0x84c10a865a952f 0x84c10a865e9533) (w 0x94c33986aa9537 0x1b6635786d884a7 0x6cc1574a9d88c2 0x2a8614182a0953f))))) (q (q (q (q (w 0x161a551c5b90ad1 0x84c1574aa58c46 0x2aa62da864c954f 0x2aae0a381450379) (w 0x245a556c1f70ca9 0x1942557c5d106f2 0x17443264ab185ba 0x2ad602185869567)) (q (w 0x160a55bc5590ad1 0x10455a4ab9885e 0x16841d68a0a956b 0x2aee2ac85669417) (w 0x197255ec5b70cb1 0x11fc30c4abf8602 0xeb42c74ac18b42 0x2b162ac8ab49587))) (q (q (w 0x19621efc47f07bd 0x2b1e28b85430852 0x193a551c5b51545 0xc0419c4ac983ee) (w 0x2b362b186269597 0x15b2567c03906c5 0x15643134ad18c96 0x2b5601281bc95a7)) (q (w 0x1bb256bc5190a81 0x2b660078019002a 0xa9a556c1f91559 0x5345674adb8c8a) (w 0x2b7628684be959f 0x130256fc2ed0679 0xb6c3284ae18c76 0x1014204891695c7)))) (q (q (q (w 0x2b9e1c88adc95cb 0xb02574c5e112b1 0x641b24aeb8302 0x2bbe204864c95db) (w 0x2bc635986f70ba9 0x1c0c2f84af383fe 0x2bd617589048e07 0x1a9a565c2dd1595)) (q (w 0x164257bc239047e 0x1c1257cc5f5034a 0x213400c800f002a 0x2bf624784a095f7) (w 0x161a57fc1890379 0x6242ac8a63085a 0x2c0e1c884be9603 0x141a582c3ad07c5))) (q (q (w 0x13e448d450787f2 0x145c28786b2960f 0x145c28786d29613 0x26ac11889669617) (w 0x21e09989f5010e 0x7c24d5c4570a89 0x150a4fac26304b6 0x53414f4b0d88b6)) (q (w 0x116c38f4b0f82a2 0x2c4e1c884c69623 0x1c7a58acae314b1 0x1e34420875f010e) (w 0xea41d78aec810f 0x6400a86fe95db 0xe141f24b1790d2 0x2c6e1d684be9633)))))))) (q (q (q (q (q (q (q (w 0x2c76458838f07c1 0x2c7e23f806f07c5 0x16542c7822d0351 0x2c8e23f83e29643) (w 0xbc1ed4b2580ca 0xe3c1ed4b2787c6 0x295652a82a09653 0x1d9a595c1890371)) (q (w 0x6cc3024b2d8bc6 0xd9a0d9c569137a 0xe3c1ee4b2f8936 0x15642f181b29663) (w 0x2ae61ca8ab88367 0xdbe1b785d10acd 0xaca599c18d055d 0x10942c14b35831e))) (q (q (w 0x7f40b24b378852 0x2cee173864e9673 0x141628583f30a09 0x454089822f0119) (w 0xc421080828a17 0xc604f80a5040a 0x3b2102c5c50c09 0x2cf60398421819a)) (q (w 0x285258ac3731629 0x13842a74a158c86 0xb4616880f2967f 0x14a45a0c04b0775) (w 0x280a5a1c4c10986 0x175c2b94a038092 0x291e523865e968b 0x2d1e15e804901d1)))) (q (q (q (w 0x19c25a4c5190ea5 0x1b40764b4b89f2 0x2d3e46584c2969b 0x26125a8c06906cd) (w 0xe542c14b5380c6 0x36c4374b558bca 0x19a435e837e96af 0x8ac32181ac96b3)) (q (w 0x272e4e5886c96b7 0x2d762ec81750ae1 0xada5afc55d0ae1 0x17a432c4b618302) (w 0x10c6218843296c7 0xd32219c5e90726 0x4625b2c13304b2 0x11ec30f4b6781e6))) (q (q (w 0x2dae1b984a896d3 0x2db61758aad0679 0x128a5b7c47b0aa5 0x12825b8c4cb099e) (w 0xd6c1af8b7389fe 0x2dde27f891a96eb 0x248249cc9390cb5 0xd7c2524b798a26)) (q (w 0x23825bdc0c706b6 0x14544c748e185b6 0x2dd65ba880c96fb 0xa721d5c3ab0b1d) (w 0xbb419c4b7f82e2 0x2e0e13b86269703 0x2b0a4cec5291339 0x112c1e44b858c82))))) (q (q (q (q (w 0x2e260e18590970f 0x45a5c5c4e11235 0x18fc4124b8d8876 0x2e4609780e6971f) (w 0x3a25c9c6410985 0x1f40744b9580aa 0x22463208890972f 0xa4a594cb271651)) (q (w 0x10f42614b9985e6 0x4f40734b9b8982 0x2e7e09688e2973b 0x2e86096807701c5) (w 0x15325d1c2470675 0xe2c2ba4ba589c2 0xd841ae89da974f 0x2e1e5c3855493b7))) (q (q (w 0xd325d4c2690c39 0x49419d4bab863a 0xce25d7c24d175b 0x9dc5cc4bb1824a) (w 0x2ed609e80ea9767 0xafa5dbc06901d5 0xe0c1ee4bb98a1a 0x183c1a94bbb88e2)) (q (w 0x32c1438a688c1f 0x1314463801494d3 0x73c1148354918f 0x2efe0398812977b) (w 0x1a41d78bbb118d 0x2eee05d80e4918f 0x15325e0c55d0ae9 0xc1419b4bc38a5a)))) (q (q (q (w 0x10ec04b850a978b 0x11e08980e5008e 0x154a04bc07307b9 0xbac49a443b827a) (w 0x93422e86068a17 0x2f1e10685dc926b 0x181a5e4c4990981 0x126c4484bcb8492)) (q (w 0x2f3e03e880e979b 0xf725e8c1290671 0x2f4e25f8069086e 0x6fa5eac1a90b21) (w 0x22443c24bd78302 0x2f225ecc28b0936 0x46c4b74bdb8a1a 0x19c6270867097bb))) (q (q (w 0xcda5efc47b07c9 0x19141604be185fe 0x2f964f582b697c7 0xaea5f3c2ed13cd) (w 0x67c15e4be98c76 0x1240258b4e97d7 0xfcc29a4bed8c8a 0x2f865f082b697df)) (q (w 0x274251cc13d1471 0x18fc15149d1823a 0x32c1514bf18506 0x3aa5f9c63f02e2) (w 0x2f3c0744bf580fa 0x2fde34c8194979f 0x208a5fcc17117e1 0x64378482393b6)))))) (q (q (q (q (q (w 0x276e4208015001e 0x2fee06580cd0de1 0x12fc26083b7165d 0x89c2fc4b2f8c82) (w 0x5c4142829e97fb 0x228612a88a097ff 0x12da600c6430571 0xdc1c74c03891a)) (q (w 0x164c32083b8980b 0x132c1f64c078b22 0xc4c3434c09881e 0xe40bd4c0b861a) (w 0x161c10d8190981b 0x157440c41918b06 0x193420583c8981f 0x19e2608c5cb08aa))) (q (q (w 0x1942609c0c10192 0x6438d4c1589e2 0x305e3a5800f002a 0x5260cc2d301e5) (w 0x7c260dc46508e2 0x3c58b4c1d859a 0x19e46044b1790d2 0x1944149864f004a)) (q (w 0x221415b4c1f8522 0x1fde3fb82929843 0x131a60ccc190225 0x111604683b3088a) (w 0x59a607c59f181d 0x19d434780dd150e 0xe92611c6a70d46 0x20943724c25884a)))) (q (q (q (w 0x17c2412c06700e2 0x33450f4c278df6 0x51c1cc85869853 0x12343c54c2b8296) (w 0x1e3c617c627185b 0x30c60a581490c8a 0x30be0a4814b185d 0xe4461784c30f1d)) (q (w 0x122c61881470b0e 0x30c60a4814b0c4e 0x1e6c4f68c2d0f1d 0x524313848b1862) (w 0xce2616c2830296 0x30ce1768c31823a 0xaf4066819d0dc9 0x30d61418bf917e6))) (q (q (w 0x22ba61bc3730ad5 0x26b43c54c39823a 0x19143c78c3b8176 0x30ac5e78786987b) (w 0x19143c786290506 0x30f45fc86430f36 0x7541018c1c979f 0x50c0b78071053a)) (q (w 0x1f43c34c1d8f42 0x13fc1018b1503aa 0x1e2c4b382cd05f6 0x30b43d08143053a) (w 0x30d43cb82a71442 0x18b405c4c35979e 0x7c418d82d31232 0x30743728c3502d6))))) (q (q (q (q (w 0x288461687a10286 0xa0c15e819d054e 0x33437240b9979e 0x67405c82d38196) (w 0x2e61418bcf057a 0x1cba5e7c97d0f2d 0x26843c540b98172 0xa0c31482a105b6)) (q (w 0x6944e74c1d9442 0x30d63218a20939f 0x161c02a839100a5 0x1b9415b822f037a) (w 0x51c39780cb019a 0x1e6c60e814b028a 0x1b9605c876f186a 0x1b940d182d30e5d))) (q (q (w 0x14644c741a3983a 0x1e4a60ec4f30dcb 0x178c3d38c1d1472 0x50c4b383210e9e) (w 0x52c2c281a30f42 0x4ec0524a39828e 0x101454e4c358902 0x12a42a2848f0786)) (q (w 0x1e4c27981290946 0x91c3d3870f186a 0x10b451c877b0492 0x1e2c3cd85870b0a) (w 0x2ec16981a7009a 0x8dc3cf877f0296 0x51c0de805514ce 0xaf405c876f028a)))) (q (q (q (w 0x15407482a70506 0x1dbc0a28147037a 0x30ec5504a398172 0x68c3d0814312ce) (w 0x28e4322878f0c52 0x91c591870e8347 0x178c3d381a30ef6 0x161c2c287870722)) (q (w 0x190c3c7879b1856 0x30b40a58a390c8a 0x51c0de805514ce 0x1cbc05c876f028a) (w 0x68e5f680ea8173 0x28e60a4814711d9 0x299e0a481470565 0x2b0a54ec12f06a1))) (q (q (w 0x10341e44ac38aba 0x30ae20e838a9647 0xd52616c50d1361 0x51c4ff4c35827a) (w 0x144c32c49ff8296 0x2e451c8776987b 0x4e4586870e9473 0x1304073850d0236)) (q (w 0x1dec1698b9d0f26 0xeb43c386411472 0x4e43874b0d876e 0x2aac02a805f01c6) (w 0x130a387ca390ef6 0x2092586c641161a 0x110c00a482585a6 0xb4c03484bf1162))))))) (q (q (q (q (q (q (w 0x165411689670542 0x19043d081430b1e 0x18ec3168a390ef6 0xeb458684990c6e) (w 0x16745e787a6987f 0x1e2c27f8c3f0b42 0x1c3c0b8876e979f 0x1e5c4d780bb0546)) (q (w 0x2f3c3c384ff162a 0x18b431d848b0f16 0x39a387c72f161a 0x1d3c397812f1876) (w 0x5240a382b301b6 0x28e43bd80b90eee 0x2eaa387c70f0f1e 0xbdc5ff4b0d825e))) (q (q (w 0x27fc3cd4bab8c7e 0x19c41249ff8e1e 0x16a40ea872f0c7e 0x2eac45089ff0f4e) (w 0x1dec3d0814302e2 0x233c3a741439472 0x2e43bb80db1876 0x2aaa3a7ca390ef6)) (q (w 0x46c4ba477b972a 0x231c07584bf0f26 0x13fc25483c30f0e 0x1dec05d82d30f16) (w 0x1541c8874f0f1e 0x51c5338aab0b0e 0x2e43bb814b0f42 0x1c3c3cd81430ede)))) (q (q (q (w 0x123c31340b98e5e 0xe8c36381438d62 0x524255878b06e6 0x17443cf877f000a) (w 0x10b40a2856b151a 0x1e5c0a585870b0a 0x51c387879b0172 0x14617878e800b)) (q (w 0x164421f83b8800b 0x51e03380e28173 0x52e13385a303a5 0x2062169c2f30521) (w 0x144c29f40b98172 0x1cbe21b85548e1f 0x18223a7c643139d 0x10e42fd476f880e))) (q (q (w 0xe2a3bbc6170c3e 0x12042a9477b8072 0x524169477f8276 0x160028773028a) (w 0x1b520a2c3610dc5 0xd8436b414986c2 0x156e1b0855a8dab 0x30121b0c3610dc1)) (q (w 0x16d4604441b8836 0x1b8627d8aae8daf 0x207a371c645169d 0x101c55947738012) (w 0x95612a8bbc8f0f 0x141a222c6410889 0x147c219450787de 0x164c31885968867))))) (q (q (q (q (w 0x165e1438bf28b27 0x2b923b9c06b0ee5 0x13ec577478b880e 0x10ce22784328f1f) (w 0x1e4e1f080371639 0xfb23cbc15d1145 0x244a271c4e309de 0x240439e479b8ab2)) (q (w 0x2ac55a89048f3f 0xa541488213058a 0x9dc48882b30372 0xa423d0c0050312) (w 0x9dc3d081b903ee 0x2dd413b88930312 0x19e436a86268f43 0xe6c1cc80d50556))) (q (q (w 0x2dd425984b50cba 0x58c14a47a7800a 0x207e0028b5882c7 0xaba36ec6dd0ded) (w 0x1612412c2c5058e 0x8541098893921e 0x24161cc85829203 0x217c56c490f8ab2)) (q (w 0x273e31084a29227 0x27fe033819d03a1 0x130c260843d09b5 0x4400480ce887b) (w 0x28e61cc84b689b7 0x207c1f684e90941 0xaca533c0050cf2 0x1282546c0d504fe)))) (q (q (q (w 0x2bd2555c4fb129e 0x128c2508651004e 0x7d40b44aaf800a 0x2ace0668b4c83eb) (w 0x3a256cc0cb01cd 0x13e456b4ae580e2 0x15125a7c76115eb 0x15025acc4f908b6)) (q (w 0x27643b14b95928e 0x2e5608d8b94977b 0x1c325e7c947126d 0x1c725f9c11f024e) (w 0x116422f883304b2 0x117c22d88348e3b 0x18bc3148bea97ff 0x3c00c801a980b))) (q (q (w 0x153a604c729002a 0xdd4481472f8e5e 0x192c2e584a30952 0x133c29f4c2f800a) (w 0x127c49544cd899a 0x1e762e2864d0f3a 0x194224bc4cf092d 0x1040704c3b85d6)) (q (w 0x12fa61fc2b1055e 0x12c25f4c4180a2 0x19041d689b49887 0xc5406d82b4936b) (w 0x240328b30988b 0x311e28d86589663 0x128a624c6cd0749 0x31362a68c4b89c2)))))) (q (q (q (q (q (w 0x143432c8abf1391 0x138427485d30a9a 0x313e00286510c9e 0x1428d851f0d0d) (w 0x11e4236800e98a3 0x150c203854098a7 0x252e002894a98ab 0x202a4e4c0051391)) (q (w 0x1452d480b800a 0x28ee0028a3a94b7 0x1a334c0050cd1 0x143364007800a) (w 0x240e00289028cdb 0x19ba33cc0050cf1 0x1433a466f800a 0x1a9e00286a68ceb))) (q (q (w 0x1a8a354c0050d51 0x1433946a3800a 0x1a7e002869e8ce7 0x29320efc00503bd) (w 0x143434a4d800a 0x2bde0028af68d0f 0x302a129c00504a5 0x143fb4c0b800a)) (q (w 0x307e0028c1e8fef 0x308a609c0051825 0xb9c3284005800a 0x17a42f688649847) (w 0x3166184898298af 0x316e33a869b0325 0x1a9a561c59d1585 0xe742c34c5d8cea)))) (q (q (q (w 0x318606c84b498bf 0x1642631c8730579 0x31962ae819f0b3e 0x1862633c5fb0c31) (w 0x19f2634c20b0402 0x19d434946698cd2 0x1164303467d82ce 0x3c00a873a98d7)) (q (w 0xfb2636c8570032 0x4a449b4c6f8cf2 0xac143871a926f 0x188c2c24c71853e) (w 0x19142604c738566 0x1cf263bc49b18eb 0x155251fc74d147e 0x53c4ab4c79827a))) (q (q (w 0x18ec31982ba92af 0x2cbc1dd84be8c67 0xa4c012867c98f7 0x109c301467d8522) (w 0x12ca63ec5e90cb2 0x227263fc51f0726 0xedc2ca489d8cda 0x240a640c6410342)) (q (w 0xdd42a284a3089a 0x8542f84c8386da 0x321e1b68c6e990b 0xe2c017803701d9) (w 0x2fae3218bea9913 0x27a24cac4f11329 0x1e7443449e98302 0x70402f872904d6))))) (q (q (q (q (w 0x16623cec15d046e 0x31c2544c8b833e 0x99c243855509c2 0xdcc3ce87c304ca) (w 0xd041fd83f5077e 0x21e4426479d8686 0x16f42d28c8d970a 0x5744a14c8f8b7e)) (q (w 0x153a647cc8f0f86 0xbfc64784e114f6 0x1e7441980c70686 0x312c2aa479d8682) (w 0xd04063834308fa 0x16f423d86149897 0x18a42c84c918b76 0xdac2b9856f0386))) (q (q (w 0x312c6488271094a 0x31c5c2884d091a 0x7ac2de81e70b3a 0x217c1a185bf0b76) (w 0x29ec2a94c4b8f3a 0xfec1fa84871927 0x16f45eb8590890f 0x1dec2b84bd78b7e)) (q (w 0x2f5c314877b8ade 0x166c13387c300be 0xfd411b8c09090e 0x16fc2dd83ff07f6) (w 0x312c419834105fe 0x121e1a1879d10be 0x16fc2dd83f50ef5 0x1e76075874a8ef7)))) (q (q (q (w 0xbfc2438c930132 0x1a1a04cc3430682 0x17ac328850f05c2 0x14fc217881d0b66) (w 0x121e27885cb0b9a 0x18225ebc1810b21 0x1c74243cc6b090e 0x7bc3d2823710d2)) (q (w 0xdcc1e74c4b9066 0x17c30a859b1226 0x9ac604848508b6 0x16ec2de87c31896) (w 0xfd41fd8c6d0686 0x121a625c83307fe 0x99c604886908b6 0x31b411b8c4b04ca))) (q (q (w 0x20cc1ff83f507f6 0x312e3218c64890f 0x323c42f859d1919 0x31b424380c709e2) (w 0xfec1fa85bd0132 0x197204cc5bf07fe 0x12ac17f8321128e 0x1ca41358868890f)) (q (w 0xc844fe876a991b 0x12c1dc4c8f85fe 0x39c05d8bb2992b 0x26604c8840992f) (w 0x294a64cc57310bd 0x5740e04a538c86 0xfd41fd8c169937 0x72c5c44c9d87fe))))))))) (q (q (q (q (q (q (q (q (w 0x163a5c4c5bf0b7a 0x16f464fc59100a2 0x27042cc4ca18b7e 0x328e2df85bd034e) (w 0x12c652c0eb182d 0x329e1ff83fb07ea 0x329c2cc80491949 0xffc1fd83f50b7a)) (q (w 0x2e1c42b4ca58b7e 0xdcc58a84e109e2 0xfd41ff863f1226 0x2e1e1c8883307f6) (w 0x329e5c383d90f39 0xa8431e80b70d75 0x17062df85c114aa 0x329c2cc81c90351))) (q (q (w 0xaa42df81eb0b7a 0x32a605d89ac994f 0x2e1414e8cab909a 0x163c0d48b870386) (w 0x7ac2de8ca70b22 0xcfc1a183410b7e 0xaa404c87dd1082 0xcfc1a08ca50b82)) (q (w 0x2bea5c3c0990fba 0x14342908ca78982 0x19741ff83fb07ea 0x2e1c3f983210ed6) (w 0xbfc65285c10c5a 0x2643ee833f0682 0x1b4c36483a4970f 0x190465582a0994b)))) (q (q (q (w 0x1f7419f8b870c52 0x5f25c3c8410132 0xa72655c1e71712 0x5242af8cab1952) (w 0x146c3138aab0da6 0x15ec40e85b3091a 0x197432d842f0012 0x2bec1db84c69957)) (q (w 0xfd432e850d1956 0x210417f83ff07f6 0x2643ee863b04ea 0x32ae5c38635067e) (w 0x3274210c02b0841 0xa1c65586bb067e 0xd0404c87dd170e 0x18a431a8a548133))) (q (q (w 0x2e1e654884094ab 0xaba655c57f055d 0x2e1c0734cad8312 0x6240df4caf8682) (w 0x19c3f987c31963 0x1aec075805517da 0x10846578afb15b2 0xffc1fd83f5046e)) (q (w 0x264431833f0682 0x32b613b8cac8843 0x3ac5f689fd1099 0x32b43f983210ed6) (w 0x19c0754caf85fe 0x218c1a08caf0f86 0x32be21087dd0132 0x2e62493c48d124d))))) (q (q (q (q (w 0x20ca5ccc0e70176 0x21a4075807d1446 0x8dc13282671812 0x288e1ff83fb07ea) (w 0x32ce04c88630682 0x2ec42689ad1081 0xa2c46580e70f0a 0x1e1465687f28f0b)) (q (w 0x1aec65987c3035a 0xd0417f81eb195e 0x10843ee809910c6 0x151204cc34113de) (w 0x14744e4442188be 0x305a3c2c65b0cba 0xffc1fd83f50132 0x302450788328133))) (q (q (w 0xfd41ff83fb04d6 0x112c2df856f06d6 0x32be2de85bb0c2a 0x49c659c4f30a89) (w 0xffc1fa83fb18da 0x112c6578c911082 0x1f0c2dd85bd0c2a 0xffc1fd826b1812)) (q (w 0xadc3f94caf87ea 0x32de0c08189196b 0x169c419805f037e 0x1f0c04c8237195e) (w 0xffc1fd826b1812 0x2cac3f94caf87ea 0x12a405d8aa11973 0x554606884109e2)))) (q (q (q (w 0x31b42b7857106d6 0x32bc33086130692 0x16fc2dd81e7046e 0xfd41ff83fb0f86) (w 0x14342898ca68693 0x112c63684f10a7e 0x16f42d386151922 0x16ec1ff83fb07ea)) (q (w 0x62415c87f29923 0x17c0df82b98302 0x12a2648cc911066 0x554147857306d6) (w 0x13c432882b90372 0x3244330861318da 0x18bc31f87dd1082 0x30241a486290c5a))) (q (q (w 0xfec1fa823704d6 0x1f0c04c85bb07fe 0x6fc02a879c8693 0x26411b8cb70f86) (w 0x1622648c34b0f86 0x4cc3b54ca79606 0x196416d851906a2 0x277a099c5e30ca2)) (q (w 0x277e30386590896 0x1964303853b0265 0x4fc4ef41338bc6 0x4cc63649df90d2) (w 0xfd411b85e313be 0x9c404c83ff07f6 0xd2443481eb03ce 0x1a1a099cc9110be)))))) (q (q (q (q (q (w 0x2e1c15143498b9a 0x5540ae87dd13bf 0x6b2648c2370372 0x32c43f982b717da) (w 0x1f0c2bd81eb00aa 0x46c57a876a995f 0x8dc65780eb1102 0xffc57d8c170132)) (q (w 0xae257ac3f507f6 0x1fca15cc6450506 0x5743ee82b91962 0x1d2a15cc1c1037e) (w 0x215c15c8055176a 0x1f0c04c823715ea 0xfd41fd83ff15f6 0xa0c4ef42b98266))) (q (q (w 0x1dac02a888093bf 0x6243a58c451962 0x1f0c3f982b9046e 0x29541a389d695eb) (w 0x18a40f389df02fa 0x2bd41538c170506 0x2641ff83fb07ea 0x5f615c81330abe)) (q (w 0x26411b8b610371 0x1f743e1813302ba 0x1f740ae8cb902fa 0x1f0c099823702fa) (w 0x117c4e288568267 0x26c4303850d0896 0x21a42f183ff07ea 0xfec1328c0904ce)))) (q (q (q (w 0x8dc09983f507fe 0xd2c511813282fb 0xfec1fa8c1702fa 0x20c04f413387fe) (w 0x5f633c8c488107 0x1e9438e845b1919 0xe2a15cc83303de 0x18fc14e8577006e)) (q (w 0xd2e2df85bb07ea 0x15cc2b786291711 0x31b238ec5bf0b76 0x2ec076813d09e2) (w 0x1c741b584a50942 0x218c64e884100fa 0xfd41fd83ff0266 0x244c02f8c9a938b))) (q (q (w 0xfd42d0859b1066 0x15c24ebc3ff07f6 0x164442f89df8c52 0x7040c0815502ba) (w 0x8dc02f8a23837e 0x1f0c1358c090b76 0x16fc099886304ce 0x16f41fa83fb07fe)) (q (w 0x16ec2de8a2294ab 0x30342b74a238b7e 0x16fc2dd81e70ae2 0x2ec0768c9c95eb) (w 0x99c3e181b51146 0x2bd44898c9100aa 0x1fcc4ec876b025e 0x164443986290c86))))) (q (q (q (q (w 0x20cc5c2884d051a 0x16fc64e8a2314aa 0x16f41fa83fb07fe 0x4cc43182670f86) (w 0xaec0d44a55846e 0x15c4314862f1942 0x6e40aa815d10be 0x8dc52a8bb58302)) (q (w 0x1f0c04c85bb03d6 0x16fc099886304ce 0x3036246884094ab 0x16f45c289c5109a) (w 0x271609988630b7e 0x164c2c781c313bd 0x20cc22e83c90722 0x16f438e836b138a))) (q (q (w 0x4cc43185bf0b76 0xffc1fd82651812 0x2494419471d87ea 0x8dc1328c09124b) (w 0x2954434871d1226 0x27161fd83f507fe 0x27643b5812f1325 0x190c0bf87f3006a)) (q (w 0xa340f3859103a2 0x16fc5c2884d00fa 0x25dc071417f8b7a 0x36c3b5812f0222) (w 0x67c3f982770566 0x2134046817f0302 0x27145c2807d0ee6 0x7bc0f582650e3a)))) (q (q (q (w 0x4cc4318c9d0132 0x16f41fd83ff0b7e 0x4461468a5510d2 0x1f0c2dd81eb1769) (w 0x2ec472417f8b7e 0x2bd43f989130f2e 0x5fc2c886290c86 0x1f0c13881391446)) (q (w 0x79c11b8a550222 0xfec1fa81eb0b7a 0x218c04c85bf07fe 0x4461468c9d0266) (w 0x8dc13589d71811 0x218c1ff83fb07ea 0x154075417f8266 0x228a3b9c1bf0e3b))) (q (q (w 0x1dcc02a81b51776 0x7ac0f382710272 0x8dc64e811102fe 0xdb41e549c58f86) (w 0x133c24b83a70da6 0x19742f48627095a 0x1b34186865b0562 0x19e40038579028a)) (q (w 0x1aea24bc66f0cea 0x2a43ce806300da 0x217c2ce8833092e 0x7040ae815702b6) (w 0x8dc3b98187138a 0x4cc431881d0b66 0x9c409c886904ee 0x79c08887c302fe))))))) (q (q (q (q (q (q (w 0x26465a8c9d03d6 0x9c409c8772892f 0x1f0c24b818102fe 0x32740f581e7046e) (w 0x35425a417f8222 0x30242d28924892f 0x99c434823704ca 0x4440bf859f1226)) (q (w 0x218c1fd83f507fe 0x17c0df41118266 0x218c04c8a2482ff 0x133e08887dd0266) (w 0x1dce06580cd0d75 0x2d9a3cec3b11326 0x2d9a489c011009e 0xd92492c011009a))) (q (q (w 0x32c07949c595b2 0x27164f789c493af 0x277e64e812f0f4a 0x277e4ef81110fb9) (w 0x213426789d90fe5 0x153a4efc9df0ed6 0x4f44e24a238a12 0x327408887dd0f4a)) (q (w 0x4e406580e2938b 0x167c0bc827106ca 0x18fc3bd859b0aee 0x1541b5837310be) (w 0x215c15c83cd0792 0x7ac3d281e7138a 0x1f741c885bf0b76 0xeb44198c9d0222)))) (q (q (q (w 0x2104099886313be 0x1434489876a84e3 0x133c3f9893110f6 0xe4404c83ff03de) (w 0x218c13883b7109a 0xa8204cc8410266 0x19044268a1d1952 0x217a138c6290c6a)) (q (w 0x20cc1a582b986e6 0x2134254848b1122 0x5545c384ff135e 0x7243e182370372) (w 0x9c42cc81810b1e 0x16f409988631082 0x1f7405d80990b7e 0x21ee4208a1d0222))) (q (q (w 0x21ec07183470539 0x1243e181b902aa 0x163c0c081c90352 0x133c3ee82710b32) (w 0x16fc0f585bd0222 0x4cc4318c9d046e 0x9ba04cc8410132 0x7ac0f385a10b4a)) (q (w 0x47447e41118132 0x1d2c09d80ea8267 0x16440c081bf00aa 0x16f43e182370b7e) (w 0x7ac0f3809904da 0x133e182891c84e3 0x8dc13886430fe6 0x2452138c099100e))))) (q (q (q (q (w 0xcec3b5850d0236 0xc144ec889b009a 0x19043f981a9109a 0x16fc2c785930c86) (w 0x2642de8807046e 0x13c48a487b83d6 0xdac1b98c98923b 0xffc48949318b76)) (q (w 0x244e0f581ef0652 0x201c13888fb10ad 0x2f5247dc0990fe6 0x23ec4268641076e) (w 0x21ec2df81eb0b7a 0x23fc4c2876a90f7 0x8dc0df80550e96 0x9b413888570f86))) (q (q (w 0x26440381eb03ce 0x21ec32185910302 0x2b7a138c5bd0b7e 0x21ee04c8807046e) (w 0x215c3b5852b0efd 0x9b443d8129023a 0x79c13782710c26 0x1d2c04c880703d6)) (q (w 0x23ee1b98b7290f7 0x21ec4268c0d1082 0x166c42f81111066 0x2640f3826f04e2) (w 0x13f4369427183d6 0x2616337887b89d6 0x7ac42f88970ae1 0x27162df85bb03de)))) (q (q (q (w 0x277e2df85bd14a5 0xa743b589770229 0xad416d811b0216 0xc1432e8bc50676) (w 0x7ac0c081c30652 0x9c411b83ff03de 0x25de04c88070552 0x2474603879d0e95)) (q (w 0x276419d876b0236 0x164c320884d060a 0x7ac2de89770b22 0x9c411b85bf07f6) (w 0x164e04c88070552 0x8dc3cec2e5066d 0x164c3ee8099100e 0x164e04c8807060a))) (q (q (w 0x334065891306c9 0xa7408e874b0ed6 0x2e242cc82e50fba 0xaa42df87a50b7a) (w 0xcdc16d833b0392 0xc1411b82710b26 0x1f72489c099100e 0x18d414f897785ca)) (q (w 0xb6c48981cb0c52 0x9c411b8593066e 0x164e04c8807060a 0x67c489c8cb0981) (w 0x9c42c987f30c86 0xbfc3ce87dc94a7 0x328c52ac2b70506 0x16640888a530772)))))) (q (q (q (q (q (w 0x1fcc321819f13be 0x16fc1fd85bd0b26 0x9c404c8807046e 0x164c2868be48b27) (w 0x2b7e44d87f294a7 0x143404c880714a6 0x164a529c0510b26 0x2e2604c880711d6)) (q (w 0x67c4ef8a5513d9 0xee425d8b890fe6 0x201c11b83fb14a6 0xee62c982710132) (w 0x16fc2de86431915 0x12ec5c487f28977 0x23ac3f944bb84e2 0x164c04c880713be))) (q (q (w 0x9c425d83b90222 0x9c603e887e8223 0x4441dcc87510c5 0x12ee04c8807060a) (w 0x21a413481250e51 0x8dc182833b0976 0x21a225dc099100e 0x218c394826910ea)) (q (w 0x8dc5d645938222 0x28a42c98099100e 0x2712475c4bb0fe6 0xad24e2c85f0c7e) (w 0xbb440349df8962 0x940b249ed8132 0x7ec0ff856882cb 0x19c56c86ba94a7)))) (q (q (q (w 0x79c17d829e94ab 0x1e41f142fb83de 0x2eb6184876a9713 0xf2c0aa89311081) (w 0x20cc11b871d0382 0x14ac5d6865c8e3b 0x1c741c884bf0a1a 0x264403874b0276)) (q (w 0x24c617f8cb48e3b 0x264403865d1136 0x2ed65c5854c975b 0x9bc2408bad0a1a) (w 0x201c4cf876b025a 0x79c04c826d0e96 0x215c38e884d03d6 0x7ac0f3809904da))) (q (q (w 0x23b238ec8eb0f86 0x1b32552c189154a 0x12c421683a30cf2 0x196c01e802104fe) (w 0x23b455281b9056a 0x624182889b1962 0x26dc5928362975b 0xb0258fc3db163e)) (q (w 0x31dc145852b0656 0x2eee32281ef03d6 0x23c47e811b013d 0x8dc1fd81eb0ed6) (w 0xa72047c099100e 0x23c09a8c4f05b6 0x159c3cd85d10fba 0xcc42f88410ab2))))) (q (q (q (q (w 0xf545678813006e 0x9bc136848106d6 0x218c3e181eb03ce 0x207404c88070222) (w 0x1aec48f83af0d76 0x1e9458f83af1776 0x1c741df8bad0fe6 0x79c137826d0902)) (q (w 0x23ac3e1885703d6 0x264403811110c6 0xf8a047c81d046e 0xfec004806f077a) (w 0x1e43a5406f8222 0xfec1de809f87c6 0x214041479b8222 0x4d4037879b00ca))) (q (q (w 0x23c426899f0ed6 0xfd442b84810e3a 0x7ac0f3826f04da 0x19604c880711d6) (w 0x201c0328b791081 0x2f8a037c84d0132 0xcec17f88d112aa 0x201c11b81290107)) (q (w 0x1f0c55287f30132 0x194403811110c6 0x1be037809911d6 0x11fc0378391013d) (w 0x7ac0f3826f04da 0x25da037c09911d6 0x8dc041408f8506 0x217a041c099100e)))) (q (q (q (w 0x1f7457a829102ba 0x2f8c13a862f0506 0x27e3e182ff0666 0xaf404c808f100d) (w 0x20c04f808f866e 0x201c47582370c8a 0x19b434040838132 0x16c02e809f84fe)) (q (w 0xc1465882b511da 0x12ac04187f30312 0x1bc41988ff103a 0x23ac08888630f86) (w 0x8dc04c880700ca 0x2a94498865c8107 0x20c42685130732 0x201c032806f1066))) (q (q (w 0x1f0c08888630132 0xe644e5406591d6 0x186334806080df 0x20e1d080dd13e5) (w 0x193209ac68f0d45 0xc1465a43a189d2 0xe44552466985fe 0x1f0c403811110c6)) (q (w 0x18d414f471d8132 0x18b414f479b8c52 0x5543cd84c704ea 0x32b40dc82db0fba) (w 0x8dc38e8bc511da 0x62404c8807060a 0x44443184bb0f86 0x264403830514f6)))))))) (q (q (q (q (q (q (q (w 0x204e573865c8e3b 0x392475c6451225 0x23a489c4c31682 0x26440382370cd2) (w 0x23e38e87f30c8a 0x2ec420810310f1 0xcec19b82db0542 0x213404c8807046e)) (q (w 0xaf417f8629011e 0xb9c5f0471d856e 0x201c38e87dd046e 0x164c137471d8132) (w 0x79c0f582730122 0x27b45e240918132 0x201c38e87f3046e 0x277c32e42738132))) (q (q (w 0x164e0c48305154a 0x19bc32b80ab13ed 0xf2c0da805b0b12 0x15dc419836b0732) (w 0xc1c42f86a30b4e 0x56c0ae81570602 0xa44149833702aa 0x1fcc14187dd05ce)) (q (w 0x79c3e1826f0b26 0x16fc2dd85b303d6 0x218c0328237103a 0x213404c88070222) (w 0x9cc3178275011e 0x2f1449883368e3b 0x247e04c8807046e 0xdbc3f98c511135)))) (q (q (q (w 0x294c3ee828305ba 0x243c2f7891f05ce 0x16a4419885f0ab2 0x218c40e85b30b5a) (w 0x9cc047884d0222 0x26440380650e3a 0x194334809080cb 0x6b2032c099100e)) (q (w 0x6aa047c049038e 0x44403287f30976 0x2cc40d6409183d6 0x28d41c889a504da) (w 0x2641fa81e70abe 0x194047818110c6 0x6ae23d81eb0222 0x271425280c70fb9))) (q (q (w 0x1442c381ad0c42 0x2f7c1f1836b0722 0x11ec0d5885f0b4e 0x7ac032808f0302) (w 0x6ae420811110c6 0x15ca0e3c0510775 0x1552139c1c90386 0x39401885730c26)) (q (w 0x12040aa874b0276 0x9cc3e1826d0372 0x79c004804d0716 0x26411b85bb07ea) (w 0x444032808f0302 0x268c3ee403183d6 0xc40d681c9138a 0x44403281eb10be))))) (q (q (q (q (w 0x2fa2018c1ab1082 0x1d2c43f84c30656 0x194047809903de 0x24432281eb0222) (w 0x71c0188a37109a 0x218c1fd81ab1066 0xc603281810222 0x143433289cd0941)) (q (w 0x112c13989b106d6 0x1614303885f0c42 0x21a413785e3137a 0x16ec0f581e70062) (w 0x218c0328181046e 0xc604c88410222 0x79c0e485a704dd 0x246032809903d6))) (q (q (w 0x308a018c03110ad 0x79e3ee81ab89e2 0xe2c2bb826d8c7e 0x6b40dc800902aa) (w 0xfd40f581c90f86 0x60411b85bf0b76 0x264403803100ca 0x1dea137c8410222)) (q (w 0xc4420826f04da 0x201a136c099100e 0xc442080990356 0x1f0c47c857084df) (w 0x16fc2dd89c50c7e 0x157c0328181046e 0x9cc13787dc84e7 0x1a1a048c26d0122)))) (q (q (q (w 0x23c3c9426d8bce 0x217c51a839103d6 0x60408888630122 0x9bc3ee829d0392) (w 0x2daa0e4c0650386 0x2ec0e4883309e2 0x24442f8841053a 0x70c13787dd0062)) (q (w 0x4a419e41c380ca 0xc411b81c305b6 0x201a0e1c099100e 0x15020e4c0990252) (w 0xb1435484e30cae 0x72419e833b043e 0x70c3e181b902b2 0x210411b881d0b66))) (q (q (w 0xc451a89bd085a 0x24442f8099100e 0x1940c0811110c6 0x19603180ea8063) (w 0x4e456c8ab30d76 0x26627888408123 0x44609889ef165d 0x1aea0e1c2db066d)) (q (w 0x72607589ef17da 0xeea137c15d0521 0xdcc252404f809e 0x12ee28c876a84e7) (w 0x1962271c4f11629 0x14ee29d84e51392 0x19622f3c2790521 0xe02334c5170bda)))))) (q (q (q (q (q (w 0x2bf238ec6790d86 0x23e61b9877b89d2 0xe64249851b0965 0x247e33986f4921f) (w 0x118a498c5810379 0x109c32c44638db2 0xc0432d46d98852 0x25de265865c92ab)) (q (w 0xccc2f587870d0e 0x182463e864d05ba 0x16cc2e289e70c0a 0x1942199c50b103a) (w 0x3ec251478781fe 0x269627f864c81f7 0x271621385e90c0d 0x19ba4e5c217037d))) (q (q (w 0x277e35189cd830e 0x19324f6c249066d 0xb8432749f38996 0x1a8a57ac687146f) (w 0x7dc3434b1f8bd6 0xbac12283369663 0x181c0fc8602848b 0x13be2778544975b)) (q (w 0x172c32684070c05 0x109c21583c89777 0x2f86470834e97ab 0x303618383010d4d) (w 0x2edc611c77301cd 0x31163a583991066 0x1f0c2e082490385 0x70e141819f1946)))) (q (q (q (w 0x17064318c451375 0xa0c15e81810386 0xee20e1c74b0262 0x17020e1c1c30c86) (w 0xa9c15b86430302 0x924199833a8773 0x301431f87c310be 0xbfc43a81c310c6)) (q (w 0x267c3b581310772 0x195c25941c38e96 0x31142c385890c42 0xadc321818110c6) (w 0x6b2199c2ff054e 0x249444287731742 0xa9c15b81170c86 0xffc1fd81ef03d6))) (q (q (w 0x328c61145c18e96 0x2216141874b0c86 0x4402680f30225 0xffc0f781eb035a) (w 0x193c11f85d481e7 0xb6c37a81c10abe 0xa843578055101e 0x12346548aab01c6)) (q (w 0xa0c3a5881d0b66 0xbec0aa88410f86 0x221407982bd0c52 0x1d2c0988283100e) (w 0x1dcc5fc885e8d5f 0x1d2c0c0819d146a 0x6445628c02910b 0x156436b869d1082))))) (q (q (q (q (w 0xbb444b86510c9e 0x221415e862905f6 0x6c45f58863188a 0x20740f781eb0d5e) (w 0x14340e182830552 0xccc32e851b0a3e 0x201c4cf876b0262 0x295407941c38e96)) (q (w 0x14ac088887f13de 0xa9c15e832b0262 0xa0c0e1884d0c8a 0x1d2c0f781eb0f4a) (w 0x172c3b7864c81e7 0x16cc19b82dd18a2 0x196c2f5850b103a 0x180459f864c8387))) (q (q (w 0x201c2fe86650386 0x19ba0e1c50d0cb6 0x6e40df80dd0042 0x321410d82b5151a) (w 0x1b4c35886fb0be2 0x2aaa17dc81d0b66 0xbec420832b891a 0x146c32d842f0b26)) (q (w 0x27643b581310386 0x1fcc182889b0e96 0x2320e1c80701e6 0x7ac5d080e300ce) (w 0x4544eb874b07f6 0xca43a583ff122a 0x1f0c17dc1eb03de 0x27643b581310386)))) (q (q (q (w 0x1fcc44d850d0e96 0x2cba0e1c80701e6 0x23443180e500da 0xe4448e8aa50ee6) (w 0x245417d84bf0f86 0xfec0f587a50262 0x3cc3f9889b0a1a 0x1d2c0e1884d100e)) (q (w 0x17f43328a2285f7 0x226c28683ff07ea 0xae41e54329900e 0x3942c880550b36) (w 0x33441981a91082 0x190459783ad076e 0x16f40d88aa510c6 0xe442df81eb0f4a))) (q (q (w 0x201c44d850d097e 0x213419488690e96 0x3ce07987f30386 0x70e07589ef14a9) (w 0x3ce3a580f30f86 0x3cc08d82ed115d 0x3ce40382fb0ed6 0xd541dc866110d1)) (q (w 0x323c3a5813d0062 0x213456c81c88573 0x7263a5813d0572 0x3cc5c38b9d0e95) (w 0x14ac15f876a8573 0x310c35d42fb8a1a 0xbec3a580eb13de 0x1fcc15c884d15b2))))))) (q (q (q (q (q (q (w 0x1d2c079813d0392 0x56c0ab8a5a81e7 0x20742d981c1037e 0xae64d088408393) (w 0x7240c08c0110c5 0xcdc17f8301037e 0xbee08083388393 0xae63ee82f30571)) (q (w 0x1d2a079c85701e6 0x6042c441c38386 0xcce240861a8653 0x1ca417f812d0b81) (w 0x3cc3a5893b0676 0x1dac44d87f30252 0xee6079824911fe 0xc4331848717c1))) (q (q (w 0xd5a1fac0f30a72 0x14e4018866311c2 0x27643b5812f01e6 0xee440383f50fe6) (w 0x14e4299874b0bfa 0x144c25583ff07f6 0x116c39443b981e6 0x3cc29c866687eb)) (q (w 0x4a42a146af865e 0x16f4357861b0896 0x3cc28980310b76 0xee63e183b910d2) (w 0x238455086290575 0x3cc1418487170e 0x19744708a5c890f 0x1b5e07980310d5f)))) (q (q (q (w 0x1fcc4ec876b025e 0x1d2c1dc8807090e 0x17021dcc0f30a26 0x14e4299851313d6) (w 0x3cc25583ff07f6 0x18642d68832890f 0x150c394844b08b6 0x1dac243811b025a)) (q (w 0x218c4d88869133e 0x16ec2de828317d6 0xee407985130062 0x3cc2898adf0e96) (w 0x144c5ee86d68773 0xee4403884101e6 0x121e09480f28773 0x4b4394824711a1))) (q (q (w 0x1a1a299c74b0236 0x21f415d45c18852 0xadc02681ad0c86 0x7ac1908117022a) (w 0xffe3a5812f07fe 0x166215cc3b90571 0x16f456043b98c52 0x26aa36bc0310b76)) (q (w 0x374337476f89ea 0x21f60c7808290af 0x221610b821f0b09 0xbfc44bc4870671) (w 0xae44268645054e 0x189c26683ec91a3 0x178c2f4840f0daa 0x1164635853f0c12))))) (q (q (q (q (w 0x2ec0ae88e31066 0x20742d982930522 0x20ca266c0f30e96 0x56c561866f00b6) (w 0x218c49181b910be 0xb044d881c90302 0x1a8c266827504f6 0x20742d985bd0d52)) (q (w 0xbfc15c884d0c8a 0xcf409587290236 0x1f740798abf0492 0x2baa0e4c30711a2) (w 0x133614881b904ea 0x92426681570391 0xbfc15c884d0c8a 0x2b920e4c8d10fba))) (q (q (w 0x67414986bb0176 0xaec15b82750516 0x1d2c0e487c311c7 0x1f7415c884d0c8a) (w 0x72643482ff11a2 0x16ec2de86670c2d 0x23fe07985390062 0x6045f1863b1225)) (q (w 0x2ec322874b07f6 0x2ec472874a9227 0x139e27383ec91cb 0x15042a18c55089a) (w 0x244c47281bf066a 0xbfc15c884d103a 0x1aa462c876b0a66 0x23443ee80f3157e)))) (q (q (q (w 0x14ce41985b3060e 0x202c311818b18bd 0x218c41985330526 0x217c47f859b0b4e) (w 0x20742d9815d02ae 0x1f0c46887dd0392 0x252a0c5c807060e 0x15042a18c550a76)) (q (w 0x133419a823f158e 0x20742d98abf0316 0xbfc15c884d0c8a 0x1f7407981c90bfa) (w 0x238c3e1880711a2 0xae442686450e96 0x201c17f88d10fba 0x225a0c5c807112e))) (q (q (w 0x201c0c587f3060a 0x30fc00386848317 0xcd6017838a8393 0x1502266c12701e5) (w 0x26607984cd0132 0x1ca409c88e10699 0x1d2c07980310132 0x1ca20c5c18b05fe)) (q (w 0x2463a580990122 0xdcc434859b10bd 0x16441c883cb12ba 0x62443186410b32) (w 0x3cc2df85bd0302 0x197204cc2b9109a 0x121c4b7418b8316 0x29aa266c0f31082)))))) (q (q (q (q (q (w 0x6040c488630c82 0x201a299c5bf0b7a 0x1f72048c091099a 0x2460c5809105e6) (w 0x1f740c5c2771315 0x15643d081bc899b 0x274c260453b82ba 0x14343d286d71132)) (q (w 0xae442686450122 0x213462087728b7f 0x1d2c048850d0572 0x1e861b98a588daf) (w 0xa8431f885f09e2 0x1ca42df88330dae 0xb6c124824710d2 0xbfc24383390676))) (q (q (w 0x191414182a7057a 0x3cc3e182b9109a 0x188c2c38862890f 0x12fc1578391075a) (w 0x143415c884d0a66 0xdcc44545338122 0x26604c81bc8b7f 0xc1407982ed17a1)) (q (w 0x201c3ee84870fe6 0x121e07988070356 0x21340798a6f0975 0x151236bc0910572) (w 0x1d2c08d813907ea 0x4bc1a643f581e6 0x146450e876b0e53 0x1d2c04880f30062)))) (q (q (q (w 0x1dcc45386ba8f4b 0x47c34046bb8e96 0xdd464182b10cda 0x128c25486250922) (w 0x13cc15c881d0b66 0x15404c468181e6 0xec34080bb01c6 0xd2c0aa81790d76)) (q (w 0x1d2c271885f0c7e 0xbfc299883307ea 0x13cc36b87f30f4a 0x121c3e18a1d01e6) (w 0x3cc1ff84ba8133 0x62c3f9434b8a1a 0x121c04c87dd0696 0xf7204cc8410122))) (q (q (w 0xdac6418833075e 0x1dcc254803b00ce 0x1d2c40e85b30176 0xd2e07982b9109a) (w 0x18642d48b1510bd 0x2e5c419845910d2 0x16f42a2844b0696 0x2643a580310b76)) (q (w 0x3cc27988070252 0xc6079880703ce 0x79e07988ad0975 0xcb20e1c1c30131) (w 0x7bc0f581c3025e 0xc436b87a50e96 0x67c5fa83ba8387 0xc8415b812f098e))))) (q (q (w 0x1464494876b0916 0xae442683fb0c8a 0xc407980910a1a 0x70c3ee80990e96) (w 0x70e0e184cc81e7 0x70c3f981e701e5 0x210404c80910062 0x246064866e8063)) (w 0x26619e82e91819 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(21,103366240837765),(24,235),(35,67103094448298091678474388),(39,1035941177416278159),(48,21763099804354644795244548),(50,87971199066247),(55,463922444504735782),(65,463918594066268167),(67,9445602259978812637200),(71,1035925232752582793),(72,119989023840511190087385094),(75,7674750867053080682629),(76,14905446628856175132704),(79,212945636062480596847296561156),(92,40878466961410820634091620507504132230),(125,414377900465692699),(136,69823768117495329786683545),(153,4362469407),(154,1319612968828518444),(161,973052911028473371045294260274),(162,222108194734179),(163,761196308224704647),(164,218259904036963),(165,8892371081156141301896),(177,454892702778163205),(178,10773132750418941878293),(179,10773348923201055662084),(180,10773348927599370608644),(189,810742502202318980),(190,252563344724350999821138575364),(191,328789163828887569),(197,5704704053),(200,88859848212345678522023942),(201,10847144907794660253702),(202,10847144912193109417990),(209,968374535937269895),(212,819750800968704134),(213,53332018733109),(214,1035923583082487942),(215,1035927981531652230),(217,508966138433806377),(227,1035941177416278183),(228,1744450652739608897727085804568580),(239,1806001728584532012),(244,12685050031),(250,10773348927599706152964),(258,62129789771824),(268,30239925592079),(270,9445818439364976648352),(282,633898146528692006746655572128),(290,62126769553453),(297,277330607695589446404865884176),(298,77379812613877415105822880),(300,8633945523490613641361),(310,18777597050402363529304283675741339692),(311,454896551270432809),(312,1013420428419653785),(313,454910297112125460),(320,15089697890763104739346),(334,103366241058964),(339,135252682399925),(347,12752183462),(351,6308683807),(360,119859452272786),(361,3557179428),(363,9076897086833086128283),(364,7583735853),(381,418870503634599957),(398,8633945526239057166495),(404,91816603738182),(405,5839167565),(409,77380144857966263972266129),(410,112163609419913),(420,2292182188181057955849465059819566),(428,80273342496835),(432,216060880781411),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(439,55531914502217),(447,11953940561512800755716),(448,11953940565911115702276),(453,112163609419908),(454,125357748953220),(455,125358017388676),(464,7248502869),(465,12027664488512367419398),(466,12027736546106405347334),(467,12027736550504854511622),(469,74357719601440902302261449),(476,9039976579837755703462),(477,1035941177416278150),(478,1035945575865442438),(495,72846340826363998915141768),(502,15053020595190753755202),(504,923326993851793540),(507,932334193106534532),(510,986377388634980484),(512,119860593524899),(525,125359158239381),(528,508960090381090833),(536,4058707082415199346758),(537,62128246087753),(541,9445746397715199697049),(542,9076807008793224528027),(546,69823399128548118870745222),(561,2271892347914856037619194541916176),(587,423386199232012307),(607,14899929286),(610,123709488226505),(615,4362526768),(621,12080816263),(625,815207064401518665),(627,123314344747336098625716290),(631,436895898468458528),(642,1835229),(643,15034196175),(645,7583834157),(669,32040334703960659788636198),(685,213861857525859),(697,1062977070777794724),(700,144296340263207871467024375518977994047492),(709,77380144848956314797605031),(713,463918594737496105),(715,1031423831812808851),(735,454910297179234340),(736,2251609936497483573855380341899308),(746,13429734148748914294828),(750,131957301805228),(751,633898146676450631113330000044),(755,32989308690468),(760,13503521126143398363182),(763,131957436235982),(764,131957436039342),(765,131407076245678),(775,633898146713231507827038060704),(793,14161526967),(804,16846110906),(820,6913007695),(821,53332153114644),(822,1769950938648330244),(823,1787965337157812228),(824,1810485),(825,1751958533056086060),(826,1823994134176776196),(827,3318039),(828,1842008532686258180),(829,59380406575172),(830,2028404386586195586886435954900998),(831,3186967),(833,3252503),(835,262470492037476332793191841836),(836,3350807),(838,3219749),(839,3252517),(840,3285285),(842,3350821),(844,3252519),(846,3350823),(847,1769972931565568044),(848,14757656497436332810258),(849,1783483730447679532),(850,14905230450026009223186),(851,1819512527466643500),(852,1842030525603495980),(855,869291495843962974),(856,14499618272979467206722),(857,14942340130748496445506),(863,3252549),(864,3318085),(866,3187015),(868,3252551),(869,3318087),(871,14942268070955837972498),(872,14647120165776485146642),(873,14610298737421724516418),(874,224307217989731),(876,663631),(878,2990417),(880,6778691661),(881,118210789040294),(882,6510313503),(883,12950091770787864870978),(884,80273342496875),(885,756685010740740136),(886,1026900988382969956),(887,900800198816596040),(888,80273342496852),(889,864771401797632064),(895,1080944183911415920),(897,15053047628335000698926),(898,963850593599782998),(899,819735405523927094),(900,1035908187637710950),(903,53332488675408),(904,1053969319149887660),(909,83572682702980),(910,247613398103503846055725809668),(916,7121298999746992791705),(919,1153045214430617760),(925,1008886589873487968),(935,8781695141208258961583),(941,711649014467035166),(951,53331481591825),(955,77380144848956866029813934),(957,6107603012),(958,810728206269186100),(959,9445818456959444263057),(960,34156176199688195116933124),(962,31132644057447569260118047),(963,6174285845),(965,55531042119757),(967,5704917069),(969,8560316181430479790216),(971,454893802491289620),(973,135802303979684),(974,35738289086512),(975,900803498021822473),(976,6936790978778857381961),(979,30226613870109839220727812),(985,73752924623199417563578428),(998,454900949786730537),(1009,8892371098750474723463),(1019,2150098844208105591415719610859524),(1031,73752887527039391577047177),(1033,14428987454),(1034,8560329705973257527462),(1036,8560329705973257527465),(1037,8855301951524280041616),(1039,247610980104290664207699984388),(1040,32989040254996),(1041,16106971203),(1042,33539064520742),(1067,119989097627488584571437060),(1077,4362526751),(1078,463922444504809545),(1079,51682885672982),(1080,6510010399),(1081,1071984270166614182),(1082,7584145470),(1083,34088551882774),(1084,50583374045204),(1085,14610298739071461736514),(1086,56630687752199),(1087,123705729687688),(1088,106113543643272),(1089,60480052568134),(1090,56631426015279),(1091,869283249036984350),(1092,689125516221349918),(1094,74357498236005668642955430),(1095,118210252169394),(1096,127008023134409),(1097,495452588020785190),(1098,1108009217821393055),(1100,122060220735623),(1101,6308765751),(1102,19949268407121976427069444),(1103,1112523260997050516),(1104,8633945523490613698722),(1105,30240126828564),(1106,9445818456959310438560),(1108,7933005284632488460420),(1109,104465886945415),(1110,869295344739147911),(1111,35738154696735),(1112,1044947826982305928),(1113,1053947328648847525),(1114,69822882570179408582426756),(1115,104465886994601),(1116,6641553030194527731764),(1117,725163659089313856),(1118,7895931627206777421888),(1119,8892375584755768656008),(1120,135254360244403),(1121,869284349085950048),(1122,127554691555464),(1123,70730610069669692843434119),(1124,123709488152735),(1125,14161469606),(1126,7010483411371183726734),(1127,869282149525782664),(1129,72846562326919316090921136),(1130,77379886544987041975279776),(1131,8560158544446727987336),(1132,118209782366374),(1133,14429905059),(1134,8892235973167320187016),(1135,4362526752),(1136,1548385),(1139,110511657263249),(1140,1810492),(1141,122060220588198),(1142,35737819299878),(1143,869298093920936096),(1144,74357940935341591244529842),(1145,53332153090118),(1146,13540387581146570522690),(1147,2271904730338006202848682145497134),(1148,55531444805705),(1149,55531042127945),(1150,35737349390367),(1152,463901001477644326),(1153,262468981064678267941168398340),(1154,495452590436966473),(1155,604187283354563639420124758212),(1156,32989040255012),(1157,2150183033198643116711202311913476),(1158,1098977826827305021),(1159,56630956449865),(1160,34088551882790),(1163,486444291267928132),(1164,609140252437344605872013459604),(1165,753729),(1167,1643872141999194156),(1168,53332622876737),(1171,50583374045237),(1172,53332018872373),(1173,486444289657053225),(1174,8412616123095850721344),(1175,1080989267109191734),(1176,4095641094160554164232),(1177,35737685082132),(1178,508967235931873297),(1179,6510329921),(1180,62126568210481),(1182,884789),(1183,454914145604223049),(1184,1153027620096827559),(1185,414377898519330836),(1186,454910296508121096),(1187,117658348167263),(1188,8412616116498780954676),(1190,8412616117598292582454),(1191,6174646341),(1192,81919790981188),(1193,1098981675453816996),(1194,7382507579),(1195,8634116660276118233255),(1196,1564782),(1197,869298093987987566),(1198,508960089106333704),(1199,1026930671908069381),(1200,1941596),(1201,9003042535651304448173),(1202,508960089106333764),(1203,8633945525140149616802),(1204,1098977826827509908),(1205,53332622876752),(1206,900799097895395409),(1207,53332622876704),(1208,53332018872340),(1209,53332153114694),(1210,122602056810528),(1211,6241869886),(1212,1080950779504222263),(1213,53332488675360),(1214,7584129116),(1215,884833),(1216,135254360342623),(1217,6510067743),(1218,262471398990104467993576652804),(1219,10738671637),(1220,46733271146546),(1221,5704687666),(1222,10268868641),(1223,53332622934047),(1224,794655),(1225,905316444572688532),(1226,436900846606229535),(1227,12886450351),(1228,8302025743298779676831),(1229,9003056068993060806820),(1230,8302025743298712887456),(1231,5839003679),(1232,696380),(1233,696373),(1234,884821),(1235,113260906135695),(1236,495452589698629654),(1238,5839167508),(1239,5704925204),(1240,7584145502),(1241,105565935476894),(1242,1040455223679312073),(1243,118210789040275),(1244,454910296507842580),(1246,60480052568102),(1247,9003038032051945513128),(1248,1107994922022486151),(1249,103366240018453),(1250,62128782958640),(1251,131957435981998),(1252,33551491928950896100589612),(1253,283753167957860360),(1254,119988322814690197361541124),(1255,54432000286740),(1256,4362510367),(1258,91819959591047),(1260,5838921759),(1261,119860593524820),(1262,62129655570480),(1263,17613609726801645310645872814238875652),(1264,633898146528692006745246269599),(1265,9445746393866908729503),(1266,9445818456958974943392),(1267,7584129084),(1268,9076870067985173766183),(1269,1564766),(1270,508942496182009897),(1271,10738671749),(1272,9445602264932722991264),(1273,7248535643),(1274,8892384591956164354210),(1275,463922444504735766),(1276,633896029395852146353091379345),(1277,936859236700323909),(1278,5838979103),(1279,8560113501852780404871),(1280,9999917138),(1281,9076843046387410083975),(1282,124807187701924),(1283,508946894630821896),(1284,124806717800596),(1285,8892371099301170454694),(1286,8892371100950437871782),(1287,360328106927792145),(1288,1153027620096704575),(1289,633898146528692003997742284960),(1290,127005875388551),(1291,9445818439364506919072),(1292,86867794649172),(1293,62871559003799854343397511),(1294,1548373),(1295,1031423832416747653),(1296,135252212621487),(1297,9445746397715870875808),(1298,127006345191605),(1299,8560329696077853819015),(1300,12282282047),(1301,12281438247),(1302,8486367012868504215616),(1303,999899734335553695),(1304,1153027619761283232),(1305,508966136420106257),(1306,56631627399206),(1307,7248240693),(1308,463918595878494230),(1309,2048766033420227578026672261546020),(1310,633896030576466281221019943071),(1311,1080973871933423697),(1312,1153045214430232671),(1313,5704925237),(1314,9076870068535266418886),(1315,74357461319984126634999870),(1316,106115154362527),(1317,8486403092793753395252),(1318,119989355976491107170304004),(1319,1080990366486618164),(1320,7785350250756844961924),(1321,55531914371117),(1323,90716488089668),(1324,6936790978778857381956),(1325,2150190453584585897409895756611588),(1326,869298093987987519),(1327,508963389520142377),(1328,6510305342),(1329,495452590638030889),(1330,7584178224),(1331,144296340648633082010574631419854062665732),(1332,968373436022988947),(1334,34088551628819),(1335,968380035039142047),(1336,6510305312),(1337,53332421550112),(1338,45633893752854),(1339,490947890224078898),(1340,1026918033095172228),(1341,1826878),(1342,135254360342590),(1343,463924642386993193),(1344,463926291654434857),(1345,60479649538079),(1346,62129320009798),(1347,247725470047715335),(1348,6308716575),(1349,7584178256),(1350,47832447107091),(1351,876604),(1352,125351909556284),(1353,118211393142943),(1354,753723),(1355,7584055341),(1356,401455),(1357,6308634671),(1358,9445602264933595340953),(1359,2287643990610569142309),(1360,1098981675453816980),(1361,7181475876),(1362,463909248888660009),(1363,247725470584791078),(1364,876636),(1365,5704925261),(1366,6174416941),(1367,17614137136308263362734176921129730054),(1368,6174548027),(1369,815239503753126021),(1370,56631425687559),(1371,59380540940324),(1372,463924644064911433),(1373,59380540940356),(1374,876638),(1375,6308765755),(1377,9076870067985376272585),(1380,7248158765),(1381,4362559520),(1382,490947890223923237),(1383,108312969494662),(1384,454914694219014180),(1385,56631627497522),(1386,184668476852469765),(1387,53332488224799),(1388,99516540985491),(1389,118210252169397),(1390,14430027871),(1392,135254830145715),(1393,1548380),(1395,14429184071),(1396,1958079),(1398,579421832775745762476176982148),(1399,6174679117),(1400,2271899778577775274351287710793772),(1401,2271899778577775274351287710793789),(1402,2190762707686417882119095995187244),(1403,14905446628855839596585),(1404,74357830281905344559374511),(1405,981902380337037398),(1406,50583642480708),(1407,463901000940683272),(1408,463926292258414633),(1409,14899929159),(1410,8560329699926614810760),(1411,794689),(1412,14942340134597927993410),(1413,14610298741271156064322),(1414,579414275993122874328551252121),(1415,134153036538019),(1416,648571678293106761),(1417,1108007568553951303),(1418,815207064065974345),(1419,1080983771162443888),(1420,8560226111637156855941),(1421,127008492937417),(1422,8560316181430479683716),(1423,14610330274165867102252),(1424,609136625549358428175966994566),(1425,490936345016475718),(1426,8892375589155761168519),(1427,1044949476249747589),(1428,8560316185279173566662),(1429,463901001410486308),(1430,1035914783298019358),(1431,1040453574143000708),(1432,2150158270771006118243477641109550),(1433,463904850171019311),(1434,463901001544548359),(1435,56631426162767),(1436,10773389459995748507652),(1437,7248289845),(1438,905323041642455173),(1440,1035941177416278153),(1441,74357424422001728391020681),(1442,8892375604549394137252),(1443,9076622340863711936647),(1444,756691605327175720),(1445,794677),(1446,720660062952104069),(1447,963857188186144800),(1448,63778253305456582278062212),(1449,87421443252359),(1450,508963389319012425),(1451,423386199433338911),(1452,53331213156369),(1453,9113515823514512384134),(1454,73753367372096930460377261),(1455,9003074085041173471396),(1456,12752183335),(1457,7584071759),(1458,579414276066963901515499298961),(1459,67103426624814251013980302),(1460,77380144848956865694474416),(1461,454914145604149268),(1462,50581897322528),(1463,9445818456959444656288),(1464,52232909922324),(1465,5704925252),(1466,67),(1467,696385),(1468,53332153114689),(1469,5704802357),(1470,53332488675359),(1471,1031427680908943508),(1472,4362584096),(1473,53881573138485),(1474,8781695141208057897161),(1476,8560226109437932413073),(1477,1810497),(1478,8191295734861366821023),(1479,1031423831812767891),(1480,106113543643284),(1481,127008023134406),(1482,963858841547317340),(1483,110512261243028),(1484,87971198312498),(1485,135254360342735),(1486,123708011389076),(1487,905310946544746641),(1488,761195758468890769),(1489,292768063391268881),(1490,1013431975908999261),(1491,604184865318429934081275101316),(1492,77380144857964063808102545),(1493,1031430430090764457),(1494,62129789599789),(1495,62126769553425),(1496,35738289143825),(1497,3691421716),(1498,1013431975908999233),(1499,110511657263239),(1500,14965727263),(1501,7584202829),(1502,1008893184392749111),(1503,8892362091551219982469),(1504,9003056070092773687460),(1505,8302025739450421870751),(1506,35738154885168),(1507,131957301805245),(1508,135254830178519),(1509,508967236401635369),(1510,127008023060627),(1511,117658348167200),(1513,64987400661665223802036359),(1514,52232104517700),(1515,9076870068535266394151),(1516,968384433085546643),(1517,135254628819039),(1519,8892375602350102446216),(1522,12282282078),(1523,7584129089),(1524,135254091743415),(1525,127005875388585),(1526,118209782030471),(1527,1008928925903593630),(1528,1031424932129833108),(1529,86871083065377),(1530,110512261300377),(1531,14647174191377277050886),(1532,1031424932129874068),(1533,815235655193903188),(1534,131957436039345),(1535,1080973868241920017),(1536,1040435979809603750),(1539,589329584920792348176835461254),(1540,981897982155816976),(1541,262470492037476332793527459884),(1542,1819512527936544812),(1543,1040457421293019305),(1544,62127574949958),(1545,15089819494550180372486),(1546,6510256188),(1547,119860593524888),(1548,67103426629303556990189710),(1549,8634089656273023344775),(1550,6510256159),(1551,2150170650171030010138756093460486),(1552,927845989125062799),(1554,12027736547755672788998),(1555,14462751817976295047214),(1556,1031423832416788613),(1557,130305551278212),(1558,14966202471),(1559,18777556485577715617030788684892504070),(1560,35738289143839),(1561,4362584095),(1562,9445746381771072995481),(1563,454917444139032612),(1564,4362567711),(1565,6174548013),(1566,7382769751),(1567,84023517582450822507380754),(1568,122060220457095),(1569,122060220211335),(1571,7382720599),(1573,1071983720276615337),(1574,68010268644528307246350356),(1576,262472003526792244406432153644),(1577,8634089656273022886021),(1578,53332622811168),(1579,131956831281231),(1580,6510092319),(1581,252559716987521837668862312452),(1582,262463237744553761983627837444),(1584,423386199231815687),(1585,9076870068535266042022),(1586,9076870067985376010409),(1587,596758434119235748101247860910),(1588,8892402627796626940069),(1589,508967237542551600),(1590,1008926177124515936),(1591,262470492037476332790507159556),(1592,73751411787505797157691526),(1593,495452587550883862),(1594,122060220809399),(1595,122060220588179),(1596,9445746396615688069273),(1597,67103316016415099577221252),(1598,7584186447),(1599,47834259382345),(1600,8560329705974398263431),(1602,13503521126143398363185),(1603,17614096571487847391846150224063021060),(1604,918844288368115865),(1609,1153045213624926270),(1610,963883583378350217),(1611,87971198328885),(1615,9076870068535266394247),(1618,2150187984958800258232302042628102),(1619,999917322159054886),(1620,9999933525),(1621,4095641109555126394930),(1622,463904850171043881),(1624,463901001410486280),(1625,53332018855968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690088,get4 s2690088 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690088 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12da079c0ff066d 0x132c57e41c38856 0x79e36183ed06fe 0x7ae0ee86a10c4d) (w 0xcea0f7c42d0cb1 0x10ac0f740998132 0xae6274865083df 0x31ba1a5c5d30c9d)) (q (w 0x6245318a8d0b6e 0xfee16486a487eb 0x6f40e082110329 0x121e02281bc87ff) (w 0x65225dc5650c99 0x7d40b481bf03ae 0x180c433419587fe 0x14ce11b8352899b))) (q (q (w 0x6522d9c3050cb5 0x19b433a86970d26 0x16f60fb86088b77 0x7d60de81f5037d) (w 0x1a0601183c3103d 0x26655f8af70131 0x1a1a35dc5810cbd 0xd7432c8abd085a)) (q (w 0x1b5e33a86a48d87 0x146c28f832b07d9 0x197410f86c28e97 0x13a417886c38cb2) (w 0x1dce175834a8ed7 0x1b240578ad30749 0x10b41f686d30cf2 0x2dd427580430cb2)))) (q (q (q (w 0x12cc251840b0f4b 0x12941b9837d10de 0x11ec1ed47c3891a 0x9f435347dd8b42) (w 0x7ac1fa817c8fe7 0x16e431380af000e 0xdcc3e183e907d6 0x12942058b7506fa)) (q (w 0x123425980430946 0x1e9c0ca41eb90de 0x1a5448583c30732 0x32921f4c3ed0d3a) (w 0xdd401180291262 0x13a432c842d07d2 0x12cc021840b16ea 0x128c252886f091a))) (q (q (w 0x1a740ca43e9891a 0xfd62ad86d50d16 0x31ba34ec2dd0c9d 0xfa23d3c3750726) (w 0x92453241eb83d6 0x7ae55e81ea87d3 0x16523e1cbf70d45 0x27ac15d4807834e)) (q (w 0xc7c0a781f09017 0xc415d82bd0636 0x20ce0628984903b 0x702420c01f15a9) (w 0x20ca426c01f004a 0x2dd4182865f085a 0x123425980430156 0x1aea42fcabd10de))))) (q (q (q (q (w 0x1a6406f83ff0612 0x8fc57b86a30cee 0x9442681bd0472 0x19de02180ab003e) (w 0x1c3235dc5b90c4d 0x262431c1310276 0xdb41f64099823a 0xbd410f86a290d3)) (q (w 0x268432c865d152a 0x225e11d86a29117 0x7d4453c2ad0cb9 0x10c33a869306e6) (w 0x2346437848d0966 0x10c3378aa91115 0x2ac25084b3004e 0x7ac5ba848d10de))) (q (q (w 0x262445c4ff051a 0x2dd433b889d0cea 0x26655f80ab0086 0x38c0be805511a1) (w 0x1284098842d004e 0x164c42f87550cbe 0x2ac04c8b57060a 0x1f6c3ea87c90176)) (q (w 0x10c4458b7503d6 0x266437848d0966 0x5f60ab81f7052d 0x5f60be8a9b0d45) (w 0x7043118a530d01 0x1a8c0ab8295052e 0x2a240be865d062e 0x19de0fc81c082fb)))) (q (q (q (w 0x128c252840b02f9 0x123425980430cde 0x10c5ba889d10de 0xc3432e417d8966) (w 0x5740ab857910bf 0x10c13b80d51146 0x238e246886f0966 0x16ee01383730b75)) (q (w 0x123425983c311a1 0x228c0ad88e291a3 0x21bc246817c91c7 0x9dc0ab857882fb) (w 0x4f44c348e582ba 0x7ac39a87d50132 0xb8436140999116 0x5f413d829309d2))) (q (q (w 0x102c259815b02ae 0x2af424684a3094a 0xa5c13c876a82fb 0x102c259817d052a) (w 0x5f624684a3094a 0x1b4c361c4e909a1 0x1964555810d085a 0x22743378abd0cba)) (q (w 0x2dd402180c90182 0x21bc24684b302fa 0x5f406388e282fb 0x2665ba8099157a) (w 0x25bc062811f1139 0x1aca0bec0ab16ea 0x197432c83fb085a 0x10c0be43fb957a)))))) (q (q (q (q (q (w 0x5f6437848d0966 0x207c6128a5f08c1 0x49c4688425080a 0x1b3436f84a10a7e) (w 0x2dd433c84f312de 0x2ac24684b30086 0x6f236fc17d10de 0x1b7c00f8025114e)) (q (w 0x26443781eb02fa 0x1b7e162865c83d7 0x264246892903d5 0x7ae35981448133) (w 0x1a8a3b5c1450c4d 0x225a40fc243047a 0x1840de42418482 0x19bc35182410422))) (q (q (w 0xb842f3406196ea 0xe641e185ba8423 0x179e17186528b77 0x6b2434c8690941) (w 0xe6c3d3488b809a 0xfc24347a786da 0x10401e81bc890f 0x290a243c487096e)) (q (w 0x6242c44897891a 0x28e41e18194914f 0x49419e4195896e 0x1daa123c24711a3) (w 0x1b04349476b8bc6 0x1041e681f506fe 0x10ac21384b7007a 0x10425b48e38002)))) (q (q (q (w 0x1a4c1cd805b03ea 0x447186b31216 0x244e0268b5a91ff 0x2ac349869b0329) (w 0x22742dd84b6832b 0x16ee0138b75091a 0xdb447f86b3032a 0x242c5ba848d004e)) (q (w 0x121a0cac02716ea 0x2b436b8bf102aa 0x2dd40ee86bb10ba 0x4c407341dd8176) (w 0x1b5e05f88328d27 0x29b2419c59b0add 0x8c0de491581aa 0x247654686790052))) (q (q (w 0x7d2491c01f079d 0xe92492c187007e 0x249448e86c50312 0x79c1bf86950d7a) (w 0xbea0f3c3e707d6 0x15744194105820a 0x7c601881f085f7 0xc721f3c03111a9)) (q (w 0xc4388431d8062 0x177e01885de8d8b 0x259a388c031120d 0xc44f048338062) (w 0x241e0188a1291ab 0x8d2459c0311165 0xc451e42358062 0x24660188918923b))))) (q (q (q (q (w 0x27e2007c031001d 0xc412c49258062 0x56018801484b3 0x27d200cc0310031) (w 0xc457649318062 0x231e01888c69277 0x22824a5c03116c9 0xc460d48a18062)) (q (w 0x26160188c5292cf 0x255a4c3c0311619 0x9f431340318062 0x5a60fe816892af) (w 0x156c31382c70d41 0xae40b4868b0d22 0x127c554819513e6 0x238c2438003004e))) (q (q (w 0x1a462468099112e 0x12dc31383c307e9 0x12342dd80ab015a 0x189a1e1c027112e) (w 0xdfc05686bd0ab6 0x2dd424683c314ce 0x22721e1c691004e 0x1fc21facb750156)) (q (w 0x70a0eec7db03ba 0x26434883c307ea 0x123444b802703ba 0xa720e1c49f129e) (w 0x14840e141dd9066 0x70e2468b730132 0x23fc25b839b03cd 0x225c04c848d01ba)))) (q (q (q (w 0x221c07141e796ea 0x156e33c874a8787 0x147c5ba809903ce 0x9c0e18099017e) (w 0x127c4a7849f1552 0x9d431f890c8387 0x1f6c35d885d0ca6 0x70c5b941e78b6a)) (q (w 0x4dc39641c3891a 0x6522ddc8870e86 0x148428d851f0656 0x26424684ff0942) (w 0x19844834195912e 0x20c420855a8d23 0x2640ca8189151a 0x79a041c1c316ea))) (q (q (w 0x225c246808309fe 0x2d840de40838176 0x20e04189ac832b 0x1df20e1c2370699) (w 0x244c08b41e7801e 0xa0c19082b70576 0x30ec19586868ab7 0x92430446a19562)) (q (w 0x19341408a7691c7 0x12342508a950e96 0x20c5ba88970132 0x26627f8879017e) (w 0x264140c4ff1551 0x1a8c0c181b88133 0x174c4ab806180c2 0x225e5ba866f0ac2))))))) (q (q (q (q (q (q (w 0x1865ba866f00c1 0x179c03082f50ca5 0x31425d8487112e 0x26bc49f84a1017e) (w 0x20c04c848d09fe 0x32c37940618502 0x26636b84a48107 0x1c22140c07910fd)) (q (w 0x12ee0078019002a 0x24722f3c0610e65 0x194e3308267142e 0x79e00c801503cd) (w 0x16a40b685d90ae1 0x16602c83cc912f 0x16a40b685d90ae5 0x5c412a883291ff))) (q (q (w 0x282416d87b284ab 0x241e01e83cc8f67 0x5c431f87b30539 0x3c00c86ea8f67) (w 0x22460c8116921b 0x227e314889e8113 0x1fb20c8cab50321 0x2e5c4a647b38f66)) (q (w 0x1843d687b30abe 0x12841b588790176 0x1aa436a47b3891a 0x26ae2cf8bc09227) (w 0xa8a4ddc39b096d 0x15aa4e9c151029a 0x31c39a49d78ab2 0x26ee06e89ba93c3)))) (q (q (q (w 0x26aa4fac5c50ad9 0xdac496863f02e2 0x27e60a782bc9357 0x284e1c88c0f1495) (w 0x28f612b825f03e1 0x254a521cbf50ff1 0x7c2525c63f02e2 0x19aa192c327064a)) (q (w 0x3241fa417d82fa 0x2ec4c6854087eb 0x2fe44284a5590f2 0x26ac5164a5f8faa) (w 0x123425084b31357 0x16b430e4a2d877e 0x1e9c04c461d88f6 0x266275848d0726))) (q (q (w 0x24321c9c28b17d5 0xc6c0f8490d802a 0x29562788a548637 0x2062533c28317d5) (w 0x1694535cbeb0c72 0x5f6289817c94db 0x5f4560cb9d0f75 0x1d4a0bec0610bce)) (q (w 0x179c2898b571722 0x2b0405d817d00c2 0x26b403085e70176 0x2b0610b819282fb) (w 0x19e2546ca8d122a 0x5f43d74ac5818a 0x1e1c4b7417d80c2 0x12344b8851309e2))))) (q (q (q (q (w 0x2b1e0cf8c008f0f 0x25f4569c49f13e9 0x2dfc14e874502aa 0x194c3a68a1d0176) (w 0x1d0c398872d0b76 0x14843c3817d15ab 0x2b7e39a89ad0e72 0xa9c0cb8833113d)) (q (w 0x2ec3988737056e 0x2b52572c65d05fe 0x2b7c3c38ae516ae 0x15f40a2478782fa) (w 0x193c1648a770c4e 0x32920a2c6590dbe 0x1e9e3d386270afa 0x10c18c80d307f6))) (q (q (w 0xd6c35986b9043e 0x12342598659085a 0x35415587a694ef 0x10b4359814514ee) (w 0x12cc32c835b0086 0x21bc27d84e9094a 0x516246865d10f2 0x1cd439c8adf0f0e)) (q (w 0x148444380e68557 0x19e443447878a26 0x2ec3c347a78dae 0x22840ea4787935a) (w 0x21a60b88bab0b56 0x20023c3c7870555 0x28743fc8b7f11f6 0x1d64098848d1326)))) (q (q (q (w 0x32a428985210ffe 0x31405f87a691f7 0x5f43c388fa8f4f 0x67c04747878556) (w 0xadc1a680e3032e 0x314252408f8642 0x1df4054866f06ea 0x1f1c4dd80e300e2)) (q (w 0x51c5ba848d011e 0x2dd419586d3143a 0x1d543e4851f0a36 0x5f44c987cf0a42) (w 0x1e1c28982ab1172 0xd5c12e831c811f 0x32a4047425d953a 0xb6c44f82a6811f))) (q (q (w 0x26844ec82ff0f66 0x221c18ec65d09fe 0xc7c18d478794aa 0x1ece05d81448637) (w 0x39c04782ab0f0e 0x19c0e647878556 0x1ecc3c341998332 0xc743ac4787811e)) (q (w 0x5143ff80bb0262 0x1e1c04782ab14aa 0x1c6422e85f0863b 0xe6410f8701079e) (w 0x1964359805500ee 0x127c07184b318fe 0x514516832b09d2 0x1fe45ba848d0cba)))))) (q (q (q (q (q (w 0x5f4155808f1326 0x26aa0a2c787063a 0x290c25284b3077e 0xc740a280bb091a) (w 0x23c155817d0f0e 0x39c52a88b8828b 0x1ecc0a282ab011e 0x1a4c3a9408f811e)) (q (w 0xe9404c84a0828b 0x1ac433686cb06f6 0x1140c986970d36 0x196c15a85810436) (w 0x321a022c48d096e 0x1e9c252417d86ea 0x2de404742ab82fa 0x32a44cf8144863b))) (q (q (w 0x1842f3831d0f76 0x2b43524145811e 0x2ac432685610c4e 0x1acc013849f1216) (w 0x159c0128b38863b 0x1d143a385590ad6 0x1d2c18e837b8d2a 0x146c030848d16ea)) (q (w 0x2fe4047832b0a3e 0x159e0a2873714ce 0x1d143a5837306f5 0x2fe42b3806116ea) (w 0x26b40a2873714ce 0x146c030804486f7 0xc1448a8b750a3e 0x2454562874a808b)))) (q (q (q (w 0x2dd402280dd060a 0x32a44d6808f06f6 0x159e2f5865a86f7 0x19341b98c0d0baa) (w 0x127c18e8c3b0d42 0xcac35986f7091a 0x147c28d848d16e6 0xc764d6808f16ea)) (q (w 0xc1448a848d0555 0x20b2155c0dd011e 0x263419c456b972e 0xde42b58b7f05b6) (w 0x19e41f686d70942 0x3745ba848d018a 0x46c0a386ee8bcf 0xb6c2ba83390b56))) (q (q (w 0x5c42cb8b7f1412 0x741be856b0c7e 0xdac20583ed0cf2 0x12342f38879094a) (w 0x3741828915028a 0xc7404780450556 0x146c28f837b16ea 0x21ec557437b9952)) (q (w 0x197406f83070d06 0x10c1ae8abf133e 0x37e437848d0966 0x10c1ae80c51139) (w 0x123443780ab0966 0x179e047899f06f6 0x1c43838bf90dd9 0x1faa0a3c0e3028e))))) (q (q (q (q (w 0x4c40a3466d94be 0x1d5c5fc8764828f 0x2a644e80a9028e 0x19b405480d30131) (w 0x150a054c04306ba 0xdcc1e080a9131a 0x179c43c84a506ea 0xdec437848d0966)) (q (w 0x1f92054cca9028a 0x51e2b58bf9172e 0x12cc0a3837d0f49 0x21e4252840b091a) (w 0xdec437848d0bce 0x2a665480a9028a 0x123425280ab01bd 0x299c3a340df90de))) (q (q (w 0x12cc0a283990e6e 0x2a6054837b091a 0x12cc32c842d01bd 0x37e047837b091a) (w 0x516055849f155d 0x15f431380af07f5 0x51443c84e9194a 0x19641958307085a)) (q (w 0x10c1ae8abf0cba 0x23c437848d0966 0xdec05480df028b 0x2a6047837b1136) (w 0x190c60789c718c9 0x2a43e5809881bf 0x2ac25084b30086 0xc74437848d094a)))) (q (q (q (w 0x2645cb87ce8133 0x129405d80610f56 0x12944f080a9091a 0x252204cc48d0152) (w 0xefc0a241479426 0x1f1c24684b3028e 0x26405480610f56 0x2ebc38a4099863a)) (q (w 0x313423d847d0fbe 0x1f3c09889930176 0x1143ea82ab0e6a 0x1434289851b0a3e) (w 0xc144ec889b0eaa 0x2a43e587ab0132 0x116030848d011e 0xcda047c1fd0521))) (q (q (w 0xcda04cc65b190a 0x249c02240a99532 0x17ac302404589fe 0x51e2d18a6a828b) (w 0xf22155c8b514d9 0xbfc563431d880e 0x16dc482865b10c2 0x1f04141832b8b72)) (q (w 0x29921bdc061008a 0x2a3c43382db0386 0x215440281370ca6 0x1da428982ff060a) (w 0x1e8c4ec86590cb6 0x18402287c10b6e 0x1da413887488783 0x1964289852110aa)))))))) (q (q (q (q (q (q (q (w 0x20c403087c10b6e 0x1f6c1e087f106f6 0x9d4195437b808a 0x123431382770fe2) (w 0x1843e0837b0b72 0x14843b4432b808a 0x21543e0874904e2 0xcac41880610a26)) (q (w 0x1142db8659008a 0x1864e38590808b 0x9c6238838507b9 0x185a195cc9503a5) (w 0x16421bdc34f15d2 0x10241e443c18bea 0x101e033887e87f7 0x11f62ba8c2b0ae1))) (q (q (w 0x51224fc1250e45 0xdc61541459532 0xa8c2b5c5750ae2 0xd222f3c6310c6a) (w 0x81c1ab43498b96 0x196a103c137123a 0xe2c38846538436 0x175c1c185728cdb)) (q (w 0x2dfc502856a8d2b 0x10fc51e832a8d43 0x2fac0a3828910e6 0xc1c0544147833e) (w 0xcae4e083648153 0x1a1a352c223035d 0x2972365c4fb09d2 0x247c2ea46d785b6)))) (q (q (q (w 0x1d2e239861e8e03 0x23923c3c13502cd 0x116c50747a582b6 0x39c03480828f4f) (w 0x5f2041cb3d01d6 0x4dc3a9417d86b6 0x21ce03e88d68f67 0x21e61c381790ae9)) (q (w 0x21ee46288a103a5 0x21ea44ec31b0d89 0x28c245ac07d0062 0x89c3a748c5825e) (w 0x1860308594844f 0x6400780150ddd 0x1a860b886a091cb 0xeaa47dc64318c5))) (q (q (w 0x166c5af43ab8be6 0x247e2288542920b 0x9b2493c05b12b9 0x55c148426d8bca) (w 0x39401a85748bcb 0x6fa4aec073070e 0x190456149ab80b6 0x271e1418c289377)) (q (w 0x21e234ac5a70d29 0x190c57c48798c7e 0xeae2d083aa9413 0x1a02481c35f1205) (w 0x5444fc468186ba 0x81e0a6820682a3 0x22d24fcc0171139 0xd6c48548b58b4a))))) (q (q (q (q (w 0x446295811086b7 0x972044c0110111 0x18a42f3425d825e 0xd262da83488bcf) (w 0x9b2350c63f0d41 0x274c48c426d8b6e 0x24060c689009217 0x51a001c0031519)) (q (w 0xfc34041478b46 0x2261fc80888d03 0x30ba2adc12f0ab5 0x46c52049198b6a) (w 0x115402e8c6e93a7 0x28b61c585729427 0x3a518c06907c5 0xf2a51ec47108ca))) (q (q (w 0xf72509c3c91426 0xcea076c0ed0836 0x7cc35140f381e6 0xf44209838a83e7) (w 0x29062328bc28837 0x290e31886390575 0x37a078c0f109bd 0x49c38540df8462)) (q (w 0xffe0ad83fe89bf 0x2e252ac22503e1 0x206205cc19f0c86 0x312a40cc36906ca) (w 0x124c26840df81be 0xbbc3534a5d8a36 0x9e41494a5f85be 0x299e2d187de94cb)))) (q (q (q (w 0xd761ae835f0965 0x12d202cc45d00b1 0x2c7a1afc51b0926 0x115430486070b9e) (w 0x29322e7c6d3103e 0x125a06cc66f01b2 0x60c4884497892a 0x111c029481f8626)) (q (w 0x206a1dac3b50b32 0x10e400a44479366 0x374543481b8826 0x1dae33a876a81bb) (w 0x19d2381c6a90e05 0x15da4d9c0bd0186 0x26cc52f402f805e 0x58e06181629367))) (q (q (w 0xa7a46ec07d11b9 0x7941964a5f82d6 0xdac4954a6b83c2 0x29de232854a94db) (w 0x1c4a543c05f0e45 0x17ec30d4a8d8142 0x14ee0c4853a953b 0x19d2557c30d0d4d)) (q (w 0x2a8c29d4487890e 0x13dc2a2453b82ba 0x8e419d44f788a6 0x1e41ee4aa3860e) (w 0x2b0e5878774957f 0x2b162f1818918e5 0x34e52680d301b1 0x38a06cc1e51295)))))) (q (q (q (q (q (w 0x57c0dc41e580c6 0xba411f833c9297 0x29362f0861885d3 0x197432c821f0be1) (w 0xc8406c86c495ab 0x15cc2ae85b081b3 0xdac2e181550aee 0x17c50786090382)) (q (w 0x24322bbc3bf0496 0x1e22234c47508d2 0x311a56fc14f11ba 0x35442b4ae58bc6) (w 0x16d42db84cc81ab 0xf240118380899b 0xe442c44857879a 0x2bae007836695d3))) (q (q (w 0x15323d9c7b30f5d 0x259c5184aed8276 0x28e653a8a389463 0x3a53ac2e51861) (w 0x162257bc46708e6 0x1aaa4d4c9a9055a 0x94612886ab8ce6 0x133257cc3050f59)) (q (w 0x1302266c86708b2 0x11045b34afd97d2 0x18ec4c04b0d87f2 0x2af44c0c6450576) (w 0x25663f885b712b2 0x23ac17f850d0cbd 0xbcc4f34b0f856e 0x16e42db8584963f)))) (q (q (q (w 0x2ce624d8b428b73 0x212a522c5f31489 0x17ec634495992b2 0x2cfe0f083ef08e6) (w 0xb2a4efc18313bd 0x2e342a640ef81de 0x10342ea4b578a5a 0x130c29883ba96b7)) (q (w 0x1440d44b5f8982 0x24c25b0c5910b1e 0x285c46a891d05ee 0x27c611489f0942f) (w 0x1c4631486310e21 0x1d02193c3270575 0xea425e4b65827a 0x29de2948a7696cf))) (q (q (w 0x2d9a5b9c3731575 0x2a640df4b678a52 0xd8c49d87dc96f3 0x640078b170976) (w 0x191426144bb802a 0x2e1e31b84bc962f 0x12fc26184d90a69 0x17342e2867c89b3)) (q (w 0x19f6190888e8a6b 0x1a1a2f2c2f10bc9 0xd9c25e488f8a02 0x1143fe4b8d86ca) (w 0x2f0622e8576975f 0x694362823111f5 0xa2449846c583c2 0x2f4615d83551787))))) (q (q (q (q (w 0x319a5eec26306a9 0x20625f0c3ef0826 0x67c0e889ff00e2 0x2eac2d743938726) (w 0x7340e882671142 0x53c0a985948b5f 0x1e4432083ad1033 0xe8c36486a293ff)) (q (w 0x1b1c4ab869e97c7 0xe821d1c3a31206 0xad40de8c0b0aca 0x1e0c1d18ab5007e) (w 0xdf41bc83bf0f46 0x17bc51a8b01008a 0xde62ac81890b0a 0x56455b81f90371))) (q (q (w 0xde60c4837902b3 0x22d43d485e30e11 0x3400b81e315be 0x78e1df81ed0026) (w 0x1bc20f6c0450f19 0x102c18e43a3808a 0x7b60f68790863b 0x4c00b800d0de1)) (q (w 0x1e8e20d83e68f07 0x27da292c6e70a49 0x204c55242ad855a 0x2ddc37946e7860a) (w 0x5c009800d0f06 0x204e2f685248f07 0x9dc06080c90391 0x10ae2158686916b)))) (q (q (q (w 0x128a048c0c10121 0x2e6255bc0c10922 0x9dc3988783025e 0x27643c84b998ea2) (w 0xeec21a843a97d3 0x143428c84bf0f2a 0x1cc400983bf057e 0x2a0c461443b8f06)) (q (w 0x10ec3c481e317ea 0x2fa418a8cad0ee2 0x78e2bd87830e62 0x1e5433088750f51) (w 0x1e0c18a82bf0a32 0x32b20f1cb9903c6 0x10d41dd443b862a 0x2a0e4fe875a9187))) (q (q (w 0x2a0a514ca2910e9 0x3400b82ff0642 0x236c3c882b70026 0x3400b81e30e0e) (w 0x78e3c1814f0026 0x92c1ab86610dfd 0x6c6588a1d046e 0x2fd402a80790dd6)) (q (w 0x236c383813d01d6 0x1e0c3c680450e0a 0x1cc40098017001a 0x12a41bc86ec9507) (w 0x2b0c05d86eb0c7e 0x4bc16d80e717ea 0x21c427887510ca2 0x236c3838a830f2a))))))) (q (q (q (q (q (q (w 0x1e0c3c680450e0a 0x1cc400b8013001a 0x18fc56143798eea 0x138c328879905b6) (w 0x2d0a3a8c77509e2 0x26bc50e848b0f36 0x4f407580e70176 0xde437787510f2a)) (q (w 0x1e3402287050af6 0x1cc43c18775029a 0xde600b8013001a 0xde23a8cae31585) (w 0x5344cd41e383c6 0x14644f5415382a6 0x1e660f1870886f3 0x25fa355c6ab049d))) (q (q (w 0xc3432d497f8b8a 0x2a0e2e5864c9337 0x1e62561c13713c5 0x1e6600b8013001a) (w 0x29a5ccc4150a9d 0x29e1c5841f0826 0x1e3427f828d0ea1 0x18fc4be86ec8ea3)) (q (w 0x343c684ff0ea2 0x2f123a8c013002e 0x1d6a49cc3051272 0x2fde2868be9857e) (w 0x2fa6286852b17d1 0x1d443be89a30f19 0x1d460098017001a 0x2fe632283210581)))) (q (q (q (w 0x2a0a600c11d0eb5 0x2d543434c0389f6 0x19044d8870896ab 0x1d441b383650986) (w 0x1d441b284bf0a1a 0x163c11685f8980b 0x22cc1ab4c0f8b2a 0x14345c64c1986a2)) (q (w 0x15b4147864e9837 0x1a1a2b6c37304e6 0x13b417182f5028a 0x2bea611c9e70a02) (w 0xfc41fb8c050746 0x222602c75107fa 0x2d8a296c52d0262 0xbd432749c5938a))) (q (q (w 0x308a5b1c6a90692 0x308e2e2864d18fa 0x309606580cd0e09 0x1c12614c4ff1629) (w 0x1c12615c06d00c6 0x1282617c06700e2 0x13b444745bf8b7e 0x2912447c2e305ea)) (q (w 0x82c3bb4c318766 0x2f22100c1e10402 0x9243ce47778a5e 0x207414481f08f3b) (w 0x7fc0fc833c988b 0x31362ae88149893 0x67c43d8289158d 0x2b1e17089de90f7))))) (q (q (q (q (w 0x2f225acc12716b1 0xeb43ee4c4f8a4e 0xd405a83648fbb 0x314e2958c7a806b) (w 0x1512090c1211745 0x1a9a62fc4f10f1e 0x176c3a54c639612 0x319621b84888e97)) (q (w 0x3a633c50d18f5 0x79a49dc93b0752 0x31a62698437082a 0x79a637c30510e9) (w 0x2252639c47908da 0xb341964c7b8c76 0x320e2f486ca865b 0x32160fa868f1615))) (q (q (w 0x79a643c5190ea9 0x149c645c46b08ee 0x1cd2646c54f0aaa 0x17140d94c8f827a) (w 0x324602287d08367 0x196264cc50d0cb1 0x6045144c9b8bc2 0xe444644a298b12)) (q (w 0x1d543d587d3114e 0x6045708bf8993b 0x2fe632283910b12 0x18ec16083271115) (w 0x191408b8bf9098e 0x1d5409b8c9d0f8e 0x293c32d82ff0fa6 0x1f7c3ec89b10a1a)))) (q (q (q (w 0x1a1c56489dc864f 0xc3c28e85230692 0x2eec4d88327062e 0x32443ed87cb0cb6) (w 0xc9e3ef8a4f0fb2 0x272433988850cb5 0x123c5ad840d0dea 0x12a454a82f50c42)) (q (w 0x13fc32889af0c9a 0x17f43ed87cb13c2 0x1c545ad8a0e9117 0x19cc22584810dea) (w 0x1f6c2f085ef0c2a 0x196a4eec5c30bfa 0x19843d589dd1422 0x277619785391172))) (q (q (w 0x2da430a825b0bf5 0x170c4ee87cf08f6 0x193454a82db05ea 0x32344f284e10ca2) (w 0x14e4197888b1172 0xc9c3e886610abe 0x96e3ec8c910fa6 0x185c23581e90bf5)) (q (w 0xb6c32785c30c3e 0x170c5b987ce864f 0x1784286861716de 0xd4c17f865b0cba) (w 0xc9c3e88661191e 0x1f6412d86610fae 0x11ae14482ba864f 0x222e3ba86450636)))))) (q (q (q (q (q (w 0x17bc02f803f17c5 0x2c046588159146a 0x222c3e3818914c6 0x98c49887150586) (w 0x1dd4193823704d6 0x1eac64887d30fb6 0xc9e12d87d70fb2 0x1f5c19381b30fbd)) (q (w 0x6ce3ec87ab04b6 0xd3a12dc27d13bd 0x116430143279786 0x1d541908afc9117) (w 0x18224eec50d0a32 0x25f43eb42438486 0x18f426e864893c3 0x114429f42d785ae))) (q (q (w 0x19263208c3089bb 0x1d52531c5d705f5 0x19142634ac9857e 0xb3447f82fc95fb) (w 0x99c1ab8c8906aa 0x79a47fc7c90f56 0x12f2580c465136a 0x190463483ad09aa)) (q (w 0x1143e98b010a06 0x120a281c4150fa2 0x19045e445078a0e 0x79c3e880450fa6) (w 0x2f02580c41518d2 0x15943eb855d0772 0x70450386090302 0x1eac125805f037e)))) (q (q (q (w 0x32443e943b98fbe 0x167c2c786410c13 0x10e44be87d70aba 0x11b438a83b9086a) (w 0x112c5808439086a 0x140c3e787df09c2 0xee628184150a0e 0x17c4a488ff0e69)) (q (w 0xbb41c883cd0792 0x1f4c3288641097a 0x1c5426a87d1008a 0x11ec2408c8b0f9e) (w 0x138422585470a92 0x14141dc841518d2 0xb7446e87c88773 0x6040c489c90f56))) (q (q (w 0x28d444185d10fbe 0x7fc2b787d70b8a 0x18c4328864d0b86 0x13243e58bc90c52) (w 0xf5c26a8c750f8e 0x1dd41c8893b07a2 0x1f6420a8c6909c2 0x1cd463484bf0772)) (q (w 0x230c0428112897b 0x31a408f8755097e 0x135c08d84bd0772 0x151420a846f03ce) (w 0x12fa089c4e10896 0x14e40898485086a 0x44e25e841518d2 0x232446184db008d))))) (q (q (q (q (w 0x283c47f87d6808f 0xbd44e4836d0dc2 0x21ac32883150cb6 0x31d43e380470eaa) (w 0x1f3c20a844b0f96 0x13242408715097a 0x1f4464584d509ae 0x151c2a48c69152a)) (q (w 0xee43ec81130faa 0x1f22023c73509c2 0xb6c17682ff06a6 0x181c11b865110ea) (w 0x2a0c54a8a9704da 0x138422587cb0992 0xee43ec80470fbe 0x1f22089c5490a8e))) (q (q (w 0x24d430382ff0a66 0x1944527887505b6 0x15240898c730e2a 0x1f7c270844b0a8e) (w 0x1f6425e87cf008e 0x11c20a85070772 0x215a023c609097a 0x2ad459a41138d7e)) (q (w 0x1464184865e83cf 0xee6095833a86a7 0x10562f089bb149d 0x15742ce822d0b29) (w 0x17dc2fc8641075a 0x121603483dc88df 0x2fba25ec07316a1 0x16b45d444d587de)))) (q (q (q (w 0x166c32444d788fe 0x196421683c889b7 0xf2a216c517089a 0xfc1d34503874e) (w 0x14fa1d3c3c9079e 0x153a283c517089a 0x2e4a023c553008e 0xa2c15e4533876e)) (q (w 0x198419945478c8a 0xbb461c433384d6 0x1a1c17583188a93 0x197432c821f0dbe) (w 0xeea2fbc6b30d72 0x67c144828b161a 0x292419088ad0cfa 0xcc20f838a8777))) (q (q (w 0x171433d82728067 0x80c52a464986e6 0xf645a04203859a 0x284a1eccb9b0986) (w 0xb0232fc493092a 0x12fc31d83910652 0x18840c843298982 0x201a0c8c4b90966)) (q (w 0x254a33dc6430762 0x15740ba8571041a 0x5d423e859d0c7e 0x2a8223ec63f0aba) (w 0x18fc05b8a25059a 0x18f416a8a248d73 0xa0c2ae86430d72 0xbb43fd46b98c7e))))))))) (q (q (q (q (q (q (q (q (w 0x69423e81f08d7f 0x2e35c80170016 0x190c00582830579 0x15c410682a48017) (w 0x287a23ec63f02ea 0x18fc0bc88790ad6 0x215e022873e8d73 0xd8a456c0451071)) (q (w 0x15d401b856b0cf6 0xa0c2ae817508fa 0x205201bc00b0c7e 0x157432181a71382) (w 0x114382447d8506 0x11f440ac6f10cf7 0xa0c2ae86b90016 0x1ae631f8b5c88fb))) (q (q (w 0x201a37fcc050dfd 0x1772403c643076e 0xe242b8800f0be6 0x18fc2ae8363159e) (w 0x5e460d86588be7 0x7c447885f30aea 0x20640d285e1006e 0xa0c32185950b1e)) (q (w 0x11f4403800b0c7e 0xf042ee45f38aba 0x3c47881f1034a 0x5e42ba85710712) (w 0xa0c321803706ca 0x1574403800b0c7e 0x2e23e85f30766 0x340a68153174d)))) (q (q (q (w 0x11f42f983ad0016 0x1ea2005c63f0aba 0xbb439c40378ea2 0x696022874082a7) (w 0x18fc18d883312c5 0x190c5128a2108fb 0x1776005859b006e 0x242a2f9ca150dfd)) (q (w 0x1d462ee863f0c86 0x166c14189c70be5 0x2ddc39f400b8016 0x2e065800a8be7) (w 0x242a3a8c7510be6 0x190c3a887390016 0x1f4a005c5dd0c7e 0x245a2eec8371316))) (q (q (w 0x123c361475186e6 0x10bc26588f68d87 0x197432d82150c02 0x2cec2078a8f066e) (w 0x22ca10ac2e70ca2 0xadc0e987a98512 0x16941c9807d17d6 0x1bfc2d083e08727)) (q (w 0xf9240cc36506c6 0x67c1c948b388e6 0x84c20486868727 0x2ac419e83390caa) (w 0x27643af421396da 0x2b2c27b86868cab 0x26420788f49187 0x194426586510c9e))))) (q (q (q (q (w 0x26632d865d085e 0x23d61588ac10565 0x26247fcc4f1309 0xdc41fd493585da) (w 0x1a9c18e86750c9a 0x193a1b8c5ef1392 0xfee175833703f2 0x12b413e8cab12ad)) (q (w 0x245451c851b06e2 0xe645ba85b70cba 0x124c1b8491590fa 0xc3432b849710da) (w 0x16dc1cc887d122a 0xddc1e4437196ea 0x1acc21984290baa 0x102459143778b6e))) (q (q (w 0x19ba18ec31d0c9a 0x1a1c1bb8429120e 0x12e42598493092a 0x1a8c62886f90cb2) (w 0x19621bbc6a70d52 0x125e32e8495843e 0xd225ccadf006d 0xc7c45b4035829a)) (q (w 0x21f617c8a5e90db 0x11f245bc59b1489 0x16dc381447d863e 0x241e3308a168e07) (w 0x2f8225dc4010975 0xdcc2df4915883a 0x34e1ae80d28b7f 0x17da1aecb751169)))) (q (q (q (w 0x2aa410945f7957a 0x22d60d88bc08427 0x258e3f48bc50ff9 0x261635985670d4d) (w 0x262e330813d16dd 0x2d824e0c38314c5 0x284e30c85910446 0x4f44c584d31149)) (q (w 0x287e00786fe942f 0x7ae35d81eb0c4d 0xbc432781fd1211 0x29165b183ec9473) (w 0x136c4da83830975 0x12ee2fe857b0fba 0xd941b38b170e0d 0x295626586509493))) (q (q (w 0x1fea229c45309dd 0x2a9c0dc44ef975e 0x17fc214870294bf 0x196429f89c9043e) (w 0xb141584a638cba 0x16744464a83858e 0xa72446c6410aba 0x106c5094a8f819a)) (q (w 0x19042c7817902e2 0x166c17d89050aba 0x4945d14aa18c7e 0x14ac5cc89e2954f) (w 0x27bc2038c52956b 0x12c62944078262 0x232409889ef01d6 0x2b7e32287ee9583)))))) (q (q (q (q (q (w 0x2c0607f81010ca1 0x85e10b821f0b11 0x73a1f3c3e717bd 0x2c360b88bab1142) (w 0x250243dc0df10f5 0x243364b2383d2 0x15746078b2107de 0xef62d083bc8cdb)) (q (w 0x26ce48489b31145 0x1264320852f098d 0x2d061d68b88966b 0xa0c06680cb0655) (w 0x2d6e08f896e96a3 0x128c247849102f9 0xa0c46c4b5d8952 0x166431b84c296c7))) (q (q (w 0x2a8c17488c296d3 0x230e49081290a2e 0x24fa181c3030241 0xdbe1b784fb0c42) (w 0x3b25b6c4ff16b9 0x22f407540ed8b4e 0x334382882900d2 0x1a2461f4b738196)) (q (w 0x123c24883ed1816 0x28d43eb46898c4a 0xf941ee85a70722 0x174c529864e9713) (w 0x150407b865094a7 0x2e4e28984e514ba 0x239a5ccc513092d 0x1f6c61148e78272)))) (q (q (q (w 0x105c2b94b9b8f96 0x1df42398b18882f 0x126c25e83af1276 0x1dd426084bf1792) (w 0x13c424684a09633 0x2e8e2898936891b 0x1be41f685d50741 0x21ec50180b88df3)) (q (w 0x2e6321855d0b3e 0x1f6c05c8c230fad 0x2e62fe84ab0f96 0x14ac32e83090ea9) (w 0x1434405487b8a1a 0x27bc3be8b2f0516 0x190c3ba88b90346 0x202e3e88b770e6a))) (q (q (w 0xbb460a4ba78c12 0x2ebe3e88ba71753 0x230e461812914e1 0x1bec06c8c8715a9) (w 0x141c3d386b10e2a 0x1dd43e7894911f2 0x1f242bd87cb0fb6 0x1f5c3708b9b175e)) (q (w 0x1f44278865105b6 0x49c2a046fb974e 0x1bec47389dd0e2a 0x2e9c321860909e2) (w 0x1cd45d787c90fa2 0x224417f86328df7 0x2b723d3c6090cba 0x1e9e30487a7075a))))) (q (q (q (q (w 0x3640bb820d0ae1 0x69c2228c1b0b1a 0x45c317828b15fa 0xc8433e8633056e) (w 0x143428c8755025e 0x22740f0855d0c86 0x186206cc7350eea 0x166c2ec82631936)) (q (w 0x25ac22584590fbe 0x1f3c304889d01b2 0x2ebc3e486fb0f4e 0x3665d387750fa2) (w 0x312c47d89e114cd 0x13c417f865b0bc2 0x1eac0cf87d1056e 0x1f220bbc80b01b2))) (q (q (w 0x37c05c87d717ce 0xe4c15b81470fbe 0x1eac0cf87350eea 0x2e60bb87d301b2) (w 0x13845588aab1391 0x48438a813b0a9a 0x196c32e851d07f6 0x36618487cb0f56)) (q (w 0x29440388a0101d1 0x2e43ec877501b2 0x122c6278c8b18ee 0x21ec39a86450982) (w 0x3644ca87d481b3 0x486226854281bf 0x3643ea851901bd 0x21d43ec40d98c12)))) (q (q (q (w 0x3643ef83090172 0x21d417f832881b3 0x17f429580df949e 0x51e32280b90fb2) (w 0x26c431d850d18e9 0x1f642c481810582 0x2e42fe8a4f0c8a 0x1f54286892082ef)) (q (w 0x3643aa8609028e 0x51c25f8608828f 0x21d417f8176828f 0x1f6430481470722) (w 0x2b431341478172 0x2ac4251855914b6 0x1f5c3d58b891876 0x16b41e984f1003a))) (q (q (w 0x12f43be83d70b4e 0x1f6c3ba88991632 0x1f7c05c87d90f96 0x31dc25f8645028e) (w 0x1eaa00ecc750916 0x1f3c3e587db1186 0x1f5a00ec609003a 0x6041928a35112e)) (q (w 0xe4400e88eb0576 0x12fc316863b0c6e 0x3643aa877518ea 0x182432281470fbe) (w 0x763ea80b90fb2 0x313c0988c8b1769 0x1f7c06c8755003a 0x763048645028e))))))) (q (q (q (q (q (q (w 0x143429589210fa9 0x3643aa8609003a 0x151200ec7d10e6a 0x2bbc29f40ad8426) (w 0x13e45be40d989ea 0x14645ad87d0828f 0x1341dd81ac82ef 0x18cc15b8a2f098e)) (q (w 0x13619081170c8a 0x84e135847f1435 0x3643288b930bed 0x5dc15487cb0db2) (w 0xb0627c85130a7e 0x17dc07b848f09a1 0x14fc3c786d90ca2 0x5dc15487cb0a82))) (q (q (w 0x31d21c9c7d109e2 0x26041c943bb8c66 0x1d5419082c10fa6 0x5de00e87c902ee) (w 0xf62160c6450c11 0x3ac4f7877d016e 0x2e445c81a301ce 0x1aa437c40b7803a)) (q (w 0x5dc05b87348727 0x2de64887d30582 0x193416d85c306f5 0x6cc13384ff0ca2) (w 0x5dc3ea86610172 0x2dc3e8801d0f92 0x1f7c06f87d8803b 0x143432280b9003a)))) (q (q (q (w 0x1f7c3ec89b10c12 0x24fa00ec0b9003a 0x2aaa05bcaf10d12 0x6244e485870c42) (w 0x2b741c883ad0fb2 0x1f2c530865b0cba 0x1f6205cc01d0f8e 0x195c1c883ad114e)) (q (w 0x37e00e87c715ba 0x14fc09386d908c1 0x1b6c06f80d912de 0x2a5405c83130d3e) (w 0x19340ff87db0f9e 0x1f1c3e884f10ca2 0x3dc26840b9803a 0x3644b780b70d12))) (q (q (w 0x194432681ff10e2 0x12a206fc4f10a0e 0x317c1b6817781fe 0x2dc160c4f10367) (w 0x2e428380df0a1e 0x12ac2fe87cb0fb6 0x19340ff87c710e2 0x1f54278801d0ca2)) (q (w 0x2e630487ab0fa2 0x122c3108b130b0d 0x61c02d8c8481bf 0x12a45ae836d06ea) (w 0x743e387cb0fb6 0x61c02d81f486f7 0x1f1c3e5868f0cde 0x9f416541f5803a))))) (q (q (q (q (w 0x7d42e783d3861a 0x3fc05f80c501ea 0x141c29f850f06f6 0x1f1c3e587db09e6) (w 0x1f4422c801d1736 0x2e43ef87d50f56 0x1f7c3e884591966 0x318a07ac7d50172)) (q (w 0x173432c83131776 0x196c4cd84f10c9a 0x1f6c07a87cf082a 0x18243e887c70f96) (w 0x2e43ef8b9b0fae 0x70205cc01d0faa 0x90a07ac0230052 0x6240ac41f58b9a))) (q (q (w 0x90e27c870e82b3 0x1a1c07bc0f70d85 0x197429f84290626 0x150406c885f0cb2) (w 0x19340ff87cb0fb6 0x743e38c1509e2 0x317c206817686f7 0x7fc3e587db1816)) (q (w 0x1f1c60a84f10c9a 0xdec28b850f003a 0x46c5fa873482ef 0x99c30c844b0a8a) (w 0xdee05c87d50f92 0x17f44be84150fad 0x8dc1dc871487b3 0xcbc333861709ae)))) (q (q (q (w 0xf643ef85ad06f6 0x196c2f0864d0b86 0x13c464887d302ee 0xdee3ea80b90fa2) (w 0x12ac3e587db016d 0x7fc43885070fa2 0x743e386510c9a 0xdec3e785fd0582)) (q (w 0x2de3ea86510fa2 0x15742cf8bd71049 0x27842f583490c82 0x178405b87df149e) (w 0x1f2c328864d0cb6 0xdec3e785070172 0x743e387d514c2 0x2dc0bb87d4816f))) (q (q (w 0x1f543e884f30fa2 0x302c2de864e816f 0xc4c21980d90692 0x116432e8b93061a) (w 0x1f3c3e587db0fbe 0x2e600e87c70a26 0x1f4a037c2ad00dd 0x11343ea80b70486)) (q (w 0x36461e806f11ee 0x1f6c32e8b930626 0x1f1c28987cf0f96 0x1f4c05c85fd003a) (w 0x1be3ea837b016e 0x1f2417689a10fa1 0x1c0c1078b60816f 0x5de5c38b848173)))))) (q (q (q (q (q (w 0x2b220d7c049035d 0x1143e982438a56 0x143400e87c70fa2 0xcbc45c8661008e) (w 0x1cd40378539016e 0x14746018984808f 0x197417182f50a46 0x1f7c3e587db0ca2)) (q (w 0x1f1c18a84ff008e 0x7e435540b7803a 0x90a156c6030c0e 0x743e384bf0a1a) (w 0x24e2121c60900de 0x4c407142c185da 0x2ec1e680550e6a 0x14941d08b710bfe))) (q (q (w 0x14e43e587db020e 0x11c3ef85e900de 0x1f4418e84ab0cba 0x1d521bdc2430722) (w 0x1f443e7837b016e 0x2de1218609075a 0x123c36180fb0ca1 0x1f6c2e683490d96)) (q (w 0x1f7c2f485eb0f96 0xc343e889a5008e 0x743e380b70cae 0x1dd40888734816f) (w 0x182418a875500de 0x2dc00e87c70cb6 0xefc2038734816f 0x1eac21a806f0eea)))) (q (q (q (w 0x1f4c18a8755114e 0x90c1c8865b1352 0x11c05b87d9149e 0x24ea07dc01d0f8e) (w 0xf44388837b989e 0x3ec3e783d708e2 0x1f5c32d89a90fa6 0x743e38775150a)) (q (w 0x90c1c887df00de 0x11c05b8a4f0fb2 0xee605f8c5c81f7 0x19344e781ff018a) (w 0x266c3e587db0ca2 0x1f442c4818d031e 0x293c12183910b06 0x1f1c02380b70fb2))) (q (q (w 0x143407d8ba5003a 0xc543aa81371362 0x196c2d987c900de 0x1f7c05b87d9149e) (w 0x7600e87c7008e 0x2d6a023c441009d 0x1c12027c761128e 0x302a037c0e70196)) (q (w 0x197432c82ef0852 0x12a424784051042 0x13cc29f80c71252 0x2acc5a9806e816f) (w 0x1d04390876100df 0x150408d8127023e 0x1ba07dc84509e6 0x10dc044406f825e))))) (q (q (q (q (w 0x29404e84190906 0x28c2044c08500c6 0x20a426483b10b3a 0x178c5b683491092) (w 0x204442585e90bd6 0x2dca0c6c03b106e 0x3aa0c7c72108ba 0x634303818f1856)) (q (w 0x20444258c23108e 0x33438280bb065e 0x8dc09e85390196 0x63e41b84ff0c9a) (w 0x14345b6898b1051 0x1d843f482bf0a46 0x212c3c889070d22 0x1c1401d88370176))) (q (q (w 0x90e09e80cb019a 0x90c54a818f109d 0x256a0c7c83709fe 0x1934328818d05b6) (w 0x20444258c23108e 0x2a5441b84ff027a 0x33438280bb031e 0x63641b84ff0196)) (q (w 0x6360c68243109d 0xcbc45e84f91729 0x63e3c8821d04ba 0x46c0978b4f1179) (w 0x9542ef4243865e 0x20da12ac2f904ce 0x9542d488471852 0x27c411888dd1052)))) (q (q (q (w 0x63c419824306aa 0x13a0c7c2670f22 0x16b446b8ae3130e 0x1e44271882900fa) (w 0x211441b84f104ce 0x7520c7c18f0cc2 0x165c0b885a9185e 0x63e133818f108e)) (q (w 0x12a43c789230ce9 0x2a6436586870d4e 0x42c0be8acb11fa 0x148c1fd80d101ae) (w 0x5f6184865d0a3a 0x9f410d8aab0d0d 0x5f415882b50c4a 0x147429183fb0cb6))) (q (q (w 0x17020bec3090cba 0x2a2462a854303ee 0x22bc1a98a9b14c2 0x48e18481230676) (w 0x720fbc18314bd 0x2eac00e42439066 0xbbe205894e84ab 0xd4e2ae859b0d71)) (q (w 0x5de32083ad02ed 0x10bc343856715e1 0x2d721e8c65d0cb6 0x14cc37f43d78a0e) (w 0x10162e2892a87b3 0x216212dc27f04b5 0xc4c59944079322 0x105617086508817)))))))) (q (q (q (q (q (q (q (w 0x1bfa20cc0451085 0x10a65e683ad090a 0x213a220c18b1085 0x2edc37f44198832) (w 0x4f4222cb3d15b2 0x20d4220874d003a 0x121609784448907 0x110400e88350e9a)) (q (w 0x13260658b968883 0x216422088710ed9 0x2f6437f44418906 0x120e5db8bf513de) (w 0x1d3409784198832 0x20d4203876d0fea 0x1241ee44078882 0x4f420c43dd80a2))) (q (q (w 0x11043fa84070e9a 0x2c8c6224407906a 0xc6c3228adb056e 0xbf416782ba8833) (w 0xc9e19382ba859f 0x1106330800d0831 0xb3e15d8283059d 0x13462d083ad164d)) (q (w 0xfbc1fc850914ed 0x14a422444d78bf6 0x138432644498752 0x112400785270a96) (w 0x135c30d85c30bb6 0xd0418d831f0116 0x2411a8327027e 0x343308ac30c8a)))) (q (q (q (w 0x186a045c47b09a2 0xc7c19f820d09ae 0x4fe23d86610636 0x135a19fc34717a1) (w 0x11ec30d82cf03c2 0x1102167c6610c8a 0xcfc1674341841a 0xd043228661027e)) (q (w 0x13440068645064e 0x22a167c66108f6 0x134400682cf027e 0x268c41b408b88f6) (w 0xb3e0d2873e827f 0x1cc5ef83bd04e1 0xb3c1c283ef0012 0x134c2aa42718116))) (q (q (w 0x285c16743278aa6 0x4f4167433f8cc2 0xd0428485548683 0xcfe23d8661067e) (w 0x22e203808b04e2 0x9c657d804513b5 0x101a1a0c049056d 0xc9c200433f867e)) (q (w 0x19141bd89b6864f 0x313c2628014868f 0xd1c524437b8c8a 0xcfc46d837b0552) (w 0x16844ff433f8116 0x176c2d08a9c86f7 0x10640f082630e96 0x236c1f7847b0cc2))))) (q (q (q (q (w 0x2124022883c870b 0x21b42fd861c877b 0xfbc33082670556 0xb3c29b898a8557) (w 0x6b21f9c3f307de 0xadc1f8826313f2 0x19845db88c506aa 0xb3c09b83210556)) (q (w 0xcfc1c281ed07e6 0x1cf4045c4070116 0xbbc2478af083db 0x7fc0ae84a30952) (w 0xaae32686511286 0x151c23b858b1685 0x2394131820d0936 0x3ac62784191492))) (q (q (w 0x68c4f2823513de 0x20a432281ed027a 0x22c3c48827008a 0x7b615484070cc2) (w 0x1d72106c0451051 0x2b6c53782ff1306 0x83610689a3003a 0x36453181090d85)) (q (w 0x146432e86df0a82 0x8d6278864d03fe 0x209c0f6820d1055 0x193c0fe8296841b) (w 0x14441f6426385e2 0x118436e85d4867f 0xc5c34343858812 0x29bc39643f3861e)))) (q (q (q (w 0x106628c85130e82 0x2e4c32680d914c5 0x13e432882f505c6 0x47c4b7873e8883) (w 0x11043a08a6f0e5a 0x10665ba801d0832 0x2e5c224cbcd0359 0xe3a230cbfb1492)) (q (w 0x118444c83dd09aa 0xaf451088db0552 0x2a3a262c2830c8a 0x119c26c417382e6) (w 0xaa423084c5075e 0x191415e8a2111b6 0x22645c644618506 0x2fcc2a0850d18ee))) (q (q (w 0x11f40b9846109e2 0x28841538c451066 0x191453788db11ce 0x197436b865088c3) (w 0x2fcc269c26b098b 0x251c27c85410236 0x135e00e841908c2 0x7fc36c81270709)) (q (w 0x26fc326853f0abe 0x131416d82671262 0xa9c31484070ca2 0x7419082b7029e) (w 0x135c27c812f0a82 0x7b410684070832 0x144c0c7855a870b 0x118426b83850a1a)))))) (q (q (q (q (q (w 0x7b4106801d0832 0x16b44394385880e 0x11262248a488833 0x1354233838f07b9) (w 0x11241d7889909b2 0x11f441981730832 0x2b6c5b18a21188a 0x22b4422864514de)) (q (w 0xe143a187950552 0x7410681ed080e 0x1a7c35a831882e7 0x268c41c420d8cba) (w 0xf764d187fa870b 0x1f9a1c4c389001d 0xbac35444199346 0x14ac47f854c88c3))) (q (q (w 0x14464d187b689af 0xf6460281a71195 0xf9e23d83e68a53 0x2bd21fac04307e9) (w 0x1041ae454385b2 0xd7613b82b1055e 0x25f4324849d0ad9 0x96c15a454b8b8a)) (q (w 0x2e22a9cb750562 0x1c8a05cc57b0bc2 0xbc45634555954e 0x160e148855b96ea) (w 0x156e06080c90ab5 0x30522c3ca03144d 0x162e2788a5905b6 0x27b22c6ca3d164d)))) (q (q (q (w 0x259c57545bd85da 0xf822e0c47108ca 0x1eba1d8c3b11406 0xbb43fe460985da) (w 0x6400a8a1e8c2f 0x7442ab8a568c37 0x270a30ec1a11902 0x279c32489f505b6)) (q (w 0x223c4be464986e6 0x2ffc395466793ce 0x1aae2f483488d1f 0x2ad235ac5170a7d) (w 0x11c430d46b9826e 0x9dc2c182b288e3 0xbc4047864e8b07 0x19440808292811f))) (q (q (w 0x186e176827711be 0x2432260c49b0981 0x14bc07846d78a4e 0x4f439940f18932) (w 0x1ee402287b68db7 0x1d4c18a8c928dbb 0x1b74330847b1586 0x17f41df808b0f5a)) (q (w 0x8d4328408b8db6 0x13e43dd423589e2 0x1eec28c898f0116 0xea454946db8116) (w 0x1bee02287b88dbf 0x42436c86c30d0d 0x14fc06c81ff062e 0x193432e86510a82))))) (q (q (q (q (w 0x42628c8a8909e2 0x2cf45db8ad90dd5 0x1d4c5a5801d025e 0x1ccc04587bb0db6) (w 0x197460585f68117 0x1ad636c86b48bef 0x2912361c8750f7d 0x266c5dd851f0626)) (q (w 0x311c32c865b0db7 0x1c461d48bd28e1f 0x193238ac9b50b19 0x13c418e8c1515e6) (w 0x48a395c5170a1e 0xe640c841238a32 0x1cd618a8a7c8323 0x2d323a5c6090ca1))) (q (q (w 0xa1c00e4755825a 0x23e312808e850f 0x1dd62f58a990c0d 0xf3a350c59f0d41) (w 0x12da22ac2ef08aa 0x85c32f81eb015e 0x8141e283c70cde 0x159c3ba85cf1776)) (q (w 0x10cc0ed85eb1532 0x76e5ba805d00b6 0x112c286854d10a9 0x1c9c55e84cd0272) (w 0x1d241f488051516 0x2912102c05f0bfa 0x193427082050a02 0x2dd421981db0692)))) (q (q (q (w 0x238c2e2814883b7 0x1adc05783190c4e 0x77c33a80d301aa 0xf140fa86a70d46) (w 0x19744d88497096a 0xfac249851b0966 0x2dd402e805b03b6 0x641b284be81ab)) (q (w 0x8820edc015001e 0x5ac00e41df8432 0x81614f801c82d7 0x7210cc2a30039) (w 0xa8400e4221854e 0xa8617b801c853f 0x72151c2f90039 0xa7400e42a5854a))) (q (q (w 0x33e14680ce853b 0x72065c0cb0039 0x18fc00e40cd819a 0xa6e14d801c854f) (w 0x720b7c16f0039 0xa3417e42838506 0xa6614c801c85ef 0x72142c2850039)) (q (w 0x5d400e417182e2 0x5e60bc801c82eb 0x720bdc28d02f5 0x254c00e42f991ae) (w 0xae015801c85fb 0x7218cc9690039 0x288400e43c59216 0xfa6502801c878f))))))) (q (q (q (q (q (w 0x720f4c28d03d1 0x2e3c00e43eb94b2 0x12de407801c896b 0x72266cadb0039) (w 0x21c00e463f94de 0x197e59e801c810f 0x7235bcb7f0039 0x2fec00e472794d2)) (q (w 0x1e265f8801c8efb 0x722cbc5970039 0x2c5400e479595b2 0x1eae638801c8f4f) (w 0x723cdc79b0039 0x138c00e47c7938e 0x1f26512801c89c7 0x723e5c8690039))) (q (q (w 0x292c00e41dd83ba 0x1a46348801c8f9f 0x723e8c89f0039 0x20c00e45e78bce) (w 0x1f4e43c801c8107 0x723eac87d0039 0x241c00e45af8b5e 0x11f623e801c8faf)) (q (w 0x72146c28d0bb9 0x2a8400e400b8016 0x1f665b1801c8bbb 0x723edcb0d0039) (w 0x2d4400e47df951e 0x203e614801c9017 0x72222c4450039 0x3ec00e418d831a)))) (q (q (q (w 0x1216242801c81f7 0x72419cc250039 0x1bc00e418f831e 0x1326264801c80df) (w 0x721a9c3530039 0x162c00e47a18f42 0x1926324801c8b17 0xb4a00ec6a10039)) (q (w 0x15bc2b982a702aa 0x3ac034883285a7 0x3b41f146a181ce 0x4f423d8661114a) (w 0xe840a2854281db 0xfca0a2c5c518fa 0x1ada1d0c5230a3a 0x20a43248847143a))) (q (q (w 0x63c427818d1326 0xf421f9c83716ca 0x1b840a2454396e2 0xfcc13b828c8d6f) (w 0x10bc292428d8fd2 0x21a632d865d07e7 0x20da146c28d0e81 0x1e9c414486d89fe)) (q (w 0x212c57887411316 0x143432881ff1022 0x1934427865b085e 0x20dc32e851d10da) (w 0x2540db809290e7 0xac4157810f0216 0x1e3c55584110c4a 0xa343dc87e910e6))))) (q (q (q (q (w 0x178419987210cba 0x19342e1884f0cb6 0x1d82049c83710da 0x2d943c8809311aa) (w 0x1984436865105b6 0x156c1554093909e 0x197421780931222 0x1fa4408884b0cb6)) (q (w 0x21b4328828d0f72 0x213c3308a11106e 0x21b432882db16ca 0x70402a83c28127) (w 0x1ca414e823702aa 0xb6c29c8741031a 0x1d8417f828d0f72 0x1fa44368651062a))) (q (q (w 0x24401e82b2812b 0x1e92087c2770ab6 0x8c1bf849100b6 0x43c25484a31146) (w 0x7bc1e640238ca2 0x128c1bf86890db2 0x43e0ad828f0952 0x6de451855b0379)) (q (w 0x1af404a8023021e 0xc4c18686730d46 0x1fa4408884b062a 0xa343dc865103fe) (w 0x193404985cb12fa 0x150a011c83710da 0x7fc48882e10ab6 0x9d414f40958cba)))) (w 0x123c5b886270176 0x212c35483d10daa 0x19740ff82db1022 0x87c847054e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,10847144930335655264275),(2,1182075622925584638699248678375628351238979588),(3,1805979735667294212),(5,127008962437172),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(14,8523427196332261318708),(17,8301998709604642111551),(21,103363288014900),(23,73753182891143741054197893),(24,1040433780048076967),(25,13423386765),(26,896314743211597958),(27,1966243),(34,712789),(35,126457260597391),(38,569519521387264316108528943263),(39,963857188186144853),(44,508946894765039623),(48,74357793388417197140197542),(50,87971199066247),(55,64684652508751575856627764),(65,7416455896730893287476),(67,9445602206650351206416),(68,4868332962466785707419261436305543),(69,1085478024068268072),(71,5570469933),(72,14647097636781151133702),(73,8301998709604642324566),(74,148380726276924753349218683477657307750441),(75,7674750867053080682629),(76,33853834118356693554806844),(79,212945636062480596847296561156),(83,60453559790618005377974404),(84,4362567727),(86,240188176235980160128348815392),(91,32040113311523071429369909),(92,334876401347877432961891086872257755562028),(101,84122639949876),(102,84122639835188),(103,81923415244853),(105,14647138180724011819012),(106,4169356013962006962185),(108,6510329933),(110,391843407506776071),(111,9076798001586788524070),(118,72846082571946966780158088),(119,279256166205636639),(120,9224362949183750496415),(121,35738289045525),(122,37936372719621),(123,423388398456643617),(125,8265105167024954974260),(130,51131653275669),(132,477434892520013855),(135,2386328116304439605483813668004723748141170734),(136,8523409190178344132761),(137,119989577323913041765015622),(144,436900846203641888),(145,477434891244937247),(153,4362469407),(154,1319612968828518444),(159,14362001461),(161,973052911028473371045294260274),(162,34156065568767197319807029),(163,6510272543),(164,218259904036963),(165,8892371081156141301896),(168,16510279843),(169,12886147133),(172,463926290647719977),(177,55528894382085),(178,10773132750418941878293),(179,10773348923201055662084),(180,10773389486384832880644),(181,95119098552372),(183,92919806599220),(184,125905424130100),(185,869295340913229876),(186,125905692565556),(187,8781695141207789461705),(188,125905155432500),(189,774711505958502453),(190,32039670495079264797777951),(191,328789163828887569),(197,5704704053),(198,68009973429065289487269940),(199,72845676707532602547552308),(200,88859848194340627136561192),(201,10847144907794660253702),(202,855784537266094088),(204,6494042136800291659911),(209,968374535937269895),(210,14362542165),(212,819750800968704134),(213,53332018733109),(214,1035923583082487942),(215,1035927981531652233),(217,3579082728199783260221),(219,262468980252917933260457410568),(225,869299194304921649),(227,1035941177416278183),(228,1744450652739608897727085804568580),(237,8191336271657133768866),(238,7121226928957875716148),(239,33247747683392912806502438),(241,1335399),(242,720660062952104071),(243,463924641380319239),(244,12685008949),(245,252569994480491213132006965298),(246,1013416031312281672),(247,647239),(248,102266259734690),(249,1783520567308533806),(250,62127776047145),(251,247725470450524196),(256,9445818460808271995045),(257,105016045478050),(258,1098981675118133300),(259,9445746381770133381279),(262,262471700446706041967331344414),(264,3959857188),(265,72845197092181738700021895),(266,459403450238091317),(267,56629546967087),(268,1098976176620339252),(270,9445818439364976648352),(272,135252682399796),(275,8560329707621518287023),(282,53332018741279),(288,14610298719827592028177),(289,869298643609600052),(290,62126769553453),(291,35738154770449),(296,277330607474187983474303238160),(297,277330607695589446404865884176),(298,1031430430090666036),(300,869296994543485073),(301,262463237633895815541051154436),(302,77378373745318368619258009),(305,3557138452),(310,279808000370424893023302664236),(311,454896551270432809),(312,119861130412236),(313,454910297112125460),(320,1013420427748515985),(321,12282388532),(322,12550823988),(323,12013690932),(326,8301998709604642791510),(332,98417364869172),(333,134701248585780),(334,103365100077108),(335,1098981675118002228),(336,106115557187636),(337,106115557072948),(338,9002857882567748780084),(339,16443547700),(342,2292184664060767528668248936874000),(347,12752183462),(348,6107603004),(351,6308683807),(352,7583834167),(359,1753240),(360,119859452272786),(361,8707908163813707907122),(363,9076897086833086054555),(364,7583735853),(372,35737148137504),(375,630853),(379,103916332482613),(380,8560158540048412770356),(381,9003096605238333579460),(382,1098981675453677620),(385,292764215100563473),(396,1098976177224319028),(397,869299743725289634),(398,5167980614),(402,860288145685758111),(403,77379554427031422361690272),(404,74357129229046807056466023),(405,74356280534697629862477956),(406,860291444891828382),(410,112163609419913),(415,1010191112170186327141122588703),(416,104465886683271),(419,68010010372119423368839315),(420,34156176199688194714189870),(421,6778486829),(425,1085494519158644788),(428,80273342496835),(429,262473514794756239832910438404),(430,25995041347460474903707669),(431,6107619350),(432,216060880781411),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(439,55531042086985),(440,4095641102958794825772),(443,18112881593412004965148078415009923116),(444,12818587679),(445,1085494517279514710),(448,11953940565911115702276),(450,15033172021),(452,1031444175261311109),(453,112163609419908),(454,125357748953220),(455,125358017388676),(457,18611342124020509706495488460495110188),(464,32040039443471537736613919),(465,80273342496855),(466,12027736546106405347334),(467,98531217821736868141146180),(469,9076883578784056991945),(472,74357498236005667703390343),(474,74357461319989074437668999),(476,2150145887743171632728846702264324),(477,122060220645559),(478,15436791910),(480,74357830281905344559308966),(482,9076897068139576197172),(483,135252212572212),(488,2211045120312826823437385816555564),(489,32989308706842),(491,32040113302515872644104198),(492,8855477605106101403780),(494,12885426229),(495,72846340826363998915141768),(499,633898146455049152787792527496),(500,124807187562548),(501,6936430685860395515956),(502,15053020595190753755202),(504,923326993851793540),(505,2251609938311388875172779078991902),(506,25692293347692855668432917),(507,932334193106534532),(509,4362584109),(510,986377388634980484),(511,727939572700690847966047551493),(512,119860593524899),(514,508962287793905705),(515,131954348261448),(517,56628540227631),(522,6174498869),(523,8560320689428623818916),(524,12214255669),(525,114912321380484),(528,508960090381090833),(532,594281042256102087718092349572),(533,2150170653798176453410861072367660),(534,53331616145476),(536,4058707082415199346758),(537,62128246087753),(541,463901001746030623),(542,9076807008793224528027),(544,53332622893122),(546,1080974422226182196),(547,8855301951524279926928),(548,4361215769275373875454511189884982),(553,436895898267099168),(554,62127574949896),(560,15089914069593136513070),(561,2271892347914856037619194541916176),(564,8043721778971679006760),(565,135252682432695),(567,8855513641600037798089),(568,8855450585157538005193),(574,8449478085502699847732),(577,8855405539813670256793),(578,8855342485019229888564),(579,1002757728983297929059017834500),(582,53332153114692),(586,6308749359),(587,770095),(591,1008885487811174433),(602,1031417233333706804),(603,73752887513523093794529332),(604,869287647755051080),(605,8892371100951109099721),(606,7785431311701242953865),(607,14899929286),(608,135254830145683),(610,869291495843938396),(612,905316444102877236),(614,118210252169268),(615,4362526768),(616,8892371093253386739845),(617,8892199926226748162140),(618,123160269267102),(619,609134509523296172465135427717),(620,9076807008792956420254),(621,1085494519158989007),(622,436900847076106257),(623,83572548182049),(625,454916894383218740),(627,123314344747336098625716290),(631,14362869824),(635,53331481927712),(641,807167736395659413863899660294),(642,1835229),(643,53332488609865),(645,7583834157),(648,11274723368),(658,2150173131189928875084353894891550),(660,72544072541014339292790897),(662,1013423726283399303),(665,127008023134343),(666,2292182176090692842454464659079174),(669,463926290647785513),(675,118209782268051),(676,532511),(677,508962288934920245),(681,32038821863774984626946052),(682,8264789916149141192745),(685,262468980252917933260457435157),(691,7583809583),(693,73753035317191153793925269),(694,3984951630218375274549),(697,1062977070777794724),(699,4949502223727066353872110811947025),(700,144296340263207871467024375518977994047492),(705,262459913014059858620387049476),(707,74357498236005668173193351),(709,454916894383177780),(710,8560302679977648242821),(713,463918594737496105),(715,1031417233669251124),(727,4665449443192504893208307923222580),(729,7382507575),(732,7181492262),(733,106113677393950),(734,62126769553449),(735,454914145604149284),(736,68010121084113462272213138),(743,8032114009534794968867087099314217),(746,13429734148748914294828),(750,596759038729724023150615117876),(751,77380144857964065150337196),(754,29140413947945),(755,9113736533433572950068),(760,13503521126143398363182),(761,1245249),(763,2150168177918171692144604450488350),(764,131957436039342),(765,131407076245678),(772,105564391055400),(775,633898146713231507827038060704),(779,117660629778493),(781,4362526773),(782,574474001627360327196016943172),(793,14161526967),(799,968380035038961716),(804,508962288934920244),(809,4161134631),(810,86867257753655),(815,905311496300437556),(819,4169441597749432172590),(820,6913007695),(821,53332153114644),(822,40878710372610799177322887009579483304),(823,1787965337157812228),(824,1810485),(825,1751958533056086060),(826,1823994134176776196),(827,490917101146767368),(828,1842008532686258180),(829,963850593599782997),(830,968380035039117471),(831,3186967),(832,3689691127350883926025),(833,3252503),(835,262470492037476332793191841836),(836,17614015441850944126937938658496708638),(838,3219749),(839,8855337954478413062225),(840,72846082535909921343668276),(841,123705729687700),(842,1085493418036633764),(844,3252519),(846,7248289851),(847,1769972931565568044),(848,7896111775043988144180),(849,1783483730447679532),(850,1035927981732978822),(851,1819512527466643500),(852,1842030525603495980),(853,34156250072239479542202414),(855,869291495843962974),(856,14499618272979467206722),(857,14942340130748496445506),(858,6510313551),(859,4169441597749901934645),(860,9445746393866707673247),(861,7181320242),(863,12885590077),(864,3318085),(865,1035920280855756840),(866,127558852468911),(868,3252551),(869,262471398990104467996261335084),(871,14942268070955837972498),(872,14647120165776485146642),(873,14610298737421724516418),(874,224307217989731),(875,68010305569566948811145256),(876,663631),(877,2292184664061321048099994796023863),(878,14362673192),(879,118211393167519),(880,6778691661),(881,118210789040294),(882,6510313503),(883,968330549096013865),(884,80273342496875),(885,756685010740740136),(886,1026900988382969956),(887,900800198816596040),(888,80273342496852),(889,864771401797632064),(892,8275500448898905409603325349347372),(893,117659019157544),(895,131951194325124),(896,277331515939669825596911108140),(897,33854018585804027250196524),(898,963850593599782998),(899,819735405523927094),(900,1035908187637710950),(903,4169459614897324703799),(904,7933032307332046069895),(906,70126220946838673094656133),(909,83572682702980),(910,247613398103503846055725809668),(915,968358592548855860),(917,2271892349124040174705098522935362),(919,1153045214430617760),(922,1108003719926439967),(925,1008886589873487968),(933,105564391309352),(935,8781695141208258961583),(936,486444291267928137),(938,716156463324733573),(941,711649014467035166),(949,2292187138127531165985949140172804),(951,53331481591825),(953,6778527789),(954,7583957039),(955,135254628819103),(957,6107603012),(958,689132665597231156),(959,9445818456959444263057),(960,34156176199688195116933124),(961,1573027),(962,31132644057447569260118047),(963,262473513614020486333089488900),(964,1031424930988851252),(965,55531042119757),(967,5704917069),(969,8560316181430479790216),(970,87971199082548),(971,454893802491289620),(972,1884323),(973,135802303840308),(974,508942496181952553),(975,900803498021822473),(976,6936430685860395556916),(977,9445746385070077509764),(978,2150098843603716500108249126813702),(979,454914145604149300),(980,860288146155643045),(981,73751411710938005415968820),(985,8301791526421677801502),(993,262474118076966323544475885574),(995,1031424930250530868),(996,127006345191476),(997,69218419633342799179481140),(998,454900949786730537),(999,1031427681043161140),(1000,135802303709236),(1001,8560320698774203703348),(1002,9002880400566489784372),(1003,72846082535898376337350708),(1004,118209782267956),(1005,70126147015721899064049716),(1006,8892371098751414640836),(1007,846766900167876660),(1009,8892371098750474723463),(1017,14905446623357811671084),(1019,2150098844208105591415719610859524),(1027,8560329705974398378119),(1029,74356280534688833165500468),(1031,55531042054196),(1033,18445188631978360631351094354817597470),(1034,117657543164036),(1036,69822882403525879189782660),(1037,1076480171736342663),(1038,1107991623487602860),(1039,30240126918697),(1040,32989040254996),(1041,16106971203),(1042,33539064520742),(1049,7895895596213285339188),(1056,22542538678277),(1062,26391030702085),(1067,1245271),(1071,6308716599),(1073,1013398437112299536),(1076,262472305868972654000351985694),(1077,4362526751),(1078,14362058838),(1079,51682885672982),(1080,6510010399),(1082,7584145470),(1083,34088551882774),(1087,123705729687688),(1088,106113543643272),(1089,60480052568134),(1090,56631426015279),(1091,869283249036984350),(1092,689125516221349918),(1093,508967238280945737),(1094,1040457422434017446),(1096,127008023134409),(1097,495452588020785190),(1098,1108009217821393055),(1100,122060220735623),(1101,6308765751),(1102,1040437629076996258),(1104,869296994543542434),(1105,30240126828564),(1106,9445818456959310438560),(1107,495452588557656105),(1108,7933005284632488460420),(1109,104465886945415),(1110,15033172055),(1111,35738154696735),(1112,1044947826982305928),(1113,8892375591354986168456),(1114,73753330465034202215948305),(1115,9076883578784258318534),(1117,725163659089313856),(1119,8892375584755768656008),(1120,135254360244403),(1123,8449622213886123122823),(1124,123709488152735),(1126,7010483411371183726734),(1127,869282149525782664),(1128,35738154827793),(1129,72846562326919316090921136),(1132,118209782366374),(1133,14429905059),(1136,1548385),(1139,110513871855761),(1140,1810492),(1142,35737819299878),(1143,869298093920936096),(1144,74357940935341591244529842),(1145,53332153090118),(1146,88859811125191751070040070),(1147,2271904730338006202848682145497134),(1148,55531444805705),(1150,35737349390367),(1152,56628540219439),(1153,32039670540121858879045636),(1154,9003096605238333579428),(1156,32989040255012),(1158,981897982156013608),(1159,56630956449865),(1160,34088551882790),(1161,32040297805993102333558828),(1162,72846340956972236466946222),(1163,486444291267928132),(1164,2292182181833754658491396832526342),(1165,753729),(1166,77379554359460933129224351),(1167,436900846203306001),(1168,53332622876737),(1170,77378373745326065200660625),(1171,4169401049959085973511),(1172,53332018872373),(1174,8412616123095850721344),(1175,1080989267109191734),(1177,35737685082132),(1178,4132548110150963568702),(1179,6510329921),(1180,62126769537079),(1181,8043748802220925706402),(1182,884789),(1183,454914145604223049),(1184,1153027620096827559),(1185,414377898519330836),(1186,454910296508121096),(1189,454889953395261445),(1190,8412616117598292582454),(1192,81919790981188),(1194,7382507579),(1195,53881573171255),(1196,7181353014),(1198,604184865318429932429323214981),(1199,1026930671908069381),(1200,1941596),(1201,7896071254737473208368),(1202,508960089106333764),(1205,53332622876752),(1206,900799097895395409),(1207,53332622876704),(1208,53332018872340),(1209,53332153114694),(1210,122602056810528),(1211,6241869886),(1212,1080950779504222263),(1213,53332488675360),(1214,7584129116),(1215,7584129121),(1217,6510067743),(1219,58337607564905675761115289),(1220,46733271146546),(1221,8892344075503443386521),(1222,10268868641),(1227,12886450351),(1228,8302025743298779676831),(1229,7382458423),(1230,8302025743298712887456),(1231,5839003679),(1232,696380),(1233,696373),(1234,884821),(1235,113260906135695),(1237,328789163828887559),(1238,5839167508),(1239,5704925204),(1240,7584145502),(1241,32038969437732522441342982),(1242,1040455223679312073),(1243,118210789040275),(1244,454910296507842580),(1245,1071983720276877513),(1246,60480052568102),(1248,9003096602489420095689),(1250,7583948848),(1252,33551491928950896100589612),(1253,283753167957860360),(1254,119988322814690197361541124),(1255,54432000286740),(1256,4362510367),(1257,1153045214429700129),(1258,91819959591047),(1259,56631627382820),(1260,5838921759),(1263,2150098843603716459575852614696964),(1265,9445746393866908729503),(1266,9445818456958974943392),(1268,9076870067985173766183),(1269,1564766),(1270,508942496182009897),(1271,10738671749),(1273,7248535643),(1275,463922444504735766),(1277,936859236700323909),(1278,5838979103),(1281,9076843046387410083975),(1283,508946894630821896),(1284,8892375605650314944687),(1285,8892371099301170454694),(1286,8892371100950437871782),(1287,360328106927792145),(1289,40878649520431437027892218338399928488),(1290,127005875388551),(1291,77380144799410121357140121),(1292,86867794649172),(1294,1548373),(1297,9445746397715870875808),(1300,824220861598588998),(1301,12281438247),(1302,71335183677949800816607364),(1305,508966136420106257),(1307,7248240693),(1308,3691421741),(1309,2048766033420227578026672261546020),(1311,1080973871933423697),(1312,8302025738900263403679),(1313,15235268791),(1314,279806488733480985624857493550),(1315,74357461319984126634999870),(1316,7932829615108083712054),(1318,8892393620597372223599),(1321,6778798125),(1322,6376087612),(1326,50583642497050),(1328,6510305342),(1330,32989308690452),(1333,105015575683230),(1334,887268506998317097),(1336,6510305312),(1337,53332421550112),(1338,35738289086495),(1340,1026918033095172228),(1341,1826878),(1343,463924642386993193),(1344,463926291654434857),(1345,33539064520726),(1347,8264789916149677891593),(1348,6308716575),(1350,515036255277526834930159779856),(1352,125351909556284),(1353,118211393142943),(1354,753723),(1355,7584055341),(1356,401455),(1359,2287643990610569142309),(1361,35737282355232),(1362,463909248888660009),(1364,876636),(1365,5704925261),(1366,6174416941),(1367,14905446627756126617644),(1368,6174548027),(1371,50583239565331),(1372,463924644064911433),(1373,59380540940356),(1374,876638),(1375,7674750867053080682641),(1376,68010010381126071458455705),(1377,9445746393866908999839),(1378,508963386433019926),(1381,4362559520),(1382,490947890223923237),(1383,108312969494662),(1384,454914694219014180),(1385,4169419075353718325269),(1387,53332488224799),(1391,1112515566226948150),(1392,135254830145715),(1393,1548380),(1394,62129319927895),(1395,14429184071),(1396,109408789782566),(1398,8302034753246813429905),(1400,2271899778577775274351287710793772),(1401,2271899778577775274351287710793789),(1403,1085487370991116421),(1404,819747495520755752),(1406,999917328870719671),(1407,463901000940683272),(1408,270357),(1409,14899929159),(1410,8560329699926614810760),(1411,794689),(1412,14942340134597927993410),(1413,14610298741271156064322),(1415,118209782268014),(1416,648571678293106761),(1419,118211594469559),(1421,127008492937417),(1422,8560316181430479683716),(1423,7584129077),(1424,609136625549358428175966994566),(1426,8892375589155761168519),(1427,1044949476249747589),(1428,8560316185279173566662),(1429,463901001410486308),(1430,1035914783298019358),(1431,1040453574143000708),(1432,2150158270771006118243477641109550),(1434,1040451924875853983),(1435,56631426162767),(1436,74357424422001727719497865),(1437,7248289845),(1439,72846340956972236735357093),(1440,70126220901798828529885329),(1442,8892375604549394137252),(1443,9076622340863711936647),(1444,756691605327175720),(1445,794677),(1449,87421443252359),(1450,153825244208539188248218461430575914139692),(1451,8302025738899525206175),(1452,6510157841),(1454,32039928803546089866297350),(1455,74357424376962982666821766),(1456,609138438975003871658447847592),(1458,1013427576855863382),(1459,9076811512392852299977),(1460,9076870067984436609190),(1461,454914145604149268),(1463,9445818456959444656288),(1464,52232909922324),(1466,67),(1467,696385),(1468,25841275027464),(1469,5704802357),(1472,4362584096),(1473,53881573138485),(1477,1810497),(1480,106113543643284),(1483,110512261243028),(1484,6510272559),(1486,123708011389076),(1487,905310946544746641),(1488,761195758468890769),(1489,6510272577),(1492,6510256193),(1494,62129789599789),(1496,35738289143825),(1497,3691421716),(1499,110511657263239),(1500,14965727263),(1501,7584202829),(1502,1008893184392749111),(1503,8892362091551219982469),(1506,35738154885168),(1507,131957301805245),(1509,508967236401635369),(1510,127008023060627),(1511,117658348167200),(1514,52232104517700),(1517,135254628819039),(1518,9445818439365110898848),(1522,12282282078),(1523,7584129089),(1524,68010305569533958764396599),(1526,118209782030471),(1529,86871083065377),(1531,8227959505888927055927),(1534,131957436039345),(1536,5829828726513952366625),(1537,7583998029),(1538,80273342496881),(1539,589329584920792348176835461254),(1540,981897982155816976),(1541,262470492037476332793527459884),(1542,1819512527936544812),(1544,62127574949958),(1545,15089819494550180372486),(1546,6510256188),(1547,119860593524888),(1548,9445602263833949544608),(1550,6510256159),(1551,2150170650171030010138756093460486),(1552,927845989125062799),(1553,62129521336386),(1555,14462751817976295047214),(1558,14966202471),(1559,7895967656007152246870),(1561,4362584095),(1562,9445746381771072995481),(1563,454917444139032612),(1564,4362567711),(1567,84023517582450822507380754),(1568,122060220457095),(1569,122060220211335),(1570,9076667379610174193826),(1571,7382720599),(1572,59927746158624),(1574,8560329707622524969126),(1575,135255031505111),(1576,262472003526792244406432153644),(1579,131956831281231),(1580,6510092319),(1581,252559716987521837668862312452),(1583,53332018831392),(1584,423386199231815687),(1585,262472608284849956900372332588),(1586,8855446084306689687696),(1587,64987363763653681385341023),(1589,508967237542551600),(1590,1008926177124515936),(1591,62129319714871),(1594,122060220809399),(1595,122060220588179),(1596,9445746396615688069273),(1597,1108009217821139103),(1598,7584186447),(1599,47834259382345),(1601,2292187139941325809354706210111532),(1610,963883583378350217),(1611,87971198328885),(1612,1826926),(1613,1957982),(1615,9076870068535266394247),(1619,999917322159054886),(1622,463904850171043881),(1624,463901001410486280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690088 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213405589030ed5 0x3d43c042ab8bd2 0xaac2548b711232 0x2a0c1638825030e) (w 0x18042f48095021e 0x196c32e856710ea 0x24c4be85cb0046 0x212c43686510c9a)) (q (w 0x1ee441b87e91022 0xc443534023851a 0x19d434280e10616 0x56c4514007800e) (w 0x2dc429240938192 0x6fc4f483cc812b 0xa7c0c6874081eb 0xa0c41b89a105b6))) (q (q (w 0x192442382a70046 0x20a2087c837027e 0x43c09f87410d42 0x268c348410f96ca) (w 0x2d94011810f109e 0x15ca011c791106e 0x43e2eb861f0826 0x24f20c6c5090e5d)) (q (w 0x2a64598428d8692 0x31f430289f3058a 0x2eec32c865b0c9e 0xb1e01188448557) (w 0x1182185c46508e1 0x25c214433385ba 0x26ac33a4097875a 0x4d40b4437f93be)))) (q (q (q (w 0x292209ac5c50b9a 0x198456141698f06 0x13b440943c388f6 0x1046328865b0cba) (w 0xbb420885010ca1 0xabc3118a7e8823 0x10a6605865a8827 0x193428781ff1392)) (q (w 0x11ac0f844618ca2 0x11ae23789ba88cb 0x11c631486350431 0x1a284c1270edd) (w 0x124415982af03ce 0x62420941e78c4a 0x61c06b82b28827 0x55e0ab86768a87))) (q (q (w 0x63221ac43513c5 0x16fa0c6c3ef07f2 0x1a221fcc37315a2 0x181625184a9081a) (w 0xb1a30fc40f0ba9 0xcbc30b463589e2 0x19de27089d28c93 0x1a1610d821f1221)) (q (w 0x213a350cb530e41 0x8dc12681d50b52 0xbfc4558962849b 0x1a8235ec32f066e) (w 0x192441986bd049a 0x1a862cb8c2f02e2 0x30bc1268ba10e41 0x9360b886a10b2e))))) (q (q (q (q (w 0x1e24324832f12c5 0x93612681710d42 0x9343b086491871 0x18c41980e6849b) (w 0x9343dc82470e42 0x21122cbc0eb0c92 0x165c096813b009e 0x9343dc82470e42)) (q (w 0x20ca027c8370c92 0x1ff409c80e700ca 0x2bcc3284065809e 0x151422f84570c9a) (w 0x13cc09385170a1e 0x2114408884b01f6 0x1c8401188370abe 0x13e02787fd00ca))) (q (q (w 0xad4021827f01c1 0x1a0c0c4841311da 0x19618286a30e06 0x84451b815d0c3d) (w 0x4dc3eb40e183b2 0x17640ba857281f7 0x91e23e82b6826f 0x1ef2126c5130881)) (q (w 0xfc33c44419846 0x2c2424a8a60807f 0x1bd437b8af10ce6 0x115e32585d50a0e) (w 0x153463b85c1038d 0x14ac15b889516ae 0x1d4c62781311192 0xbfc57c83090c8a)))) (q (q (q (w 0x1dc402287b90cba 0x24843dd41c78f6e 0x15ec39987b7038e 0x279423b86d6838f) (w 0x198409e8c790a9e 0x1f1436e873308bf 0x12560e387af1362 0x36416281ff08ad)) (q (w 0x197460a84f10c9a 0x12542cbc7bb08af 0x71c3d7808b0f6a 0x1ec43e089b10f8a) (w 0x19420e3c55f0f6e 0x193c2e684958d96 0x1ebc33086148b83 0x197432c83090bc2))) (q (q (w 0x1d4c48685d708ee 0x1143dc852b0a4e 0x135c04645278f6e 0x201c0988b2f022e) (w 0xc2457c87531412 0x1dc432e852705fe 0x136c320859b0aba 0x1143dc845f0f5e)) (q (w 0x1ccc0e387bf0f6e 0x157c3d887c10b2e 0x2362fe87b70f6a 0x2a26bc45912d5) (w 0x1eb2293c7b71346 0x71c3df85271136 0x27bc05a83d88b2f 0x1eb431980e70576)))))) (q (q (q (q (q (w 0x4443a940b58c82 0x197417f80b5057e 0x1eec2cb87af027a 0x1b74399877109ae) (w 0x1edc3da808d0f8a 0x26ea046c1c70f7e 0x1efc04686dd1936 0xe0c1a3408d838e)) (q (w 0x161c1ed86eb1642 0x26d425d830b0b1a 0x19042ce855d0ee2 0x26dc59040b5875a) (w 0x12220e3c6410022 0x10e457b802d082e 0xe1c59383e108d2 0xec440d8586868f))) (q (q (w 0x15740e383470dd6 0xeb44dd86410b3a 0x2cd45a441c7816a 0x71c05a87bb075a) (w 0x2be432d40b5811a 0x2a1a3c5e1038f 0x1edc1a383b18356 0x1ebc1d887b6868f)) (q (w 0xdac4b287c48763 0x19342e1856f0bba 0xe441d881ab054e 0x15743d783470b1e) (w 0x13c405a87b50c82 0x46c08b43478f6e 0x1eb4412868718be 0x83c3a783230456)))) (q (q (q (w 0x30540ff87b10f82 0x6043db84f10c9a 0x149c2ae859116c2 0x196c0d98c0a8647) (w 0x149c3d683230bc2 0x19343a98c1503fe 0xd1c28c850f0a2e 0x14343d887c109e2)) (q (w 0x2d43da8641011a 0x170c4d241b38f6e 0x15454643238f6e 0x1f141e483cb08ba) (w 0x6a450982230456 0xe442c88c9f0f6a 0x2b3c20d8c770b1e 0x15c41b580330072))) (q (q (w 0x23428683230ade 0x157464f858f016a 0x268c15340338c82 0xce3db80330073) (w 0x19b201cc0390f6d 0x88e32084db0766 0xbfc2fc8233022d 0x178432d83150ea6)) (q (w 0x1542111c2230f5a 0x17d433082430c1e 0xc543d787b30446 0x1dc432d81c705fe) (w 0x1eec05a808d0a1a 0xe401985e10366 0xce288800b0f5a 0x1f143d786091271))))) (q (q (q (q (w 0x149c3d680330b36 0x26bc05d829e8073 0x189413e85c105b6 0x1eb43d887c104ea) (w 0x166c3e285670a4e 0x1edc32d842f0066 0x50a0d9c2a7011a 0x1040c9869706c2)) (q (w 0x6ca0a1c2af0562 0x159c217814304ee 0x1ec43e08c030cb6 0x1f142bd808d0abe) (w 0x1eb43db80330b36 0x122c44a41438a4e 0x28e435181491706 0x93a0c9c7ad0f82))) (q (q (w 0xd241c889c500b2 0x1734245848f098e 0x5e43ef87328367 0x126c24c836705a2) (w 0x6cc313827505ae 0x1edc2ae87710076 0x64c153850d022a 0xc543a9832f0f66)) (q (w 0x2d43da803905fe 0x52434f86ad0c82 0x1ec415585cd0d46 0x166c3e2808d0cae) (w 0xc3418987c10066 0x157c29387ad0286 0x1dec60540398af6 0x9fc313411597aa)))) (q (q (q (w 0xdd433781938922 0x1a8c0a48039022a 0x1f0460182ab0b9a 0x1f142bd855f0f62) (w 0x2d43da80330b36 0xc4c04686570f6e 0x149c3d68143061a 0x45636383a68073)) (q (w 0x145c0d9c3491115 0xc3401c87bb0a1e 0x1eb40a186570626 0xcc2cd87c50a4e) (w 0x2343d880b50f6a 0x178c3d881b28067 0xe628785170f7e 0x11743898aed0e65))) (q (q (w 0x1ec41a440b58896 0x178c3d887c10556 0x2d628680b48287 0x1ecc1a641b3811a) (w 0x125416d83310f5e 0x181c301823703f2 0x147432d82ff0366 0x178c3d887c10286)) (q (w 0x1efc04680390f76 0xb4a01cc7b70066 0x188c2ab86030b86 0x2f5455c844f06d6) (w 0xefc04685b10072 0xcc3df85e30bfa 0x1ecc02687528073 0xc0418787ad0f5e))))))) (q (q (q (q (q (q (w 0x1361df86c3061a 0xb1416489890c7d 0x266c32d87af0f5a 0x14643a987b712aa) (w 0x178c286804d0f76 0x11643ba404d8f7e 0x50c05a87ba8287 0x234019804d0072)) (q (w 0x23402680390eea 0x191419440398066 0x13fc3a5404d95f2 0x1f14399845f016b) (w 0x114a0a1c7b70072 0x7fc5ae8af101fe 0x3054395864d073a 0x6ce287851709e2))) (q (q (w 0x2bc4380842f12a9 0x6cc0a187ba838f 0x1edc3d887c10072 0xcc3df808d0abe) (w 0x50e27f87b68073 0xbfc18983bb0f59 0x70e0e1860683f3 0x1ebc3d989990896)) (q (w 0x1343a987bb05fe 0xfb2026c2ff0a1a 0x2c24026851d0a46 0xb140fc86a70d52) (w 0x1f042f18bbb10ea 0x7fc16d850d0f62 0x1822026c64d0ca2 0x194402687c50116)))) (q (q (q (w 0xe43da808d0286 0x1edc37d80330f7e 0x1c0444287be8067 0x157c3e085fd05f6) (w 0x22145aa40398b86 0xc5444a8752809b 0x1efc320800b0f5a 0xf4401c87c5009a)) (q (w 0x1884247836b06da 0xb8c4d784a90916 0x1f04326865105ea 0xcc270855f0f62) (w 0x268c15380450f72 0x182201cc7b70f6a 0xe439980bb173a 0xe601984e10ca2))) (q (q (w 0x21da026c5ef0cb5 0xca020c9110082 0xe601c808d8a0a 0xa92046c5390119) (w 0x23a4019414392a2 0x268c22240338c12 0x1edc019808b027a 0x1ccc01c808d0f76)) (q (w 0xe635881148067 0x2512046c15513ad 0xf2208ac3cf084a 0x1eda0fcc1ef0db2) (w 0x1e9a045c08b016a 0x1ed405ac4ff1346 0x1edc01987bd0116 0x1ec401984408117))))) (q (q (q (q (w 0xce04587c50f82 0xa72045ca6b069d 0xdfc353422382de 0x10462d423396ea) (w 0xb1613a8204849f 0xb2618986531221 0x2eec4aa830718a1 0x142c2f188751362)) (q (w 0x1b4c231811285a3 0x17b428f84308227 0x308c3a642d38db2 0x1cfc26b873c85af) (w 0x1cc44d1847c8647 0x2d40f643298e7e 0xfe43e643318bfa 0xb5c198873e868f))) (q (q (w 0xb5e3a2874916ea 0xca416b8c1d0e85 0xb5e190872d0e7e 0x1ce20bbc5a102ed) (w 0x1042194c2d71236 0xce429e811d10ae 0x2dd432e832902a6 0xb5c39c82ff0e92)) (q (w 0x1d245ba893482a7 0xb5c17f81530e72 0x2c333874482a7 0x178c2f582150e8e) (w 0x54c32e865b085e 0x1ce417f874916ea 0x1f3c019415385ae 0xf2400f803e85af)))) (q (q (q (w 0xf4c002401f879e 0x208448480c301fa 0x9dc3288a390592 0xc43ed400585e6) (w 0x852018c59f04aa 0x28e4557403f860a 0xbe401843298626 0x13c43f340318b3e)) (q (w 0x1f9c02287e885f3 0x3c1c48b448663 0x1f9c15f875e869f 0xdfe027874086c3) (w 0x28ea1c4c51709b9 0x49c0dc8a711532 0x1a244ab862704b6 0x1fa439080330712))) (q (q (w 0x15842b2806f031e 0x1d84427817303fe 0x8d4328897d0c9a 0x1b8431a884b16ea) (w 0x211c2c5837d09c6 0x13e1638837009e 0xca037c0cd01d1 0x2874015418f83aa)) (q (w 0x2142037c83900de 0x2e7403741d5901e 0x2b8c10e406f819a 0x1dfc2a7807f09c2) (w 0x198409e865d0a1a 0x28741a882ff01d6 0x1bc41df86ff0cc2 0x1c1a10ec13d0f2a)))))) (q (q (q (q (q (w 0x5cc5b783c317ee 0x3014330821d0dde 0x87609e87950dfe 0x1bc10e87950e75) (w 0x126c21e425b809e 0x4bc27f8ae30fa2 0x32c393883904b6 0x13c037821d0e76)) (q (w 0x148c28e868680df 0x2eec3ba82e305ea 0x13fc22e86510cb2 0x30b425f421d8bc6) (w 0x2dd410e882b075e 0x4e4391888710aa 0x96e15f87ea843b 0x214c59785290a1a))) (q (q (w 0x4c00885fd043a 0x2142008c8870012 0xeac26d882b0f4e 0x14cc1db84d90c6e) (w 0x2aac1c9421d8c82 0xb8c17a821f058f 0x1e9c32886590cba 0x169c1c7439389fe)) (q (w 0x20ac034871107c6 0x122c21184370726 0x245ba84c309b2 0x143441c885910aa) (w 0x96a1c9c4bf09aa 0x12fc28683930c8a 0x20e40978011110e 0xb8c17a878484b7)))) (q (q (q (w 0x1fac328831d062a 0xebc028882b0fb2 0x874429825b0722 0x2dd427f801110b2) (w 0x1bc41c8887025e 0x18e414f4011809e 0x554102421d8c56 0x14cc0e0862d0c76)) (q (w 0x96e02a80670066 0xed42cc861317f9 0xfa41db86410b2a 0x75615381d48727) (w 0xa140df8259150d 0x4c1c982050302 0xe4e01982371056 0xed42cc8a0d17f9))) (q (q (w 0x29e40dc855d0302 0x24019839302aa 0xe4e11b83b70c82 0xdcc10281cb0c39) (w 0x744508851050a 0x8dc12d81d50726 0x20ac0098351069a 0x20e450e8839176e)) (q (w 0xa140ea82048397 0x17c0aa872304b2 0x8dc0c48cb10372 0x171c275826c84b3) (w 0x28cc3d086070b92 0x954391885108ba 0x228413288590586 0x8dc12c803304ce))))) (q (q (q (q (w 0x72c4298a1d069a 0x4c5ba84cd0fd6 0x72e41c8bb71056 0x214410283730119) (w 0x131a046c255050a 0x16bc31d805114f6 0x7c40b587d50f36 0x4c03381d5011a)) (q (w 0x15ec17f8bb71056 0x6f427e8680811b 0x5545ae8273094a 0x75414f82050176) (w 0x2bc13a862510aa 0x104c1ca82b5055e 0xec04680330312 0x23617f8bb71056))) (q (q (w 0x92c1ab860d10b1 0x280c0e08599046e 0x87439180550092 0xedc32081e501c6) (w 0x18f424589ae815f 0x15740ba81f105aa 0xa6c14c89b910a2 0x4c0aa80af0176)) (q (w 0x2be5db882b0c82 0x190415388c10409 0x6d408a41e5876e 0x57c27e82af1206) (w 0x9cc4dc83eb0c4a 0x2ec0f2885106e6 0x215401d80af053a 0x20ac046885305fe)))) (q (q (q (w 0x2be41c81cb176e 0x7342cc83b517f9 0x4560d0814b07d2 0x4540a5c1551371) (w 0x7407188510176 0xedc057803300ce 0x72c04688530c82 0x7641c8bb71056)) (q (w 0x23632083b716d1 0x1540338aff0065 0x4560b88032815f 0xe444dc841310a2) (w 0x2bc07180530176 0xb14157405382aa 0x664019818903aa 0x894046885300a6))) (q (q (w 0x744778231045e 0x2edc41581cb05fe 0x75417e401d9072 0x214407180bb0296) (w 0x1fac3ec847d0092 0x2edc4158013003a 0x1bc00881cb1072 0x4641c8a1d009e)) (q (w 0x7616d89a106c1 0x7433089eb06a1 0x68c621850d0a56 0x2d72029c13d01d6) (w 0x1fd438b824b138a 0xc543b3408d8fca 0x15412d865d1962 0x1312057c0670066)))))))) (q (q (q (q (q (q (q (w 0x13fc04680af046e 0x740298361157a 0x19c286852b0066 0x68c62180bb00c6) (w 0x4f45db80e701d6 0x13c037803b0022 0x7611b86ae8023 0x1caa029c8710ebd)) (q (w 0x1bc437484e31606 0x14345ba86ef180a 0x236470802a80df 0x742868c4300de) (w 0x2d643ae401d8f2a 0x4e4438806f8e1a 0xcfa00ec01d025e 0x14242a2854108a2))) (q (q (w 0x2a5411d86a909f2 0x2ab455487250ece 0x21c438640af89f2 0x150454a84608297) (w 0xe2408d80af18be 0x1d6c2788795179a 0x52c43887690ebe 0xe2434440af96ea)) (q (w 0x6c55689710a12 0x13e405d877d0dd2 0x41c0978b910f2a 0x1cc0348079015e) (w 0xcc0278b75003a 0x282c384401d8022 0x4bc242879506d2 0x666438875a815f)))) (q (q (q (w 0x6645e688710ecd 0x2be0398069015e 0x55406588e10539 0x25b417a87028333) (w 0x196442f86510db2 0x13e425f850d0a7e 0x12e046807f0096 0x1bb415389611209)) (q (w 0x1c2437884f909c6 0x18c0cc86ef0dfe 0x60c057808d0096 0x6fc65881550302) (w 0x44027801d0382 0x86200ec03300aa 0xa7a025c0cb050e 0x19443f682db054e))) (q (q (w 0x1f9c065828709c6 0x2363f2870705f2 0x1b4057cb590e2d 0x23da046c7e5011a) (w 0x193454c87650ba2 0x143c28b89830cb6 0x7740aa81bb098a 0x32c524419996ea)) (q (w 0x6ec27c81988377 0x249413086630bfa 0x15ec015807f0272 0x6b417f847d0546) (w 0x133418d831f0302 0x23446d863f0fb2 0xae02a80330a72 0x1243ec80af0fc9))))) (q (q (q (q (w 0x1d5a015c02b00c6 0x6ec5c8808d846a 0x1cc5ba87790fce 0xc7c22440af80d2) (w 0x2bc46d87d9099a 0x2564015807300d2 0x76008804f003a 0xae40c837b0dfd)) (q (w 0xeb4034c975097d 0x1a64548068815f 0x32c27c80af0f32 0x239c0748bf3019a) (w 0x74008804f1102 0xec2268b5c815f 0x666384883d105e 0x2cdc0ff811f0bed))) (q (q (w 0x1e3c310848f0c9a 0x2ec5ba86510946 0x2aa4286853f0a82 0x1c7c26988428377) (w 0x209c0e0c12708b2 0x46c55481990376 0x33405d85410a7e 0x4427c80af0196)) (q (w 0x46c0e041998a1a 0x209c28685410a7e 0x1a220ddc01109f2 0x128c5ba811f0db2) (w 0x19342da840903fe 0x1944286853f0a82 0x69c3ec41c18176 0x32c06686ef0fca)))) (q (q (q (w 0x1c1c00586ec8397 0x11345b58b5d0076 0x14fc0e089590396 0x13c28681990376) (w 0x2bc06580cd0176 0x25c20ccc01109f2 0x202c26381bb8916 0x70600980bb0c8a)) (q (w 0x2ec4ac803b07ad 0x1d6a0e5c01109f2 0x2dd4383863f046a 0x1f920eec0cb019a) (w 0x13c0ee81c10396 0x1ad434441c18022 0x16d40e5cb75046a 0x19440ff84a9081a))) (q (q (w 0x704008864d0946 0x70600884f90176 0x2e42e884611079 0x4dc1f4879b1076) (w 0x27432d86110412 0x2144c382ff014a 0x7fc3af8087069a 0x194428386e505b6)) (q (w 0x17f413584c5014e 0x1e3441f80cd16ea 0x1c7c09c82a90efa 0x13e44138a9516b2) (w 0x2241a18116813b 0x47c3af8087010a 0x14e442184590a8a 0x21638f8139104e)))))) (q (q (q (q (q (w 0x2d64042809d0c99 0x216413877d09f2 0x1f9c31f86e50ebd 0x13e40cc81c1010a) (w 0x2bc00e8011009e 0x13341bc875e810b 0x1512043c7e70c7e 0x22608d81391622)) (q (w 0x27641384f901c6 0x1a3a052c1090eb9 0x116c05240a792da 0x15142788aa90296) (w 0x38c08d812f0272 0x29604e84f116ea 0x2e611a84e30ec9 0x11f405c82350eb9))) (q (q (w 0x233c04688db099a 0x2bc042809d014a 0x440278b75003a 0x21660e8764803b) (w 0x1a2046c6e50eb9 0x132408d80cd006e 0x5bc4548b1c80d3 0x16b425c88bf0f96)) (q (w 0x2761df84c900fa 0x29606688e10445 0x161454a82f51391 0x273c42d848f06da) (w 0x2be3d384a30952 0x17442f78c630989 0x193454a82f5137a 0x2bc41d883d0112)))) (q (q (q (w 0x22627c8aa916ea 0x19a401d895f1205 0x1bbc25184a90dc2 0x224413882d105e) (w 0xb6c14e80bb0196 0x16a40c08aa90ca2 0x99c45f81cd0b46 0x13e4027809d014a)) (q (w 0x212044c011003a 0x14c04340858f4e 0xb6c4c3808d010a 0x5c4029c4f90ca2) (w 0x99c044814d02d6 0x4400e804f013a 0x1be56b806e810b 0x99c14e816b00a5))) (q (q (w 0x32c25a8017013a 0x21c1518052810f 0x14e04e8267096a 0x6e3778b590035) (w 0x6c065801700a5 0x19c0278011013a 0x74042807700e2 0x13e45f985448037)) (q (w 0x2284150825d04ca 0x29c01b85390cc6 0x4e4037405384ca 0xb6c12e83570236) (w 0x13e402980370ca2 0x2e5a029c5390cc6 0x13e4029844500d2 0x44027801d0036))))) (q (q (q (q (w 0x2a5c54a83b88023 0x20ec4bf88428037 0x4200ec0451072 0x2fcc2a0404f915a) (w 0x14e022883909f2 0x1a641c85150ebd 0x1faa00ec01d0021 0x144c029406f977a)) (q (w 0xa1460c8139009e 0x198c00e82a7053e 0xcc200ec29d0022 0x13e25580450caa) (w 0x2e7400e40538022 0x2f3c037401d9722 0x39c097811b0956 0x5ac03f406f8022))) (q (q (w 0x1f441418b47103a 0x13a016c29d005a 0x3a40168011025e 0x42016c0e70272) (w 0x5cc0374085808a 0x7401683bf0bfa 0x1a4407d8052805b 0x53400e802d027a)) (q (w 0x63429b401d853a 0x14e470801c805b 0x2e7402989a11071 0x28a200ec01d05b6) (w 0x26c2029c3990bc6 0x14c413406f8a42 0x78c3488bb71086 0x44022877d027a)))) (q (q (q (w 0x1b6c43a4087803a 0x20fc5ba89b115ca 0x21c3f385e3008a 0xb2044c011008a) (w 0x27dc413898b142e 0x3ec3af80db0a42 0x12ac04488430cc2 0x21c3f3813d03c6)) (q (w 0x2eda016c011008a 0x93441c4087825e 0xb40088b75010a 0x2260338032805b) (w 0x1952046c2831429 0x2343f38011010e 0xb400e883d0efa 0x2d4c0344087810a))) (q (q (w 0x2d6427c853f0e3e 0x21fa034c83908b2 0x13c00e877d00c6 0x209c41e808d00d2) (w 0x2143be802d010e 0xca027c011003a 0x1a622e85fd0aee 0xa9c03480670061)) (q (w 0x13c38f8c231076 0x1e345ba8087104e 0x1df4016883d107e 0x1952018c01d010a) (w 0xc4421878d01f6 0x443be808d0fce 0xb400e8085107a 0x1c7c5a98654809f))))))) (q (q (q (q (q (q (w 0x209c027883916b2 0x20f404687e70022 0x21400e877d005a 0x1c7c093897a809f) (w 0x51c3af812f0426 0x13c3f1883909f2 0x1df441e80311086 0xb400e8011010a)) (q (w 0x1c1c46d8a488023 0xb60e88032803b 0xaa018c1811221 0x26ca015c4ab179a) (w 0x14bc636404f83ee 0x10bc38140678a62 0x1974042c5b300d3 0x49408e870c810f))) (q (q (w 0x276094873a811b 0x29606680cb1801 0x29407580630119 0x1c7a046c11b131a) (w 0x494052c721008a 0x46c5db8ac100c6 0x234296832f0f06 0x20ca031c11b01d6)) (q (w 0x32c3be8169008a 0x652053c2a9019a 0x1e2418c8155064a 0x1a4a057c283054e) (w 0xcbc0468063014e 0x1b4094849e80c7 0x18c08d80cd01c6 0x12dc0ea883880db)))) (q (q (q (w 0x1e0c02a8283015e 0x1e44158033065e 0x49439180e31742 0x272046c0630236) (w 0x1c8c04680cb16a6 0x1b40318763024a 0x882031c11d0252 0x18c167864502a6)) (q (w 0x1b617f833880c7 0x104a046c47f157d 0xdec3cc409d8722 0x12ac053c3630dfe) (w 0x4f43d18a0c815f 0x1cc43c187990cc2 0xe341b1814f0dfe 0xe32057c815015e))) (q (q (w 0xdac24640a7814e 0x29c37880af0e76 0x170c4828798814f 0x305205cc4f10c9a) (w 0x1bc405c82a705e6 0x2bc39d8acf0dfe 0xca053c363014e 0x11ec18540af8b5a)) (q (w 0x36e32380f08173 0x3112033c52b00cd 0xdc59740f182a2 0x4de2da8700823f) (w 0x23da041c0110105 0x16d457841398b6e 0x52e20081da828f 0x4d20a8c5eb0d55))))) (q (q (q (q (w 0xe7c16941358b6a 0x1e5ba800682d7 0xca0b7c25f0065 0x99c019417184ca) (w 0x6362d4803282e7 0xca0cac59f0065 0x168c01941998b56 0x7462d280328383)) (q (w 0xca0eac2690065 0x1dc01941db84ae 0x1ee03d803280ef 0xca03ec07d0065) (w 0x1ac019407180e2 0x65e0cb803280d7 0xca0cdc19b0065 0x67c01941a18342))) (q (q (w 0x5b60b68032833f 0xca03ac0750065 0x67401941c5838a 0x73e0e78032833b) (w 0xca0e6c1cd0065 0x6c40d4403383a6 0x6b60d881ac8353 0x1fa0bdc1b102f5)) (q (w 0x17f445a407f8362 0x74e2da83d08363 0xfdc3ad8c67057d 0x143422b806683bb) (w 0xd6437481dd0296 0xfdc1fe83f1180a 0x8820a5ca490dde 0x52c37841dd88fa)))) (q (q (q (w 0x157c37f85a70297 0x31b40d9845683c7 0x30141ac86e91192 0xfdc1fe83f106ca) (w 0xbc40ab864e8367 0x157c0d986f082af 0x326457e41b38eb6 0x163c2f0822d0352)) (q (w 0xd941b486410b2a 0x2c5a0f2c1e306ce 0x4da0fbc36706ca 0x87c104c64d03fe) (w 0x36442f84f1182a 0x143403386590cba 0x305406c82088427 0x87c1e18c6d09e2))) (q (q (w 0x196432e885f0de6 0xfc437f8c051136 0x37a06cc3f707fa 0x51c2b78aab0c52) (w 0x143c32681ff0b86 0x157c2788c150cd2 0x87605c83da8413 0x624109820901b1)) (q (w 0xda41ac81f70e0e 0x794384855f180a 0xd940f1821d18da 0xfc41fb83fd014e) (w 0x1c240d986ef0de2 0x15d206cc75b03ca 0x1c6a0d9c2a7022a 0x5b432882db130e)))))) (q (q (q (q (q (w 0x15ca0f2c6ff02e6 0x1bcc0f281f792c2 0x29c0d984f10356 0x6ae0f186f106d2) (w 0x3640d588c90e75 0x5ea06cc75b06ca 0x42463641ab8416 0xefc2af814a83cb)) (q (w 0x15d40d5856e8297 0x8260b980328357 0x1bbc10e81e50de1 0xd6437480d90296) (w 0xff41f88365014e 0xf8206cc1e307ee 0x1ec1ef414b80fa 0x52c38d41e3815e))) (q (q (w 0x1bfc05386ef015e 0x5f437941e586ca 0x82e1ac86e90022 0x53c3cc81c1039d) (w 0x84e3c18173029a 0x7920d9c18d0365 0x443c186f10f4e 0x29c1b481b30dda)) (q (w 0x82c3ad41b38dfe 0x9c446481e502d2 0x1bc40d984f10e76 0xfdc1fe83f106ca) (w 0x1bba0d9c0110f06 0xc0c604808d02fa 0xd64464875b02d2 0x1bc405386ff0dd2)))) (q (q (q (w 0xfdc1fe83f106ca 0x1c1400886f30f06 0x1cea046c1b30746 0x1bcc378808d1752) (w 0x166c0fb408d8022 0x1c1406c814d0f32 0x29c37f84f1008a 0xc9a0b4c6ed0de2)) (q (w 0x15cc60385d70c16 0x166c26d813d0cc2 0x53c3cc8783111a 0x11438280d9029a) (w 0x1bfc37681690e76 0x5363788369014e 0x1f743778373068d 0x1bc405386ff0f32))) (q (q (w 0xe8c382808d02ba 0x2fa425f40a7829a 0x29c1b2814f9492 0x1a053c3a30e0a) (w 0x156c2c18911007a 0x19440ff801d036e 0x250c06480c10c9a 0x1c14053873b09e2)) (q (w 0x1ba40a6815d0746 0x2daa00ec08d0de2 0x13c42df8c15051e 0x19ec0f280d90dda) (w 0x74109808d0de2 0x53c138408d8dfe 0xff41fb808d0e76 0x74109836507e2))))) (q (q (q (q (w 0x15a200ec71b0dfe 0xa5414b86230c96 0x29e54c8250811b 0xad413e821b010d) (w 0x295405640878562 0x21a056c545084e 0x21e18285b30ee6 0x3662e885010c99)) (q (w 0x53603885470039 0x7c20a7c47b1609 0xf8a0b4c16f03b6 0x720bec07d015e) (w 0x3e00c8015001e 0x308c41080bd0009 0x27643b4876d05e6 0x562768348800b))) (q (q (w 0x7200cc93d0ca2 0xffa0d9c0eb0682 0x1db20dbc00101aa 0x76e4fe865b165a) (w 0x720f2c19f17c9 0x28640f241f78112 0x6fc1cd87c283cb 0x9242e5837701aa)) (q (w 0x2cec054850b0602 0x1da43ac82e7042a 0x1a640db80d28417 0x2af424b82d90d46) (w 0x6de10585211512 0x34c000805d07fd 0x17ac0f940d38d32 0x34c2e78c47113a)))) (q (q (q (w 0xdc2908a89157a 0x6dc3af82a90bfa 0x10cc5ba82a903ca 0x17f40028756806f) (w 0x13b452e400596ea 0x125c146835f021a 0x142908a8913fa 0x1145ba8433006e)) (q (w 0x17a45ba828c806f 0x148454484970cb2 0x31841d284b2821b 0x17a4364810d0926) (w 0x2a2432c84970d46 0x1d74290883105b2 0xbcc00c4037806e 0xc3c18b843316ea))) (q (q (w 0x1d9c290882f0cba 0x28ac0ed4019806e 0x14843ae83990b12 0x178c2bd85fd1362) (w 0x6403780050032 0xa4c0128166800b 0x1a7c17082790422 0x22ec4f740198d1a)) (q (w 0xde0ce82b6804b 0x3ac3228b390de1 0x22ec3f380250346 0x3aa012c73f1072) (w 0x2c9c00e406f80ee 0x157423784390b0e 0xeb432089bb0b3a 0x59e62081ac821b))))))))) (q (q (q (q (q (q (q (q (w 0x26820dbc8990359 0x107c05041db85ca 0x75401983e5134e 0x28623a83ef015e) (w 0x22220f2c1d5031d 0x60465341f380fa 0x178c4d88b0f0a1a 0x12fc02381168417)) (q (w 0x45e59f817a808f 0x2364019828902d1 0x84e13a893282f7 0x86e1c185a71165) (w 0x53210ecbcd0219 0x8a40d6414d833e 0x6b614585470576 0x87e0c786a50059))) (q (q (w 0xadc15e87a90065 0x89608a87888447 0xbb418289390131 0xa401388a2845b) (w 0x8be1708a648053 0x3132118c40f026d 0xb211dc19f032a 0xc1c02642238446)) (q (w 0x1964442842a809b 0x15644e4865b1106 0x174c0b085688497 0x31c279894282c3) (w 0x67410440c782ba 0xf02104c06b015e 0x224a0cdc1c10336 0x2c0c20942518312)))) (q (q (q (w 0x231c00e4255862a 0x4f41ab4257977e 0xc617f803084b3 0x7212dc9a30e7d) (w 0xa2c12ec08900e2 0x99606583c484bf 0x2112133c19d0fb1 0xbfc1ae4269915a)) (q (w 0x1afc056854084d7 0x4da136c80d09f2 0x1764516427186da 0x8bc09b8b3a84e7) (w 0xa262488b8284eb 0x9b63fd812904d9 0x50a095c12b0841 0x15cc2b8836b0c72))) (q (q (w 0xa362e18143854e 0x5c00680130039 0xb4028821e801b 0x5c403d818e8027) (w 0x137c210870a802f 0x1ee16d828c80a3 0x228c11782f10f0d 0xf9c076428d9042)) (q (w 0x3b6057807d027a 0x201c0cf814d0445 0xaa147c1950aba 0x74403e814b070e) (w 0x52e44681a1075a 0x15ac20e8bc70539 0x45415385710aea 0x8620d0c55d032a))))) (q (q (q (q (w 0x66c2b581f1050a 0x15741a98115054e 0x1620e8c1c1001a 0xe7449340598736) (w 0x24604887f68527 0x113c02d83970799 0x1a8c36a8956852b 0x20840488c13093a)) (q (w 0x524144866e8123 0x24604882e10d46 0x1a1411e831103bd 0x1a8a0efc2770306) (w 0x2dec55b866f082a 0x1e5c0ae8ad28513 0x150c0ef82890122 0x9dc2f2809316f6))) (q (q (w 0x77e45484c68123 0xa264ef805b0379 0x23c214bc3e90ad5 0x9dc0274299850a) (w 0x6ce4f781b2809f 0xa6e3f080110e6d 0xa7e13f80ab0565 0xa8640180110e8d)) (q (w 0x1932159c2770bc9 0x1d12161c65103fe 0x2d02162c8010022 0x13e405642d388fe) (w 0x2b609482ed126e 0xb560ec8147146d 0x67c0bd854704b9 0x16cc4ac42fd8382)))) (q (q (q (w 0x195c0e143038b6e 0x8f463541c385fe 0xe04216430b8bd6 0x1bdc0ad81470d82) (w 0xb84070821104de 0x13d40ec8279146e 0x3417e40e189ca 0x34192846482b7)) (q (w 0x11b423c800e83b3 0x1be09d806e84f3 0x4ee3fd84f10ffd 0x320a17ec4f10e7d) (w 0x13fc39f43118bd6 0xb8417886a2862f 0x123c1b681468633 0xc6e25184a90c9a))) (q (q (w 0x7c218fc777001d 0x3412141f1801a 0xc96006891c8487 0x2cba193c00d1275) (w 0x34088433f801a 0xd0e006889c8223 0x80a1a3c00d0979 0x341954203801a)) (q (w 0xd460068ac08657 0x91a07dc00d01f5 0x344544247801a 0x77600681dc86af) (w 0x5a20bdc00d02f5 0x340ef4169801a 0x77e1d68714801b 0xedc07480350399)))))) (q (q (q (q (q (w 0x288a0e6c25d088e 0x4f429586b90eee 0x2f406181c886b3 0x5bc30c40c384ee) (w 0x65c0ec85fb0bb6 0x1b7c057807d02f6 0x1cc08b41c98c8a 0x45e2d3821b0d2a)) (q (w 0x5f623383a902f9 0x35e06b80d10cdd 0x2ca20ecc66513c5 0x16841f788b708ce) (w 0x6160c28b788437 0x11a1afc2ff008d 0xcd21b0c52b0262 0x5b40c78573122a))) (q (q (w 0x5b60f0816f0bb2 0x5be0e781af031d 0x15740cf81950b21 0x78609c8658835f) (w 0x88a0e2c1c501c5 0x7040cf82bd04be 0x43c13942238c86 0x3b633080ec821f)) (q (w 0x39c61088cd0365 0x1ac00e425f8642 0xec00e407580ea 0x17a428b86588077) (w 0x6be32181ae84e7 0x8f611e89cb0acd 0x7e1d3801f0d99 0xada19ac64115bd)))) (q (q (q (w 0x85c32d41a7834e 0xc7413189c90d0e 0x8bc1cc816b121e 0x23d425783ca842f) (w 0x401480210c4e 0x228c13b828d0292 0xa3641083190d32 0x30fc24782951815)) (q (w 0x5240c986270af2 0x228c11783190d06 0x9dc16c8b751042 0x2442a58c03103e) (w 0x314410640918126 0xb6406a8455047a 0x8f6178834a841b 0x29c458481210d65))) (q (q (w 0x17b437c412189ee 0xd2e07e83d285e3 0xd8e322828b1039 0x10a20b0c55902c1) (w 0xe6418e816b06e2 0x30340824365921e 0x243c32882170d66 0xb9c1cc816b063a)) (q (w 0x23e04788f2820b 0x8c210bcb01042d 0x38420a42318602 0x3860228b990d4e) (w 0xb5402f81850d0d 0x92a16ac31d0226 0x38416a815d0422 0x243c0b5831d0d66))))) (q (q (q (q (w 0x44a070c399008a 0x5840ab808f00be 0x243c0b5831d01c2 0x244202fc399008a) (w 0x2b34148408f849e 0x20ec11d87e681c3 0x55e27a84e68227 0x5863fc81ed0fc9)) (q (w 0x93e17785d11575 0x26c2148c17311a5 0x2eec16c88230742 0xb562fe85e310ea) (w 0x9d2011c0230ff9 0x126c5b3426384c6 0x436320846b021a 0x9d64d88ae7114d))) (q (q (w 0x88c42743678bc6 0xa3e12d8643051e 0xda603e8bfd0065 0x9621b6cb75007d) (w 0x5cc3308c35065a 0x148c613432d8222 0xf721b8c65b0032 0x19040cd832d06da)) (q (w 0xfc3f4419b84b6 0xde6111825a86ef 0x2dd41bb884f1092 0x53a1bbc2690046) (w 0x10620a7c1c100fa 0x96c0ad8b75007e 0x2744061893286f7 0xc14020827716ea)))) (q (q (q (w 0xcb40f482588187 0x96c0ad81730cc2 0x225439a875883d3 0x15b432580e0865b) (w 0xcb424587fb127e 0x20043f087f904ee 0x53c0ad864103d2 0x1db20a7c37b04b6)) (q (w 0x2dd410a83090222 0xbfc53a421584b6 0x67c08882b70eda 0x30c3fa432d84b6) (w 0x534075432d865a 0x27bc08f414d8346 0x5343fa82bf0a1a 0x202409e81110eda))) (q (q (w 0xddc12d814f065a 0xaec63d8766829f 0xcb632282ff0612 0x1c9419682e51761) (w 0x1fba196c25b00de 0x20f2196c32d0186 0x53c1c0c2f31342 0x13b43678328829f)) (q (w 0x2f432880e1011e 0xbcc4d18163127a 0x9dc42a8b751766 0x214c0ad87eb0592) (w 0x53c428825b10b2 0x30c3f4408f86ee 0x23c58f884681c3 0x1b8c0e682b6829f))))))) (q (q (q (q (q (q (w 0x4442a3806f11b2 0x532037c25b033e 0x1be12d806f027a 0x17f40378b1f0fd9) (w 0x13b416581d2829b 0x194407e85cb062a 0xbcc5d9893d0eca 0x9dc16c8b75163e)) (q (w 0x53c0a6825b0222 0x2c7c42d40fd811e 0x308a07ec08f01fa 0x3f4428885516ea) (w 0xfc011408f811e 0x2dd4424828f0fd2 0xdec10a403f811e 0x20240cd87e081fb))) (q (q (w 0xdc415f414d8aba 0x1db418a8a390592 0x7a408888670fea 0x96c14780fd029a) (w 0x3f601f808f0abe 0x964166816d05ed 0x198409e80ed06aa 0xcb4401818d02e6)) (q (w 0xfc047825b10ca 0x1b14030403f81fa 0x15740ca8643033e 0xfc2fe884901c2) (w 0x102047c023011e 0x2f43af8535062a 0x62c1798bb3127a 0x96c088827716ea)))) (q (q (q (w 0xfc2fe806f0832 0x2ce4067406f811e 0x39c24180eb13de 0x96c09e87ef066a) (w 0x33c0c5883c819f 0x17f4037832d1006 0xfe1c2808f007e 0x12ac42182230661)) (q (w 0x1be01f825b008a 0x81c61a8031039d 0x27640b986610ebe 0x210c0e0836d09de) (w 0x22b402284ab00de 0x20ea018c03f04b6 0xfc0228031163e 0x325411380328063))) (q (q (w 0x6bc11d8061087e 0x15740ca8643033e 0x6bc21f837906d2 0x96c1988113033e) (w 0xdb4019c1950abe 0xfc25580450062 0x43c038818e80c3 0x5cc3308207064a)) (q (w 0x164014871c80df 0x1dc22a80a5140e 0x12ac12d8b7500aa 0xa3405d80e3008a) (w 0x1a5c001806f1086 0x209c51c82c90032 0x13bc4ec875f03e6 0x20fc01980611176))))) (q (q (q (q (w 0x12ac018855f032a 0xfc12d88ad008a 0xe01f84ab077a 0x21ba00cc57b1696) (w 0x2dd4084866b07ea 0x1b7c18f40298a26 0x41410b8c488063 0x2d2c13440338c9e)) (q (w 0xab4093812080b3 0x1864cd8bad0d4e 0x28e441f8365104d 0x2d2c0018331008a) (w 0x186c277406f96ea 0x27640f940778662 0x1bc12d8b4b0662 0x25ca037c077065e))) (q (q (w 0x9b2014c83d0052 0x1de27782e7182a 0x20fc5ba8033104d 0x267c3af403385ce) (w 0x13bc019807d10fe 0x1dc0018269008a 0xa4001403384b6 0x1bc154801910c2)) (q (w 0x6441908a188007 0x19840b9869b186a 0x14c48788430d66 0x2dd41cc831d02d6) (w 0xc019806f0552 0x2d2c1348045107e 0x22043af402984b6 0x209c4d8807d0a42)))) (q (q (q (w 0xcc037802903da 0x2d2c13480450006 0x1f9a001c13f04b6 0xf7430d802983b6) (w 0xbbc06484a88067 0x1e1406b86d109f6 0x189c60f82e10632 0x14742db857f01a2)) (q (w 0x244415880410a46 0x2dd418a82bf0cb6 0x28e413b840b0956 0x221c64b40418006) (w 0x12ac01f804104b6 0x10640198b4b0006 0x31644b787fa8067 0x1f4075811b0a32))) (q (q (w 0x11cc0e4404184b6 0xc9a037c6450062 0x13644b780a117b6 0x5f4037875f0282) (w 0x3ac08d86450032 0xc019825b00fa 0x82c421406f8a72 0xc0198019107a)) (q (w 0x14340dd8c7480ef 0x104037807712de 0x3a405d80eb0236 0x96c001803300fa) (w 0xbcc45783dc8083 0x96c03e80eb0236 0xbfc10982ba80df 0x222417280778672)))))) (q (q (q (q (q (w 0x46c05d804100de 0x191403e80eb01d2 0x106001825b0066 0x191400c8b3904b9) (w 0x1be001825b0066 0x1da047c9d107b9 0x3ac074811b0176 0xc12d80330c8a)) (q (w 0x97424d8b5e80ef 0x1d8c172807717da 0xcc32280190ffe 0x1045a5800304b6) (w 0xb9403b40a1811e 0x96c050806f1112 0x10604780411696 0x3c415d83450401))) (q (q (w 0x63c26c8197006a 0x5cc057817d02f6 0x3a407588810c8a 0x9201ac20900fa) (w 0xd419782a91346 0xc12d801910b2 0xfc10580410066 0xc01984ab1696)) (q (w 0x3ac03e806e8007 0xc020825b027a 0x665a583848007 0x153400784770cc9) (w 0x14ac464899d0a9e 0xce4d1875e804b 0x30c014403593a2 0x23a401240298956)))) (q (q (q (w 0xb940148645189e 0x96c00c80350262 0x1e9416f80ee804b 0x150c158804f01a2) (w 0xc5ba8277062a 0x9601283dc8053 0xd60398bcd0039 0xae01a81df0055)) (q (w 0x214c3f5843b0ec5 0x1f9a01acb4b0006 0x9d4001403f983a 0x218401440418bc6) (w 0x1c444dd838e80df 0xcfc26c84d50886 0x261d686410012 0xeb4320821b09b1))) (q (q (w 0x1d94063875e80e7 0x1de001821d10e2 0x1d8c18a8a7b1635 0x1faa039c07300ee) (w 0xd40398757007e 0x198433888a4806b 0x96c0128035027a 0x1be0378766807f)) (q (w 0x9401f84070082 0xb543f74073877e 0x101c03987f10eae 0x1ce01283bf007e) (w 0x262c3f184d117d1 0x2e412d8bcd004a 0x18dc5234077936a 0x60458d88910a1a))))) (q (q (q (q (w 0x23e1d686411222 0x23c18a84050ec9 0x101c10e809706d6 0x96c00183bf00ee) (w 0x1cc4da80b9004a 0x24bc5364077806a 0xfc10e80970fda 0x2e4001825b00ee)) (q (w 0xd601a8073136a 0x4f40f685fd0905 0x641df802504b6 0x1f8c0154035806a) (w 0x6ac1ea88808057 0x18c4297895d097e 0x169c018800f0c52 0x940978003022e))) (q (q (w 0xfe12d80350dbe 0x1fac429853b10a1 0xfe001803f1696 0x101c0208b4b10a5) (w 0x1faa039c3bf004a 0xfe01f80731696 0x1e5c42880b71075 0x143455e800316ea)) (q (w 0x4bc07280bb1636 0xd1c458859d004a 0xc41d68bcd1122 0x1ce12d80350c82) (w 0x1cc3f589290fcd 0xfe01f88910916 0x101c1c080410831 0xfc46483c3075a)))) (q (q (q (w 0xfe0128035077e 0x1b7c01f88e704bd 0x9412d8035025e 0x32b418a8032806b) (w 0x4da019c0030702 0x55c007864d0806 0x11c35485310a5e 0x19a42dc82ff061a)) (q (w 0x2dd40c48cad0a76 0xc40f82b3006a 0xfe012825b025e 0x196441c840305e1) (w 0x1aa4286852b00ce 0x16e417f830d008e 0x2dd40c48cad0a76 0xc40f82b3006a))) (q (q (w 0x19e012825b025e 0xcc2fe8b4b0702 0x32b402089788067 0x1be019806f0006) (w 0xfe020803f00cd 0x14ac048826b008d 0x21945a5883d10a6 0x4bc01f882f10c2)) (q (w 0x12ac12d806f020e 0xcc0018035004a 0xecc54940338832 0x1063308358807f) (w 0x268c41f80290ebd 0x2e0c2478c0a8053 0x1a8c33a8149052a 0x19e060830d0652)))))))) (q (q (q (q (q (q (w 0x10641c80411085 0x196c1ae842f0129 0x3a037cb750cba 0xfe3208777007e) (w 0xcc32089a30081 0x9412d80291696 0x96c08888388083 0x244033806e80e7)) (q (w 0x207c35b80931806 0x12ac5ba88551056 0x1cc083857b006a 0x2d2c15980290082) (w 0x244a033c0030066 0x207c0378b83061a 0x122c20186bb028a 0x1cc0338895007e))) (q (q (w 0xacc01481070082 0x12ac5ba82771696 0xcc320857b0006 0xa2c0d940298832) (w 0xce09783210cfa 0x269c00780810145 0xd8c2a383b304c2 0x7413c89b7035a)) (q (w 0x27bc07581a300fe 0xc00c813d189e 0xa43228025006a 0x96c014803304b6) (w 0x189463f4025804a 0x1bf435185f10bca 0x125c5ba805f01a6 0xc32e830f0cb2)))) (q (q (q (w 0xcc430d80228053 0x1e9200cc0250032 0x13c05e86510696 0x3745ba8bb305e6) (w 0x64022883f04ee 0x6601280030662 0x4da019c025027d 0x98c08082e91596)) (q (w 0x24f432880a90a02 0x5201ac2f30006 0x194405489c50602 0x1e741798b75127a) (w 0xa200ac0030492 0xcc00c82a90a42 0xd62af80348053 0x9c312827b090d))) (q (q (w 0x9bc04682110d4e 0x2dd40ae823d0f9a 0xb9c32880a9107e 0xfe0018033008a) (w 0xfc41d80150069 0x16200ac033008a 0x2f741a1403583da 0x20f413483210cc2)) (q (w 0x17c5a5875f110e 0x20fc0018b750052 0x64012801509de 0xcc022884304b6) (w 0x9400a84ef006a 0x54432c40298032 0xa45ba85211512 0xbcc32884ed127a))))) (q (q (q (q (w 0xa0412f40358066 0x138401a875f1482 0x13bc41382f30ca2 0x22ec01282690032) (w 0x11400a825b1696 0xbc54840358066 0x170c00e80e31486 0x18bc14581550176)) (q (w 0x8441178a3705c2 0x69c321820d0576 0x1441e81070642 0x22ec01a83bf00a6) (w 0x5427780291696 0xaa40198045107e 0xc12d8b750032 0x1614c8003804a))) (q (q (w 0x1dd4030401583e2 0xdfa00cc4590bc6 0xbfc04e40258006 0x1c3a014c131008e) (w 0x7aa017cb750bc6 0x291413e82b1095a 0x352019c51b16ea 0x115432784b11506)) (q (w 0x197401985cb1822 0x1c3c2f58433005e 0x60c3f9403396ea 0x226a01ac2b50562) (w 0xfe5518acb010a 0x12ac5ba824d04d1 0xb410183408083 0x1932023c19d039e)))) (q (q (q (w 0x14e328804f80f6 0x5a44ea80db0281 0xb410f800f164a 0x1f434a8013031e) (w 0x63408a817d0296 0x1c410f40598006 0x26c632405f803a 0x4c62083e31162)) (q (w 0x111402f818f005a 0x12c0a5819900fa 0x4e0018115054e 0x72016c00300a5) (w 0x2f343e980310012 0xa9c2ae86411382 0x542004c0030b4e 0x13c4326865b1562))) (q (q (w 0x4428280588063 0x143408c40538006 0x2cc37285410e5a 0x86426f82290456) (w 0x1d43d582870486 0x5c0c781cf00d6 0x14c17e873902e6 0x63408a8539054e)) (q (w 0x13c60a40538006 0xc29c87fb0276 0x2240f28718809f 0x12c3fc805f16b2) (w 0x179c0e882a70022 0x166001818d022a 0x73c16d80490f55 0x1ce40b98651031e)))))) (q (q (q (q (w 0x454153805905fa 0x940298003031a 0x94c28481368093 0x5540dc88251202) (w 0x624326804f03fe 0x2014401813b182a 0x157c00880090ff6 0xc2d385fd0a72)) (q (w 0x2c0462f81368013 0x19a459586051202 0xb8c32681ff0212 0x17d400a404f982a) (w 0x136c4dd89c1182e 0xc153855d0c82 0x540278746802b 0x170c0a1815502ea))) (q (q (w 0xbf460a864d05b6 0x157c004873f0e92 0x2600185a70bfa 0xc6c0a38b0118bd) (w 0x141c32682c30a1e 0x201409d801588ae 0x14e42af87fb0ff2 0xbf400a873c809f)) (q (w 0x13c008873f0e92 0x2d7200ac0030abe 0x2ec06680cb0076 0x2400a403b8006) (w 0xa6c02485fd16ea 0x443fe40098006 0x200a00ac0030e82 0x202440281a10032)))) (q (q (w 0x2dd400980030ff2 0xc008829b0a72 0x8741b388028027 0x12600180111012) (w 0x1a0c055827d187d 0x18143438c0b006a 0x141c5848b0b0a1e 0x8d426b864d03ea)) (q (w 0x201429c813b1806 0xd63fd830b08b2 0x2d74420829f000d 0x6245628251175a) (w 0x141c22c85e30526 0xf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,53),(2,9076897086833690337467),(3,18777495630924891720333470386457337897),(4,72846230208941148703735872),(5,127008962437172),(6,74357129229057803380998276),(7,14631420108),(8,12953264180),(9,594280437793075160418269790248),(10,14362001472),(11,8560194579840212541480),(12,2292174759634386110750379888533544),(13,2292174756309397353416185234898948),(14,9798992004),(15,2069018729440621881818145087463442),(17,123709420126272),(18,15369683030),(20,313097166607872143826427107074548989091881),(21,72846340961486832418758809),(22,1044961018637942869),(23,508965038922063927),(24,34155733477834273975705662),(25,279806489102456397846158958633),(26,3894502447669623511774495955673129),(27,104465886666792),(28,17614339972784909714679224528248799298),(29,46246910207425675119935561),(31,33853686377764868942274592),(32,1835095),(34,712789),(35,8560140531147125874728),(36,594280437793160728808975163433),(37,1098968479300739124),(38,6912745519),(40,684626315781611612),(47,574473698178397806022343311400),(49,100609676443681),(50,1248992834102643217118120634384007391632236574),(52,33854018585813373099032620),(54,105007723020320),(62,110511187370024),(65,905311496299872308),(67,4132530095202631082006),(68,84121834545192),(69,77378373745325516384477342),(74,17614218290706688381977924330357768212),(76,33853834118356693554806844),(79,212945636062480596847296561156),(83,33853833920188962692202512),(86,6510100545),(87,132506789158952),(90,6778691657),(101,84122639949876),(102,84122639835188),(107,14647012062339440762884),(108,827469),(111,9076798001586788524070),(121,35738289045525),(122,4990062091780815136696132941717512),(123,423388398456643617),(125,1085491218207727668),(134,8855477612803689996489),(138,125905154768936),(143,1080990919061856388),(145,477434891244937247),(149,508960090381361169),(153,4362469407),(154,34156176055558711644823556),(155,33853944789819433645621292),(156,277332120254960645426268094510),(163,277331515718263861816842534956),(164,218259904036963),(169,12819292312),(172,463926290647719977),(176,8301935614672255844406),(178,10773132750418941878293),(179,8486502191232848289833),(180,132503634845736),(183,70126183859674299409661992),(184,106114751537192),(185,132504104607784),(187,8892402627247810994377),(188,125905155432500),(191,328789163828887569),(194,56628003282952),(198,132506789388328),(199,1044931881580167208),(201,53881774465043),(203,100617059360808),(204,128108474212392),(208,8855477612802010939432),(210,14362542165),(212,819750800901324841),(216,9003042494412235284497),(219,69521425950594337068081193),(224,132506789404712),(225,58337607492815641633226815),(226,6161955702528705462312),(227,152464613262206035820603251584587484479532),(229,2150175606163165502680491287306284),(231,1044931881714614312),(232,74357830277400643674472488),(234,132503030603816),(236,72543851180099201760755871),(238,1108011415368032308),(240,277329399876718607331272179758),(241,8892235975917911023656),(243,144296839372812731837691380616004783882244),(245,252569994480491213132006965298),(247,647239),(248,12483674284),(250,62127776047145),(251,689131016531509288),(252,5302198340),(258,1098981675118133300),(272,135252682399796),(274,1031424929914322984),(278,477437640024006711),(280,277331515718277365468026486828),(281,17613751703668870946134825588492484612),(282,53332018741279),(288,14610298719827592028177),(289,106115557081140),(290,62126769553453),(291,1031430429822206004),(293,262474421895003363621527306284),(295,6913040461),(297,277330607695589446404865884176),(298,8191322699275465728031),(299,72846230253995293899169938),(306,74357940782199408543555636),(307,968374534258720808),(308,15034138720),(312,2271899776763833066040989986439212),(313,7584096335),(316,123709689569425),(321,12282388532),(322,12550823988),(323,12013690932),(324,144291854118722097375731950729916395347972),(328,72846562326919316090921000),(331,604184865318312831692454404148),(333,100059853537332),(334,103365100077108),(336,126450682822708),(337,106115557072948),(338,9002857882567748780084),(339,16443547700),(341,508967238281019458),(347,12752183462),(348,6107603004),(351,6308683807),(352,7583834167),(353,753709),(354,125351036977204),(355,18611342124020509854078448249426264108),(359,1753240),(360,4169441598849547780161),(361,72846340961481333920702609),(363,1031427681042202664),(375,630853),(380,100062068449334),(381,9003096605238333579460),(382,10201342045),(385,7181353025),(389,508960089106145321),(392,279808000481118873212244410412),(395,1245277),(398,5167980614),(401,900803495941906526),(405,9076694401208206639236),(408,14362787894),(409,1842030526073380910),(415,127008492937348),(420,34156176199688194714189870),(423,72846340952475784269037701),(424,8302003220352303620249),(425,1085494519158644788),(427,968384434159108228),(429,262473514794756239832910438404),(431,69521425950593786372677695),(432,69521536631058230643253401),(439,55531042086985),(453,112163609419908),(478,15436791910),(481,8892344071655152689311),(483,135252212572212),(489,32989308706842),(502,15053020595190753755202),(505,2251609938311388875172779078991902),(509,4362584109),(520,262474421710517902988297093150),(521,463909248687333417),(538,77379554458557169173528735),(554,62127574949896),(561,2271892347914856037619194541916176),(568,135800693096500),(586,262468980880156775211914870828),(605,8892371100951109099721),(607,14899929286),(608,135254830145683),(615,4362526768),(621,1085494519158989007),(623,83572548182049),(625,454916894383218740),(631,14362869824),(641,807167736395659413863899660294),(643,53332488609865),(658,2150173131189928875084353894891550),(676,532511),(681,32038821863774984626946052),(682,8264789916149141192745),(691,7583809583),(697,1062977070777794724),(709,454916894383177780),(713,463918594737496105),(729,7382507575),(732,7181492262),(733,106113677393950),(734,62126769553449),(735,454914145604149284),(750,596759038729724023150615117876),(751,77380144857964065150337196),(755,9113736533433572950068),(761,1245249),(770,148380726114667955120609724848413004251156),(779,117660629778493),(799,968380035038961716),(815,905311496300437556),(823,1787965337157812228),(826,1823994134176776196),(827,1153045206041075745),(831,3186967),(835,262470492037476332793191841836),(836,17614015441850944126937938658496708638),(846,7248289851),(849,1783483730447679532),(851,1819512527466643500),(852,1842030525603495980),(863,12885590077),(868,3252551),(869,262471398990104467996261335084),(872,14647120165776485146642),(873,14610298737421724516418),(874,224307217989731),(880,6778691661),(882,6510313503),(883,968330549096013865),(892,8275500448898905409603325349347372),(897,33854018585804027250196524),(903,4169459614897324703799),(936,486444291267928137),(938,716156463324733573),(953,6778527789),(955,135254628819103),(957,6107603012),(958,689132665597231156),(962,31132644057447569260118047),(965,55531042119757),(969,8560316181430479790216),(970,87971199082548),(975,900803498021822473),(995,1031424930250530868),(996,127006345191476),(1004,118209782267956),(1042,33539064520742),(1049,7895895596213285339188),(1056,22542538678277),(1067,1245271),(1073,1013398437112299536),(1076,262472305868972654000351985694),(1077,4362526751),(1082,7584145470),(1087,123705729687688),(1101,6308765751),(1123,8449622213886123122823),(1124,123709488152735),(1128,35738154827793),(1142,35737819299878),(1148,55531444805705),(1150,35737349390367),(1163,486444291267928132),(1167,436900846203306001),(1174,8412616123095850721344),(1175,1080989267109191734),(1178,4132548110150963568702),(1183,454914145604223049),(1184,1153027620096827559),(1186,454910296508121096),(1189,454889953395261445),(1190,8412616117598292582454),(1195,53881573171255),(1196,7181353014),(1200,1941596),(1207,53332622876704),(1211,6241869886),(1214,7584129116),(1227,12886450351),(1228,8302025743298779676831),(1238,5839167508),(1246,60480052568102),(1250,7583948848),(1254,119988322814690197361541124),(1263,2150098843603716459575852614696964),(1265,9445746393866908729503),(1270,508942496182009897),(1271,10738671749),(1273,7248535643),(1277,936859236700323909),(1287,360328106927792145),(1294,1548373),(1311,1080973871933423697),(1318,8892393620597372223599),(1321,6778798125),(1328,6510305342),(1337,53332421550112),(1341,1826878),(1344,463926291654434857),(1354,753723),(1355,7584055341),(1356,401455),(1359,2287643990610569142309),(1361,35737282355232),(1362,463909248888660009),(1365,5704925261),(1381,4362559520),(1392,135254830145715),(1393,1548380),(1395,14429184071),(1396,109408789782566),(1411,794689),(1421,127008492937417),(1429,463901001410486308),(1454,32039928803546089866297350),(1466,67),(1467,696385),(1472,4362584096),(1477,1810497),(1487,905310946544746641),(1489,6510272577),(1499,110511657263239),(1500,14965727263),(1506,35738154885168),(1509,508967236401635369),(1523,7584129089),(1537,7583998029),(1541,262470492037476332793527459884),(1553,62129521336386),(1561,4362584095),(1563,454917444139032612),(1567,84023517582450822507380754),(1575,135255031505111),(1579,131956831281231),(1591,62129319714871),(1615,9076870068535266394247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690088 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7e25480bf003d 0x4c02480350ff1 0xa6c5ba80111012 0xc58380150012) (w 0x5c17e80508027 0xc3a681150332 0x68400c8746802f 0xa6c5ba80170e7a)) (q (w 0x54004874d0e92 0xc0098b070e72 0xd6c07f8a72802f 0x18140e584a1004e) (w 0x193413982c30b96 0x157c17e82350ca2 0x2dd41df873f0e92 0xa6c00a80090e9a))) (q (q (w 0x9f40f540198006 0x141c28781cb0692 0xc8c32681f5000e 0x1d242af82fd1806) (w 0x1cfc39e830b08b2 0x4c3a680170032 0x5414d8b750012 0x2e8c003c003160e)) (q (w 0x12ac00884ee8013 0x5e42b80138006 0x15c2003c009000e 0x2600182a712c2) (w 0xc15382970539 0x754468871e8033 0x22435f818f046e 0x4540c6804b00be)))) (q (q (q (w 0x443fd857b054e 0x1042013c0030e7e 0x9c1828c330b26 0x1fec003883f16ea) (w 0x9e001873f0022 0x9c18286bf0131 0x20fc42180110ff6 0x9e0018b750e7e)) (q (w 0x88201ac0030409 0xc15140498006 0x14600182a4809f 0x332029c0030195) (w 0xc14340598006 0x19e00182a680c3 0xa12035c0030505 0xc0bc406f8006))) (q (q (w 0x1ce001824280e3 0x197a03ac003078d 0xc3ca40778006 0x1fe00187c680f7) (w 0x1f22040c00309c5 0xc2f340858006 0x20e0018082811b 0x1772005c0030015)) (q (w 0xc3ec408f8006 0x24e00188328123 0x1df204bc00306a5 0xc2c5409b8006) (w 0x286001863e813b 0x91a051c00301f5 0xc09a40a58006 0x2ae00184708153))))) (q (q (q (q (w 0x42059c0030229 0xc0ee40118006 0x18e0018062816f 0xb5a025c0030095) (w 0xc11240b98006 0x2fe0018264817b 0x99a060c00302c9 0xc0d040c38006)) (q (w 0x32600182c4818f 0xa6a065c0030541 0xc0e840cd8006 0x664463805e8007) (w 0x33e05980670096 0xc145e281030675 0x34e4d6802481a3 0x5a40378a1d0069))) (q (q (w 0x12c02f8089031e 0x634059857b00ce 0x1b2c0a3869c806b 0xfec01684fb09d2) (w 0x157c32d85ef0bda 0x2cc5ba83050e92 0xb60138035031a 0x5bc18b8ae31281)) (q (w 0x1ce43308173039e 0x634059857b005a 0x1c01380350e86 0x4437387fe805b) (w 0xd6016800704d2 0x18641f185e115d1 0x2cac0de823700aa 0x170c16d805102aa)))) (q (q (q (w 0x62427f864d0ca2 0x95c029806108f6 0x95202fc0670b4e 0x14ac01440619772) (w 0x1b9c03087591192 0xa602f80110af6 0x19bc1778841094d 0x19436586a30f0a)) (q (w 0x64c312827d0086 0x15f447682b507f6 0x16cc55285ef0bda 0x16e402284ef060a) (w 0x2dd400880438312 0x9c01680350052 0x189413e82c68053 0x23b402681ef07f6))) (q (q (w 0xd60c48aa5060a 0x283c0c28a9504e1 0x1c2c3cf864d0586 0x153c225848109c2) (w 0xf0c29589e30e7a 0x157c03085bb0e5a 0xd439c87430cc2 0x1d240138b750abe)) (q (w 0x69401680070052 0x71a014c0270052 0x1be4199864f0572 0x160405580de805b) (w 0x13ec18e8aab0076 0x17bc62b83fb005a 0xc1432e865b0a1a 0x2dd42af80cf106a)))))) (q (q (q (q (q (w 0x219c00388590af6 0x9405980111012 0xa43a68027008a 0x219c2af8034805b) (w 0xd63a680111012 0x2edc03b807b0039 0xa401a802c8077 0x7c2014c02716ea)) (q (w 0x3c3818005041e 0x23c2e185d70d3a 0x226c1fd85e1085e 0x19043ff83050cb6) (w 0x157404b801109b6 0x214c3a1885904d2 0x16014800700ce 0x265c0b78237099d))) (q (q (w 0x95c04680190006 0x19c059818d0096 0xbac03440038022 0x26432e865b05ba) (w 0xc1443089348033 0x6410781a8805b 0x17842db8591193e 0xd3a01acb750cb6)) (q (w 0x14ac3bb833f00e2 0x13632084db0b36 0x15742cd86410069 0xc5ba8305005a) (w 0x3a001c029000a 0x178404785d7189e 0x1343ac83150cb6 0xc40184db0c82)))) (q (q (q (w 0xe00280110052 0xb6c0dc815500a1 0x6404c82390306 0x185c04c400f860a) (w 0xc277884b060a 0x9c0148b75008a 0xc4c09b40038022 0xe2c2f084030cb6)) (q (w 0x170c03882fb011e 0x2a5432680090586 0x1143a084bb062e 0xc3a3855d0b36) (w 0xa401380670abe 0x35c2a94003800a 0x31c570800e8013 0x226c286811f00b2))) (q (q (w 0x1144278641021a 0x21943a680111012 0xa4002800310ce 0xe5ba8067004e) (w 0x1632d85b710d1 0x3e32e8ae70825 0x13ec274852503c1 0xc5bb87e6804f)) (q (w 0x1ffa001c003019a 0xc3a180110582 0x31bc41e4029800e 0x1304006402d8006) (w 0x14ac3188637070e 0x170c39685710ae6 0x19c32d82ab062a 0x1d24014800316ea))))) (q (q (q (q (w 0x1d1c2f181990166 0x360018029019e 0xd42016cb770059 0x1d644648131086a) (w 0xb44018875062a 0x17f401480110cca 0x5c451f402d8006 0x194416d834d0386)) (q (w 0xbfc18a85bb062e 0x31bc32c873910ea 0x1c01687470bc6 0x3600680030bfa) (w 0x17f4006810d018d 0x4ca006c0290006 0x17a45e5402d8492 0xc142b34035889e))) (q (q (w 0xad40c989cc809b 0x16f2028c14901ae 0x17e001800d060a 0x17c18a88750195) (w 0x443fd40658006 0x2ba446440698e7e 0x1d64037c1890bc6 0x1cb2038c0111006)) (q (w 0x252037c74700de 0x1de32d865d0bd2 0x17c032807100dd 0x1960018029001a) (w 0x17c3fc80110e79 0x17f40148065021a 0x180407a406f8006 0x142f089f30bfe)))) (q (q (q (w 0x1c622a865b0cba 0x1a2044c0110e7d 0xdd4281408d80be 0x1b24028800100ba) (w 0x148c28e85b70da6 0x618a82bf0cb6 0x1c644f1877704f1 0x4443186650eb2)) (q (w 0x16c02e801a80a3 0x1dc00280710996 0x16601865d0ace 0x6e1ba80c50951) (w 0x6c05482890ce9 0x1aa435386d50326 0xc4c27f864d152e 0x1443a48005061a))) (q (q (w 0x12ac2bd8c030002 0x2340d885fd0c82 0x157c032855d00de 0x340038b7500ce) (w 0x602f80030052 0x1d7c11b811d0675 0x1f4182887f031e 0x66405982cf00d2)) (q (w 0x1140124005904e 0x160008029000a 0xcbc18286bf13d9 0x36002800300d2) (w 0x15bc247836b0941 0xc4432685c30692 0x196c4e2824505ba 0x27b4424855d0b3a))))))) (q (q (q (q (q (q (w 0xc141248c6f009a 0x11442580231052 0xc5ba8067001a 0x1600280010052) (w 0x20fc01780c70779 0xefc00185fd008a 0x360008025000a 0x6e07980d116b9)) (q (w 0x17413f81fb0465 0x6fc47681b9104a 0x61c182801a805f 0x13418289ed005e) (w 0x340018249006a 0x20dc42580290046 0x226a00dc0050002 0x1c3c01984ef0cae))) (q (q (w 0x11441f873f0022 0x340008b750abe 0x600d80050006 0x1d52002c10d019d) (w 0x19c0d8400d80b2 0xc2fe80048037 0x1600080070fd6 0x8e00185fd018d)) (q (w 0xbfc18483610ead 0x1401187ef10ea 0x1fac39b80cd0006 0x762002c0070002) (w 0x112c01687570262 0x4343f785e31796 0x33419780030bfa 0x43f580050e6e)))) (q (q (q (w 0xb40664023800e 0x15ec1af88748053 0x1fbc006811e805b 0x17f400d8717005a) (w 0xa43ab81310a56 0xc00280230fca 0x1c00087eb0e6e 0x11a000c0010662)) (q (w 0x210c39f809b031a 0x405e80b90166 0x1fc025801c8007 0x1600080b300ce) (w 0x1e0008ae30171 0xe001800d89fe 0x30c0028317000d 0x20fc16840058002))) (q (q (w 0x20f40028837101a 0xe00180010016 0x1405e80bb01a5 0x292001c0010006) (w 0x2e43fd8073032e 0xe00680030002 0x18c02482ed00d9 0x1e00080058c8a)) (q (w 0x1ac03f832b097d 0xbfc53d80010c8a 0x19140338049017e 0x1c012400d8002) (w 0x8e411f8230800f 0xcf432783390ca2 0x18c001855f05da 0x203441e82d10002))))) (q (q (q (q (w 0x1c000800b107e 0x1a4001c007008a 0x2e008800c800f 0xc00580b70e71) (w 0x601280010c8a 0x60008045000d 0xb4a001c86b0ec5 0x2c1c41c40078b42)) (q (w 0xd5c3c9400b8ff6 0x1f4074805300b2 0x214a006c001015e 0x1faa003c0070dce) (w 0xfcc2d940038006 0xc1427e89770cba 0x30fc33f868a8037 0x189424881fd0182))) (q (q (w 0x128425489170b7e 0x1b84434402386e6 0x20ac00d8022804b 0xc1442a8851001a) (w 0x8e0008743020e 0x1e18280070aa9 0x3ca012c8f90049 0x12a42df8625153e)) (q (w 0x20ac1b9801b0942 0xc0838023000e 0x216442a8743060a 0x2dd458388510fd6) (w 0xc2001c0010016 0xc5ba830514c2 0xec3f240078016 0x1c5c2a2812d08b2)))) (q (q (q (w 0x1cdc17c812b0252 0x2dd409180070eae 0x2142003c3030006 0xc0c00380011846) (w 0x247a001c00316ea 0x46c04140078a2e 0x14c02c83568037 0x25bc28680e9097e)) (q (w 0x6e3ff807d0036 0x6c011c0810ff1 0x43ff87391002 0x12a41ab89fa8037) (w 0x1e405d805300b2 0x49c2258719173e 0xa627985410a7e 0x2c6c1c88a811005))) (q (q (w 0x2004014850d097e 0x6d40f340298002 0x1a243c583cf003e 0x141c0fe815f0ac6) (w 0x24b43a885bf127e 0x1b943ac80290ff2 0x2dd439c84f30036 0x1ffc40287e11002)) (q (w 0xe000800b0006 0x3a402980590039 0x24200dc0c300fa 0x191403a8b1b036e) (w 0x7e0028002803b 0x1ce4400801b0045 0x7401140298002 0xbfc014865d0a1a)))))) (q (q (q (q (q (w 0x440086450092 0xc005801f0ffe 0x211440880ac8007 0x224001c0030ffa) (w 0x29cc28780f68017 0x112c526865a803f 0x137c00385451816 0x1d1c1d681e30e16)) (q (w 0x2bc2e1801f0496 0x1d34326836b02e6 0xbd417186e1013a 0x3245ba86511846) (w 0x40088749065e 0xc005801105fa 0x1c040873c800f 0x2c008832f0192))) (q (q (w 0x1cb2003c0010006 0x2dd406680a1046a 0x1c008832f003f 0x443a180030016) (w 0x15c33740078006 0x6f454c82530482 0x64c4ab89df0372 0x12841be85650ac2)) (q (w 0x19344be82c30396 0x1d245ba82fd0dc2 0x419780c90022 0x7e008832f003e) (w 0x8e3658159004d 0x2c003801f0e85 0xcbc00a80030022 0x201461140038006)))) (q (q (q (w 0xe0208002800f 0x205c29c886b0821 0x324001830510ba 0x1684015400b8002) (w 0xc140058934803f 0x442e88170192 0x6c53d801c8017 0x76322804905fe)) (q (w 0x2c3f680050191 0x20ea002c001108e 0x4002800b808a 0x3ac4f781f6800b) (w 0x1d72013c13100f6 0x14435875f016a 0xa60068003004e 0xaec3ae82ff0049))) (q (q (w 0x1d7c035801b0c8a 0x2dd429c85490eae 0xa44ac8003004e 0xec414401b800a) (w 0x21ac3b08131004a 0x212c00280030a72 0x1a1a013c305106e 0x10bc28e8019049e)) (q (w 0x23f432d865d1532 0x143b98acb0612 0xcbc30b83388053 0x2aa016c0630057) (w 0x12415b8093038a 0x4c401682ff006e 0x212c00180290ec2 0x6c013833100c6))))) (q (q (q (q (w 0x2ddc421401b96ea 0xf404f401b8036 0x6fc0dc88ed0042 0x21c11c81830216) (w 0x9e44d8019007e 0x1dcc5ba83050dce 0x1fba014c0050606 0xc29c801f0822)) (q (w 0xb401287e4805b 0xb618180030a72 0x4c423d8b8b1331 0x1dec1f6402f8006) (w 0x1f944a6836f03f2 0xc1c18086a9005e 0x1dcc3f38757005a 0x59a016c0010606))) (q (q (w 0x197400c850d0af6 0x12403a82bd05fe 0x1ac03186451546 0x1fd42a4802c8033) (w 0xc0c5ba80290032 0x9a00cc0050036 0xcbc5ba83050086 0x1400d83030ee6)) (q (w 0x1252013c019106e 0x6044de85ed05da 0xbfc04282b71092 0x18c5518acb0056) (w 0x6441b80270662 0x2dd400d87730606 0x1fea00cc5f3000a 0x4400687f9016a)))) (q (q (q (w 0x60c54c817e801b 0xdbc01c813908c6 0x7c3fd87f9125a 0x196c291851d1006) (w 0x14e418a82bf00c2 0x34402800316ea 0x6400a80111012 0x251200dc001000a)) (q (w 0x1fec3fc80eb00aa 0xe445408803003e 0x6c3ac81311192 0xc00a8005001a) (w 0x3600c80111012 0x1fec05a801d02c1 0xc008800d0fc2 0x3600c8015000a))) (q (q (w 0x6e23d80af0521 0x1b444a28021186d 0xac4058858101ae 0x1b4c13e8957055e) (w 0x15641278a530496 0x197428e85230cb6 0x13c045401d862a 0x70400e8746803f)) (q (w 0x178400d85df0e7a 0xc543a48b750cb6 0x5cc051801f0e5a 0x400186610552) (w 0x5dc00787468037 0x2a644a58008801f 0x4e436981d70306 0x1cf2004c315000a)))))))) (q (q (q (q (w 0x1784004800f003a 0x196c28685230a3a 0x1d245ba8315057e 0x1ce43a6801b01b2) (w 0x1400c8015001a 0x302c01182c28013 0x23e40fc8313061a 0x1cfc39e8373004a)) (q (w 0x364004872d0786 0x545ba85390036 0x1ce43a68749000a 0x2600680030032) (w 0x33432281530091 0x6400a800d0012 0x3e41e980a68013 0x2e043288337024a))) (q (q (w 0xcbc18286bf07f6 0x360048045107e 0x13b4042824b0779 0x3e32882ff0a02) (w 0x1afc5c08acb0ee6 0x20fc006833100c6 0x140228b750956 0x1cfa006c32f0012)) (q (w 0x24022800d0026 0x242c9822c801b 0x1afc0078b808027 0x4c19880631596) (w 0x1142558b75107e 0x140068773065e 0x4440240058012 0x5c004400d8e92)))) (q (q (q (w 0x19dc19c4005800a 0xbb4001865d0ca2 0x17f433283050007 0x1f9a004c32f000a) (w 0x17a416e82eb0d96 0x1934155864f0bd6 0x142fe8959125e 0x26004800116ea)) (q (w 0x191402482ff0005 0xb7417583108007 0x20dc327864d0556 0x2dd400288470b8a) (w 0x400482a912b2 0x17f400486650006 0x1d12001c32f000a 0x1c40040098022))) (q (q (w 0x45ba80050006 0xc00080088007 0x1e0068c228007 0x2dd40018c230009) (w 0x171432684ff107e 0x40058003000a 0xe0028be70003 0x40028b75000d)) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h12 h14 h28 h44 h52 h58 h59 h60 h62 h63 h64 h75 h92 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4071,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),Z2863⟩,⟨Z289,Z1256,Z2057,Z3424⟩,⟨(R u14 Z684 14),(R u63 Z1557 63),(R u62 (R u14 Z2349 14) 62),Z3824⟩,⟨Z936,Z1737,Z2613,Z3990⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4094,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1154 u151 151),(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨Z402,(R Z1337 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3519⟩,⟨Z785,Z1585,(R u63 Z2401 63),Z3908⟩,⟨Z972,Z1785,Z2679,Z4006⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4119 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1194,(R u101 Z1997 101),(R u121 Z3039 121)⟩,⟨Z469,(R Z1393 u75 75),(R (R Z2219 u75 75) u108 108),Z3639⟩,⟨(R Z827 u78 78),Z1640,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3930 u12 12)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1819,(R u101 (R u85 Z2746 85) 101),Z4028⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4148,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1222,Z2034,Z3310⟩,⟨(R Z534 u12 12),(R u62 Z1507 62),Z2329,Z3701⟩,⟨Z901,(R u37 (R u1 Z1678 1) 37),Z2547,Z3971⟩,⟨(R u85 Z1060 85),(R Z1868 u108 108),Z2806,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4075,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R u37 Z1908 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z344,(R u121 Z1274 121),Z2061,Z3430⟩,⟨Z727,(R u63 Z1563 63),(R (R (R Z2380 u78 78) u106 106) u126 126),Z3868⟩,⟨Z945,Z1757,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3994⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4104,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1166 85),(R u37 Z1961 37),(R u121 Z2930 121)⟩,⟨Z406,Z1341,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3525⟩,⟨(R u14 Z793 14),(R Z1601 u127 127),Z2413,Z3913⟩,⟨Z983,Z1796,Z2686,Z4010⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4126,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1200,Z2009,(R (R Z3155 u126 126) u127 127)⟩,⟨Z479,(R u21 Z1458 21),Z2276,Z3645⟩,⟨(R u21 (R u1 Z847 1) 21),Z1647,Z2476,(R Z3934 u12 12)⟩,⟨Z1022,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2766,Z4035⟩⟩,⟨⟨⟨Z176,Z4155,Z176,Z176⟩,Z1227,Z2044,Z3317⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R u14 Z1514 14),(R u62 Z2335 62),Z3756⟩,⟨Z908,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3975⟩,⟨(R u85 Z1066 85),(R u37 Z1880 37),(R u63 Z2814 63),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),(R u37 Z1915 37),Z2902⟩,⟨Z353,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2074 57),Z3493⟩,⟨(R Z771 u75 75),Z1570,Z2386,Z3899⟩,⟨Z957,Z1765,Z2642,Z3998⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4108,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1170 85),(R u37 Z1974 37),(R u121 Z2936 121)⟩,⟨(R u1 Z421 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2188,Z3560⟩,⟨Z810,Z1608,Z2426,(R Z3921 u12 12)⟩,⟨Z989,Z1801,(R Z2698 u124 124),Z4020⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4133,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1205,Z2020,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z524,(R u85 Z1481 85),(R (R Z2299 u61 61) u173 173),Z3663⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1655 u92 92),Z2485,Z3962⟩,⟨(R Z1039 u92 92),Z1845,(R u62 Z2770 62),(R Z4039 u106 106)⟩⟩,⟨⟨Z181,Z1231,Z2048,Z3322⟩,⟨Z660,(R u62 Z1518 62),(R u62 Z2341 62),Z3773⟩,⟨Z924,Z1725,Z2589,Z3982⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1890 101),Z2829,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1141 21),(R u101 Z1935 101),Z2908⟩,⟨Z398,Z1322,(R u121 Z2102 121),Z3501⟩,⟨(R Z776 u75 75),Z1574,(R u63 Z2392 63),Z3903⟩,⟨Z968,Z1773,Z2646,Z4002⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4115 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1187,(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨(R Z455 u75 75),(R Z1389 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3611⟩,⟨Z820,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2435,(R Z3925 u12 12)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1813,(R u37 (R u21 Z2719 21) 37),Z4024⟩⟩,⟨⟨⟨Z148,Z4137,Z148,Z148⟩,Z1216,Z2028,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z530,(R u85 Z1493 85),(R u101 Z2313 101),Z3689⟩,⟨Z896,Z1659,(R u57 Z2490 57),Z3966⟩,⟨(R u21 Z1046 21),Z1854,Z2792,Z4043⟩⟩,⟨⟨Z185,(R u57 Z1242 57),Z2052,Z3327⟩,⟨(R u14 Z675 14),Z1537,(R u62 (R u14 Z2345 14) 62),Z3817⟩,⟨Z929,Z1729,Z2593,Z3986⟩,⟨(R u21 Z1080 21),(R u101 Z1895 101),(R Z2856 u127 127),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4072,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1104 85),Z1905,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R (R Z298 u69 69) u78 78),(R u121 Z1265 121),Z2058,Z3425⟩,⟨(R u14 Z687 14),Z1559,(R (R Z2376 u106 106) u126 126),Z3825⟩,⟨Z941,Z1750,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3991⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4095,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),Z1958,(R u57 Z2927 57)⟩,⟨Z403,(R Z1338 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3521⟩,⟨Z787,Z1587,(R u63 Z2402 63),Z3909⟩,⟨Z979,Z1787,Z2680,Z4007⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4120 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1195,(R u101 Z1998 101),(R u121 Z3040 121)⟩,⟨(R u14 Z476 14),Z1447,(R (R Z2220 u75 75) u108 108),Z3641⟩,⟨Z830,Z1641,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3931 u12 12)⟩,⟨Z1016,Z1822,Z2753,Z4029⟩⟩,⟨⟨⟨Z172,Z4149,Z172,Z172⟩,Z1223,Z2035,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨(R (R Z612 u75 75) u92 92),(R u62 (R u14 Z1510 14) 62),Z2330,Z3703⟩,⟨Z903,(R u101 (R u65 Z1692 65) 101),Z2548,Z3972⟩,⟨(R u85 Z1061 85),(R Z1869 u108 108),(R u63 Z2811 63),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R u37 Z1910 37),Z2888⟩,⟨(R Z347 u69 69),(R u121 Z1277 121),Z2064,Z3488⟩,⟨Z731,Z1565,(R (R (R Z2381 u78 78) u106 106) u126 126),(R Z3895 u12 12)⟩,⟨Z946,(R Z1760 u106 106),Z2627,(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4105,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1167 85),(R u37 Z1969 37),(R u121 Z2932 121)⟩,⟨(R u1 Z408 1),Z1353,Z2170,Z3545⟩,⟨Z797,(R Z1603 u127 127),Z2415,Z3914⟩,⟨Z984,Z1797,Z2689,Z4017⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4127,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1201,Z2011,(R u62 Z3178 62)⟩,⟨Z488,(R (R Z1470 u61 61) u157 157),(R u37 Z2278 37),Z3649⟩,⟨(R u21 (R u1 Z849 1) 21),Z1652,(R Z2482 u108 108),(R Z3935 u12 12)⟩,⟨Z1028,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u62 Z2767 62),Z4036⟩⟩,⟨⟨Z177,Z1228,Z2045,Z3318⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R u62 Z1515 62),(R u14 Z2336 14),Z3765⟩,⟨Z920,Z1712,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3976⟩,⟨(R u85 Z1068 85),(R u37 Z1885 37),(R u63 Z2815 63),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1131 21),(R u101 Z1932 101),Z2903⟩,⟨(R Z375 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2076 57),Z3495⟩,⟨(R Z772 u75 75),(R u63 Z1571 63),(R u63 Z2388 63),Z3900⟩,⟨Z959,Z1770,Z2643,Z3999⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4109,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),(R Z1983 u167 167),(R u121 Z2937 121)⟩,⟨(R u65 Z437 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3561⟩,⟨Z811,Z1609,(R Z2429 u127 127),(R Z3922 u12 12)⟩,⟨Z990,Z1808,Z2700,Z4021⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4134,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1206,Z2022,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨Z525,(R u85 Z1487 85),(R u101 Z2304 101),Z3665⟩,⟨(R u85 (R u65 Z875 65) 85),Z1656,(R Z2486 u108 108),Z3963⟩,⟨(R Z1040 u92 92),Z1847,(R u62 Z2771 62),Z4040⟩⟩,⟨⟨Z182,Z1232,Z2049,Z3323⟩,⟨(R (R Z669 u69 69) u78 78),(R u62 (R u14 Z1519 14) 62),(R u14 Z2342 14),Z3774⟩,⟨Z926,Z1726,Z2590,Z3983⟩,⟨Z1076,(R u101 Z1891 101),Z2838,Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4090,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1142 21),(R u101 Z1936 101),Z2909⟩,⟨Z399,Z1334,(R u121 Z2106 121),Z3505⟩,⟨Z777,Z1580,(R u63 Z2394 63),Z3905⟩,⟨Z969,Z1774,Z2674,Z4003⟩⟩,⟨⟨⟨Z88,(R Z4116 u106 106),Z88,Z88⟩,Z1188,(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨Z459,(R (R Z1390 u75 75) u92 92),Z2207,Z3613⟩,⟨Z821,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2437,(R Z3927 u12 12)⟩,⟨(R (R Z1012 u52 52) u148 148),Z1814,(R u101 (R u85 Z2736 85) 101),Z4025⟩⟩,⟨⟨⟨Z151,Z4141,Z151,Z151⟩,Z1217,Z2029,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z531,Z1500,(R u101 Z2317 101),Z3690⟩,⟨Z897,(R u37 (R u1 Z1666 1) 37),Z2511,Z3968⟩,⟨(R u21 Z1052 21),(R Z1865 u108 108),Z2795,Z4044⟩⟩,⟨⟨Z186,(R u57 Z1245 57),Z2054,Z3328⟩,⟨(R u14 Z677 14),(R (R Z1550 u78 78) u126 126),(R u62 Z2346 62),Z3820⟩,⟨Z930,Z1730,Z2594,Z3987⟩,⟨(R u21 Z1081 21),(R u101 Z1896 101),(R Z2858 u127 127),(R Z4068 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4073,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1105 85),(R u37 Z1906 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z331,(R u121 Z1268 121),Z2059,Z3427⟩,⟨(R u14 Z690 14),(R u63 Z1560 63),(R (R (R Z2378 u78 78) u106 106) u126 126),Z3854⟩,⟨Z943,Z1751,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3992⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4096,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1157 85),(R u37 Z1959 37),(R u57 Z2928 57)⟩,⟨Z404,Z1339,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3522⟩,⟨(R u14 Z791 14),Z1591,Z2404,Z3911⟩,⟨Z980,Z1788,Z2683,Z4008⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1197,(R u101 Z1999 101),(R u121 Z3041 121)⟩,⟨(R u14 Z477 14),(R u21 Z1449 21),(R (R Z2221 u75 75) u108 108),Z3642⟩,⟨(R u21 (R u1 Z836 1) 21),Z1642,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3932 u12 12)⟩,⟨Z1018,Z1825,(R u62 Z2764 62),Z4030⟩⟩,⟨⟨⟨Z174,Z4150,Z174,Z174⟩,Z1225,Z2042,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨(R (R Z613 u75 75) u108 108),(R u14 Z1512 14),(R u62 Z2332 62),Z3704⟩,⟨Z904,(R u101 (R u65 Z1698 65) 101),Z2560,Z3973⟩,⟨(R u85 Z1062 85),(R Z1870 u108 108),Z2812,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4081 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1111 85),(R u37 Z1911 37),Z2890⟩,⟨(R Z349 u69 69),Z1288,(R u57 Z2067 57),Z3489⟩,⟨Z736,(R u63 Z1566 63),Z2382,Z3897⟩,⟨Z954,(R Z1762 u106 106),Z2630,(R Z3996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4106,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),(R u37 Z1970 37),(R u121 Z2933 121)⟩,⟨(R u1 Z414 1),Z1358,Z2183,Z3546⟩,⟨Z808,(R Z1605 u127 127),Z2417,(R Z3919 u12 12)⟩,⟨Z985,Z1799,Z2692,Z4018⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4128,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1202,Z2016,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z499,(R u85 Z1475 85),(R u37 Z2281 37),Z3651⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1653 u92 92),(R Z2483 u108 108),(R Z3936 u12 12)⟩,⟨(R Z1036 u92 92),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u62 Z2768 62),Z4037⟩⟩,⟨⟨Z178,Z1229,Z2046,Z3319⟩,⟨(R (R Z617 u92 92) u108 108),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z2339 14) 62),Z3767⟩,⟨Z922,Z1723,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3977⟩,⟨(R u85 Z1069 85),(R u37 (R Z1888 u5 5) 37),(R u63 Z2823 63),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4086,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1133 21),(R u101 Z1933 101),Z2906⟩,⟨(R Z377 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2080 57),Z3496⟩,⟨(R Z773 u75 75),(R u63 Z1572 63),Z2389,Z3901⟩,⟨Z962,Z1771,Z2644,Z4000⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4110,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1180,(R u101 Z1985 101),(R u121 Z2938 121)⟩,⟨(R u65 Z440 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3608⟩,⟨Z812,Z1614,(R Z2432 u127 127),(R Z3923 u12 12)⟩,⟨Z992,Z1810,(R u37 (R u21 Z2710 21) 37),Z4022⟩⟩,⟨⟨⟨Z141,Z4135,Z141,Z141⟩,Z1213,Z2023,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z528,(R u85 Z1488 85),(R u101 Z2307 101),Z3668⟩,⟨Z883,(R Z1657 u92 92),(R Z2487 u108 108),Z3964⟩,⟨(R Z1041 u92 92),Z1848,Z2776,Z4041⟩⟩,⟨⟨Z183,Z1235,Z2050,Z3325⟩,⟨(R u14 Z672 14),(R u62 (R u14 Z1520 14) 62),(R u62 Z2343 62),Z3810⟩,⟨Z927,Z1727,Z2591,Z3984⟩,⟨(R u21 Z1077 21),(R u101 Z1892 101),Z2839,Z4061⟩⟩⟩,⟨⟨⟨⟨Z35,Z4092,Z35,Z35⟩,(R u21 Z1143 21),(R u101 Z1937 101),Z2910⟩,⟨Z400,(R Z1335 u92 92),Z2124,Z3506⟩,⟨(R u14 Z780 14),Z1582,(R u63 Z2398 63),Z3906⟩,⟨Z970,Z1775,Z2676,Z4004⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4117 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1189,(R u101 Z1995 101),(R u121 Z2945 121)⟩,⟨(R u14 Z465 14),(R (R Z1391 u75 75) u92 92),(R Z2217 u108 108),Z3632⟩,⟨Z822,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2439,(R Z3928 u12 12)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1817,(R u101 (R u85 Z2742 85) 101),Z4026⟩⟩,⟨⟨⟨Z157,Z4142,Z157,Z157⟩,Z1219,Z2030,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z532,(R u62 Z1504 62),(R u101 Z2322 101),Z3694⟩,⟨Z898,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3969⟩,⟨(R u21 Z1057 21),(R Z1866 u108 108),(R Z2803 u126 126),Z4045⟩⟩,⟨⟨Z187,(R u57 Z1248 57),Z2055,Z3351⟩,⟨(R u14 Z678 14),(R (R Z1551 u78 78) u126 126),(R u14 Z2347 14),Z3821⟩,⟨Z932,Z1732,Z2606,Z3988⟩,⟨(R u21 Z1083 21),(R u101 Z1898 101),Z2859,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4074,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1107 85),(R u37 Z1907 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z334,(R u121 Z1271 121),Z2060,Z3428⟩,⟨Z724,(R u63 Z1562 63),(R (R Z2379 u78 78) u126 126),Z3866⟩,⟨Z944,Z1754,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3993⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4103 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1159 85),(R u37 Z1960 37),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z405,(R Z1340 u92 92),(R (R Z2142 u58 58) u170 170),Z3524⟩,⟨(R u14 Z792 14),Z1596,Z2409,Z3912⟩,⟨Z982,Z1791,Z2685,Z4009⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4125,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1199,(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨(R u14 Z478 14),(R u21 Z1452 21),(R Z2222 u75 75),Z3644⟩,⟨(R u21 (R u1 Z842 1) 21),Z1646,Z2475,(R Z3933 u12 12)⟩,⟨Z1021,Z1831,Z2765,Z4034⟩⟩,⟨⟨⟨Z175,Z4154,Z175,Z175⟩,Z1226,Z2043,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R u62 Z1513 62),(R u14 Z2333 14),Z3752⟩,⟨Z906,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3974⟩,⟨(R u85 Z1064 85),(R u37 Z1875 37),Z2813,(R Z4054 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4082 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R u37 Z1913 37),Z2895⟩,⟨(R Z352 u69 69),Z1305,(R u57 Z2070 57),Z3491⟩,⟨Z742,(R u63 Z1569 63),(R u63 Z2385 63),Z3898⟩,⟨Z956,(R Z1763 u106 106),Z2641,Z3997⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4107,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1169 85),(R u37 Z1972 37),(R u121 Z2934 121)⟩,⟨(R u1 Z420 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2185,Z3559⟩,⟨Z809,Z1606,Z2421,(R Z3920 u12 12)⟩,⟨Z988,Z1800,(R Z2694 u124 124),Z4019⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4129,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1203,Z2017,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R Z510 u78 78) u106 106),(R u85 Z1478 85),(R u37 Z2287 37),Z3661⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1654 u92 92),(R Z2484 u108 108),Z3961⟩,⟨(R Z1037 u92 92),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2769,Z4038⟩⟩,⟨⟨Z180,Z1230,Z2047,Z3321⟩,⟨(R u14 Z621 14),(R u14 Z1517 14),Z2340,Z3769⟩,⟨Z923,Z1724,Z2588,Z3981⟩,⟨(R u85 Z1073 85),(R u101 Z1889 101),(R u63 Z2824 63),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4087,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1140 21),(R u101 Z1934 101),Z2907⟩,⟨Z386,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2086,Z3500⟩,⟨(R Z775 u75 75),(R u63 Z1573 63),(R u63 Z2390 63),Z3902⟩,⟨Z967,Z1772,Z2645,Z4001⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4114 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨(R u65 Z441 65),(R (R Z1388 u75 75) u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3610⟩,⟨Z813,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2434 u127 127),(R Z3924 u12 12)⟩,⟨Z995,Z1811,(R u37 (R u21 Z2716 21) 37),(R Z4023 u106 106)⟩⟩,⟨⟨⟨Z147,Z4136,Z147,Z147⟩,Z1215,Z2026,(R u63 Z3231 63)⟩,⟨Z529,(R u85 Z1490 85),(R u101 Z2311 101),Z3670⟩,⟨Z894,(R Z1658 u92 92),Z2488,Z3965⟩,⟨(R u21 Z1044 21),Z1850,Z2791,Z4042⟩⟩,⟨⟨Z184,(R u57 Z1239 57),Z2051,Z3326⟩,⟨(R u14 Z674 14),Z1527,(R u14 Z2344 14),Z3816⟩,⟨Z928,Z1728,Z2592,Z3985⟩,⟨(R u21 Z1078 21),(R u101 Z1894 101),(R Z2853 u127 127),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4093,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1144 21),(R u101 Z1938 101),Z2911⟩,⟨Z401,(R Z1336 u92 92),Z2135,Z3517⟩,⟨(R u14 Z781 14),Z1584,(R u63 Z2399 63),(R Z3907 u106 106)⟩,⟨Z971,Z1782,Z2677,Z4005⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4118 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1193,(R u101 Z1996 101),(R u121 Z2981 121)⟩,⟨(R u14 Z466 14),(R (R Z1392 u75 75) u92 92),(R (R Z2218 u75 75) u108 108),Z3635⟩,⟨Z823,Z1634,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3929 u12 12) u106 106)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1818,(R u101 (R u85 Z2745 85) 101),Z4027⟩⟩,⟨⟨⟨Z160,Z4143,Z160,Z160⟩,Z1221,Z2031,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z533 u12 12),(R u14 Z1506 14),Z2325,Z3696⟩,⟨Z899,(R u37 (R u1 Z1677 1) 37),Z2541,(R Z3970 u106 106)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1867,(R Z2804 u126 126),Z4046⟩⟩,⟨⟨Z190,(R u57 Z1251 57),Z2056,Z3422⟩,⟨(R u14 Z683 14),Z1553,(R u62 (R u14 Z2348 14) 62),Z3823⟩,⟨Z934,Z1735,Z2607,Z3989⟩,⟨(R u21 Z1085 21),(R u101 Z1901 101),Z2862,Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
