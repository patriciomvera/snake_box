import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2673579 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1098977826827436180) (lf 139104396091621) (lf 126456051843126)) (node (lf 1543675923) (lf 141300197728417) (lf 2056315) (lf 1543675923)) (node (lf 12953329809) (lf 14966972615) (lf 3424565) (lf 12953329809)) (node (lf 12685025453) (lf 193520556802080) (lf 3219847) (lf 12685025453))) (node (node (lf 11074084997) (lf 8254890043) (lf 131407143362735) (lf 16913031292)) (node (lf 14295670933) (lf 11953868503918561476612) (lf 9445872513900345131196) (lf 14295670933)) (node (lf 125905692598437) (lf 14295916691) (lf 3227973) (lf 125905692598437)) (node (lf 11745419407) (lf 9003074085041039229124) (lf 13087408144) (lf 11745419407))) (node (node (lf 13355901063) (lf 106115557138605) (lf 1007667) (lf 131955623329876)) (node (lf 1237141) (lf 127008023109831) (lf 141303956119745) (lf 1237141)) (node (lf 96218610196615) (lf 9076798001593970114710) (lf 3473751) (lf 96218610196615)) (node (lf 132503030849705) (lf 136904835916005) (lf 1597603) (lf 132503030849705))) (node (node (lf 25840603766799) (lf 106115691372703) (lf 1728691) (lf 138553766936676)) (node (lf 7010483411371519295630) (lf 6241755205) (lf 3383707) (lf 7010483411371519295630)) (node (lf 1044928033423917192) (lf 53332555817045) (lf 3359079) (lf 1044928033423917192)) (node (lf 3959873587) (lf 136904835670185) (lf 105565196386356) (lf 3959873587)))) (node (node (node (lf 1597573) (lf 1396149973036711974) (lf 139104127590605) (lf 13087801408)) (node (lf 10403111059) (lf 1153027620231053472) (lf 1007707) (lf 10403111059)) (node (lf 1351843) (lf 16040714383) (lf 3408183) (lf 1351843)) (node (lf 15906218149) (lf 15101321437) (lf 3441021) (lf 15906218149))) (node (node (lf 13221666949) (lf 16845889723) (lf 62129856946225) (lf 15302459492)) (node (lf 47832447049751) (lf 125907571875973) (lf 9445872510601273245884) (lf 47832447049751)) (node (lf 99517413499013) (lf 1744981) (lf 3244363) (lf 99517413499013)) (node (lf 8781505959783715618958) (lf 1892455) (lf 131951059927056) (lf 8781505959783715618958))) (node (node (lf 9731907719) (lf 1135012671898730668) (lf 1666398938913718322) (lf 125358687682646)) (node (lf 1220745) (lf 13490512069) (lf 3162371) (lf 1220745)) (node (lf 127004935774343) (lf 2040023) (lf 3391835) (lf 127004935774343)) (node (lf 106114751766697) (lf 132506789404873) (lf 14228414548) (lf 106114751766697))) (node (node (lf 96217938911367) (lf 864796144299327662) (lf 16712114357) (lf 16913358972)) (node (lf 1318945) (lf 14832738501) (lf 3178789) (lf 1318945)) (node (lf 1433773) (lf 6510321749) (lf 3506535) (lf 1433773)) (node (lf 12148170899) (lf 1007723) (lf 123157382692916) (lf 12148170899)))) (node (node (node (lf 1597587) (lf 100617327796375) (lf 9298226494919463764140) (lf 123158187999296)) (node (lf 5704425491) (lf 811075) (lf 16980598971) (lf 5704425491)) (node (lf 1351717) (lf 132505178595529) (lf 3522871) (lf 1351717)) (node (lf 4228259887) (lf 106993846205060452603936802) (lf 3408255) (lf 4228259887))) (node (node (lf 4764917767) (lf 68723570860085) (lf 141303419363565) (lf 16107765872)) (node (lf 12282159251) (lf 7822338331541218279556) (lf 25636487230) (lf 12282159251)) (node (lf 6641602578041397330052) (lf 1531270608053633044) (lf 3391829) (lf 6641602578041397330052)) (node (lf 35737416605737) (lf 131407143297191) (lf 13423067166) (lf 35737416605737))) (node (node (lf 11342520453) (lf 4362592287) (lf 2007251) (lf 126458870415456)) (node (lf 120409073901723) (lf 1695949) (lf 3252619) (lf 120409073901723)) (node (lf 8486285992611741450374) (lf 2040021) (lf 3473761) (lf 8486285992611741450374)) (node (lf 132503030833297) (lf 136905372803301) (lf 2031651) (lf 132503030833297))) (node (node (lf 1187857) (lf 35738356260897) (lf 16443547829) (lf 1187857)) (node (lf 6509830161) (lf 15906480269) (lf 3522857) (lf 6509830161)) (node (lf 1053944579064430754) (lf 8389369941) (lf 3457393) (lf 1053944579064430754)) (node (lf 33538661834773) (lf 2056427) (lf 16644472884) (lf 33538661834773)))) (node (node (node (lf 4630683653) (lf 1107986125593821334) (lf 7584210991) (lf 1638595)) (node (lf 46732801122309) (lf 1859779) (lf 1711436586065690716) (lf 46732801122309)) (node (lf 55528894308389) (lf 5704933395) (lf 3506497) (lf 55528894308389)) (node (lf 12819243183) (lf 1603340847750594628) (lf 3539327) (lf 12819243183))) (node (node (lf 13355786375) (lf 8389107765) (lf 9445818464106941382832) (lf 123159530176596)) (node (lf 118209782145171) (lf 12027736546106338197510) (lf 141304224686273) (lf 118209782145171)) (node (lf 30239724216359) (lf 188022327492678) (lf 3539285) (lf 30239724216359)) (node (lf 62125695639569) (lf 9076843046387410583718) (lf 131951999451166) (lf 62125695639569))) (node (node (lf 13490266249) (lf 4228309023) (lf 2023603) (lf 16644833376)) (node (lf 4093911061) (lf 1794255) (lf 3416479) (lf 4093911061)) (node (lf 1333088032240467976) (lf 1117015867253227720) (lf 3342691) (lf 1333088032240467976)) (node (lf 8855234388183685070992) (lf 136904835899561) (lf 116559507521576) (lf 8855234388183685070992))) (node (node (lf 7674638256168252850316) (lf 1441187619047604256) (lf 16577781943) (lf 7674638256168252850316)) (node (lf 12953329823) (lf 7449731143) (lf 3326251) (lf 12953329823)) (node (lf 4094009381) (lf 1008928926708973774) (lf 3539315) (lf 4094009381)) (node (lf 103915996881045) (lf 62129722662957) (lf 116560447045686) (lf 103915996881045))))) (node (node (node (node (lf 1106053) (lf 9002857884217955877012) (lf 132507057823949) (lf 131953610063926)) (node (lf 10134659219) (lf 869299194305052832) (lf 1024123) (lf 10134659219)) (node (lf 15101075617) (lf 16040714439) (lf 3506485) (lf 15101075617)) (node (lf 15906250925) (lf 1585320401323032608) (lf 3375485) (lf 15906250925))) (node (node (lf 13221568645) (lf 12819341499) (lf 1080995317913600174) (lf 14228717652)) (node (lf 1237015) (lf 11953940561512599404548) (lf 9445872513900345000124) (lf 1237015)) (node (lf 99517145063557) (lf 14698602707) (lf 3293509) (lf 99517145063557)) (node (lf 16040452263) (lf 9003074085041039229092) (lf 13422952464) (lf 16040452263))) (node (node (lf 13356032135) (lf 139101174472885) (lf 811091) (lf 16644735060)) (node (lf 1319063) (lf 127008023044231) (lf 141303419248833) (lf 1319063)) (node (lf 127005338443943) (lf 16711868629) (lf 3490135) (lf 127005338443943)) (node (lf 106114751783057) (lf 128108608659657) (lf 1638435) (lf 106114751783057))) (node (node (lf 43432789811215) (lf 106115691307167) (lf 9224480056518695862450) (lf 16644882534)) (node (lf 8191075032088930599054) (lf 7315497029) (lf 3178761) (lf 8191075032088930599054)) (node (lf 1044931881915957384) (lf 68725718605909) (lf 3408231) (lf 1044931881915957384)) (node (lf 3691405331) (lf 893035) (lf 13423247412) (lf 3691405331)))) (node (node (node (lf 1204359) (lf 1396149973036711958) (lf 139104127590573) (lf 13423345728)) (node (lf 14161207443) (lf 1153027620096835744) (lf 1007675) (lf 14161207443)) (node (lf 1368227) (lf 1712209) (lf 3424567) (lf 1368227)) (node (lf 12684992653) (lf 17248821471) (lf 3506557) (lf 12684992653))) (node (node (lf 13221798021) (lf 9224227824150620029082) (lf 1657386792662171696) (lf 15436677222)) (node (lf 47832446984199) (lf 125908377247941) (lf 25636585582) (lf 47832446984199)) (node (lf 125906229502117) (lf 1531274456545771588) (lf 3293515) (lf 125906229502117)) (node (lf 1450033) (lf 1612349146651181094) (lf 16644177936) (lf 1450033))) (node (node (lf 11342520455) (lf 1564735) (lf 2023669) (lf 131955757547606)) (node (lf 87970997764232) (lf 13490512009) (lf 3187075) (lf 87970997764232)) (node (lf 127005875364007) (lf 1843413) (lf 3318163) (lf 127005875364007)) (node (lf 132503030833321) (lf 136904835915977) (lf 15033720928) (lf 132503030833321))) (node (node (lf 113810124955783) (lf 864796144299262110) (lf 16980549861) (lf 16644964464)) (node (lf 2214846481) (lf 15906480325) (lf 3375401) (lf 2214846481)) (node (lf 1532077) (lf 68725987057741) (lf 3178861) (lf 1532077)) (node (lf 12550856883) (lf 1941739) (lf 125356405981236) (lf 12550856883)))) (node (node (node (lf 873787397950718084) (lf 855784546461073558) (lf 1957999) (lf 16644571200)) (node (lf 46732801122323) (lf 1614019) (lf 16846119099) (lf 46732801122323)) (node (lf 29140078370853) (lf 8855446076609906966728) (lf 3375425) (lf 29140078370853)) (node (lf 7449485359) (lf 15504023779) (lf 3441023) (lf 7449485359))) (node (node (lf 9597689991) (lf 68723839311925) (lf 141303419363505) (lf 2031816)) (node (lf 10671546503) (lf 1630279) (lf 141304224751857) (lf 10671546503)) (node (lf 8412490009117514285188) (lf 1531274456545656852) (lf 3424597) (lf 8412490009117514285188)) (node (lf 26941055115281) (lf 9076870068535266394310) (lf 116558836432926) (lf 26941055115281))) (node (node (lf 13490004101) (lf 4228341815) (lf 2007219) (lf 15033262176)) (node (lf 119857371898002) (lf 1679555) (lf 3293443) (lf 119857371898002)) (node (lf 26940786663461) (lf 1843401) (lf 3490145) (lf 26940786663461)) (node (lf 106114751733905) (lf 132506789388489) (lf 2031779) (lf 106114751733905))) (node (node (lf 6493974569610265067656) (lf 1441187619047702576) (lf 16443416757) (lf 6493974569610265067656)) (node (lf 6510092321) (lf 1695823) (lf 3162411) (lf 6510092321)) (node (lf 1417261) (lf 139103322218715) (lf 3482023) (lf 1417261)) (node (lf 1387141674136125476) (lf 1941613) (lf 138550545711156) (lf 1387141674136125476)))) (node (node (node (lf 4630814725) (lf 1107989974220062870) (lf 110620845065368920025317422) (lf 15033983072)) (node (lf 12147925139) (lf 1613893) (lf 1711436586065559612) (lf 12147925139)) (node (lf 55528088969221) (lf 5839151123) (lf 3522881) (lf 55528088969221)) (node (lf 11879702671) (lf 1603340847750594596) (lf 86871082516496) (lf 11879702671))) (node (node (lf 10134610055) (lf 106115557187765) (lf 9445818463007429755056) (lf 125358553464916)) (node (lf 100615985488007) (lf 127007486189767) (lf 141304224555201) (lf 100615985488007)) (node (lf 56628540153895) (lf 188022327492630) (lf 3359063) (lf 56628540153895)) (node (lf 62126769446929) (lf 9076870068535266164902) (lf 16644292638) (lf 62126769446929))) (node (node (lf 7379454313395251101828) (lf 106115691405495) (lf 2056419) (lf 138553498501216)) (node (lf 34636696870935) (lf 1925327) (lf 3449251) (lf 34636696870935)) (node (lf 97318121808009) (lf 12765696388745191374874) (lf 3391845) (lf 97318121808009)) (node (lf 8855301943827497320592) (lf 128108474212521) (lf 117659019165736) (lf 8855301943827497320592))) (node (node (lf 7674638256168252850312) (lf 141300197744829) (lf 16712130793) (lf 7674638256168252850312)) (node (lf 15100813471) (lf 14027448519) (lf 3391789) (lf 15100813471)) (node (lf 7315365933) (lf 1843297) (lf 3252619) (lf 7315365933)) (node (lf 846776247694688404) (lf 68726792429645) (lf 117659958689846) (lf 846776247694688404))))) (node (node (node (node (lf 1204357) (lf 1098981675319459988) (lf 132507057823917) (lf 16644489270)) (node (lf 10403094675) (lf 1153027620231151792) (lf 8389615707) (lf 10403094675)) (node (lf 303139) (lf 13893165199) (lf 3522869) (lf 303139)) (node (lf 12684992677) (lf 193520556703776) (lf 3391869) (lf 12684992677))) (node (node (lf 11074117765) (lf 16845873339) (lf 1974385) (lf 14362935382)) (node (lf 47830836371475) (lf 125907840344261) (lf 9445872513899808129212) (lf 47830836371475)) (node (lf 125906229469349) (lf 14430134419) (lf 3342663) (lf 125906229469349)) (node (lf 16040583343) (lf 9003056068993060733092) (lf 116557896908816) (lf 16040583343))) (node (node (lf 7305658333200028598407) (lf 139101174472877) (lf 811059) (lf 138552693194836)) (node (lf 1237129) (lf 8486466157489772093634) (lf 1157563659344281824) (lf 1237129)) (node (lf 100616656707719) (lf 1761493) (lf 3539287) (lf 100616656707719)) (node (lf 132504104607919) (lf 128108608659625) (lf 1638563) (lf 132504104607919))) (node (node (lf 87420906365063) (lf 105015911309471) (lf 16980582645) (lf 2031723)) (node (lf 8191210140627843072142) (lf 7315628109) (lf 3211543) (lf 8191210140627843072142)) (node (lf 1044931881915941000) (lf 53332555767885) (lf 3424615) (lf 1044931881915941000)) (node (lf 12282405043) (lf 909419) (lf 116560312827956) (lf 12282405043)))) (node (node (node (lf 1597575) (lf 1396146124410372118) (lf 8855504637150434525356) (lf 116561118134336)) (node (lf 7748434236364146507923) (lf 565315) (lf 8255135803) (lf 7748434236364146507923)) (node (lf 1466531) (lf 62128917192781) (lf 3473719) (lf 1466531)) (node (lf 15906349229) (lf 17248821457) (lf 3359103) (lf 15906349229))) (node (node (lf 4764803079) (lf 1548349) (lf 1657386792661942320) (lf 1638507)) (node (lf 10256632915856606773254) (lf 125907840311429) (lf 210014909087806) (lf 10256632915856606773254)) (node (lf 125905692565637) (lf 12544200348022960848916) (lf 3342667) (lf 125905692565637)) (node (lf 35737416622121) (lf 1612345298024710182) (lf 10940039198) (lf 35737416622121))) (node (node (lf 13490004103) (lf 4362592315) (lf 2056437) (lf 16644751446)) (node (lf 3959676955) (lf 14027399365) (lf 3195139) (lf 3959676955)) (node (lf 127005875298439) (lf 16711852233) (lf 3375457) (lf 127005875298439)) (node (lf 106114751766673) (lf 136904835915945) (lf 15436374118) (lf 106114751766673))) (node (node (lf 113811198828687) (lf 860289795624386718) (lf 16980549813) (lf 138554572243056)) (node (lf 6509830175) (lf 13758931085) (lf 3408169) (lf 6509830175)) (node (lf 1532079) (lf 8389402717) (lf 3342703) (lf 1532079)) (node (lf 12282388627) (lf 1958123) (lf 126455917625396) (lf 12282388627)))) (node (node (node (lf 1409359877) (lf 1107989974220161190) (lf 7584211047) (lf 138551351017536)) (node (lf 5704425477) (lf 1630403) (lf 1135045110511911098) (lf 5704425477)) (node (lf 55528357437477) (lf 5839167571) (lf 3408193) (lf 55528357437477)) (node (lf 7449600047) (lf 8634112179769926238370) (lf 3473791) (lf 7449600047))) (node (node (lf 10134560903) (lf 68723839311917) (lf 9445818464107210014896) (lf 16913072252)) (node (lf 12282224791) (lf 56630687948871) (lf 141304224751841) (lf 12282224791)) (node (lf 8412526040113556504708) (lf 14832804037) (lf 3473749) (lf 8412526040113556504708)) (node (lf 35737416572945) (lf 9076870068535266394278) (lf 117658348077086) (lf 35737416572945))) (node (node (lf 11342585993) (lf 4228341791) (lf 2056439) (lf 15772418144)) (node (lf 119859250970779) (lf 1794253) (lf 3326211) (lf 119859250970779)) (node (lf 26940786663433) (lf 2040033) (lf 3514795) (lf 26940786663433)) (node (lf 132504104607913) (lf 132506789388457) (lf 16912769148) (lf 132504104607913))) (node (node (lf 7674566190327676371080) (lf 1441187619047702560) (lf 16712130791) (lf 7674566190327676371080)) (node (lf 53330676293649) (lf 5436465223) (lf 3244331) (lf 53330676293649)) (node (lf 4094042157) (lf 139103322218701) (lf 3359091) (lf 4094042157)) (node (lf 1387141674136125460) (lf 68727060930661) (lf 105565330604086) (lf 1387141674136125460)))) (node (node (node (lf 9463472261) (lf 9076653868811560468630) (lf 132507192058063) (lf 2031683)) (node (lf 117110136283283) (lf 55531042086981) (lf 139105067180221) (lf 117110136283283)) (node (lf 88255274378863047984037892) (lf 6107586579) (lf 3547567) (lf 88255274378863047984037892)) (node (lf 16040468655) (lf 1603336999258325028) (lf 10939924496) (lf 16040468655))) (node (node (lf 13355835527) (lf 139101174472891) (lf 1007715) (lf 14227955796)) (node (lf 7896026205551422750854) (lf 127008023060679) (lf 141303956250849) (lf 7896026205551422750854)) (node (lf 56628540137479) (lf 1540278906820018198) (lf 3408215) (lf 56628540137479)) (node (lf 106114751783081) (lf 9076870067985174806694) (lf 12080930868) (lf 106114751783081))) (node (node (lf 3020038157) (lf 106115691405471) (lf 2056371) (lf 131956697071716)) (node (lf 10551816850933027127318) (lf 1794243) (lf 3514795) (lf 10551816850933027127318)) (node (lf 792726454291169416) (lf 14967070875) (lf 3457381) (lf 792726454291169416)) (node (lf 1466419) (lf 136905372803241) (lf 131952670539816) (lf 1466419))) (node (node (lf 7674638256168252833928) (lf 141300197744817) (lf 17249018089) (lf 7674638256168252833928)) (node (lf 106113677910161) (lf 14966989007) (lf 3375413) (lf 106113677910161)) (node (lf 90673421238059478307602444) (lf 193520556802128) (lf 3449251) (lf 90673421238059478307602444)) (node (lf 1098981675319574692) (lf 68726792429613) (lf 123157516910646) (lf 1098981675319574692))))) (node (node (node (node (lf 1335429) (lf 1499191) (lf 139104396091565) (lf 138550679928886)) (node (lf 14161191059) (lf 1153027620231151776) (lf 8389615675) (lf 14161191059)) (node (lf 811043) (lf 16040845519) (lf 3359031) (lf 811043)) (node (lf 11611185293) (lf 1585320401323032608) (lf 3416479) (lf 11611185293))) (node (node (lf 11074183301) (lf 12819325083) (lf 62129856946257) (lf 15034024032)) (node (lf 47832446984211) (lf 125908377215173) (lf 9335178535360133824700) (lf 47832446984211)) (node (lf 125905424130181) (lf 8043744303020015894674) (lf 3162443) (lf 125905424130181)) (node (lf 16040452239) (lf 9003074083391570215076) (lf 123154966773776) (lf 16040452239))) (node (node (lf 1188959098322862084) (lf 139100905971885) (lf 679987) (lf 123159664394326)) (node (lf 1319061) (lf 7896134315035445444742) (lf 1157563658807279808) (lf 1319061)) (node (lf 127005875314855) (lf 1761481) (lf 3359067) (lf 127005875314855)) (node (lf 132503030849681) (lf 136905372803303) (lf 14227767331) (lf 132503030849681))) (node (node (lf 96217938927759) (lf 105015642808479) (lf 16712114405) (lf 2031851)) (node (lf 8191210140077751713934) (lf 14027432133) (lf 3522847) (lf 8191210140077751713934)) (node (lf 10994736881380318609442) (lf 68725987057749) (lf 3457383) (lf 10994736881380318609442)) (node (lf 12550840499) (lf 876643) (lf 117659824472116) (lf 12550840499)))) (node (node (node (lf 1335443) (lf 11437260579116744491030) (lf 9298240007368015970476) (lf 117660629778496)) (node (lf 1220629) (lf 581699) (lf 16980599003) (lf 1220629)) (node (lf 1859747) (lf 62128917192721) (lf 3506487) (lf 1859747)) (node (lf 3288719399) (lf 6913040483) (lf 3383707) (lf 3288719399))) (node (node (lf 2617434119) (lf 4362575931) (lf 1657386792527724592) (lf 1925320)) (node (lf 10671546515) (lf 125908377182341) (lf 25636585534) (lf 10671546515)) (node (lf 125906229436549) (lf 1531274456545771540) (lf 3375445) (lf 125906229436549)) (node (lf 26941189333009) (lf 128108608413863) (lf 13087522846) (lf 26941189333009))) (node (node (lf 9731907717) (lf 4362592311) (lf 2007267) (lf 125359358771296)) (node (lf 6107160603) (lf 12175328519692063703106) (lf 3227907) (lf 6107160603)) (node (lf 6715398561535624495238) (lf 1745097) (lf 3408225) (lf 6715398561535624495238)) (node (lf 132504104607917) (lf 128108608430249) (lf 1925283) (lf 132504104607917))) (node (node (lf 927837191354310790) (lf 1581121) (lf 16443547861) (lf 16913465468)) (node (lf 53330676293663) (lf 15906611405) (lf 3457321) (lf 53330676293663)) (node (lf 1532067) (lf 68725718556749) (lf 3375473) (lf 1532067)) (node (lf 1482805) (lf 1925347) (lf 131953475846196) (lf 1482805)))) (node (node (node (lf 4630585349) (lf 1107989974220161174) (lf 7584211023) (lf 1638467)) (node (lf 5704687637) (lf 1728707) (lf 2072701) (lf 5704687637)) (node (lf 29139809902597) (lf 6107603027) (lf 3473729) (lf 29139809902597)) (node (lf 11879702695) (lf 1876069) (lf 3506559) (lf 11879702695))) (node (node (lf 11208302727) (lf 8389140541) (lf 8892402629997261095088) (lf 117661971955796)) (node (lf 12282159239) (lf 56630687883271) (lf 141304224751809) (lf 12282159239)) (node (lf 1368103) (lf 1761367) (lf 3490133) (lf 1368103)) (node (lf 62126769446953) (lf 8781695141208057757862) (lf 123155906297886) (lf 62126769446953))) (node (node (lf 13490069641) (lf 4228309039) (lf 2023651) (lf 131956428636256)) (node (lf 119859250946194) (lf 1695939) (lf 3350935) (lf 119859250946194)) (node (lf 1333091880732508196) (lf 2040009) (lf 3539297) (lf 1333091880732508196)) (node (lf 132504104607889) (lf 136904835899593) (lf 13423149096) (lf 132504104607889))) (node (node (lf 7674638247921714299016) (lf 11806208975238779502624) (lf 16712130743) (lf 7674638247921714299016)) (node (lf 10805829777) (lf 7449747535) (lf 3309867) (lf 10805829777)) (node (lf 7315267629) (lf 1008927827197329612) (lf 3506547) (lf 7315267629)) (node (lf 1387137825643986964) (lf 62129722662989) (lf 13423263798) (lf 1387137825643986964)))) (node (node (node (lf 10000343173) (lf 4228358203) (lf 132507192058031) (lf 2031811)) (node (lf 12147925125) (lf 55531042021381) (lf 9445872513900345131228) (lf 12147925125)) (node (lf 99517413531813) (lf 14698586323) (lf 3178821) (lf 99517413531813)) (node (lf 12819226791) (lf 130307766132901) (lf 100065222246416) (lf 12819226791))) (node (node (lf 11208417415) (lf 139100906021045) (lf 1007699) (lf 15772319828)) (node (lf 10805764245) (lf 127007083520135) (lf 141303956250817) (lf 10805764245)) (node (lf 100617059377319) (lf 14430036119) (lf 3424599) (lf 100617059377319)) (node (lf 97318524493969) (lf 132506789404901) (lf 12886237248) (lf 97318524493969))) (node (node (lf 112161729912964) (lf 106115691372719) (lf 1859763) (lf 16644866148)) (node (lf 10551816850933027094542) (lf 1053962173398220994) (lf 3547567) (lf 10551816850933027094542)) (node (lf 1044931881915957412) (lf 1810525) (lf 3539301) (lf 1044931881915957412)) (node (lf 3691421747) (lf 132506789159081) (lf 16644374568) (lf 3691421747))) (node (node (lf 1204243) (lf 141300197728433) (lf 1153058410315284712) (lf 1204243)) (node (lf 123708011454623) (lf 16040730831) (lf 3391797) (lf 123708011454623)) (node (lf 11879686309) (lf 1585320401323032608) (lf 3187075) (lf 11879686309)) (node (lf 1098981675319574676) (lf 110016824881924623630434348) (lf 125356540198966) (lf 1098981675319574676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84e10984590435 0x7ee0fd84530409 0x12ba10dc1e5042d 0x19ce12c86718906) (w 0x12ba33ac3150675 0x161c2ad4677887e 0x12a422684a48cf3 0x12a62c7853a894b)) (q (w 0x161233dc58f0a0d 0x19fe2a7867d8b0e 0xdac340c3810932 0x4e4104436b87f6) (w 0x13d408e816704ae 0x133c26584d109d2 0xed208ec0010992 0x82a09cc45908be))) (q (q (w 0x164c28784af0882 0x14fc2a184db09ba 0x13a6223833a84af 0x4a341c315065d) (w 0x1632342c09b013e 0x1a262c186878b1e 0x1a2e241849b095e 0xc5405482570675)) (q (w 0x11a4236866e8d1b 0x12dc25a86108d1f 0x196c26086148d23 0x115424f46918d22) (w 0x97413181708d27 0xd441ab862284bb 0x18cc1a786428d2b 0x189a34cc6950d2f)))) (q (q (q (w 0x18ca34dc35706aa 0x1a7e32c869d86a6 0x163c29746a18d36 0x16da352c53b0d47) (w 0x1532353c10301f2 0x1aae2c686a98b1e 0x15d627085750891 0x14c2356c54f0705)) (q (w 0x1ac62a786af8b0e 0x1aa619c86a90a75 0x1464359c5550aa5 0x12aa1c2c3850a33) (w 0x540fb46b58906 0x1ade2be8532802b 0x12ba196c3150659 0x1aee24186b9849e))) (q (q (w 0x1634270851304f1 0x2b627280ac8d7b 0x5c2272c45903fd 0xd5c2f846bf8392) (w 0x75414546c18bc6 0x141e28382088d87 0x1b1631180a10bc5 0x17ca2b7c58f0add)) (q (w 0x190a363c46908ca 0x14aa364c5f10142 0x59c16784f70a96 0x11b423285f08d97) (w 0x2740f481fe8d9b 0x11b412184a2813b 0x59c26b84f88d9f 0x1b4633b833889f3))))) (q (q (q (q (w 0x19ca369c49102e1 0x12c236ac3830d56 0x5fc0b846d7882a 0x13fe2c384fe8db3) (w 0x187e2e9861f0025 0x1b6e29b85550a05 0x1b761a383570c99 0x18cc36fc3490c49)) (q (w 0x15cc29a46dd8dba 0x1b861ce83310aba 0x1b8e0a384790775 0x12c2372c13f0425) (w 0x155429b46bd8d7a 0x1ba60ea81648dcf 0x1bae084810b02c1 0x12ba2b0c58f0ac1))) (q (q (w 0x13dc0b346ed8912 0x15be2b7858c89ef 0x4a377c6770675 0x18922d6c5ad0b5e) (w 0x9d215dc2c10576 0xdb424d45af849e 0x1bce241849a8de3 0x10da1c1c0f10705)) (q (w 0x65c14144118822 0xd741bc4437833e 0x38607280e10602 0xce21aec49308c5) (w 0x1b42249c4e10a76 0x136c26e85930a86 0x93c104850b0a1e 0x1bd62be853e8da3)))) (q (q (q (w 0x1ae419c86f78b26 0x1b463688441088e 0x8242c9857d0a15 0x15ec267450b895e) (w 0x1bee00084f50df3 0xe841d28189081d 0x8fc12381708dfb 0x14a2380c1ff0dff)) (q (w 0x1be616780010df2 0x126a381c01b02b1 0xabc37e467f8cfe 0x1c1e0f282008e0b) (w 0x141a249c4930a5d 0x10241d0450789c2 0x1c2e20483a28e13 0x12ba386c1df0411))) (q (q (w 0x89c134470f8d56 0x1352134c0e501c6 0x110c1cc44d589ae 0x1364298855b0656) (w 0x9940c2817089af 0x79410d820103fe 0xdec13784c68ab7 0x126421384aa8e23)) (q (w 0x15342c1859306fa 0x14ec29f84e109b6 0x15542a147138672 0x5c2287c50f0e2b) (w 0x9c4338471783d6 0x160c2c983810936 0x14fc27084db0a9a 0x120c18a83390a76)))))) (q (q (q (q (q (w 0x120c24c427186ce 0xda404b832e8e33 0x138438ec52f0e37 0x146413a44e18a76) (w 0x1aa41c042758702 0x1aa635883808a33 0xe0238fc3150671 0x143c10647218cfe)) (q (w 0x1c8e1b683808a1f 0x1622392c46908fd 0x126419987278d6e 0xe8c1d283f30536) (w 0x126c21f832e8e53 0x136c26e85890a6e 0x226ec5010a06 0xcba267c4d1099e))) (q (q (w 0x162422384db0a66 0x111e26e849b03ea 0xcba268c4670741 0xa12249c3150926) (w 0x18c226dc19f032e 0xd7226ec62907ea 0x13e42b6435d8646 0x52c38b82168a03)) (q (w 0x7940fe45338216 0x1c5e11484628a6f 0x1442278c4df09e1 0x1cae104851189be) (w 0x17ba396c1e90025 0x17ac2f083f5097e 0x12b612584ac8e5f 0x59a26fc4df0a09)))) (q (q (q (w 0x4ac29b45058df6 0x13d627a81668df7 0x1cc624c8727065d 0x5c2294c529059d) (w 0x48c39647338476 0x126a396c20503fe 0x14c42c2832b087e 0x15cc2b8453189b2)) (q (w 0xe1c21785510ae3 0x1cde01381fe8e6b 0x168a39cc18503fd 0x102c1d1473b861e) (w 0x1cfe1b483808e7b 0x132626584c90001 0xcba265c3690925 0x10dc0a7474186d2))) (q (q (w 0x13be2b984ee8e87 0x1bca19ec50f0679 0x145426c87458b0a 0xa6c19544d98b5e) (w 0x106c12685008b5f 0x93625584af032a 0x42c0a186ff0e59 0x794380474788ca)) (q (w 0xe92380c10b029e 0x9643454749855e 0x131c09784108e97 0x7fc0fd81e90026) (w 0x118a208c46908fe 0x932190c32103da 0x1c842aa82350b2e 0x8d624183810aa6))))) (q (q (q (q (w 0xd5c36e86d10bed 0x1d1c380814b0c16 0xb6c1598137096e 0x1a141ab8349058e) (w 0x18d414a80430216 0x11fc36383570d82 0x93636383af08ea 0x1d2265c0970995)) (q (w 0x132c36e4553809e 0x93634a82b3049a 0x17a368c4250e21 0x13e03d8079009e) (w 0xe02346c2590d19 0x3b4390470181da 0x1c46241836d0472 0x14023a3c3f50931))) (q (q (w 0x654224841b020e 0x109c11881f105ee 0x12ac33883e302f6 0x15dc24c849b06fa) (w 0x15542c1854d0b26 0x14fc2a1858f0afa 0xc5438f84930a76 0xea431183670906)) (q (w 0xd5c1a8824d0566 0x7c61a483570c4a 0x179412682b304e1 0x7c41a485e706a2) (w 0x17bc24187128463 0xc5411885e1097e 0xacc2f385e506ce 0xd441a481f1049a)))) (q (q (q (w 0x7943a1860a83e3 0x126c116872d03fe 0x14ec074858f0b06 0xc5424183390a32) (w 0x10c08586850566 0xd9c1ab8469052a 0x9c612087328463 0xd5c16382310575)) (q (w 0x10c1a4829503e2 0x6141244231849a 0xd4411886228577 0x125c368423186ae) (w 0x3cc11a8231049a 0xbcc12683a906da 0x8c40218295058e 0xd442e3863d0692))) (q (q (w 0x65c208423586ae 0x794009814f0252 0x1cb40fd81ff03d2 0xe02179c4690216) (w 0x1d142c380f30a9e 0xbcc116823506ce 0xb4417d823104de 0x1a141ab82c705b6)) (q (w 0x11d4085834903e2 0xec41d78043052a 0x7c6126849706f6 0x161c29e871f0db9) (w 0xacc241849b0b0a 0x3c4390423186ce 0x124c06c8518846b 0xd9c11c85e7062a))))))) (q (q (q (q (q (q (w 0xd241ab86230462 0xacc23a872506a2 0x7c60f8824d075e 0x8c6255856f0855) (w 0x9361d282eb0745 0x85a16dc251095d 0xdc422342f3816a 0x1c9c24d42f78472)) (q (w 0x25c1b886830823 0x70c138442b8472 0x7f2223c289050e 0x60c250845d02fe) (w 0xdc4208832e8a03 0x1ea29dc4830823 0x1054255453f80ce 0x15561b8832e8a87))) (q (q (w 0x33606680cf0d95 0x9aa2b7c57d0b25 0xee22bbc16902d6 0x161623a83c10726) (w 0x14da2e3c2230491 0x12622f2c1e50e6e 0x1a9419745e7887a 0x19a4138463d8cea)) (q (w 0x4cc0fe46698486 0x862341c16b03ce 0x108a342c0410086 0xdc437946a58606) (w 0x1c4e1c983b48da3 0x16322b7c56f0ac9 0x73c12e458d8d46 0x159a351c2870516)))) (q (q (q (w 0x2dc0a845678ae6 0x85410b810b032e 0x18603080cc8e4f 0xaea066c5730ab9) (w 0xaee10081ff0446 0x9c412e81970511 0x73412e455d8482 0x6a22b9c2870516)) (q (w 0x157412e81c300ce 0x6a62b9824104e2 0x5c22aec45d03fd 0xa2c12d825f039e) (w 0x52c10a472d850e 0x1cde37b86748e67 0x1d0e00f802103f5 0x1b623a2c4010941))) (q (q (w 0x1cdc33946d98332 0x23c2aa47378152 0x1d3e01c83b88e9b 0x7fc10281e70db1) (w 0x9fc29f42058516 0x113c22f81fc8ea3 0x113c22f82008ea7 0x135626a80008eab)) (q (w 0x9c23a5c3710e95 0x53410c4757838a 0xa2412f82708eb3 0x1cdc2dd475b8516) (w 0x1d7e032807a8ebb 0x1a2a135c22304d5 0x4bc100476184a2 0x68c10a476388e2))))) (q (q (q (q (w 0x86c0cf82188ecb 0xe3c1d5476783ca 0x1cce23c87328ed3 0x9aa3b5c4790435) (w 0x802135c21b0ece 0x92c10947398e72 0x6d42d4476d826e 0x894231476f836e)) (q (w 0x146e28e851a8ee3 0xcea3b9c1970425 0x120c16d86f78dee 0x1d9c2ad826a85b7) (w 0xa22135c1e503fe 0x8522adc0ff04ba 0x15bc2584775807e 0x15962be85648adf))) (q (q (w 0x15f6122823d02e1 0xa223bbc0970aa9 0x18f23b9c25f0ee6 0x120c215463d862a) (w 0x139e28e84e68857 0x14763ad87570e59 0x1cb612081cf0515 0x81422e83eb0941)) (q (w 0x816121828703fe 0x2f60f281e90179 0x42401281870265 0xfc61f884948eaf) (w 0xe52162c2950589 0xa5416343958532 0xa5e14b8326858f 0x53a158c2930561)))) (q (q (q (w 0x42c0a8414f8216 0xc9e1f6842282a3 0x103a206c3eb0819 0x42409943eb87d6) (w 0x4c608481308267 0x14da09ac1090269 0x11dc10d440f88d2 0x125623487068847)) (q (w 0x1b62383c4770e49 0xfb435246d98212 0xffe1f183fe87db 0xae2151c28d0545) (w 0xa3415042b9851e 0xa861f2841a851b 0x1c2a1c8c3e70721 0x11ac39e43e788d6))) (q (q (w 0xbce23b82f28837 0x1402352c46f0e91 0x11e42994247848e 0xbde04b82f68a03) (w 0x15ca0b7c16f0d05 0x11bc382453381fa 0x6a607e81a888df 0x2082c1050239)) (q (w 0x1334000411d89a6 0x59e27981668003 0xb3a0bec4fb02f9 0x14ac16744cd8a4e) (w 0xb3e29682ce89a7 0xd6a279c54706b5 0x15641c8435b8a92 0x11262bc84488723)))))) (q (q (q (q (q (w 0x5f2279c58f09e5 0x161c1ad417d8b0e 0x59e2bf816686b7 0x2266c57f0999) (w 0x15ec29040018b02 0x14862a5852289f7 0x134a08ec54b0239 0xb5c00944d38a96)) (q (w 0xa4e149801285af 0x4a14ac2950025 0xb4c00942998532 0xb7616e801285a7) (w 0x4a291c6190025 0x188400945278c12 0x14b630d80128a57 0xb7a009c5a10025))) (q (q (w 0x170416f40118022 0x2600482de8a8f 0x151a006c00d05bd 0x43c1ca42df8b9e) (w 0xa660878298872b 0xe422a3c4690bc9 0x17142914107820e 0x148e2df85268723)) (q (w 0x14b2293c5d50a55 0x1674009452b8b96 0x91e23682468027 0x148a280c5010425) (w 0x4ca296c0b70162 0x152610087390042 0x2400680110c3d 0x2c4149454b8cce)))) (q (q (q (w 0x2c430f4559816e 0x11e41dc4573816e 0x82a2bdc1470af3 0x15fe2cc820b8a22) (w 0xe8c0f384050491 0x11c43aa81fb0402 0x76a2c0c3d5024a 0x5fc09a41db8332)) (q (w 0xb8c365413582c2 0xe6c1ce83e302ee 0x17bc20a85ec8b0f 0x79409182008b1f) (w 0x37a2d0c46d0b3b 0x37c03180dd00c2 0x18e12b867480c3 0xa2206ec0cd0735))) (q (q (w 0xc2c03e40df84be 0x170601381fc8b7f 0x5c40b7c16f03ce 0xa2c14382470332) (w 0x147c14645cf840a 0x19f42f3839a8bcb 0xc5c37c45e78cf2 0x4441ce46098632)) (q (w 0xcac047844303f6 0x62420643338666 0x1abc33c83328887 0x7f417784428667) (w 0x115422c84a10946 0x128c0c186d28887 0x11b42e74183894a 0x62409945cf8486))))) (q (q (q (q (w 0x11740fe81ff004e 0x7fa013c4a50946 0x5c20b7c1e702de 0xa0a30cc1cd0386) (w 0x4ec1d5461b8496 0x1da2310c38f082a 0x18642d546838276 0xe02369c5d30cce)) (q (w 0xd8437686f98d56 0x1a1c33b832e86c3 0xe042a7854d0d5e 0x1c1620a87688cef) (w 0x12ba385c2590961 0xd9c2f3473d84aa 0xfa424c45e787ea 0x12661fa871887d3))) (q (q (w 0xf8c266856b07fd 0x8261298208899b 0x8221ffc17707fd 0x7940ff420983c2) (w 0xfa61f183e88e33 0xfee1fd829d09ad 0x1da226bc0310759 0x1c620c7c193031e)) (q (w 0x135a0c9c46d0486 0x90c29b402f805e 0x122c25744d788da 0xb9617283988e93) (w 0x4ca1ccc02b0525 0x1754334475b880e 0x4241cc45d58486 0x12b620984ac8733)))) (q (q (q (w 0x13da150c56d0541 0xed20d6c1ad0362 0x1bca0d8c41f0296 0x8dc390456d845a) (w 0x1a0c17c83ac8cd3 0xdfa3b4c13b071e 0x124425047798616 0x1be637c86708ef7)) (q (w 0x11a429b85470265 0x1bfc20384a08efb 0x120c390440782e2 0x1e0600683988eff) (w 0x9c2283c50709d5 0x14cc0d48447034a 0xd9c1c041a981fa 0x73c0e281708a67))) (q (q (w 0x43408481fc839f 0x16cc0d485a48f07 0x53a31fc5c90c7e 0x53e1dc83b30346) (w 0x1af21cac3ef0729 0x1ac419743ef84a2 0x7fa3c2c3810d63 0x8b439045c18b82)) (q (w 0xe0435584aa8e43 0x1e1e24184150d57 0x12842e0875b03f9 0xc9a3adc45508b2) (w 0x7403c478985fe 0x4fc10a401d80f6 0x1cfe079873e8f17 0x8c620a84830461)))))))) (q (q (q (q (q (q (q (w 0x127a102c46d0409 0x11e43ac449f8802 0x1d3e01b874e8eb3 0xe042a684a90675) (w 0x68c1d881508f1b 0xc3c39a40438086 0x1d6c22141518376 0x132428f82a28887)) (q (w 0x80439c81328547 0x106424586ca8267 0xce425884af05f2 0x7fa28fc4a90d0e) (w 0x4ac1d1475b88e6 0x11d423f478f880a 0x19c185807a8f23 0x11d41e3847e8f27))) (q (q (w 0xecc0f883b48f2b 0x1e5e1c983a283e3 0x13423ccc3d108fd 0x1d923cdc3c10726) (w 0x5342c24765834a 0x11dc3ba84228f3b 0x12cc3cc477583ca 0x1c3e38783808f33)) (q (w 0x11d41e0839303e1 0x11d41e0847e8f3f 0x100434987988f43 0x1864141469388ce) (w 0x35c073461981fa 0x14dc12d86d881cf 0x1e961c7839a8f47 0x1e9e233839308c5)))) (q (q (q (w 0x7d23d4c6af0655 0x3b43c646db8db6 0x7ea3d6c0a90f57 0x82c2a247af824a) (w 0x1ec626f855e8417 0x15607b80550195 0x7fa0dac1b504f1 0xac41d247b388d2)) (q (w 0xa0a1f3c3e70f6b 0x11ac24f47b784ba 0x57c0cf8288893f 0x1dee200877a833f) (w 0x1d123dcc3930749 0x1b6c198474588d6 0xbde24182f68f77 0x185e30e83570c2d))) (q (q (w 0x11fa3ccc4670f31 0x8623dec4650966 0x11cc10047bf828e 0xf1c3de47c18142) (w 0x79423882008f87 0x49404d82008f8b 0x4943e247c788e2 0x6760ce83268f8b)) (q (w 0x1f2609281e703f9 0x85235fc1bd0d7d 0x3b435447cb88f2 0x1a02354c3690e36) (w 0x4c2340c3670906 0xe4c2bd47cd8056 0xd9c24186aa8f9f 0x3d4077859a8fa3))))) (q (q (q (q (w 0x38c11380d68fa7 0x120c11c86f081af 0x32c02b835881c7 0x1bc61e287ce844f) (w 0x1cfa2e1c3570b85 0x1f3e33a84a90a9a 0x1d8a334c36d0cd1 0x97c3c54763813e)) (q (w 0x168604f85a08fab 0x7e091801f02c1 0x19da389c14b0e25 0x174233bc36901da) (w 0x103425045c38b86 0x143c19d45d186ea 0x1f5e095841a8a1f 0xeaa3ecc0f9050d))) (q (q (w 0xbac158456f8ade 0x1ede07c87b68fb7 0x1f76238823b0f91 0xed43efc303058d) (w 0x2dc02580ca8fc3 0x32c02c83588fc7 0x1f9e23b847e8fcb 0x1c4a0dfc1bf0a7d)) (q (w 0xac158453f88f2 0x41e14881068e27 0x1dea0f8c47503e1 0x11d43d3429188d6) (w 0x1a4e25986928ef7 0x13923d3c4710f91 0xdbc1fd44e58896 0xfee225844286df)))) (q (q (q (w 0xfba013c46d004d 0x6f40cf40ef81de 0xfbe2368406833f 0xede1db84570775) (w 0x1e021ddc1e90f8d 0xbc28244078022 0x7cc0c8821f0102 0x1c34106815703ee)) (q (w 0x77c28884f109be 0x7ca0c8c5c30276 0x137c0c8815702ea 0x5d609d81df09e2) (w 0x63c0ca850702ad 0x4720c7c6830276 0x83400c802f0102 0x19e433d81f7073a))) (q (q (w 0x77c27684eb09fe 0x4ec08c838f0c2e 0x540ba402f8b86 0x5630b81df09be) (w 0xa3424283190891 0xb8c21483ff023a 0xe741cd8587002e 0x55c01680150abe)) (q (w 0x14842b5802f02b2 0x1da430b84f702ce 0x63c1c7813b075a 0x1a0c1f2811903be) (w 0xc74224402f8b86 0x18242244167891a 0x133427d8487051a 0x5d62e182e30a52)))))) (q (q (q (q (q (w 0x112426483170bc9 0xbc0ba848d02ce 0xe6c171842902ee 0x185c00a855f073a) (w 0x55c34183e50ed2 0x4ec1d68159005a 0xa8a00ac5c3071e 0xd54308402d8b86)) (q (w 0x5d61ee87bc82cf 0x12920bbc3490c1d 0xba4389418f85d6 0x1a4c1d083a30323) (w 0xd5c305428d8802 0xc661ee87e68547 0xc760fb87b10739 0xeb6025814502c1))) (q (q (w 0x78e05381e30419 0x19621ffc3290d31 0x3c42cd442986a2 0xc3c318444381da) (w 0xb8c1fc86ca8893 0xb8e2e1839d0736 0xae2243c4890955 0x170c26442b98a4a)) (q (w 0x62e18000891b 0x133a255c5c309a9 0x170c08e44c98b86 0x13362e184f6823b) (w 0x13e2030c5c300c1 0x170c27a44cf8b86 0x13c62e186ca89ab 0x147a0d6c5c30359)))) (q (q (q (w 0xd4432044f58b86 0x13e6259831889ef 0x13ee1ee83e10c61 0xed2282c1390431) (w 0x141e1c98147078a 0x57433581370e09 0xf3c02c83df0cc6 0x123624684e2826f)) (q (w 0x14aa271c46509f1 0x19540088009001a 0x147e06c849a89f3 0x12ac1674521865e) (w 0x20401882f50a4b 0x19d41be8019053a 0x1acc197832b0672 0x164c2cb86af0dea))) (q (q (w 0x1c8a17ac3150b22 0xba40c7452981e6 0x12942478376831f 0x405643778942) (w 0x2b623c87be8003 0xb1a252c4790a0d 0xd5c31740398072 0x15ae09d870c8abf)) (q (w 0x1ad22afc55f0ccd 0x5ec0174587882a 0x77c2b581f304a6 0x13ac2b0867b09fe) (w 0x46427686790736 0x17c03a402f871e 0xae625582b88b87 0x17961d187cd0741))))) (q (q (q (q (w 0x39a304c0a70675 0x39e0058041007a 0x175611686d10ba9 0xe6a317c1e50429) (w 0x11a0bcc17902f6 0x11640fe4047891a 0x54c1d5448d8896 0x54e33c85650f4a)) (q (w 0xfde1fc83f709e1 0x95c1fcc4e90afd 0x46c14f839c89d3 0x150c21e83aa8237) (w 0x3d40da439d882a 0x134c08a84cc836b 0x9ce06c82728757 0xb9614e82e50655))) (q (q (w 0xb2269c3150e81 0x26c2954565802e 0x4ec381802c8aff 0x12ec14545658aca) (w 0x8842ba46418486 0xe743b686d68443 0x19560a683b88aeb 0x96c12f810b02e1)) (q (w 0x85e2af82170432 0x1cf20d7c1af09a9 0x1224167448b8916 0xb3e25884af05f2) (w 0x1d22333c261050d 0x44c082468384a6 0x6ba082c11903be 0xb8401641138366)))) (q (q (q (w 0xe82016c32f0662 0x102c09841af877e 0x6be1c981ae85c3 0x9720b8c55f02e1) (w 0x157c237425d8abe 0x14062af850088df 0x9c2365c55f0df9 0x157c35142718abe)) (q (w 0x14762af851c8d47 0x156a368c55f0db1 0x157c2be455b8abe 0x1b662af86fe8afb) (w 0x111a135c55f04d5 0x157c00444478abe 0x173e2af85ce8013 0x320c1c55f0305))) (q (q (w 0x157c008400d8abe 0xfbe2af83ee8023 0x73a0d4c55f0351 0x157c30c41cf8abe) (w 0x1bd62af87a28c33 0x1eda35fc55f0d7d 0x157c20346fd8abe 0x5541048112880f)) (q (w 0x11e30b84c9008e 0x2089c1e10441 0x7ea0aac6170102 0x130c28e41e184e2) (w 0x8863c185ce8413 0xf5409084050745 0x4940cf82708abf 0x1bfe35f8288833f))))))) (q (q (q (q (q (q (w 0x48637e812102c9 0x60c3ee84910ba1 0x1b0c0de82470d7e 0x60e23682430c82) (w 0xa2c143825b0d7d 0x15f435f80de837b 0x39206fc1bd047a 0x1ae059806b01ae)) (q (w 0x1ee206bc44103e5 0x35c24d41bd878a 0x434084820081af 0x7040e5817083e7) (w 0x11c409285368883 0x139408f82168ba3 0x9940b8464183f6 0xc3c2cf426584ce))) (q (q (w 0x504034804484cf 0xd6e242835a808b 0x5c2242c1ed0159 0x794056459f84b6) (w 0x2b422f857a8e07 0x12ec0c14705879e 0x90c2ae86ce8307 0x11040b1455d88da)) (q (w 0xf6c35f81648883 0x32a367c1250fba 0x972386c04b0166 0x7263ec828b0392) (w 0xa0a2cfc25f0b3d 0xe420adc1fb02b6 0x6640ae472380a2 0xf140b0473d8db2)))) (q (q (q (w 0xe3c17243c58292 0x141a3a4c6790d5e 0x141e23c86f107da 0x2b416581eb0881) (w 0xf7e1ef81470e0a 0x1732220c57d050d 0x174a2e6c10d015a 0x1c1608485bd092a)) (q (w 0x1da61e687e10771 0x16ec2d082db0cdd 0xb6e05180b50ae6 0x5542558251059d) (w 0x146401887490d0e 0xda43c6854f0a9a 0x1f9432c80e90e7e 0xb6c38186630d3a))) (q (q (w 0x187432f80950122 0x81c18a83370652 0x14aa0aac08f0f8a 0xd5405b80b10e7e) (w 0x28c33a84a90a9a 0x11a424a826b0246 0x23c382815508ee 0x16ea0aac6c104de)) (q (w 0x28c05a878d01da 0x1d9c08f81e085b7 0x13920f0c1e5042e 0x1f940f080e90e42) (w 0xdc434e865905b6 0x184c0c9866f0906 0x23c18a83370652 0xb6e076877e83c3))))) (q (q (q (q (w 0x14ac2d6852706d2 0x2d405b80b10326 0x85c13545278a5a 0x149a296c1e50e72) (w 0x8b424a812306aa 0x14b40f2846903fe 0x1c140f0847708d2 0xd542f441e1811e)) (q (w 0x8d611682348a4f 0x9c20f0c1e10d81 0x5540f045a18faa 0x1cfc1b486b082ab) (w 0x1ac634f81e1862a 0x1042390c1f90e79 0x1ac2208c483046e 0x94433b46b182aa))) (q (q (w 0x2dc1aa85ad0a56 0x125409180b50162 0x16b606081550d62 0xb5c0f0835509f1) (w 0x27c04d82dd05a6 0x86408581450a5a 0x11dc0f281550b5a 0xaea27cc6b108d2)) (q (w 0x19022d6c1ff0db2 0x187c115808903ca 0x85409f814502e2 0x113408f81230b3e) (w 0x15b438c81fb09ca 0xdc42aa86e70b16 0x174c0f281930cde 0x2dc04f861e8113)))) (q (q (q (w 0xc5430980890106 0x9c42cf86e4827f 0x1a1c338456d8482 0x86c2aa824b0a5e) (w 0x190618a844b0d1e 0x51411580850c3d 0x1154372821302e2 0x14dc08f82170b3e)) (q (w 0x4fc2b686410b82 0xc542e986130112 0xda40b3408983ca 0x4fe04480a30c7a) (w 0x1ce4138859f0f15 0x11a423b81e50f66 0x14de0f285a082cf 0x22409f80c102cd))) (q (q (w 0x4fc06081f2827f 0x1852060c08908d2 0xc5411686d90a76 0x21c38b8170827f) (w 0x1744291811f072a 0x16b409f8547081e 0x1d9c211870308d2 0x11dc10c81450216)) (q (w 0x103a09fc1e50112 0x4fc29b8217023e 0x11dc06082190216 0x5540f284f90112) (w 0x159c2cb839c8113 0x58a060c5410e2a 0x5c40e583df0072 0x15ec0d283ed0606)))))) (q (q (q (q (q (w 0x117c10983cd0272 0x4fe23b821903d6 0x17c40aa81e10a4d 0x12b421a41458112) (w 0x8b40ea83dd050a 0x1cbc1fa849b0bde 0x1cc4343858b07e6 0x1554241852f0dce)) (q (w 0x119c36385eb06e2 0x12fc3f341678bc2 0x1ad42c384fb0b1e 0xc542aa852f0d0e) (w 0xf842f141cb8bda 0x72c2f984b70fce 0xda431e41cb8be2 0x28c26085e9072b))) (q (q (w 0xf340a3813f0fce 0xc5419b81670396 0x5142f085bd0be2 0x1e42044c1550112) (w 0x2cc30f4145879a 0x19f428f4155815e 0x18f433a878d0a7a 0x59e241831506ce)) (q (w 0xf7e05181cb8d3e 0x196220fc41f0769 0x162c1a986b30e7e 0x8dc1b8849b0c66) (w 0x75430d44358906 0x11433586710baa 0xacc1fa86870b16 0x1cc430f852f0dce)))) (q (q (q (w 0x26c04f874d0926 0x3e402c87e5011e 0x184c1b8869d0c66 0x1cdc2dd83df086a) (w 0x181418a83290906 0x5921efc089066e 0xdec35041c18382 0x1ec0338270886b)) (q (w 0xc3c2d581d30506 0x16ea256c5d30616 0x48c0aa44f98f5a 0x1ac30f451f83f6) (w 0x1f92035c09b013e 0x1d24167451f8a3e 0xd8417a85190a9e 0xda418a824f0e7e))) (q (q (w 0xb94167452381e6 0x10f425586af0cf2 0x146425780950a9e 0x78439f836105ea) (w 0x3cc1b48315049e 0x29c293c0ab05cb 0x181430b869f0f9e 0x196408181828a77)) (q (w 0x1e320c1c6130ba6 0x12e436180e906d2 0x16aa2a0c243062a 0x1afc025803b00f6) (w 0x79c05e830b061e 0x7fc28f87e506fa 0x12a404780e90a9a 0xca433a863d0f1a))))) (q (q (q (q (w 0xdec2e98315066e 0xee2a0866b0486 0x60c309868f06d2 0x9f43af407b8cde) (w 0x3c418584ad0b56 0x12c2a7838106fa 0xcbc30f866b0d5e 0x26c04f84b906d2)) (q (w 0x3e428f81c9011e 0xdec03d80a90b76 0x14ec30982430306 0xc5419483df0cde) (w 0x22419b85d30c0a 0x32c028861e80f7 0xa6c29840bd8e1a 0x6341c383a70a9e))) (q (q (w 0x79c2d58249061e 0x8043aa80550cd6 0x494238858103f6 0x14a20c1c367092e) (w 0x60c3a686af0a9e 0x2a42dd823701e6 0x9bc34f81670146 0x197c0448605062a)) (q (w 0x1b3c319418380f6 0x2f404f861f0096 0x2a42dd80f90776 0x60c30981cb0146) (w 0x197c04485d30c0a 0xf541d1418380f6 0x3cc3c641cb8802 0xc541b4803b0c26)))) (q (q (q (w 0x197c34e865908e2 0xc04072403b8cde 0x1a40228721058a 0x392162c6d90282) (w 0x504034815d0332 0x128c205838b02e2 0x1ac2a54141894e 0x5041b983750712)) (q (w 0xb143d381fd08ba 0x27c30f804b078a 0x174c1a980fb017a 0x1ae09283bb08e2) (w 0x153c1d386af0b5d 0xc3c0a8838707e6 0x1540e585ab0cd6 0x3cc1b484710eaa))) (q (q (w 0x106c0b840bd824a 0x2f4047878481f7 0x19641b4831501e6 0x1ae19b80a300d6) (w 0x129c1d382e90561 0x117420d840b07b6 0x1d4c0fe86fd013e 0x90c3ee86bf03f6)) (q (w 0x2a42dd806b0c26 0x4940c1866f0076 0xca403d865f08e2 0xee04485d30c0a) (w 0x1b643d3875301f5 0x1ae0b08165032e 0x1f6203dc1e90e45 0xd5401d40bd84ba))))))))) (q (q (q (q (q (q (q (q (w 0x50604485f681f7 0x32a0a8c3dd0381 0x1ee100870d00f6 0x137427d804b0dd1) (w 0x27c398839107ea 0xc5403d808f0136 0x3e4241839708d2 0x168c11a815a80f7)) (q (w 0x15607c80550196 0x1cc40e484bf09b9 0x97402a808f03f2 0x3e403d8109023e) (w 0x29c05582e50c16 0x16c41b481670146 0xc5424187370c4e 0x3ec1cb803b0c2e))) (q (q (w 0xfaa02ac6350282 0xbac23f8249097e 0xe8c22c81e7031a 0x1ebc3aa8201074a) (w 0x18a409283d908d2 0x1a9c13f819e80f7 0x1ca430881650ea6 0x14ac1b884110096)) (q (w 0x182a07dc4830b96 0x1044025804504e2 0x28c159810f0ea6 0x124c39483910b62) (w 0x1cdc07d836702ce 0x18a41ec83150906 0x23c04d809f06aa 0x1542fb846900f6)))) (q (q (q (w 0x18a2022c0890076 0x18d402a8045024a 0x1b5a022c03b06ae 0x3cc127836105ea) (w 0x182c318862b06d2 0x15630b85f70c4e 0x7ec12183dd079a 0x12c3b4407b86aa)) (q (w 0x1ef402a814302c2 0x90c22c835500f6 0x7ec3aa82010db2 0x1ee234833703e6) (w 0x31c0f386bf0515 0x90c25b878303fa 0x6741d940fb88d2 0x52414a82d70532))) (q (q (w 0x324375816502c2 0x5d407d8055079a 0x1b6207dc09f0136 0xf7406486eb02a2) (w 0x11d4246824300aa 0x18a403d835501f6 0x5d41aa805480f7 0x3e43d685b080ab)) (q (w 0x12dc2ae820506be 0xd5418a862700aa 0x11403d81090bee 0x149a02ac0890076) (w 0x3cc0f0878d0122 0x12dc313860b06d2 0x17dc02a83cd08fe 0x11a430b831506aa))))) (q (q (q (q (w 0x156044803b008a 0x25404882b70955 0x3cc0f085230a32 0x18ac305869b06d2) (w 0x11d427282430bee 0x11430b831500aa 0x2f202ac0890076 0x1eb430585b1096e)) (q (w 0x17dc313836903c2 0x23c0fc8355062a 0x1ec08f810900aa 0x18a4044803b008a) (w 0x494375806a80ab 0x12c14c83e680d7 0x4941dd806b00a2 0x11a4194805507b2))) (q (q (w 0xec1ab80450076 0xe8c01487da8077 0x2ac3c64045874a 0xda404880f305ca) (w 0x4d40b14055862a 0xee01d86c080d7 0xcc203dc43d05c5 0xac43654017802e)) (q (w 0xa1c205825c8113 0x10ac01d40bd8942 0x1da207dc66f0193 0x1a1414a4125828e) (w 0x50604b81e0826b 0x1ea42c841438076 0x54620b82b88293 0x120c35a84270e61)))) (q (q (q (w 0x153c1be8367062a 0xcbc29786af0d0e 0x19d20adc367062a 0xc54051815d89c2) (w 0x5d61ab863482cf 0x60e37986890d75 0x19620cfc75d0c09 0x11dc09241c182b6)) (q (w 0xf6423387e6824b 0x7e605882188397 0x11fa0fec3570c4d 0x119c314420188ce) (w 0x57a11ac357028a 0x1da20afc1090216 0xb2c0b1424988ea 0x3ea162c1470af6))) (q (q (w 0x1492064c0c902ea 0x16ea07dc2b7056a 0x50430942b58d52 0xd4c0a186588597) (w 0x61c09b816485c7 0x1f40df857d0dfa 0x3c418585ab03a6 0x15842a7838106fa)) (q (w 0x1c6c1b4852f0d5e 0x32401d831501f2 0xad432c80590ba6 0xd4c32c82e30c26) (w 0xcc209bc03b062a 0x1abc0fb802d0036 0xb2c32c401b89fe 0x15f4090402d86a6)))))) (q (q (q (q (q (w 0xc2c2d581d3037e 0x3e41c0837d01e2 0x1aa435785bb0a9e 0x1964016871b06d2) (w 0x4dc32f83db06a6 0x174c064803b062a 0x6ec13c402d80b2 0xb4319405981ea)) (q (w 0x4861058674805b 0xc3c07a838500b1 0x4f415b833c80b3 0x4de16383bc81eb) (w 0x91411e825d0dfd 0x13d209ec0f90392 0x596376837d061a 0xb406484b503f9))) (q (q (w 0xb425b82a30286 0x12ac08340c98192 0x50e1ab85f6820f 0x6ee01d81410d41) (w 0x1ab20dfc3570c55 0x1c6c2d186af0892 0x37c074810106d2 0x1f9c1f0860b0b8a)) (q (w 0xc5435081430632 0x37e064803b08ca 0x4f42d880a902b9 0xc541ab860b0b8a) (w 0x2a437b870a827b 0x32409e803a82bb 0x175a06fc69b01be 0x158400a413d86ae)))) (q (q (q (w 0x7dc18e84fd053e 0x77c08c838f005e 0x1b9c1b2832e805f 0x7d43dd85030aca) (w 0x4120e4c1df062a 0x6ac0ab8105822e 0x94c0e4822d050a 0x1424276856b0496)) (q (w 0xc5405380ab0036 0x25c017813b03be 0xc5409e813b0a1e 0x3d20e4c1df0c2e) (w 0x72435040f58156 0x44c08241c981be 0x44e29c852f0a22 0x82e28186e70e35))) (q (q (w 0x7dc08b81070225 0x77c29c84df03ea 0x7da089c71b020f 0x44c08c81178416) (w 0x2ac05381df062a 0x1a6c09e8097072a 0x44e30b80df0392 0x140c02386e7002d)) (q (w 0x4140fb815702b2 0x1424276856b04a6 0x4ec0ef86170036 0xc241344017805e) (w 0x161200dc421060e 0x68c0d281a701c2 0x29c00b4047864e 0xc540ef80f50a1e))))) (q (q (q (q (w 0xa8a082c0970276 0x28c2ba41138226 0x12a42b086870676 0x5420acc71d02af) (w 0x1dcc22041518062 0x16c405180e904c2 0xda4354863d0f0a 0xc540a183570b8a)) (q (w 0x44e08980970d36 0x3ec24480cf09e5 0xf5c2ff40a5814a 0x44c15140cf8bee) (w 0x18ac09d820e8227 0x10342a283c70a22 0xe7c17781890cea 0x16c425082590152))) (q (q (w 0x3e42fb81dd08ba 0x64c2ae81fb0f66 0x175c2e28243040a 0x119423f83570d82) (w 0x7763d986c08393 0x3ee19c848701f5 0x16c20fbc2430d81 0x33c20a820582ba)) (q (w 0x1bd4318862b04ba 0xe5c3cc83c1048e 0x90c2e782870516 0xd5c36080c70b8a) (w 0x119418a847f0392 0x7261fd86c0819f 0x105406380bd0409 0xd5c2e285f70c62)))) (q (q (q (w 0xc540e48745037e 0x11dc23a845508ca 0x7dc067845903ba 0x19d2067c11301be) (w 0x105418a80fb014e 0x33e06782a281bf 0x11a07dc097022d 0x1f7c0a740478036)) (q (w 0x33c25b82a28227 0x165408d80de819f 0x159c33c87490e2a 0xc5431085630ad2) (w 0x96409040df871e 0x33c1ab862c822f 0x486232828c819f 0x4640ef80fb0cb1))) (q (q (w 0x33c18a802d0bbe 0xc405381068393 0x1c6c1b484cb0c7a 0x177c30b8315012e) (w 0x45e0548116820f 0x724067802d020d 0x3ea0e4c4bb0cb2 0x3ee18a811903be)) (q (w 0xad4102c0f90ccd 0x1402107c3150417 0x9142cf816782ce 0x198c2e9820f047b) (w 0xb42ef80fb0c0a 0x69421c40fb819e 0xf240e783ef050a 0x1174185830f0cd6))))))) (q (q (q (q (q (q (w 0x23c2a681ff06fe 0x2a433a863d0952 0x187a107c2430ba6 0x26c05f8219029a) (w 0x18140c981e5013e 0xd7c2dd85ab041e 0xfec07480f90202 0x90c2e7816f004e)) (q (w 0x18cc07d86cd0be2 0x33c33185d3005a 0x77c08b40bf872e 0x2fe05f86a081f7) (w 0x41e067802d020e 0x41c302823d0415 0x33c33185d3062a 0x91c12e84f8820f))) (q (q (w 0x90c2e982870516 0xe841528376822f 0x3e42dd420b88d6 0x45e08b87ad041f) (w 0x1d8c11ec573042d 0x45c30281e508f2 0x90c1b4820b0816 0x18cc1e181070be2)) (q (w 0x197c1c983150652 0xdec0678663017e 0x33c0e480bf8d42 0x106420b807a820f) (w 0x1ee24584b1095e 0x25c1b480f10f09 0xa0c280816b0da6 0x1ea0e4c261016a)))) (q (q (q (w 0x14d434380cd0dda 0x72415a407b8a5e 0x72607c82b4819b 0x196413d824502cd) (w 0x153c0b241678976 0xcac29786af0d0e 0x59c0664165862a 0xc5408386050392)) (q (w 0x2fc25d86590cc6 0x2040a840cd819e 0xa7c19c833b085a 0xccc2548571065e) (w 0x153c2a685510d5e 0x41e187831506fa 0x16fa0a8c1ab0da6 0x7ec1be80570eae))) (q (q (w 0x3c4047854d0b56 0x19d43c6863d0952 0x6e40834167862a 0xcbc2c682ce820f) (w 0x89c255808f0926 0x59c05180ab014e 0x5cc0b2829d053e 0xca413086fd0c0a)) (q (w 0xda42e98315066e 0xa0c1258659072e 0x16ec3d6860482cb 0x44403d832e82cf) (w 0x59c0c984d7011e 0xa0c12581650b76 0x19641b48243062a 0x41c2d58101005a))))) (q (q (q (q (w 0xe5c0b7836902a2 0x18cc32c802d0bbe 0x65c1db407b8486 0x10b4095841303b2) (w 0xacc1f985710746 0xdf428c87350aa2 0xe4c038830f01e2 0xb442e141078356)) (q (w 0x194072837905fa 0x7fc04281550c3e 0x79c11580d10b82 0x1b4c02b81cd0922) (w 0x19ac19b81070b56 0x90c25d86590972 0x1daa042c27d0786 0x1eb43d586050146))) (q (q (w 0x196413e80850b76 0x9740b340858976 0x3462e983150b3e 0x21612180850505) (w 0x28c054876b0c09 0x3a407c878d0b76 0x196418a80d1010a 0xe4c1e187d70976)) (q (w 0x17c403d865f06d2 0x185c31980cd0d9a 0x12e43358663005a 0x33c05f84bb0cb2) (w 0xe8417083a480f7 0x31c0c9408588d6 0x89c2d540bf8c0a 0x7a4026861e819b)))) (q (q (q (w 0x7ec0ff80cb025e 0xaa409783a481a3 0xfe01f83b8820f 0xa9420383110875) (w 0xe8c1d0848f039e 0x5960f587ca82a3 0x59e37586bf02c5 0x1d14148845b02a1)) (q (w 0x6f20a8c40108d6 0x1ea093c2a9024e 0x16ea03dc0cf0cca 0xa7c14e8205014a) (w 0x1b84297863d0c0a 0x1c6c2658369005e 0xc5408c86a1012e 0x199401685df0c2e))) (q (q (w 0x15343bc402f871e 0x19d40d284a90872 0x2fc10380a904da 0xd7c14286590b76) (w 0x73c074810301f2 0x17c40b78221004e 0x1994016802f0d9a 0x18cc2e981510cbe)) (q (w 0x159c08d8014814b 0x1424286867909de 0x560ef8119071e 0x92c054820f050d) (w 0x4ec00a856b041a 0xbc32f401583be 0xbe31980a507a6 0x16ec05f83150f59)))))) (q (q (q (q (q (w 0x40c07c835f0cb2 0x1b342f88221004e 0x18cc05283d3005e 0x142a013c665005a) (w 0xa1c05e824b0902 0x174c07d85bb01f2 0x5432f846b03be 0x199401685df0276)) (q (w 0x1a8418a86a8802b 0x5430282050b76 0xc541b48116802b 0xbe00a85f10d42) (w 0x2960c980c70441 0x84c08084db03b1 0x4ac2cf8285050e 0x135c04f8573014a))) (q (q (w 0x1812052c5d30326 0x1b342f880a5005e 0x19940168027002a 0x177a00ac0cf00f6) (w 0x9e332802d020a 0xc5401381590c09 0x12e433584bb0cb2 0x1584343839c804f)) (q (w 0xdf41868564805f 0x13ac297854d065a 0x3440478369005e 0xcec15b80a3014e) (w 0x197c07c80c10672 0x4ec0ae80df0b76 0xb42ef8415062a 0x14bc3a0402f8cca)))) (q (q (q (w 0x18140c98157011e 0x9c36685f1005e 0x19ac3198617062a 0x5425d86590972) (w 0x78a00ac07b019e 0x7d400b84fd0cf6 0xc5409d81df01ea 0x3e405a8772802f)) (q (w 0x16ec35486a0804f 0xc5400b8605004e 0x199401685df012e 0x174c2be822d00f6) (w 0x33c00a82430be2 0xdf402b8792802f 0x1abc078854f0b56 0xda438d85bb0f0a))) (q (q (w 0x9fc14086590d52 0x15f404b80170976 0xc542e986330be2 0x5600a8243019e) (w 0x44004800d0721 0x9e14881ce802f 0x184a017c2a50e11 0x141200ac0cf002a)) (q (w 0x50400a407b88f2 0x5fc21d40a58d42 0x13442f283a3059a 0x29436040a787a2) (w 0xe8c0c78712814b 0x11943a2845b09a2 0x2f61e884010966 0x140205fc3bf0f2d))))) (q (q (q (q (w 0x11c3cf40c184ca 0x33e0f08014808f 0x332068c2b10109 0x69c09b40cd8146) (w 0x1d8a034c06d00d2 0x11c4083406d83ca 0x3d623c81b081bf 0xae2000c6170001)) (q (w 0xf3c16240fb851e 0x41e1f183f6820b 0x1a208bc3d10241 0x7cc13540698342) (w 0x29e23380a68237 0x1f0a030c0eb00c1 0x115c08b412188ea 0x33c35041178f32))) (q (q (w 0x1664222872a819f 0x4de20a86d70ade 0x3ea01dc62d0075 0x18207dc417082a) (w 0x28c3e740618496 0x11dc00a826f0236 0x294313808f08ca 0x18a20a0c357019e)) (q (w 0x185c2fb862d00aa 0xca408b8055802a 0x18ac09d8136822f 0x1642d180f7008e) (w 0x93c13785b10c62 0x93c031868d0146 0x175c00a83370bee 0x9e2023c11700aa)))) (q (q (q (w 0x11c313405584e6 0x11e06783570282 0x94424581ad04ed 0x1a1c0188001023a) (w 0x153428c878d0a36 0x3cc1b4822d0aae 0x7fc04a80910e7e 0x23c18a820703ca)) (q (w 0x5430e8665019e 0x6b402a400188da 0x155c13a851b045e 0x1cfc0798369023a) (w 0x18c04080ab012a 0x2940008605049e 0x18742ef8659002a 0x606780470cca))) (q (q (w 0x56236823f02dd 0x2023c0970bc5 0xd5c01d4001886a 0xee052800103de) (w 0xec332802d0001 0x2fc0c285e48003 0x694283402d8726 0x12cc20080a68077)) (q (w 0x42c10c40558726 0x52c0b84059821a 0x11e402c80c080c7 0xea42e6813e80b3) (w 0x1042bd40a5828e 0x5c2053c3cd024a 0x12dc0a240ab8332 0xa6414a857a8183)))))))) (q (q (q (q (q (q (q (w 0xee01d84a4819f 0xb7c00680110525 0x84a08bc2af0556 0xc6c30441258082) (w 0x4ee0588484826f 0x1d209fc57703b5 0x133c150406580ca 0x2fe23580be8283)) (q (w 0xb620083bf0059 0x127a0a2c33509a1 0x107419a8117091e 0x546200879f0f36) (w 0x21604282d10561 0x2a412b83f90ddd 0x62c027415784b2 0x71c0b8404f80f2))) (q (q (w 0x5760a687ca82b3 0x5920b9c0490195 0x4720b2c16704b6 0x18ba08ec4cd056e) (w 0x5420c2c14708f2 0xfd434041518966 0x3cc1b684d88317 0x12f4336418f846e)) (q (w 0x1a1416341938cb6 0xee410c841d067e 0x8ec0e74197876a 0x1cb4351855b0333) (w 0x40cf866e834f 0x25c36d8776833f 0xef40858062812f 0x432640638726)))) (q (q (q (w 0x16440a98592835b 0xe3c2c384150462 0x2bc009415387ea 0x4e02b80530b36) (w 0x15e2fd80010bf1 0xe92057c0b50ed5 0x69403d41b18782 0x6e60b4814b0a02)) (q (w 0x5841d68051019d 0xee2028c13b028e 0x8020b0c10b021e 0xd5c2e241bd87a2) (w 0x2fe20080be838f 0x174a0e4c3490c3d 0x42412641c7838e 0x10f406e410f821e))) (q (q (w 0x42408687c081bb 0xecc0d18326821b 0x17c03b41a38772 0xa1c368828a80bf) (w 0x1cc406e8534839b 0xd5c30f40dd865e 0xb4c16b82dd002e 0x2843ad4017838e)) (q (w 0x13fc33e80d683b7 0x25e11c809681af 0x78623b84bf0379 0x53a0f1c4030741) (w 0xe4c0d8403f807e 0x6940b841b188ce 0x6e41f6807a83df 0x6340f741f5867e))))) (q (q (q (q (w 0x7be111843b0872 0x1e12100c30f0705 0xdf2102c367062a 0x8361b3820b8cfe) (w 0x19c2107c22d0efd 0x119c3d0422189d2 0x7142be8026845f 0x19c02740278972)) (q (w 0xd02027c1c301fa 0x19207ec4610422 0x93c0da40498092 0x6d60d2832680cb) (w 0x2ae11181810155 0x51c1e6801f0929 0x3cc334401f8246 0x14cc1b385208303))) (q (q (w 0x19f43578699062a 0x120c2cb86b30b22 0xc025806a8387 0x1e44392844f0492) (w 0xf341ab834908ea 0x11e415f86548097 0x14fc0d2821c80d7 0x1c620e2c4790296)) (q (w 0x22c3b542238446 0x21e23880870446 0x8a438c80830ed5 0x11e40438463044a) (w 0x21e23881e50726 0xe8c0c6809b0405 0xe4c0a581710256 0x21c007847103ca)))) (q (q (q (w 0x79404182188447 0x80a112c4790446 0x11c409583a3031a 0xbc2478010831b) (w 0xb5416486ca8023 0xb1c231801107e2 0x107c0e280b90116 0xc0c112818d02e2)) (q (w 0x21c1118579076a 0xe4c23c800b001e 0x1dc2005c47103ca 0xb641018171052e) (w 0xe8c1638045080a 0x11c4001812f01be 0xfac11f8170801f 0x114156818d0406))) (q (q (w 0x37c00783a50746 0x42c0a68295025e 0x11e41da83b30a7e 0x2c23881e50726) (w 0x1140358292801f 0x4ac0c683a50052 0x2c23881e50726 0x53434285788023)) (q (w 0xbe0f2839308f2 0x21e21887070c3d 0xa4c0d1808b8742 0x11e4017829505ae) (w 0x3c00584710726 0x1e3a007c1c700da 0x78c006402f88e2 0x8a4231831f022e)))))) (q (q (q (q (q (w 0xec41638041043a 0xbc0b8847103ca 0x3c0e3839301ea 0xa4a017c41d08f2) (w 0x21a05cc3a50d4a 0xee40a680b9025e 0xe4c238800b005e 0xe8423c800f038e)) (q (w 0xee40a680b90732 0x2c2388393005e 0xbe23c800f038e 0x53414a812f0171) (w 0x11c41c983b50766 0x11e400781c70016 0x2e40978016810f 0x7141f640b988e2))) (q (q (w 0x2e40a685790082 0x71c00581e50726 0x22a05cc087001e 0xbc03580df054e) (w 0xe4c00780870172 0xd14007c00b08e2 0x11e41618654805f 0x8fc20e83ea810f)) (q (w 0xab410183a30012 0xe4c14980290732 0x4bc0e4408b88e2 0x5c41ae808b074a) (w 0xecc0b0814b0022 0x11c40f284790772 0x3c043802f0016 0x12741f5408b8726)))) (q (q (q (w 0x5c4231814b083e 0x80c004835d0646 0xe941d18045055a 0x11e40088295025e) (w 0xbc005847103ca 0xb0415e8393010e 0x1ed2004c00f0116 0x240038109021e)) (q (w 0x3c017808b057a 0x4d2003c4710726 0xebc0f2806d03f2 0x1e23c8007038e) (w 0x9c4004c76500c5 0x11e438c87390476 0x1c0e3847103ca 0xfc416c83268017))) (q (q (w 0x167c13886fa801f 0x2dc3ac401188e2 0x5a022c1e5005f 0x42022c04500da) (w 0x71c0f2815d0eca 0xe4c23c814d077a 0x1d9c0084063800e 0x460e384790ed6)) (q (w 0x8ec13882410011 0x4404180170b82 0x79423c800b00c6 0x1e00381c708e2) (w 0x11c423c80b10235 0x112003c045000e 0x176a003c0070136 0x190a004c5d90002))))) (q (q (q (q (w 0xbb43cd400b835a 0xd8c1ad401185e2 0xb541bc4045862e 0x64405f406385a2) (w 0x5ca045c401035e 0x119406040b98166 0x276239809c817f 0x4a060c25f0dc9)) (q (w 0x11ac0164013806a 0x37e05581ee805b 0x14b2085c3e50281 0x130c0d3410f83e6) (w 0x50623c8196822f 0x1f403a819b00dd 0x7b4093801680fb 0xf7425f8724824f))) (q (q (w 0x1924000863a82bb 0x5ce2cf821482c3 0x5c20c6c09f03f5 0x64622f81eb0abe) (w 0x5020cbc2c70345 0xe20a0c147020a 0x59c181810503ea 0x7ac09c857b0d7e)) (q (w 0x382082c14708be 0x1a40d282c70082 0x222034c3ed0606 0x68c0a782d10006) (w 0x5d433740e18726 0x5d6163814e82cf 0xbca0cdc4bf0d45 0x18c07241a784c2)))) (q (q (q (w 0x6be07b80b8835b 0x5920e2c3690c89 0x7440ac4165828e 0xe43a7814e82b3) (w 0x72624181808073 0x9c20c8c4530321 0xd5c31241d18ea2 0xa1c0cc828883c7)) (q (w 0x5bc0e74199897e 0x754121846d004e 0x5be13886c0804f 0x4540d9805d02f9) (w 0x17633c83fd02f2 0x974138812b03f5 0xdb40e2411584c6 0x51c01d87ca8257))) (q (q (w 0x5e638885b48077 0x11a0bec3570b61 0x6ce2e280f90332 0xcec38a85970ce5) (w 0xcbc0d9817d0152 0x40b383670d5e 0xd5c34a8631062a 0x86a0e2c6a10dba)) (q (w 0x11dc02381990186 0x1abc19781c50bee 0xc541ab85c50c62 0x1b74000816706ce) (w 0x43a0e2c6950d42 0x11c28e84690186 0x11dc25f8695011e 0x43a023c3570b8a))))))) (q (q (q (q (q (q (w 0x147423480c3018e 0x1b02063c477097e 0x1b9c2c580c701c6 0xc542e28047065e) (w 0x59c1b383570c62 0x1a5435086dd0002 0x404b8166808f 0x77c34a86dd062a)) (q (w 0x17403040978d82 0x14f427381c506de 0x5f4054833b0a8a 0x185c08080f90b46) (w 0x40b383150c5a 0x57409e86dd0d2a 0x1c941e3862b071e 0x12fc0de8629012e))) (q (q (w 0x19c202ec3570c62 0x1740cc824b0386 0x59c2e286a1012e 0x18c434a86dd0002) (w 0x6cc197405d86ae 0x162418586b701be 0x1a8c116849b041a 0x120c39b85b101f2)) (q (w 0xc542e2805d08f6 0xd9c1ab8631097e 0x1a8436e800102ce 0x11c2fb405d8d2a) (w 0x5a023c35700ba 0xa2a02ec1330136 0x1c3a013c243004e 0x19aa030c78d087e)))) (q (q (q (w 0x2c400b4097808e 0x37e094818c818f 0xfaa071c4bf064d 0x119c0d883a30556) (w 0x43e09883c10726 0x17ea045c08b0d25 0x119c04541298692 0x502045c15100aa)) (q (w 0x72c219815f0322 0x3d61c983c101ea 0x4960a681250f39 0x8ba0a8c1c902cd) (w 0x29c052415d898e 0x11d40078320814b 0x5ac0b4839308ce 0x1792053c007021e))) (q (q (w 0xbfc189410f87d6 0x1bc40fa80a482bf 0x5f61e08393028e 0x212021c04303e9) (w 0x6e420d8327025a 0x3bc2da80b500b2 0x24000864b036e 0xd5c1a4869902fa)) (q (w 0xe4c0f88413000e 0xd440a181510782 0x164271808a80b3 0x1660a1800702a2) (w 0x1c271802d0179 0x7b4192877a805b 0xf041c980870732 0xc540a486b4810b))))) (q (q (q (q (w 0xb541f880850c1e 0xa6c01582b102d6 0x10c426883a30bca 0x7c42098467045e) (w 0xd9c00383930782 0x784306802d0c2a 0xe4c0f880f506a2 0xd5c0a180590782)) (q (w 0x8bc00084c6810b 0x1640bb837b0d32 0x29c16b4059810a 0xfb4168879d08de) (w 0x71c1e0839301c6 0xb1a043c22f096e 0x10840d28585024a 0xd0c1a680870296))) (q (q (w 0xf04082803a810f 0xd5c044408b838e 0x118c1a48297000a 0xb64087816b001e) (w 0x11d43b280e305a2 0x7c40458087000e 0xf0411784b70726 0xc0cb400588ce)) (q (w 0x1b2c0c4813105a2 0x119c23a879b0362 0x1a02007c3c10726 0xee410880cb01d2) (w 0xe8c0b483f307da 0xac0148023021e 0x1c2338475055a 0x12dc1e0839303e2)))) (q (q (q (w 0xc9a011c08b045e 0x2242ac82d10372 0x1c1ab800f0046 0x7c40458087038e) (w 0x8bc25b81670726 0x8e00284670782 0xee40d1830701f9 0x1434c80230086)) (q (w 0x7c404280590116 0x50c1e0839308ea 0x8e17b8638800b 0x1c360826f0d22) (w 0xc82014c22f0982 0x5c16c816b07e2 0xabc0a682c7021e 0x3c1da83b30556))) (q (q (w 0x11d4014834d010e 0x1c1e0839308ce 0x3e11784b703c2 0x1a4400783430045) (w 0x130400386c104de 0xd5432d400f845e 0x3c1aa815c8053 0x191a007c143000a)) (q (w 0x3c1aa86990002 0xb2007c0050692 0x10043498055028a 0xae00383c10726) (w 0x1b041a883550045 0x3c0158029000e 0x49a002c0050286 0x3d40be803b00d6)))))) (q (q (q (q (w 0xf040a18005094a 0x292002c4670726 0x84c22f857b067e 0xf340a38475042a) (w 0x4fc0128552800f 0x2dc0b28163019e 0x4ec05a80c3018a 0x15ec22f80ad00a2)) (q (w 0x6d41f687890612 0xf340a381c7034a 0x4fa007c357000e 0x5940b1802500ea) (w 0x2d406180c5026a 0x51c0e380510276 0xc1417d800708ea 0xd5c1e6833f058e))) (q (q (w 0x1b8c03d81390082 0x50c1e68147001e 0x15dc2e3877c800f 0x7943ba87590176) (w 0x90c3bf8166801f 0xd5c3184023845a 0xa612f8732804b 0x9c2015c00109ed)) (q (w 0xb60f285470052 0x1ad433a803101f5 0x24c04c803b8e3e 0x179c06e853d0b22) (w 0x40b383f506ce 0x4643128695062a 0x10e00086988083 0x9400280410c51)))) (w 0x1c09e83570692 0x83 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(2,136904701681718),(3,1121528264114118710),(4,1139528367697362984),(5,139104865665236),(6,119860593524871),(7,5111783784083663729045799399915655),(8,1121523316177870989),(9,905306547423526928),(10,1139536062601142440),(11,9798992004),(13,591805161882311353947127013526),(14,7674638256168252850309),(15,9187518980838741319813),(17,7121294492293772574752),(18,16712073328),(19,77380587593311189430714528),(20,1040437629077045423),(21,1139547611029438551),(22,75264155536068065482784901),(23,127005875388551),(28,40878466961410820634118651451989622921),(29,945889557783802553837109264388),(31,609136625549358428175966994583),(32,9187559539618028634165),(33,2072663),(34,1878069770197835802),(35,16711688304),(36,7674566198024459092103),(37,9445854489055400894630),(39,62871669760841434258464913),(43,1139528367697477686),(46,73752887527039391576932484),(47,515044718053547153251739172996),(48,3579082729298287919126),(49,123160269340877),(50,11806353092075787198481),(52,334877730738144887407620718386919809220767),(54,125906363785349),(62,515045321926098099812703469702),(68,41875631369449486008200261808541991044),(75,16107708528),(78,117110606307475),(85,105016045478050),(87,1040435979809628319),(92,720663361486987399),(95,1139547610426122409),(96,869295345141883030),(99,100615448477828),(100,1157518020081016917),(102,614085967227608350223302320144),(104,42041541452770861791971978035911262340),(107,15385147558008749203492),(110,309517654545131344502293037076),(111,103366241132677),(112,2810228773410230943500361131498120320994689192),(115,67103426665348848495616135),(119,495449289687171103),(131,279807395833728110513388732462),(133,33854018585804027250196524),(134,14295670947),(137,40878608940755437874414784485063458950),(138,69218124476437017641869460),(139,72846082535908821832040607),(141,74357940782199410422628500),(142,17614360247762339142214889415664353284),(144,139104932995303),(148,136901412175926),(149,138552692973661),(153,73752887527039391577047172),(154,74356280534697629862477956),(155,188022327271443),(158,16711483432),(160,596757225156504617180370174121),(161,16711598134),(167,609136625549358428175966994566),(169,563012082741321769),(170,136350113390724),(171,5838921759),(172,1085469776657268881),(173,4612194978517433884692),(175,8855513638850856059080),(176,1139536064413335652),(179,2064508),(183,869298643609600052),(184,102266259734690),(185,74356059173768746019111074),(186,40878466961410820634118651451989622918),(188,7895918101014799630389),(192,68727664812097),(193,563000535318757431),(194,1040435979809628329),(197,4612194980717128228896),(198,103366241058949),(199,68725986828343),(201,9482761497890326970464),(205,75264524470952287177801887),(206,131957436039345),(207,1116992773749923925),(209,74357793388417197140459718),(211,1121502422369714335),(212,9445602259984048185489),(214,554661822695220587937372749966),(215,87421107708039),(218,131957436039359),(221,761166616981053505),(223,16711991398),(224,74961665520464112378355732),(225,210564866121815),(227,163),(228,8389402689),(230,9445602263833949544608),(231,1085473625552068770),(232,42705668583689965552067585973433802888),(237,117110606307506),(238,1121499673254854708),(241,16711860310),(248,9187550532977523703905),(251,139101174472756),(253,103366241058964),(254,16711942240),(256,1585329197751697425),(258,4612122915425703165972),(260,72846082535909922618753184),(261,4612235510914415722556),(262,4612235510913945960508),(263,851249055560073248),(267,9076667379610442629270),(272,562997786338320406),(275,614085967227608350223437562001),(282,1153058409308037220),(286,74962477483486619274412164),(302,869299742987010207),(307,6715263423305535332406),(312,869298644079460514),(332,124804368744580),(337,16711680064),(344,954875284611965060),(349,76171329511625752231428244),(365,563003285909766175),(379,8389304373),(437,4612235513113774497824),(469,17614319690372888063741565640026431525),(500,208915598762076),(502,131957435981998),(511,213),(519,1121499673590669476),(525,9335097462319832473764),(529,1121500773102297238),(532,15034130528),(533,68725315903541),(538,225),(539,869298093920936096),(545,86871083065377),(547,77378373754332164943773841),(548,1080973868241920017),(586,1121496924677243028),(588,1711436585461653596),(596,3383639),(612,1787965337157812228),(617,1531277205459083284),(618,1783483730447679532),(622,1080989268317282413),(626,135802303979668),(632,262470492037476332793191841836),(652,3579082729299630407712),(653,3547457),(661,1008886589873487968),(665,1585335794821406752),(667,74356059200793093166407842),(673,210014909112423),(675,1121499673590669445),(676,73752887527039391577047177),(696,3481969),(697,136351724003460),(703,8264956578477043122272),(706,1121523316177813670),(718,9002835366219214913669),(719,869299743725289634),(755,126035128889805808591347748),(779,67),(780,58337681405932862709162129),(783,136349240836228),(798,414379000178327572),(799,77379074744117759553290256),(826,188022327517206),(828,3416421),(831,1589839396126556220),(832,563009333559468064),(833,25636069431),(835,3383679),(837,68725651259452),(842,2039892),(843,2031700),(844,84),(845,2039904),(846,2031841),(848,96),(853,549499634189041696),(855,3416405),(857,3514721),(858,25636610158),(859,3449173),(860,210014908719159),(862,495431697299800096),(864,1474612),(866,109961162686516),(868,136349441753140),(872,105015844151461),(874,37782510945682611237027871),(878,86),(879,16711745622),(881,8781695141206178586793),(886,25636331582),(892,563003285909782560),(894,7121289985950399873183),(896,193520556802079),(897,1040432131384615062),(898,100616253898804),(899,1153058409375260853),(903,549492487027671072),(908,1098981675453816980),(915,74357424264358147099336872),(923,562997787881824287),(925,900799097895395409),(929,103366240837765),(931,14020088513050473963612),(933,562996686692474911),(939,125355601207437),(940,1040432131183132807),(944,563000535318757407),(947,1107986125795221654),(951,1080943079768596521),(954,1121500773102297223),(959,563003285909766176),(963,4612194981816639914016),(966,3579082729299630096406),(970,1153058410181042407),(973,1121526065091354820),(975,1121527164602982497),(978,1603340847884836900),(982,3579082729299630284831),(1000,563010433071095840),(1001,711647912471830561),(1002,9076667379610442653865),(1003,9335097462319832539309),(1009,824251651279978631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2673579,get4 s2673579 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2673579 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x2d430587610b61 0x27c1b3822d0236 0x10c02e81670a8e 0x11d41ab802f0d32) (w 0xbe0f181e508d2 0x59c1b384dd01b9 0x18a431183150002 0x59c0ad869880a3)) (q (w 0x1441e58707096e 0x9c4047840f0222 0xbc01680290266 0x11a40e3835103c6) (w 0xd2402086c103ca 0x940a18007000a 0xbdc0b340078d36 0xd2432386390002))) (q (q (w 0x10cc0a0402586a2 0x4d2016c147076a 0x2ac37187190106 0x1c0c0c281e50866) (w 0xa6404182ba805f 0xb40178163006a 0x51c0c2801f0e06 0x11a409081e50b96)) (q (w 0xf1c38384bf08ea 0x20c007852a803f 0x4840f280050266 0xf1c38384bf08d2) (w 0x17f401286c1003e 0x1d842db400f800e 0xaec34c80af06e2 0x1c1c0c984bf0c22)))) (q (q (q (w 0x8b40908425078e 0x151c04f846903ca 0x17f401286c1001e 0x27c2bf400f800e) (w 0x11a423a811b0eb2 0x1c1c25f800f03ca 0xf1c2fe80250d82 0x17d2007c355000e)) (q (w 0x120c21280470302 0x15a00fc007001e 0x7c303833706a2 0x51c025401f8252) (w 0x1642012c01f000a 0x46435a823301ae 0xd9c2eb86290c16 0x69c2158178805b))) (q (q (w 0x1434c8357005a 0x9400f87070d82 0x113c0f8841308a6 0x59c00383c7001e) (w 0x1c3ca834908ca 0x1425f82a2800b 0x604007401f800e 0x142598166801f)) (q (w 0x120c0074005800e 0xea002c01f000a 0x1adc09b832b0032 0x160c2c484a90d0e) (w 0x1e0ad831506ce 0xfa43a380c90469 0xd9c0028483000e 0x2fc0b386dd0d32))))) (q (q (q (q (w 0x1a62007c6a1008e 0x191c30886530376 0x1200cc355001e 0x6434c83670306) (w 0xd5c007860b046e 0x59c00086dc801f 0xd2434c800f0033 0x964076870e801f)) (q (w 0x9600c8698803f 0x16c40da816d01cd 0xc0c1f682d500c6 0xc07080890e6e) (w 0xe4c1e0879f0226 0x14103847508ce 0x125c1a4837b001e 0xb63508047084a))) (q (q (w 0x18a41b380070931 0x1a5402386dd005a 0x1a84002835706a2 0x1a82016c0250546) (w 0xbe002802d031e 0x1af201ac0f70091 0xfc00dc01b01d2 0x18a42d883930782)) (q (w 0x81c23a81b701de 0x14127800f04de 0xc0c20986a1005a 0x106a01dc00f0bae) (w 0x1dbc03b805f030e 0x6c2dc40418356 0xdc001804101de 0xf042c2803f029e)))) (q (q (q (w 0x19b42ee865d0726 0xc2418182ff0076 0x81c23a8413083a 0x93c017800f04de) (w 0xb44350802d000a 0xd241a881608037 0x6c3cf803b8cc2 0xea00dc6a1005e)) (q (w 0x1942d2403b805e 0xb9c2d9851b006a 0x12c43cd81570b32 0x59c31b80090812) (w 0x104c016824f005e 0xf040ba86a10f3e 0x81c00d800f0726 0xd440088475000a))) (q (q (w 0x11d41a48175001a 0x6c0078005040e 0x3601d83c10726 0xbc0b380010c49) (w 0x361ab8349001a 0x1af407480690fa5 0x57c01e805f0082 0x1f5c20081a3033a)) (q (w 0x2415880d10f36 0xe4001835102ce 0x81c23a835702ea 0x93c017800f06f6) (w 0xb5416c802d000a 0x104c1e08393001a 0xd24350803b0f3e 0xe6c18683aa8007)))))) (q (q (q (q (q (w 0x1a0c083843d085e 0x19e42b886ed0d72 0xf9420c84170d0e 0x1af428985150a2e) (w 0x93c0db861704f2 0x1b7c090802b01e6 0xc002802d0d42 0xd241a881670012)) (q (w 0xe1ab800f005e 0x72002c4490b51 0x114278400982b2 0x3e21186c0801b) (w 0x1b02008c1e90d81 0x7fc360401b823e 0xae11d86c0803b 0x1b02016c2410d81))) (q (q (w 0x7ec360402f8142 0xe604d86c0806b 0x1b0201dc4690d81 0x11c4360403d88e6) (w 0x10609186c0807f 0x1b02022c1e50d81 0x4bc360404983ce 0x14624a86c08097)) (q (w 0x1b0202ac7430d81 0x15243604057888e 0x17638c86c080b3 0x1b0202fc63f0d81) (w 0x1dd436040658352 0x1ae27286c080d3 0x1b0203ac7670d81 0x14dc360406d80da)))) (q (q (q (w 0x1ee10486c080ef 0x1b0200ac0150d81 0x45c360408383b6 0x21e08686c0810b) (w 0x1b02045c1330d81 0x6343604093813a 0x26e2ce86c08133 0x1b02013c0270d81)) (q (w 0x454360409d83a2 0x28606f86c0813f 0x1932011c0230d81 0x13c0b740a5833e) (w 0x60008166809f 0xfc02e80ed0045 0x29e008801c8047 0x177a042c0ff0109))) (q (q (w 0x10401a40ab827a 0x113c22f801c8083 0x28601680a0815b 0x9a002c73b0009) (w 0x7c2dc40278972 0x12c04c40af8c06 0xd1c1a486328097 0xa1c02486d08133)) (q (w 0xe405340bb8516 0x75c00a84c48073 0x19412e86fd0c32 0x3a407880cc802b) (w 0xca41bd82050c7a 0x32053c33706ce 0x95406d82f9032a 0xdac2dd854f02f6))))) (q (q (q (q (w 0x1aac3c685190efe 0x3e429986810e1e 0xd9c30e866501d2 0x42a006c483062a) (w 0x87c17c8195023a 0x14643bf83f502f6 0xd9c340870f0d56 0x1bf205ec483062a)) (q (w 0x27200ac01503a6 0x18cc00a82270026 0x16ac10680650616 0x3b407880d90b76) (w 0x19941cb800d017a 0xca41bd861d0ba6 0x24404a8483066e 0x5540724013814e))) (q (q (w 0xcdc027800900c6 0x5bc033802b0dba 0x3e42e98057098a 0xdb4107400983ee) (w 0x7dc33780f1002b 0x24185820a8057 0x120c1b6802b0b56 0x7dc016866f04ba)) (q (w 0x261bd85d3045a 0x2e411380930c3d 0x134c364402b82aa 0x1644357802b011e) (w 0x120c050824b095e 0x75c33786fd0506 0xcdc07c837b0972 0xae2e980650dba)))) (q (q (q (w 0x1314027c3ff0015 0xdec2e980650056 0xae00486dd066e 0x12ba021c0430db9) (w 0x73c141824b0386 0x20c02481cd098a 0xdec01a80f90ba6 0x10c33784830dba)) (q (w 0x32c026835880c7 0x19640aa861f00c6 0x13636e833701f2 0x28402580130cbd) (w 0x190c02181670dba 0x2f2009c65900c6 0x197c07880a7012a 0x13403f8039007e))) (q (q (w 0x16ac0b386430026 0x1964015804300c6 0x4e36e86170cca 0x76226845d0039) (w 0x18142dd83670f59 0xe618a80010cb2 0x195c241836d015d 0x13600181be8087)) (q (w 0x16c4076836d0f0d 0x1a5a026c04d06ae 0x1a8436e804d0072 0x62a01cc0250086) (w 0x16ec321865f01da 0x20c01f86590cd6 0xe4022805d03ba 0x2943214039804a))))))) (q (q (q (q (q (q (w 0x85a026c6dd066e 0x18e02287e3018e 0x8ac03e82d901a5 0x10dc1c6817103b2) (w 0x167c0b982870506 0x31405880170142 0x19e0228103016e 0x1e406a82d900dd)) (q (w 0x73402d808d071a 0x5ac0bf8037002e 0x85c03a82190042 0xfc3ab80670196) (w 0x134022805d08a2 0x1ac1a5835306aa 0x40c01a8109003a 0x20c02640218072))) (q (q (w 0xd2c026403783ba 0xdc02481cd0982 0x8400d804100c6 0xd403580390206) (w 0x77434e80128037 0x130431940218036 0xd40108049039a 0xe61a9801b01f2)) (q (w 0xfd42f387a50ca1 0x14f431480970cf2 0x15406580a30cea 0x12dc0b381110096) (w 0x1a540018049039a 0x4c07c802106ae 0x1b7401a80390036 0x27c0d68088807f)))) (q (q (q (w 0x11c2f3854e8083 0xd9c020862906fa 0x32c0198627000a 0xfc00b80b3035e) (w 0xd5c1a8847d0d2a 0xe400984b702ce 0x114c0248011039a 0xcdc00d80f90042)) (q (w 0x44408480ad0dba 0x66c0094005806a 0x4600280350212 0x17dc2d880a90441) (w 0x16dc0ab85fc802f 0xa0c12580168037 0x2ea00bc049039e 0x5a010c1dd097e))) (q (q (w 0xd6401e808300ba 0x9c0b380110042 0xd408486dd066e 0xdb400f4011800a) (w 0x5e24186050b76 0x1b7400880f90036 0x2a40304021808a 0x92c30286590b76)) (q (w 0x12e4251828506be 0x1140e7802102ce 0x42400e84530092 0x3e40748005006a) (w 0x197a008c6dd0022 0x3632c8643001a 0xcdc008808306b1 0x4ac38740118dba))))) (q (q (q (q (w 0x11c008401d8906 0x1b72008c005084a 0x254264401b8036 0x65410f803109aa) (w 0x1e3404083e302f6 0x1a043e8877f0a32 0xd9c18a86f9040a 0x6c1ab80168043)) (q (w 0x9e00883570026 0x16ec32180ed0041 0x9c02280830cb2 0xd5c00986dd0c2e) (w 0xd3c00540138022 0x441ab801302ce 0xda008c6dd066e 0x1ec04281cd0092))) (q (q (w 0x1400881030986 0x1722002c0350212 0x3ac2d34011810e 0x802009c4430b6e) (w 0x16941b684830cfe 0x2436a85ba8043 0xdb418780f10c0a 0xd442d581f702ce)) (q (w 0x7dc0b3822d0042 0x8421486388043 0x9e34d86588043 0x126c106800704cd) (w 0x8435083670906 0x7dc0b3822d0dba 0x1a2a010c005086a 0x1d2c2db403186ce)))) (q (q (q (w 0x72018c0310bfa 0xffc00ec05f01da 0x15c12580310036 0x84038810100ca) (w 0x7dc0b3822d038e 0x5a010c435000a 0x6c125801d06a2 0x59c008806500ae)) (q (w 0x1c421a800503ee 0x92c01840118202 0x8b402181d70512 0x10d400281f702ce) (w 0x4600881010042 0x4600881c700c9 0x11c004c0090cb1 0x760108435000a))) (q (q (w 0x6c0fb801502cd 0x10d4008801d0026 0x10d400d4011800a 0x10941a884c4802b) (w 0x140fb8011086a 0x16cc241801e8037 0x180200ec36d0bf2 0x160c00386870a86)) (q (w 0xdb400e84830936 0x109426280030036 0x10d40fb8167045a 0x1b7400a80050022) (w 0x10c25f80168007 0x140fb81670006 0xe00a8011086a 0x11c24d80070bed)))))) (q (q (q (q (w 0x120c11683570c46 0x7dc0b3836d0dba 0x10d4001800906a2 0x10d40fe8003800a) (w 0xe21a80030cb2 0x1b43278153008d 0x1dc05880ab0a56 0x196423b800f00d2)) (q (w 0x5bc2cf80290ca2 0x7dc0b3802d0b96 0x1e0018045000a 0x30c03980130efd) (w 0x5cc39387570342 0x11dc028800f00b2 0xdb4116803b034e 0x5bc014802d0b3e))) (q (q (w 0x7dc0b38003008a 0x16ea008c007000a 0x8b406580b505b6 0x1400181f702ce) (w 0x443198053001a 0x59c003836d0dba 0xc002870503ee 0x112c01d823c801b)) (q (w 0x14016800d0116 0x16ea006c003008a 0xdb400180230012 0x140fb8167000e) (w 0x3c03480c6800f 0x167c006806d000e 0xc002802d0e0a 0x11dc04d8572800f)))) (q (q (q (w 0x1c3ea80c10896 0x114002870502de 0x120c0b340038006 0x16ea003c00503ee) (w 0x162c35980090e02 0xdb411680070936 0x1600281f702ce 0x14001c3510005)) (q (w 0xe21a80030cb2 0xd5c36481c10001 0x10d436e8003011e 0x16ac01585ba800b) (w 0x59c10280f101da 0xcdc32c800b0d92 0xc017808f0dba 0x160028435008e))) (q (q (w 0x189a003c0030d8a 0xc047800102b6 0x1b740038005086a 0x143194001808e) (w 0x1a6400c82f70002 0x264027866e8003 0xd5c000860a8007 0x72430940058392)) (w 0x401280050006 0x435004e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h36 h44 h47 h52 h58 h59 h63 h64 h76 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2673579 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1338 u92 92),Z2790,Z4058⟩,⟨(R u1 Z408 1),Z1648,Z3105,(R u1 Z408 1)⟩,⟨(R u76 Z820 76),(R u101 Z1995 101),Z3566,(R u76 Z820 76)⟩,⟨(R u85 Z1104 85),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3868,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1456 21),Z2851,Z4100⟩,⟨(R u76 Z501 76),(R Z1734 u36 36),Z3206,(R u76 Z501 76)⟩,⟨Z922,(R u121 Z2100 121),Z3635,Z922⟩,⟨(R u85 Z1167 85),Z2588,Z3905,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1537,(R u57 Z2925 57),Z4120⟩,⟨(R u108 (R u76 Z595 76) 108),Z1808,Z3309,(R u108 (R u76 Z595 76) 108)⟩,⟨Z968,Z2222,Z3721,Z968⟩,⟨Z1215,Z2675,Z3992,Z1215⟩⟩,⟨⟨Z308,Z1585,(R u121 Z2944 121),Z4146⟩,⟨Z771,(R u37 Z1910 37),Z3341,Z771⟩,⟨(R Z1039 u92 92),Z2330,Z3784,(R Z1039 u92 92)⟩,⟨(R u57 Z1248 57),Z2693,Z4035,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1363 u28 28) u59 59),Z2796,Z4066⟩,⟨(R u65 Z443 65),(R Z1657 u92 92),(R u63 (R u57 Z3117 57) 63),(R u65 Z443 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2000 101),Z3574,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1109 85),(R u108 Z2462 108),Z3876,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1488 85),Z2863,(R Z4106 u36 36)⟩,⟨Z531,Z1754,Z3210,Z531⟩,⟨Z926,Z2117,Z3665,Z926⟩,⟨Z1180,Z2594,Z3914,Z1180⟩⟩,⟨⟨(R u76 Z172 76),(R Z1550 u78 78),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4125⟩,⟨(R u108 (R u76 Z606 76) 108),(R u108 Z1846 108),Z3317,(R u108 (R u76 Z606 76) 108)⟩,⟨Z972,(R u108 (R u76 Z2259 76) 108),Z3735,Z972⟩,⟨Z1219,Z2679,Z3996,Z1219⟩⟩,⟨⟨Z343,(R Z1601 u127 127),(R u121 Z2976 121),Z4159⟩,⟨Z777,(R u101 Z1936 101),Z3488,Z777⟩,⟨(R u85 Z1060 85),(R u14 Z2342 14),Z3791,(R u85 Z1060 85)⟩,⟨(R u121 Z1271 121),(R u37 (R u21 Z2720 21) 37),Z4041,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1381,Z2804,Z4070⟩,⟨(R u14 Z466 14),(R u37 (R u1 Z1678 1) 37),(R u121 Z3138 121),(R u14 Z466 14)⟩,⟨Z883,Z2043,Z3579,Z883⟩,⟨(R u21 Z1131 21),Z2511,Z3882,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1507,Z2887,(R Z4110 u36 36)⟩,⟨(R u76 Z541 76),Z1760,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),(R u76 Z541 76)⟩,⟨Z930,(R (R Z2141 u44 44) u58 58),Z3708,Z930⟩,⟨Z1193,Z2639,(R Z3969 u36 36),Z1193⟩⟩,⟨⟨(R u76 Z181 76),(R u63 Z1563 63),(R u121 Z2933 121),Z4134⟩,⟨Z660,(R u101 Z1889 101),Z3322,Z660⟩,⟨Z985,(R u108 (R u76 Z2265 76) 108),Z3761,Z985⟩,⟨Z1224,Z2684,(R Z4011 u60 60),Z1224⟩⟩,⟨⟨Z353,Z1609,(R u121 Z2981 121),Z353⟩,⟨(R u14 Z792 14),(R u101 Z1941 101),Z3515,(R u14 Z792 14)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u14 Z2348 14),Z3829,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1294,(R u101 (R u85 Z2746 85) 101),(R Z4047 u60 60),Z1294⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1391 u92 92),(R u63 Z2815 63),(R Z4080 u36 36)⟩,⟨Z479,(R u101 (R u65 Z1704 65) 101),(R (R Z3179 u58 58) u64 64),Z479⟩,⟨Z898,(R u57 Z2074 57),Z3618,Z898⟩,⟨(R u85 Z1157 85),(R (R Z2562 u52 52) u58 58),Z3886,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u14 Z1519 14),Z2910,Z4115⟩,⟨Z554,(R Z1788 u36 36),Z3305,Z554⟩,⟨Z941,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3715,Z941⟩,⟨Z1201,Z2644,Z3977,Z1201⟩⟩,⟨⟨(R u76 Z187 76),(R u63 Z1572 63),(R u121 Z2938 121),(R Z4138 u60 60)⟩,⟨(R u14 Z683 14),(R u101 Z1895 101),Z3331,(R u14 Z683 14)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u108 Z2270 108),Z3774,(R (R Z1013 u28 28) u52 52)⟩,⟨Z1231,Z2688,Z4023,Z1231⟩⟩,⟨⟨Z403,(R (R Z1631 u28 28) u64 64),(R u121 Z3040 121),Z403⟩,⟨(R u76 Z809 76),(R u37 Z1970 37),Z3525,(R u76 Z809 76)⟩,⟨(R u21 Z1081 21),(R Z2429 u127 127),Z3841,(R u21 Z1081 21)⟩,⟨Z1331,Z2766,Z4054,Z1331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1339,Z2791,Z4061⟩,⟨(R u65 Z434 65),(R Z1653 u92 92),(R u63 (R u57 Z3106 57) 63),(R u65 Z434 65)⟩,⟨(R u76 Z822 76),(R u101 Z1996 101),Z3569,(R u76 Z822 76)⟩,⟨(R u85 Z1106 85),(R (R Z2459 u47 47) u64 64),Z3873,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1475 85),(R Z2856 u127 127),(R Z4103 u36 36)⟩,⟨Z512,(R Z1735 u36 36),Z3207,Z512⟩,⟨Z923,(R u121 Z2102 121),Z3639,Z923⟩,⟨(R u85 Z1168 85),Z2589,(R Z3906 u36 36),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1539,(R u57 Z2926 57),(R Z4121 u60 60)⟩,⟨(R u108 (R u76 Z598 76) 108),Z1811,Z3310,(R u108 (R u76 Z598 76) 108)⟩,⟨Z969,(R u108 Z2252 108),Z3722,Z969⟩,⟨Z1216,Z2676,(R Z3993 u36 36),Z1216⟩⟩,⟨⟨Z309,Z1587,(R u121 Z2945 121),(R Z4151 u60 60)⟩,⟨Z772,(R u37 Z1911 37),Z3351,Z772⟩,⟨(R Z1040 u92 92),Z2335,Z3786,(R Z1040 u92 92)⟩,⟨(R u57 Z1251 57),(R u37 (R u21 Z2710 21) 37),(R Z4038 u36 36),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1364 u28 28) u59 59),Z2797,(R Z4067 u36 36)⟩,⟨(R u65 Z447 65),(R Z1658 u92 92),(R u63 (R u57 Z3118 57) 63),(R u65 Z447 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2011,Z3575,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1110 85),(R u108 Z2467 108),Z3878,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1496,(R (R Z2881 u52 52) u64 64),(R Z4107 u36 36)⟩,⟨Z532,Z1755,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z532⟩,⟨Z927,(R (R Z2138 u44 44) u58 58),Z3668,Z927⟩,⟨Z1182,(R (R Z2616 u52 52) u59 59),(R Z3915 u60 60),Z1182⟩⟩,⟨⟨(R u76 Z175 76),Z1553,(R u121 Z2930 121),Z4129⟩,⟨(R (R u76 Z612 76) u92 92),(R u108 Z1853 108),Z3318,(R (R u76 Z612 76) u92 92)⟩,⟨Z980,(R u108 (R u76 Z2262 76) 108),Z3756,Z980⟩,⟨Z1221,Z2681,Z4000,Z1221⟩⟩,⟨⟨Z344,(R Z1603 u127 127),(R u121 Z2977 121),(R Z4162 u60 60)⟩,⟨(R u14 Z779 14),(R u101 Z1937 101),Z3508,(R u14 Z779 14)⟩,⟨(R u85 Z1062 85),Z2343,Z3810,(R u85 Z1062 85)⟩,⟨(R u121 Z1274 121),(R u101 (R u85 Z2736 85) 101),Z4042,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1388 u92 92),Z2806,(R Z4076 u60 60)⟩,⟨Z469,(R u101 (R u65 Z1692 65) 101),(R u121 Z3150 121),Z469⟩,⟨Z894,Z2058,Z3614,Z894⟩,⟨(R u21 Z1133 21),(R u121 Z2516 121),Z3883,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1513,Z2894,(R (R Z4111 u36 36) u60 60)⟩,⟨(R u76 Z543 76),Z1765,Z3301,(R u76 Z543 76)⟩,⟨Z932,(R (R Z2143 u44 44) u58 58),Z3710,Z932⟩,⟨Z1194,Z2641,Z3970,Z1194⟩⟩,⟨⟨(R u76 Z182 76),(R u63 Z1566 63),(R u121 Z2934 121),Z4135⟩,⟨(R (R Z666 u69 69) u78 78),(R u101 Z1890 101),Z3325,(R (R Z666 u69 69) u78 78)⟩,⟨Z990,(R u108 (R u76 Z2267 76) 108),Z3762,Z990⟩,⟨Z1225,Z2685,(R Z4012 u60 60),Z1225⟩⟩,⟨⟨Z400,(R (R Z1628 u28 28) u64 64),(R u121 Z2982 121),Z400⟩,⟨(R u14 Z793 14),Z1958,Z3517,(R u14 Z793 14)⟩,⟨Z1076,Z2358,Z3830,Z1076⟩,⟨(R (R Z1310 u28 28) u58 58),Z2753,Z4048,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1392 u92 92),Z2829,Z4086⟩,⟨(R u76 Z488 76),Z1712,(R (R Z3181 u58 58) u64 64),(R u76 Z488 76)⟩,⟨Z899,(R u57 Z2080 57),Z3619,Z899⟩,⟨(R u85 Z1158 85),(R (R Z2563 u52 52) u58 58),Z3897,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1527,Z2911,Z4116⟩,⟨Z555,Z1797,Z3306,Z555⟩,⟨Z945,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3716,Z945⟩,⟨Z1202,Z2645,(R Z3978 u60 60),Z1202⟩⟩,⟨⟨Z190,Z1580,(R u121 Z2939 121),Z4139⟩,⟨Z736,(R u101 Z1896 101),Z3333,Z736⟩,⟨Z1027,(R Z2299 u47 47),Z3776,Z1027⟩,⟨Z1232,Z2689,Z4024,Z1232⟩⟩,⟨⟨Z404,Z1636,(R u108 Z3086 108),Z404⟩,⟨(R u76 Z810 76),(R u101 Z1985 101),Z3528,(R u76 Z810 76)⟩,⟨(R u21 Z1085 21),Z2435,Z3854,(R u21 Z1085 21)⟩,⟨(R Z1335 u92 92),Z2770,Z4055,(R Z1335 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1340 u92 92),Z2792,(R Z4062 u60 60)⟩,⟨(R u65 Z437 65),(R Z1654 u92 92),(R u57 Z3111 57),(R u65 Z437 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1997 101),Z3570,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1107 85),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3874,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1482 85),Z2859,(R Z4104 u36 36)⟩,⟨Z525,Z1750,Z3208,Z525⟩,⟨Z924,(R u121 Z2106 121),Z3651,Z924⟩,⟨(R u85 Z1170 85),Z2591,Z3907,(R u85 Z1170 85)⟩⟩,⟨⟨Z139,Z1541,(R u57 Z2927 57),Z4122⟩,⟨(R u108 (R u76 Z600 76) 108),Z1812,(R Z3311 u127 127),(R u108 (R u76 Z600 76) 108)⟩,⟨Z970,(R u108 (R u76 Z2253 76) 108),Z3724,Z970⟩,⟨Z1217,Z2677,(R Z3994 u36 36),Z1217⟩⟩,⟨⟨Z331,Z1591,(R u121 Z2973 121),(R Z4156 u60 60)⟩,⟨Z775,(R u37 Z1913 37),Z3424,Z775⟩,⟨(R Z1041 u92 92),Z2340,Z3787,(R Z1041 u92 92)⟩,⟨(R u121 Z1265 121),(R u37 (R u21 Z2716 21) 37),Z4039,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1365 u28 28) u59 59),Z2802,Z4068⟩,⟨Z455,(R u37 (R u1 Z1666 1) 37),(R u57 Z3124 57),Z455⟩,⟨(R u85 (R u65 Z873 65) 85),Z2025,Z3577,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1111 85),(R u108 Z2478 108),Z3880,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1500,(R (R Z2884 u52 52) u64 64),(R Z4108 u36 36)⟩,⟨(R Z533 u12 12),Z1757,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z533 u12 12)⟩,⟨Z928,(R Z2139 u44 44),Z3670,Z928⟩,⟨Z1187,(R (R Z2618 u52 52) u59 59),Z3962,Z1187⟩⟩,⟨⟨(R u76 Z176 76),(R u63 Z1557 63),(R u121 Z2931 121),(R Z4130 u60 60)⟩,⟨(R u14 Z621 14),(R u108 Z1855 108),Z3319,(R u14 Z621 14)⟩,⟨Z982,(R u108 Z2263 108),Z3758,Z982⟩,⟨Z1222,Z2682,Z4004,Z1222⟩⟩,⟨⟨Z346,(R Z1605 u127 127),(R u121 Z2979 121),Z4163⟩,⟨(R u14 Z781 14),(R u101 Z1938 101),Z3509,(R u14 Z781 14)⟩,⟨(R u85 Z1066 85),(R u14 Z2345 14),Z3825,(R u85 Z1066 85)⟩,⟨(R u121 Z1277 121),(R u101 (R u85 Z2742 85) 101),Z4043,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1389 u92 92),(R u63 Z2811 63),Z4077⟩,⟨(R u14 Z477 14),(R u101 (R u65 Z1698 65) 101),(R Z3155 u127 127),(R u14 Z477 14)⟩,⟨Z896,(R u57 Z2067 57),Z3615,Z896⟩,⟨(R u21 Z1144 21),Z2537,Z3884,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1515,Z2907,(R Z4112 u36 36)⟩,⟨(R u76 Z544 76),Z1782,Z3302,(R u76 Z544 76)⟩,⟨Z934,(R u108 Z2154 108),Z3712,Z934⟩,⟨Z1199,Z2642,Z3971,Z1199⟩⟩,⟨⟨(R u76 Z184 76),(R u63 Z1569 63),(R u121 Z2935 121),Z4136⟩,⟨(R (R Z668 u69 69) u78 78),(R u101 Z1891 101),Z3327,(R (R Z668 u69 69) u78 78)⟩,⟨Z995,(R u108 (R u76 Z2268 76) 108),Z3763,Z995⟩,⟨Z1226,Z2686,Z4014,Z1226⟩⟩,⟨⟨Z401,(R (R Z1629 u28 28) u64 64),(R u121 Z3027 121),Z401⟩,⟨Z797,(R u37 Z1959 37),Z3521,Z797⟩,⟨(R u21 Z1078 21),Z2369,Z3833,(R u21 Z1078 21)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2764,Z4050,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1393,Z2838,(R Z4097 u60 60)⟩,⟨Z495,Z1729,Z3193,Z495⟩,⟨Z906,(R u57 Z2083 57),Z3620,Z906⟩,⟨(R u85 Z1159 85),(R (R Z2565 u52 52) u58 58),Z3899,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1530,(R u57 Z2923 57),Z4118⟩,⟨Z564,Z1799,Z3307,Z564⟩,⟨Z956,(R (R Z2194 u44 44) u59 59),Z3718,Z956⟩,⟨Z1213,Z2646,Z3984,Z1213⟩⟩,⟨⟨(R u14 Z261 14),Z1582,(R u121 Z2941 121),Z4144⟩,⟨(R Z747 u47 47),(R u101 Z1898 101),Z3337,(R Z747 u47 47)⟩,⟨(R Z1036 u92 92),(R u101 Z2317 101),Z3780,(R Z1036 u92 92)⟩,⟨Z1235,Z2691,Z4030,Z1235⟩⟩,⟨⟨Z405,Z1641,(R u108 Z3095 108),Z405⟩,⟨Z811,(R u101 Z1986 101),Z3563,Z811⟩,⟨Z1102,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3861,Z1102⟩,⟨(R Z1336 u92 92),Z2771,Z4056,(R Z1336 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1341,Z2794,Z4063⟩,⟨(R u65 Z441 65),(R Z1655 u92 92),(R u57 Z3112 57),(R u65 Z441 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1998 101),Z3572,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1108 85),(R (R Z2461 u44 44) u64 64),Z3875,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1487 85),Z2862,(R Z4105 u36 36)⟩,⟨Z528,Z1752,Z3209,Z528⟩,⟨Z925,Z2112,Z3661,Z925⟩,⟨(R u85 Z1171 85),Z2592,Z3909,(R u85 Z1171 85)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1544,(R u57 Z2928 57),Z4124⟩,⟨(R u108 (R u76 Z604 76) 108),Z1813,(R Z3314 u127 127),(R u108 (R u76 Z604 76) 108)⟩,⟨Z971,(R u108 (R u76 Z2258 76) 108),Z3733,Z971⟩,⟨Z1218,Z2678,Z3995,Z1218⟩⟩,⟨⟨Z334,Z1596,(R u121 Z2974 121),(R Z4157 u60 60)⟩,⟨Z776,(R u101 Z1932 101),Z3467,Z776⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2341,Z3789,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u121 Z1268 121),(R u37 (R u21 Z2719 21) 37),Z4040,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1367 u59 59),Z2803,Z4069⟩,⟨Z459,(R u37 (R u1 Z1672 1) 37),(R u121 Z3137 121),Z459⟩,⟨(R u85 (R u65 Z875 65) 85),Z2031,Z3578,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1130 21),(R u57 Z2490 57),Z3881,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u14 Z1503 14),(R (R Z2885 u52 52) u64 64),(R Z4109 u36 36)⟩,⟨(R u76 Z539 76),Z1758,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R u76 Z539 76)⟩,⟨Z929,(R (R Z2140 u44 44) u58 58),Z3707,Z929⟩,⟨Z1188,Z2630,Z3968,Z1188⟩⟩,⟨⟨(R u76 Z178 76),(R u63 Z1560 63),(R u121 Z2932 121),Z4133⟩,⟨(R u14 Z622 14),(R u37 (R Z1888 u5 5) 37),Z3321,(R u14 Z622 14)⟩,⟨Z983,(R u108 (R u76 Z2264 76) 108),Z3759,Z983⟩,⟨Z1223,Z2683,Z4008,Z1223⟩⟩,⟨⟨(R Z352 u69 69),Z1606,(R u121 Z2980 121),(R Z4165 u60 60)⟩,⟨Z787,(R u101 Z1939 101),Z3512,Z787⟩,⟨(R u85 Z1069 85),Z2346,Z3826,(R u85 Z1069 85)⟩,⟨Z1288,(R u101 (R u85 Z2745 85) 101),Z4046,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1390 u92 92),(R u63 Z2814 63),(R Z4079 u36 36)⟩,⟨(R u14 Z478 14),(R u101 (R u65 Z1703 65) 101),Z3158,(R u14 Z478 14)⟩,⟨Z897,(R u57 Z2070 57),Z3617,Z897⟩,⟨(R u85 Z1156 85),Z2541,Z3885,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u14 Z1516 14),Z2908,Z4114⟩,⟨(R u76 Z546 76),Z1785,Z3303,(R u76 Z546 76)⟩,⟨Z936,Z2170,Z3713,Z936⟩,⟨Z1200,Z2643,Z3972,Z1200⟩⟩,⟨⟨(R u76 Z185 76),(R u63 Z1571 63),(R u121 Z2936 121),Z4137⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1894 101),Z3328,(R (R Z669 u69 69) u78 78)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u108 (R u76 Z2269 76) 108),Z3764,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1228,Z2687,(R Z4022 u36 36),Z1228⟩⟩,⟨⟨Z402,(R Z1630 u64 64),(R u121 Z3029 121),Z402⟩,⟨(R u76 Z808 76),(R u37 Z1961 37),Z3524,(R u76 Z808 76)⟩,⟨(R u21 Z1080 21),(R Z2377 u78 78),Z3840,(R u21 Z1080 21)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2765,(R Z4053 u36 36),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1449 21),Z2839,(R Z4098 u60 60)⟩,⟨(R u76 Z499 76),Z1732,Z3205,(R u76 Z499 76)⟩,⟨Z920,(R u121 Z2096 121),Z3632,Z920⟩,⟨(R u85 Z1166 85),Z2580,Z3902,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1533,(R u57 Z2924 57),Z4119⟩,⟨(R u76 Z592 76),Z1801,Z3308,(R u76 Z592 76)⟩,⟨Z967,(R u108 Z2205 108),Z3719,Z967⟩,⟨Z1214,Z2674,Z3988,Z1214⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1584,(R u121 Z2943 121),(R Z4145 u60 60)⟩,⟨(R Z749 u47 47),(R u101 (R Z1904 u69 69) 101),Z3339,(R Z749 u47 47)⟩,⟨(R Z1037 u92 92),Z2329,Z3783,(R Z1037 u92 92)⟩,⟨(R u57 Z1239 57),Z2692,(R Z4031 u60 60),(R u57 Z1239 57)⟩⟩,⟨⟨Z406,Z1647,(R Z3100 u92 92),Z406⟩,⟨Z813,(R u101 Z1987 101),Z3564,Z813⟩,⟨(R u85 Z1103 85),(R (R Z2457 u44 44) u47 47),Z3866,(R u85 Z1103 85)⟩,⟨(R Z1337 u92 92),Z2777,Z4057,(R Z1337 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
