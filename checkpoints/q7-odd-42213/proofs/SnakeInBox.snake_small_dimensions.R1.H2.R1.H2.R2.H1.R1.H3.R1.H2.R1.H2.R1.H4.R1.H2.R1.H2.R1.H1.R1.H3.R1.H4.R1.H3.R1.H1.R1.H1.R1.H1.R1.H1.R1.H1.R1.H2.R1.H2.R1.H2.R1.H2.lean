import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874334) (lf 155653) (lf 155653)) (lf 1333091880732508168) (lf 100949364644900102929432590) (lf 1007707)) (node (node (lf 92918464454789) (lf 16644489270) (lf 92918464454789) (lf 92918464454789)) (lf 3288703017) (lf 12617996332616565440534) (lf 3490079)) (node (lf 47830433718291) (lf 104466222637210) (lf 1843297) (lf 3391829)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 7584194637) (lf 3408255))) (node (node (node (lf 4630585349) (lf 14362001443) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 53331750412305) (lf 141304358887615)) (node (node (lf 112710479126669) (lf 17046683715) (lf 112710479126669) (lf 112710479126669)) (lf 1080961229026328744) (lf 123709622395033) (lf 3244331)) (node (lf 84023517546408279781031942) (lf 34638307647519) (lf 8302034753247350751392) (lf 3375457)) (node (lf 417827) (lf 128106595147973) (lf 132507192058063) (lf 117657408552976))) (node (node (node (lf 4764803079) (lf 11274838056) (lf 4764803079) (lf 4764803079)) (lf 3288702989) (lf 123709085573265) (lf 3195139)) (node (node (lf 7674638256168252850312) (lf 139652339056726) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499191) (lf 123160135155916) (lf 3506487)) (node (lf 153933305790484) (lf 581699) (lf 1612349146651181094) (lf 3457383)) (node (lf 810742502000967812) (lf 1695949) (lf 132507192074449) (lf 109961363914776))) (node (node (node (lf 40134925950983) (lf 123157382692916) (lf 40134925950983) (lf 40134925950983)) (lf 7449468967) (lf 745555) (lf 3293449)) (node (node (lf 1946329093) (lf 17046683755) (lf 1946329093) (lf 1946329093)) (lf 101717107974313) (lf 69825364451359) (lf 3408201)) (node (lf 17044376608787) (lf 1630279) (lf 128108608430249) (lf 3424627)) (node (lf 127005875314855) (lf 14027432133) (lf 811059) (lf 123155772080156)))) (node (node (node (node (lf 1335429) (lf 2031646) (lf 1335429) (lf 1335429)) (lf 97318121824393) (lf 14027448463) (lf 25502367852)) (node (node (lf 110512261111941) (lf 14362001475) (lf 110512261111941) (lf 110512261111941)) (lf 7583703081) (lf 122060287959238) (lf 3309861)) (node (lf 30238247673863) (lf 1564735) (lf 193520556818512) (lf 3539285)) (node (lf 52228882882575) (lf 7896134315035445444742) (lf 132507057627309) (lf 3539327))) (node (node (node (lf 10000343173) (lf 15435874339) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 53331750395921) (lf 140754602934462)) (node (node (lf 113261375774854) (lf 126457259802696) (lf 113261375774854) (lf 113261375774854)) (lf 3557187603) (lf 1117012018962432152) (lf 3309873)) (node (lf 118207768879239) (lf 140200551866551) (lf 9445746396616225063072) (lf 3490145)) (node (lf 1351717) (lf 128106595147913) (lf 8855513644349823500462) (lf 131951059927056))) (node (node (node (lf 79187223900077411688054791) (lf 123156577386536) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7315234829) (lf 114912724066449) (lf 3293443)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (lf 1396146124410372118) (lf 1826911) (lf 3375425)) (node (lf 101715631349911) (lf 1630403) (lf 128108608413863) (lf 3244399)) (node (lf 56628003282983) (lf 1695939) (lf 141303419314353) (lf 10201423896))) (node (node (node (lf 22541666230281) (lf 131953475846196) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 5570600981) (lf 3178773)) (node (node (lf 86321931657363) (lf 17047683198) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297257) (lf 105785658228184424664121374) (lf 3539273)) (node (lf 102814874558611) (lf 47833655336967) (lf 136904835670185) (lf 3449251)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 2031796) (lf 16644276252)))) (node (node (node (node (lf 1597575) (lf 12080021539) (lf 1597575) (lf 1597575)) (lf 101716705222793) (lf 16040845519) (lf 3113068)) (node (node (lf 110512261243017) (lf 15435874371) (lf 110512261243017) (lf 110512261243017)) (lf 97318524493969) (lf 122060220711062) (lf 3326247)) (node (lf 47830836371475) (lf 4228309039) (lf 123710025212065) (lf 3473751)) (node (lf 123705863938201) (lf 44535120453701) (lf 62129856897103) (lf 9663963152))) (node (node (node (lf 11074117765) (lf 16107044899) (lf 11074117765) (lf 11074117765)) (lf 1433763) (lf 62128917192721) (lf 141304358969569)) (node (node (lf 10035389090457605750796) (lf 16644636744) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1482805) (lf 8255168603) (lf 3424565)) (node (lf 819738705199775878) (lf 21475344432) (lf 7315431461) (lf 3391845)) (node (lf 29140078338053) (lf 8560262142083443769540) (lf 62129856946257) (lf 10200793112))) (node (node (node (lf 11208351879) (lf 131952670539816) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 132506252353737) (lf 3416479)) (node (node (lf 1677893651) (lf 15772467302) (lf 1677893651) (lf 1677893651)) (lf 105015777091735) (lf 53332690001999) (lf 3506497)) (node (lf 101715631349897) (lf 598085) (lf 1071984270166769830) (lf 3375473)) (node (lf 56628540203047) (lf 1925339) (lf 8892402629997261095088) (lf 139648178307096))) (node (node (node (lf 79791760605864921497911300) (lf 13087719478) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452263) (lf 186922480205844) (lf 3375385)) (node (lf 99516339658901) (lf 136901614280857) (lf 123710025162959) (lf 3260747)) (node (lf 119859250954395) (lf 98530627489893313900199942) (lf 893035) (lf 3391869)) (node (lf 1384489) (lf 15906480269) (lf 16712016089) (lf 11274616862)))) (node (node (node (node (lf 1089541) (lf 1335363) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 53331750412361) (lf 1720444884831944766)) (node (node (lf 9887797121270329483268) (lf 16107044931) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030833321) (lf 136903762043081) (lf 3457321)) (node (lf 47832447049751) (lf 8523341871) (lf 141302345474257) (lf 3211615)) (node (lf 123156108116112) (lf 12101424440460528091144) (lf 69826438291503) (lf 100065222246416))) (node (node (node (lf 7231862348606289805445) (lf 17046683683) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925307) (lf 123709085573321) (lf 141304291786976)) (node (node (lf 6493974569610265067656) (lf 14362173526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1387137825643986964) (lf 14967070875) (lf 3359031)) (node (lf 963870385950048390) (lf 21475344432) (lf 195720318058532) (lf 3539301)) (node (lf 99517413531813) (lf 8560262142083443753096) (lf 1657386792662171728) (lf 98966247473176))) (node (node (node (lf 13356032135) (lf 12080144436) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 8855446076609906966728) (lf 3547567)) (node (node (lf 1946361877) (lf 16107044971) (lf 1946361877) (lf 1946361877)) (lf 104465954168998) (lf 53332689936415) (lf 3211591)) (node (lf 7969822186296669536392) (lf 565253) (lf 132506789404873) (lf 3482023)) (node (lf 88859811120685952352403462) (lf 7315529805) (lf 1007715) (lf 100066027552796))) (node (node (node (lf 92919001325703) (lf 126456051843126) (lf 92919001325703) (lf 92919001325703)) (lf 3288719401) (lf 1540282755446358086) (lf 3490073)) (node (lf 810733704834072708) (lf 4228341787) (lf 140202699579599) (lf 3178833)) (node (lf 156132597465100) (lf 127007486189767) (lf 1941739) (lf 3506557)) (node (lf 26940786647049) (lf 7449747535) (lf 141303956054201) (lf 1597470))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 876574) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732491784) (lf 14027448519) (lf 1007675)) (node (node (lf 110510650499205) (lf 139650191573046) (lf 110510650499205) (lf 110510650499205)) (lf 3288702993) (lf 122610110881991) (lf 3522847)) (node (lf 17044108140551) (lf 103916399665309) (lf 193520556818512) (lf 3424597)) (node (lf 8117414155484147122316) (lf 118211393151111) (lf 7584194605) (lf 3441023))) (node (node (node (lf 2483134469) (lf 14362632278) (lf 2483134469) (lf 2483134469)) (lf 876591) (lf 53331750395977) (lf 141304358756543)) (node (node (lf 112711552868493) (lf 17047249022) (lf 112711552868493) (lf 112711552868493)) (lf 1080961229026328720) (lf 136904298930329) (lf 3260715)) (node (lf 100615582834835) (lf 69823216672815) (lf 9445746397716005191840) (lf 3408225)) (node (lf 811043) (lf 119311039013063) (lf 140203907735759) (lf 123154966773776))) (node (node (node (lf 2617434119) (lf 13087604776) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 132505178595473) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11437260579116744491030) (lf 123160135155868) (lf 3522871)) (node (lf 1261021641035644936) (lf 680003) (lf 1612345298024710182) (lf 3506535)) (node (lf 1368103) (lf 1679555) (lf 141303419363537) (lf 117657945423896))) (node (node (node (lf 13745036271621) (lf 126455917625396) (lf 13745036271621) (lf 13745036271621)) (lf 4228243471) (lf 679955) (lf 3178765)) (node (node (lf 3557007381) (lf 17047576702) (lf 3557007381) (lf 3557007381)) (lf 101717107974297) (lf 69825364418639) (lf 3424585)) (node (lf 32437673631771) (lf 47834058006599) (lf 136905372803273) (lf 3506547)) (node (lf 127004935774343) (lf 14832771277) (lf 679987) (lf 126454307012636)))) (node (node (node (node (lf 1597573) (lf 17046683678) (lf 1597573) (lf 1597573)) (lf 128104984289447) (lf 14966972615) (lf 25502367852)) (node (node (lf 92919001391241) (lf 14362894422) (lf 92919001391241) (lf 92919001391241)) (lf 62125695639569) (lf 999917878962077846) (lf 3211559)) (node (lf 47830433718279) (lf 4228341815) (lf 193520556818512) (lf 3359063)) (node (lf 52231030431767) (lf 8486430125394151096454) (lf 130307833036972) (lf 83572547584016))) (node (node (node (lf 11074084997) (lf 15436374118) (lf 11074084997) (lf 11074084997)) (lf 1417379) (lf 62128917192777) (lf 1153061708313116862)) (node (node (lf 26939175837705) (lf 13422649416) (lf 26939175837705) (lf 26939175837705)) (lf 3959873587) (lf 1117015867454455960) (lf 3277107)) (node (lf 118209782161559) (lf 140200551833775) (lf 843875) (lf 3514795)) (node (lf 3020234789) (lf 128107668906181) (lf 9372026984762365821102) (lf 16644177936))) (node (node (node (lf 10134560903) (lf 126455112319016) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 132506252353741) (lf 3318163)) (node (node (lf 10403111059) (lf 16644833376) (lf 10403111059) (lf 10403111059)) (lf 1396149973036613654) (lf 53332690034775) (lf 3408193)) (node (lf 101715094462601) (lf 1613893) (lf 131407143297191) (lf 3285391)) (node (lf 30239321546759) (lf 1794255) (lf 141303419117745) (lf 15771828248))) (node (node (node (lf 40133852274697) (lf 16644472884) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 22817685572) (lf 3211543)) (node (lf 99516071190675) (lf 136901614297241) (lf 105785658223678075989245982) (lf 3162443)) (node (lf 120407060603027) (lf 56629748359175) (lf 1117024664621465768) (lf 3187075)) (node (lf 8486322024707362447522) (lf 13758931085) (lf 17249018089) (lf 139648446742556)))) (node (node (node (node (lf 1335443) (lf 12080930868) (lf 1335443) (lf 1335443)) (lf 128105521225897) (lf 14966972559) (lf 2089087)) (node (node (lf 6198790635083801870468) (lf 15436636262) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030849705) (lf 123709622509769) (lf 3375401)) (node (lf 47832446984211) (lf 4228309023) (lf 141302345490641) (lf 3490135)) (node (lf 123705863938193) (lf 44535120453641) (lf 62129856897071) (lf 10939924496))) (node (node (node (lf 11074183301) (lf 16107462768) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 101553310987325458780586000) (lf 141304358904033)) (node (node (lf 10035389090457605750792) (lf 139651399532616) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 29140480991253) (lf 12765696389844703002650) (lf 3473717)) (node (lf 963853893275631750) (lf 21475344432) (lf 195720318304324) (lf 3424613)) (node (lf 3557138469) (lf 7969930299079227113608) (lf 62129856946225) (lf 10200834072))) (node (node (node (lf 13355835527) (lf 16644374568) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 123709085524113) (lf 3449251)) (node (node (lf 1946329107) (lf 131956831289446) (lf 1946329107) (lf 1946329107)) (lf 101717107859607) (lf 69825498701911) (lf 3522881)) (node (lf 6789122479188201341064) (lf 4899512325) (lf 127558852591782) (lf 3408241)) (node (lf 56628540137479) (lf 1053962173398220994) (lf 9445818464107209818288) (lf 10469228572))) (node (node (node (lf 84122371432583) (lf 109963377180726) (lf 84122371432583) (lf 84122371432583)) (lf 16040583343) (lf 22817570836) (lf 3408153)) (node (lf 99516071190661) (lf 136901614182553) (lf 140202833862871) (lf 3293515)) (node (lf 119859250946194) (lf 98531217785703672605851654) (lf 909419) (lf 3416479)) (node (lf 26940786663461) (lf 1695823) (lf 16712016057) (lf 12080021534)))) (node (node (node (node (lf 872488965) (lf 1597603) (lf 872488965) (lf 872488965)) (lf 8560118005452542083208) (lf 62127843434569) (lf 1720444884026638398)) (node (node (lf 86321394720901) (lf 16107724912) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833297) (lf 119311441666201) (lf 3506473)) (node (lf 47832446984199) (lf 8523341855) (lf 123709890896033) (lf 3277151)) (node (lf 123156108083344) (lf 1477220814650114056) (lf 110620845065368920025317422) (lf 9664225296))) (node (node (node (lf 1105927) (lf 17046986878) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 132505178595529) (lf 141303889133792)) (node (node (lf 7674566190327676371080) (lf 15772336214) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387137825643986964) (lf 122060556427418) (lf 3408183)) (node (lf 1253401) (lf 2621488) (lf 1892455) (lf 3359079)) (node (lf 95119098552453) (lf 647245) (lf 1657386792662171696) (lf 100065759117336))) (node (node (node (lf 1122313) (lf 13087703092) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 8855378520966094717072) (lf 3358983)) (node (node (lf 29138736029701) (lf 16108052592) (lf 29138736029701) (lf 29138736029701)) (lf 104465954168982) (lf 69825498701855) (lf 3293511)) (node (lf 7969822190145161576584) (lf 112713432342661) (lf 132506789404841) (lf 3539313)) (node (lf 100617059377319) (lf 5436448781) (lf 1007699) (lf 10469531676))) (node (node (node (lf 110511187370119) (lf 12214689846) (lf 110511187370119) (lf 110511187370119)) (lf 62125695688745) (lf 1540282755446358038) (lf 3522841)) (node (lf 1237015) (lf 12819341499) (lf 1008928926708973774) (lf 3293521)) (node (lf 88521223397525) (lf 127008023060679) (lf 1958123) (lf 3539325)) (node (lf 10920688686960707141640) (lf 6375989319) (lf 136904835801273) (lf 13422362654))))) (node (node (node (node (node (lf 1106053) (lf 1925150) (lf 1106053) (lf 1106053)) (lf 97318121824421) (lf 14966989007) (lf 8523833435)) (node (node (lf 92919001325701) (lf 13422362691) (lf 92919001325701) (lf 92919001325701)) (lf 7583703085) (lf 119311441649815) (lf 3178789)) (node (lf 30238650343447) (lf 103915996946589) (lf 193520556818512) (lf 3473749)) (node (lf 8117414157133615890572) (lf 127008023044231) (lf 893005) (lf 3473791))) (node (node (node (lf 2483200005) (lf 15033172003) (lf 2483200005) (lf 2483200005)) (lf 876603) (lf 62127843418185) (lf 140754603065566)) (node (node (lf 1171471) (lf 117661166649416) (lf 1171471) (lf 1171471)) (lf 3691421747) (lf 136903761928345) (lf 3309867)) (node (lf 118207768879251) (lf 69823216672799) (lf 9445746397716005126304) (lf 3440993)) (node (lf 1351843) (lf 114912455614601) (lf 140203907735727) (lf 126453501706256))) (node (node (node (lf 4764917767) (lf 109962437656616) (lf 4764917767) (lf 4764917767)) (lf 3020201997) (lf 123709085556937) (lf 3252619)) (node (node (lf 1543675923) (lf 15033262176) (lf 1543675923) (lf 1543675923)) (lf 1396149973036711974) (lf 121510666272924) (lf 3277119)) (node (lf 153933305790472) (lf 811075) (lf 1612349146650951718) (lf 3539303)) (node (lf 30239724216359) (lf 1794253) (lf 141303419363505) (lf 123155503644696))) (node (node (node (lf 22541666164741) (lf 12080472116) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 6107619411) (lf 3326221)) (node (node (lf 3556941829) (lf 16644964464) (lf 3556941829) (lf 3556941829)) (lf 136901614297269) (lf 52232641437727) (lf 3457353)) (node (lf 50029859676187) (lf 56630151028807) (lf 136905372803241) (lf 3539315)) (node (lf 127005875364007) (lf 15906513101) (lf 1666398938913718322) (lf 15771861020)))) (node (node (node (node (lf 1204359) (lf 11274616867) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 16040714439) (lf 3113082)) (node (node (lf 110511187435657) (lf 15033172035) (lf 110511187435657) (lf 110511187435657)) (lf 7583703057) (lf 122060287959190) (lf 3227943)) (node (lf 47832447000599) (lf 4228341791) (lf 23623114832) (lf 3408215)) (node (lf 10551960982613777399830) (lf 8486466157489704943750) (lf 1957999) (lf 85771570872336))) (node (node (node (lf 13221568645) (lf 1335403) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 53331750363153) (lf 140203706269886)) (node (node (lf 44531361882121) (lf 15772221512) (lf 44531361882121) (lf 44531361882121)) (lf 3691405331) (lf 1794139) (lf 3375413)) (node (lf 118209782145171) (lf 105015844192430) (lf 7315677221) (lf 3539297)) (node (lf 3557105701) (lf 128107668971721) (lf 9372022478413690945710) (lf 139647641436176))) (node (node (node (lf 11208302727) (lf 11275165736) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 123709085556881) (lf 3326211)) (node (node (lf 84672462880915) (lf 139653010145376) (lf 84672462880915) (lf 84672462880915)) (lf 11437260579116744491030) (lf 69825498701915) (lf 3440961)) (node (lf 101715631349909) (lf 5167980613) (lf 130857454854342) (lf 3309935)) (node (lf 56628540153895) (lf 1925327) (lf 9445818464107210014928) (lf 131951596797976))) (node (node (node (lf 40134926016521) (lf 139650057355316) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 22817685524) (lf 3277079)) (node (lf 99516339626131) (lf 101716973658265) (lf 123710025195735) (lf 3195211)) (node (lf 102265051635858) (lf 56630687948871) (lf 1080992019110232232) (lf 3219847)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 17249018073) (lf 286750)))) (node (node (node (node (lf 1597587) (lf 12214255651) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 16040714383) (lf 1720444884832075870)) (node (node (lf 7379454313395251101828) (lf 1925187) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030849681) (lf 136904298930391) (lf 3408169)) (node (lf 30238650327047) (lf 8523341879) (lf 141302345490593) (lf 3539287)) (node (lf 123705863905425) (lf 1477224663142154308) (lf 69826572574767) (lf 92368640737296))) (node (node (node (lf 13221666949) (lf 2031651) (lf 13221666949) (lf 13221666949)) (lf 1925295) (lf 101553901283135817486237712) (lf 141303956250849)) (node (node (lf 97316510998665) (lf 123159664394326) (lf 97316510998665) (lf 97316510998665)) (lf 169328347856932) (lf 14967087323) (lf 3506485)) (node (lf 963870386017198226) (lf 2621502) (lf 195720318304292) (lf 3457381)) (node (lf 3557072901) (lf 8560262138234951729288) (lf 62129856716849) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 139649252048936) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 132505178546321) (lf 3482023)) (node (node (lf 3556941843) (lf 16644882534) (lf 3556941843) (lf 3556941843)) (lf 105015642742935) (lf 53332690001951) (lf 3547567)) (node (lf 7969714099905612644488) (lf 4899512325) (lf 130857387475110) (lf 3441009)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 9445818464106941382832) (lf 92369446043676))) (node (node (node (lf 92918464454791) (lf 117659958689846) (lf 92918464454791) (lf 92918464454791)) (lf 16040452239) (lf 1761367) (lf 3424537)) (node (lf 99516339626117) (lf 833265998702641304) (lf 140202833862863) (lf 3342667)) (node (lf 1286173) (lf 98531217821735768159698950) (lf 876643) (lf 3441021)) (node (lf 22542605918217) (lf 5436465223) (lf 16711884985) (lf 12214255646)))) (node (node (node (node (lf 1409359877) (lf 13422362659) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123400) (lf 44535523123217) (lf 14093884496544365527102)) (node (node (lf 95117487743109) (lf 2031683) (lf 95117487743109) (lf 95117487743109)) (lf 132503030800529) (lf 136903762043033) (lf 3522857)) (node (lf 84022336846697872777953286) (lf 34638576148511) (lf 141302345375905) (lf 3318163)) (node (lf 303139) (lf 1477224663142154248) (lf 110621361578709332567638062) (lf 13087408144))) (node (node (node (lf 1543577607) (lf 98967321215016) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 114912858284177) (lf 3162371)) (node (node (lf 7674638247921714299016) (lf 131955757547606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 169328347742228) (lf 123709890977949) (lf 3424567)) (node (lf 1261021641035644936) (lf 1597507) (lf 56631493189671) (lf 3408231)) (node (lf 99517145063557) (lf 745549) (lf 1657386792661942320) (lf 10201096216))) (node (node (node (lf 22541666164743) (lf 109963242962996) (lf 22541666164743) (lf 22541666164743)) (lf 7449485359) (lf 8855446076609906966672) (lf 3383707)) (node (node (lf 1677893637) (lf 2031723) (lf 1677893637) (lf 1677893637)) (lf 101167352037526) (lf 69825364451415) (lf 3342663)) (node (lf 7969822190145161560200) (lf 109964384813188) (lf 136904835915977) (lf 3359091)) (node (lf 127005338443943) (lf 7315497029) (lf 1007667) (lf 109961632350236))) (node (node (node (lf 110512261111943) (lf 15772074038) (lf 110512261111943) (lf 110512261111943)) (lf 3288719377) (lf 1540278906820018198) (lf 3244315)) (node (lf 17044108140563) (lf 12685107355) (lf 1144037465621479630) (lf 3342673)) (node (lf 6936696433977169445004) (lf 118210990497927) (lf 1941613) (lf 3359103)) (node (lf 1333091880732508196) (lf 7449731143) (lf 1153058409375531192) (lf 14362001438))))) (node (node (node (node (node (lf 1204357) (lf 16107044894) (lf 1204357) (lf 1204357)) (lf 101716705222823) (lf 16040730831) (lf 8523833403)) (node (node (lf 110511187370117) (lf 13423370312) (lf 110511187370117) (lf 110511187370117)) (lf 3288670225) (lf 122609976533143) (lf 3227941)) (node (lf 47830836387863) (lf 103916332548268) (lf 23623114846) (lf 3490133)) (node (lf 34636696870935) (lf 8486466157489772093634) (lf 892973) (lf 3506559))) (node (node (node (lf 4630683653) (lf 15033720928) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 62128917192781) (lf 140754603065534)) (node (node (lf 43433863667727) (lf 123158724870216) (lf 43433863667727) (lf 43433863667727)) (lf 3959857203) (lf 1008925627905540248) (lf 3326251)) (node (lf 100615582834823) (lf 96114251522628260181950494) (lf 9445746397715736690848) (lf 3473761)) (node (lf 1368227) (lf 119310502125705) (lf 140203773452495) (lf 15771762704))) (node (node (node (lf 4765048839) (lf 117659019165736) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 132505178579145) (lf 3260675)) (node (node (lf 5570224147) (lf 15772418144) (lf 5570224147) (lf 5570224147)) (lf 1396149973036711958) (lf 123160135041180) (lf 3350935)) (node (lf 153933305774088) (lf 1614019) (lf 131407277777095) (lf 3211631)) (node (lf 25841275035655) (lf 1925325) (lf 132507191877809) (lf 126454038577176))) (node (node (node (lf 40133852209157) (lf 15772057652) (lf 40133852209157) (lf 40133852209157)) (lf 11879702695) (lf 5839151123) (lf 3457297)) (node (node (lf 83417800140907063963435012) (lf 139654083887216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107875993) (lf 69825364418591) (lf 3490121)) (node (lf 10404224882845128286226) (lf 56630687899719) (lf 132506789159081) (lf 3252619)) (node (lf 127005875298439) (lf 14832738501) (lf 2039989) (lf 131951865233436)))) (node (node (node (node (lf 1335431) (lf 11275624488) (lf 1335431) (lf 1335431)) (lf 128104447402121) (lf 13893165199) (lf 25502367852)) (node (node (lf 110512261177481) (lf 15033983072) (lf 110512261177481) (lf 110512261177481)) (lf 91882494582086001678942224) (lf 118761685827734) (lf 3309863)) (node (lf 30238650327059) (lf 8523341883) (lf 123710025212121) (lf 3424599)) (node (lf 88521223381137) (lf 1646665) (lf 69826572574823) (lf 9663922192))) (node (node (node (lf 10000375941) (lf 1925283) (lf 10000375941) (lf 10000375941)) (lf 1925293) (lf 62127843385361) (lf 141304358969585)) (node (node (lf 44533509398541) (lf 131954818023496) (lf 44533509398541) (lf 44533509398541)) (lf 92484965266054652776169490) (lf 6376087635) (lf 3391797)) (node (lf 118209782145159) (lf 139650796044462) (lf 6644342821) (lf 3375461)) (node (lf 2751766533) (lf 128107668906121) (lf 1974385) (lf 85772107743256))) (node (node (node (lf 13355786375) (lf 15771959336) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 132505178579089) (lf 3350935)) (node (node (lf 1220629) (lf 15435915366) (lf 1220629) (lf 1220629)) (lf 105015777091751) (lf 53332690034719) (lf 3473729)) (node (lf 101715094446217) (lf 5167980613) (lf 130857454854310) (lf 3342703)) (node (lf 56627600613383) (lf 1794243) (lf 9445818464107210014896) (lf 16644243480))) (node (node (node (lf 40134926082057) (lf 12214362166) (lf 40134926082057) (lf 40134926082057)) (lf 11745419407) (lf 186922480205844) (lf 3293463)) (node (lf 86321931657349) (lf 136901614280873) (lf 140202833862875) (lf 3244363)) (node (lf 119857237680274) (lf 56630687883271) (lf 1117020816129196200) (lf 3375485)) (node (lf 8486322024707295297670) (lf 14832738445) (lf 17249018041) (lf 1335326)))) (node (node (node (node (lf 873787397950718084) (lf 12215148598) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123428) (lf 1712209) (lf 1720444884832075838)) (node (node (lf 42333143965709) (lf 1597547) (lf 42333143965709) (lf 42333143965709)) (lf 97318390276241) (lf 123709622509721) (lf 3424553)) (node (lf 47830836371463) (lf 4228243487) (lf 123709890961617) (lf 3391835)) (node (lf 88521156264080) (lf 12101424440460528091144) (lf 69826438291535) (lf 98965710602256))) (node (node (node (lf 13221798021) (lf 2031779) (lf 13221798021) (lf 13221798021)) (lf 1532067) (lf 101553901350691461298487312) (lf 141304291852528)) (node (node (lf 97317584773257) (lf 126458199326806) (lf 97317584773257) (lf 97317584773257)) (lf 169328347856916) (lf 14832853147) (lf 3522869)) (node (lf 963870386017198214) (lf 21475344432) (lf 195719646969892) (lf 3506533)) (node (lf 88253503491431971867082756) (lf 8560262142083443769480) (lf 62129722499121) (lf 92369177608216))) (node (node (node (lf 13355901063) (lf 100067638165556) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 132506252353681) (lf 3514795)) (node (node (lf 29139004497941) (lf 139653412798566) (lf 29139004497941) (lf 29139004497941)) (lf 855785096552431766) (lf 69825498701903) (lf 3162439)) (node (lf 7969822190145161576596) (lf 630853) (lf 136905372803303) (lf 3457393)) (node (lf 88859811084653856798556166) (lf 5436448837) (lf 9445818463007429755056) (lf 98966515908636))) (node (node (node (lf 110510650499207) (lf 123157516910646) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 52232641372183) (lf 3473689)) (node (lf 702645114753925252) (lf 1116994424628740264) (lf 140202699612375) (lf 3359055)) (node (lf 156132597514260) (lf 118211393167559) (lf 1007723) (lf 3473789)) (node (lf 26940786663433) (lf 6376005711) (lf 141303956185273) (lf 548894)))) (node (node (node (node (lf 2483101701) (lf 13423108168) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034107016) (lf 62128917192783) (lf 141304358887647)) (node (node (lf 95118293082253) (lf 2031811) (lf 95118293082253) (lf 95118293082253)) (lf 797232803100295312) (lf 136904298930377) (lf 3162411)) (node (lf 84023517438318590189256710) (lf 69823216705591) (lf 9445746397716005191888) (lf 3342687)) (node (lf 319523) (lf 1477224663142137864) (lf 140203907735783) (lf 109960827043856))) (node (node (node (lf 2617319431) (lf 100066832859176) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 132506252353743) (lf 3187075)) (node (node (lf 7674638256168252850316) (lf 16644751446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 846777897163456660) (lf 123709890863261) (lf 3473719)) (node (lf 1261021641035644936) (lf 565315) (lf 1612349146651181126) (lf 3424615)) (node (lf 810742502202319010) (lf 12175328519692063703106) (lf 1657386792527724592) (lf 13087473688))) (node (node (node (lf 40133852209159) (lf 117659824472116) (lf 40133852209159) (lf 40133852209159)) (lf 4228243495) (lf 712787) (lf 3178761)) (node (node (lf 3556974613) (lf 2031851) (lf 3556974613) (lf 3556974613)) (lf 104465886920854) (lf 52232909938719) (lf 3375433)) (node (lf 1269787) (lf 112163408068740) (lf 136904835915945) (lf 3391859)) (node (lf 100616656707719) (lf 7315496973) (lf 811091) (lf 117658213859356))) (node (node (node (lf 84122371432581) (lf 131953610063926) (lf 84122371432581) (lf 84122371432581)) (lf 7583703087) (lf 1540282755446259734) (lf 3522845)) (node (lf 30238247673875) (lf 12819325083) (lf 1144036915530088654) (lf 3375445)) (node (lf 8117288054694580748428) (lf 127007083520135) (lf 925805) (lf 3383707)) (node (lf 1333088032240467976) (lf 7449862223) (lf 1040507) (lf 15033171998))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11e2475c3130669 0x134423c48ed86ce 0x1da439248ef86da 0x50428388f18cea) (w 0x6f415f48f381be 0x17fc30c48f581ea 0x11ea47cc32511ef 0x176c23548fb88be)) (q (w 0x1dd438288fd8c12 0x1ccc39a86530caa 0x19562bf83510a72 0x5a47fc5db0c31) (w 0x1cc2480c07b010e 0x24163a989038ee6 0x19c432e870b08fd 0x135423f4907828a))) (q (q (w 0x242e06f82b69213 0x13e4244490d854a 0x24463bf870a921f 0x1dfc35c49138dbe) (w 0x23e248bc671122b 0x1dcc3b8491989b6 0x182448ec7231237 0xf9c0c1491f8a0e)) (q (w 0x4340a0492187d6 0x24962c786169247 0x5fc0c282fd02e5 0x24a64888670924f) (w 0x24ae035814508f6 0x1864496c5dd058d 0x195c3c186c1125f 0x24c638787130ca6)))) (q (q (q (w 0xf4a499c5e308f5 0xb1a49ac4f509de 0x24e608c8937854a 0x1df249dc45f08d9) (w 0x24fe3b7893d8efe 0x139c4a0c60d0c32 0x46423e49438bfe 0x24c423d494588be)) (q (w 0x251e22f811909ce 0x252627883770915 0x18244a5c91b0ea5 0x35c15b494d8b72) (w 0x41c48440d78bc6 0x9b416781ee9213 0x2546295853e929f 0x254e25284a3114d))) (q (q (w 0x254c46584a11161 0x1f0424f87c492a7 0x1bfa4aac9530f9e 0x1b2a4abc70b0efe) (w 0x1db437649598ee6 0x25763bf872092b7 0x1d742f2495f8efa 0xbc4429475d8cba)) (q (w 0x1da435842ed85da 0x1d043ac871092c3 0x259648a86ac92c7 0x17f24b3c59f0c4d) (w 0x177c29b49698ad2 0x1fec4b487f092d7 0x1dcc380496d9012 0x1c2a4b8c72312df))))) (q (q (q (q (w 0x25ce282895d92ba 0x154a4bac65d0d59 0x25e61bd897783c2 0x1f1c3e187c10f6e) (w 0x1cac394497b8f76 0x142c4bfc6d112fb 0x25643574981866e 0x14224c2c3311307)) (q (w 0x14224c3c78712fa 0x15844bd49898e46 0x25ee3e387c10f6e 0x1c0a4c5c37b091d) (w 0x176c30a498d8ed2 0x14164b88504931f 0x264645984a11199 0xbb441e82f310d5))) (q (q (w 0x264e18a861885db 0x1b224cac2ef12d1 0x11441db49978efe 0x266e3bf876e9333) (w 0x1b22335c66b0239 0xce4162899d922a 0x1b344b082bc933f 0x158c2fe49a18662)) (q (w 0x2174252886a9347 0x269e35c82c4934b 0xae24d4c4510a51 0x1dfc3a849ab854a) (w 0x192e325866e935b 0x1bca337c99d0671 0x89c1df86a50e3a 0x26c60ef82dc935f)))) (q (q (q (w 0x26ce45885e710b9 0xafa4dac37d002d 0x193c35349b78372 0xdf424746a7844e) (w 0x26ee47f84789373 0xeda4dec5e10a6d 0x8ea4dfc3b507c2 0x1dcc35749c18496)) (q (w 0x20dc44f80169387 0xb9c1798880913f 0x1c1c39586b4938b 0x126c25288be938f) (w 0x22c424e88a49393 0x1d6438249cb9392 0x273e23789cd8e6a 0x25c428649d18a6e))) (q (q (w 0x2756194823a93a7 0xce44cbc9970ef9 0x27664c1833a93af 0xaec4edc5e308e1) (w 0x277e4e9847293bb 0x26d24f0c72b0e0d 0x6443ff49b58692 0x6940d3821a93c7)) (q (w 0x279e3bf873a93cb 0x27ae2a189e98e5e 0x1df2352c6a5044d 0x27b630b89ad935a) (w 0x15844f7c1e30439 0x27ce20685ac93e3 0xb724fac3e90b99 0xf9c1e949f783c2)))))) (q (q (q (q (q (w 0x149c294840b096a 0x5ae0b584ba93f3 0x5a4fdc9971249 0x5a4fec129024a) (w 0x4943fcc7ef0ff2 0x205a4ffc7fd0252 0x5a500c1a705ba 0x220c501c1270246)) (q (w 0x267419a4a059146 0x25864b08774940f 0x1da43ba4a09856e 0x28364b0860c9417) (w 0x276415e4a0f857a 0x1842508c1ad0512 0x2340aa4a138afe 0x22f431788c0942b))) (q (q (w 0xc54144899e942f 0x17fc3ba860c933f 0x189c35888c10ca6 0x6b4152826d056a) (w 0x17bc423887503d2 0x217c0d382f305d6 0x15fc50b4a198bce 0x285e30686110bfe)) (q (w 0xee250dc2770675 0x24fc4c94a1d80b6 0x24543b7493f8bfe 0x17fc18a860d058a) (w 0x1f4431787cc943f 0x1ee417287ba9443 0xbac17888569447 0xc4c1994a239446)))) (q (q (q (w 0x289e18a82c4944b 0x5a514c6c90669 0x1dc2515c0ef01d2 0x28be19a8a2d92b2) (w 0x1dcc34a4a318c22 0x7f451ac6af1467 0x28de0d68289056a 0x56251cc28d0675)) (q (w 0x57251dc0fb019e 0x280c4808a3d81de 0x3a44804a038246 0x2406501815b02ae) (w 0x280e34b87690d99 0x1b0c24086590e29 0x290650682b4947f 0x1ec2521c1f105e9))) (q (q (w 0xc4c3d84a4589aa 0xefc4ad8746948f 0x1e0c38989ba9493 0x1af436086530cae) (w 0x26ee18a84d3058a 0x1e0c387c7690e1d 0x264c526c4791497 0x134c4dd85dd0bc6)) (q (w 0x293e18d83389377 0x1c94528c7690dc5 0x29563b486bc94a7 0x18641628a578f06) (w 0x296e08c87b094b3 0x190a52ec06d0f15 0xc3508a5f8ece 0x1a5e3b4869694c3))))) (q (q (q (q (w 0xefc0018a5f0ddd 0x19443b8860c94bf 0x299648e860c94c7 0xa9415a4a678a1a) (w 0x17fc2bf8a2094d3 0x11e2510c60d0c22 0x1dcc3704a6b89a6 0x19744d34a6d8e02)) (q (w 0x29be18a8338934f 0xb12538c5e10589 0x9bc0544a73854a 0x29de0d6853694eb) (w 0x142c53cc95f0c31 0x193253dc31b09b6 0x1dac375464d8c9e 0x1f42327c3bf0cc6))) (q (q (w 0x198e152862f143e 0x29f623585e30589 0x11ac53fc5df0a65 0x1cc632887010e62) (w 0x1f341ca857f0dc2 0x179c3dc866306a2 0x2a063dd81c306c2 0x1f3433185e70f71)) (q (w 0x7843dd8a810856 0x136c4c346638386 0x1c8c2834a819232 0x1dc426d86511507) (w 0x18bc3e88a210f62 0x1ee40d686550f9a 0x198e33187b70bce 0x1c4a510c9110edd)))) (q (q (q (w 0x2a1e3608a858e56 0x11e2544c7210a0d 0x2a2e544865d0e16 0x29141b08a8d88be) (w 0x198c3e0837b0f86 0x29160d681fc8cc7 0x2a26385865d1511 0x29ca547c1ad0ca9)) (q (w 0xc5452c4a91862a 0x2a56071846c9527 0x1dbc54bc5ff0c19 0x134c23c870b0cba) (w 0x2a6e22f83611533 0x17fc26d832514b1 0x2a7e215850a953b 0x1eda550c91d0a19))) (q (q (w 0x287c0d687bb03c2 0x194c35881c3056a 0x178c2ff860d0eea 0x1dd4329870308d6) (w 0x1ee41a885ff0c1a 0x1f0c1bd87c10bce 0x183254dc7d11536 0x1b045394aa38ede)) (q (w 0xc2423c87130cae 0x2a9e4bf8334954b 0x13241848aa98a0e 0x198c2a586250c4e) (w 0x1b0416546639536 0x43423c87130cae 0x13241b0885f08be 0x178c2354a9b8612))))))) (q (q (q (q (q (q (w 0x194435c87010586 0x141c39087230cba 0x21743f98351020a 0x179c42b8a9b06f6) (w 0xb0e18484c90386 0x1ae432e86ad1219 0x178c555c2c51537 0x2abe4b88506955b)) (q (w 0x2ac6439835108e6 0x1c1c32b86b51219 0x2ac4556846d1567 0xc2426481c306f6) (w 0x21d2556c2c301be 0x11b42f1845f1556 0x37c18484c9155e 0xb0e0e182c3155a))) (q (q (w 0x11e2555c57f10fd 0xb0c3134aad88be 0x1832161c6630a96 0x260c19a4ab1945e) (w 0xa9455ac2b71307 0x197435c8a72956f 0x10ac2864ab98ede 0x217c1bd885d1577)) (q (w 0x1dc432887231572 0x152c16186249573 0x2af653285068587 0x173255fc2cf0c4d) (w 0x23ca560c5d5049e 0x201c43488bd020e 0x2426544890891e7 0x1fcc561c0df1421)))) (q (q (q (w 0x2b0c42f4ac58fe2 0x23cc5628909108e 0xe8c1e8823b1582 0x120c19484a709f6) (w 0x189431384c90816 0x79455f85fd0bce 0x14041b082c303c2 0x198c2a58549034e)) (q (w 0x17f4241862483cb 0x120e14483388587 0x23ce2e68ac10b15 0x2b16133820703d1) (w 0xcec563ca2d0c15 0x2b2e10382a09593 0x217c566c2a5143d 0x69c43a81e905de))) (q (q (w 0x2a1c1644acf8386 0x434152847f15a3 0x2b562c1860a95a7 0x1a6c56bc72b0dcd) (w 0x16ce2d9860a95b3 0x2b2233dc6590cf5 0x2b761448adb8afe 0xd4443a837b10e5)) (q (w 0x2b7e236847308be 0x1dc432886cb14dd 0xd441cb4ae184ee 0xe8c3cb89b300d6) (w 0x21a42e6829d082e 0x2b84304857d0afe 0x21a21cbc5ff06c2 0x2b862be857f0b9e))))) (q (q (q (q (w 0x2ae420b85d510d1 0x1c8c4dd83150a1a 0x2b8430487710ca2 0x70c1b085fd072e) (w 0x78442b854b0a92 0x11aa1cbc5ff0bce 0x178c4d98ab986a2 0xc5456782c506f6)) (q (w 0x1af437183971376 0x77402c81c306c2 0xe5e0f085e710ae 0x1824570827714dd) (w 0x1af62ff86cd0eea 0xe5a537c0d90fad 0x21b435e86530e06 0x152c2a485e710ae))) (q (q (w 0x105c286439783c2 0x2b3e4c687748d7b 0x2b8e30685db08d9 0x194c32b87750e0e) (w 0x2434572c6b10d6a 0x1de44f08ade95cf 0x17fc06f8acd0c1a 0x1914321800295bf)) (q (w 0x7840e18ade8c87 0x191457388828c8b 0xe5e0f0839701be 0x2b94322c1ad0579) (w 0x194c381846c95bf 0xadc3ba85e315cf 0x2152574cae50c1a 0x37c0f2839715be)))) (q (q (q (w 0x28cc3804adf8cc6 0x2bae06f8ae89467 0x2b7e56f85ff0cc6 0x162a576c4170b99) (w 0x2bbe2e785d507ca 0x802578c4db0fe5 0x1a6c3048ae104ee 0x1b9c32886570ee2)) (q (w 0x17fc1a8839b0dc2 0x179c41e886d00de 0x152c2a481c306c2 0x2b7c33181e5072e) (w 0x2b8622f8a98872f 0x26cc436837b10be 0x22ba4d9c3610bce 0x1a40a24af38afe))) (q (q (w 0x29f63818a7c95eb 0x79456f83971365 0x194c35c8a7c83cb 0xe5e3b787750cba) (w 0x3ec4d9c4c90919 0x1c8c0a2850714fb 0x2b7e3b886510ce6 0x217257bc06f0735)) (q (w 0x1c9435e4af986a2 0x1b8c2be86530ba2 0x1bc56f839b0c12 0x15f42e846bd86c2) (w 0x17462868609082e 0x194432987230eea 0x1742329c7010e06 0x21ca2e8c7210ede)))))) (q (q (q (q (q (w 0x179c57c4adf86a2 0x2bf613b833895f7 0x2bea2e8c6c90ba2 0x2bee1bd85ff15d6) (w 0x1a7257fc42d0f2d 0x1ba4100869d8cb2 0x1bc35e839b04ee 0x1af61b0885d107a)) (q (w 0x1af2361c6590d85 0x152c2a481c30bda 0x2bec28086130c72 0x1af62ff8aeb06f6) (w 0x194413b86cb0671 0x178c23587010ca6 0x174432e86b9058a 0x1af40f08857062a))) (q (q (w 0x18e42a585490386 0x2bac57d85010c26 0x79433185e70bfe 0x194e53b88508ba3) (w 0x1ada35ec0df1355 0x298411346598cb2 0x1ba6529850c8d6f 0x17744d5cae5056d)) (q (w 0x2bae57580df14c3 0x2bac3314afb907a 0x1a8635082269603 0x1824581cacf08d9) (w 0x2c1e2ec8532960b 0x8ea377c6ef077d 0x1842181c3050606 0x176c3064b09945a)))) (q (q (q (w 0x1944380877108d6 0x1d5e3ac87569617 0x2c3628685bf0e4e 0xe52587c4c90c59) (w 0xd44588c50d14a6 0x10ac5884b138856 0x21b457c862f10d2 0x2c042e885e710ba)) (q (w 0x7961bd836103ca 0xcb22e8c3510729 0x10ac2e84b01845a 0x2c5e07d848c962b) (w 0x19ca58cc05b028d 0x1b8258dc6af0ee6 0xa245224b1d9206 0x2c864818694963f))) (q (q (w 0x1b92591c0df0571 0x2c9633b86e58eb2 0x11ba537c0df14dd 0x17744c94b2794da) (w 0x197435c877d144e 0x2ca636683388cbb 0x19ca595c5dd0c31 0x18f40014b2d92de)) (q (w 0x1c04236463d8c7e 0x2cbe339863f8ca2 0x1a62598c6cb0675 0x24a423e4b338eb2) (w 0x117c0868923166b 0x2b46568847c966f 0x1fca484c9090fe5 0x2bac4848b3989aa))))) (q (q (q (q (w 0x2c8a484c5e706c2 0x2bac42f4b3b8cb2 0x502484c5e71212 0x2cfe2368b3d965a) (w 0x2d060ce81a11645 0x2a0a5a1c4c90a0d 0x1dc450b4a838992 0x7944848662942f)) (q (w 0x198e3b4867483cb 0x24260a086758d9a 0xc4c1654b458672 0x2d2622f8b3e968f) (w 0x2b1254cca991015 0x117c5354ac5834e 0x25664ac87009697 0x2d3619a831b0fe9))) (q (q (w 0xcec33ac6750289 0x17fc18a8ab0969f 0x195e32b877896a3 0x2d4e32887710c11) (w 0x7fa5aac5ef05b5 0x281c5394b57835a 0x2d6e04f80be96b3 0xadc5aec5dd0c19)) (q (w 0x1944357877116bf 0xcd25b0c7230ca3 0x25cc23f4b638d96 0x2c96592814496cb) (w 0x2d5a5b3c06f16ad 0x2b660378af715b2 0x2d7a5b4cb3916c9 0x11625b5c7790d6a)))) (q (q (q (w 0x63c05c80c10142 0x25fe4bf850c96db 0x21fc5a5842b12e5 0x26ee4dd84d310e6) (w 0x1b7a5b2c42b16c9 0xa945494b6f8efe 0x2a4458a88729527 0x1d6439586bf0dce)) (q (w 0x1b9e58f86990d36 0x1dfc2ec872f0ca5 0xd4426d86b91526 0x21fc45788071522) (w 0x1dfc34946538dce 0xd840e189ba8dcf 0x26ec56688749377 0xc944a349bb8386))) (q (q (w 0x29cc189880a928f 0x1c4c4a2880a9527 0xd8454986c10e56 0x2a52389c8c11106) (w 0x26aa58ac45f13a6 0x46454c49ab81c6 0xa941b081c315a2 0x2a743fe4a9988be)) (q (w 0xa940e18a991182 0x2a761898a729533 0x1c045b8c7730d76 0x202c459835108d6) (w 0x2d8a5b9c5db0bfe 0x1dc440587730626 0xdec5b9860d143e 0x2a660e182a51532)))))))) (q (q (q (q (q (q (q (w 0x17fc5b9c4db1579 0x220c5bbc7f516eb 0xad254cca9916f3 0x6b42ee8b7b9306) (w 0x2b9415d4b7d8612 0x135424688c096ff 0x2d545be8abd0992 0x11fa5bec80b0bda)) (q (w 0x4ac46084d51512 0x202c42a8b7d01f6 0x17fc55e4a8986c2 0x2e0618d861896fb) (w 0x18225c1cb751511 0x2b843fe4b858afe 0x1ff25c4c12b170f 0x2df426484d3091a))) (q (q (w 0x7845448b831712 0x7941b085ed1532 0x1c1c3958b6a9513 0x2dae54a80e31533) (w 0x2a2a5c1c70f08f1 0x2e261b0845f09aa 0x2e2e30885b70675 0x21d40c782eb1201)) (q (w 0x11cc0718a9d0fbe 0x2e2c3ba87690e06 0x1e8404683b90696 0x10ac21889cb114a) (w 0x1aec391850d082e 0x22f450b87730d96 0xd240d381c31712 0x2a2431781e50a92)))) (q (q (q (w 0xefc4ad87189203 0x11ac230895b89d6 0xee43b4834b0e06 0x1e845c5808d0eea) (w 0x10ac21889cb114a 0x143420b83f7084e 0x1c8c45c88890a0e 0x22f450b87730d96)) (q (w 0x93417e83068e07 0x2fe05f818502fe 0x2d456585ed02b9 0x1fc205ac62f04ce) (w 0x2d4060808b151e 0x69c51580bf013e 0x2440ae40b58562 0x5fe25282f3017f))) (q (q (w 0x12e43e98a2b0301 0x11241e9862d096a 0x9bc13683070182 0x8a4119823504ce) (w 0x7a20c0c08d034e 0x69c0bf815d05d6 0x2a64236426f894a 0x2340c0826f019e)) (q (w 0x152c02c834906f2 0x11f20c0c2b103ca 0x2dac0c0426f81f6 0x2dac3e9418188be) (w 0x117c0f28181031e 0x1f4c2158b148303 0xbf60c788070ff6 0x1fea50bc45f16d5))))) (q (q (q (q (w 0x100c02c8349016a 0x285c40387d3081e 0xf041e584c105fa 0x1641a481810712) (w 0x18bc48087030a02 0x15240f28a890c26 0x6061468336816b 0x1ca439586d10675)) (q (w 0xcea50bc50d05fb 0x10c43c74a2b850e 0x1e3a54cc7290a1a 0x18b41848337051a) (w 0x1cac3688a8b0992 0xd8405a88071532 0x2404381845f0a96 0x79454486130c5e))) (q (q (w 0x1c3423e40b58a92 0x182c3ac87768e07 0x28dc58f85dd0d32 0x281c16549018afe) (w 0x18b4184848d01f6 0x2b2e095848c9533 0x12340958b1310e5 0x12745654b6b893a)) (q (w 0x2a645b5887e9713 0x2a6624e81c31712 0x2a74308857f100d 0x1ca439586c10ef2) (w 0x132431781c30a0e 0x11ac5aa8ade96d7 0x1de4380860d0bb6 0x1ca4391872b0ee6)))) (q (q (q (w 0x121c3118b6b0a0e 0x18bc1b08a990992 0x152c54480b506f6 0x2c4c43440b583ca) (w 0x2a262f3885d0c5e 0x1e1c38088ff08d5 0x1ca4391872b0ee6 0x1fcc26d831b0a0e)) (q (w 0x2a242f3886d15f2 0x1ca605a837b06c2 0x2e12544cb391519 0xd845444a8d8ef2) (w 0x2d605a872910be 0x1ca64e586551179 0x217a05ac5e70169 0x26ee1b08ae11376))) (q (q (w 0x70c4dd871310d9 0x102c201862511e6 0x12941c483cd0782 0xbcc2f385fd093a) (w 0x1641a481a703d2 0x2d40f2854b0a92 0x26ee0d688468e27 0xd84570885f0e52)) (q (w 0x2a3c42a4729893a 0x1ca443688b311ce 0x26b42dd4729894a 0x23cc3944a898c2a) (w 0xf0420584030c4a 0x12742528389079a 0x78417585fd0bce 0x152c2a480590692)))))) (q (q (q (q (q (w 0x264a547c0b503ca 0x2dae2698a998bfe 0x100c2ea85e70e51 0xd2424e84a50712) (w 0x15fc1cb86088e53 0x215c4348af9062a 0x20fa1cbc5ff0ca6 0xdec1cb883d159a)) (q (w 0x179c5778ae11432 0xd840e187290bfa 0x77402c826d0c4e 0x1c4c114823504ce) (w 0x152c0f280b5151e 0x240447341e58a92 0x21542f3886d15de 0x9b40ee862703ca))) (q (q (w 0x1c4c114823504ce 0x15240e180b5151e 0x2bbc47340b58a96 0x21541528229146e) (w 0x2b14436888303d2 0x17f42f382eb05e6 0x70c46688e30946 0x102c1c441e5834e)) (q (w 0x17f416184a50c4a 0xbcc0f443978692 0x189c136839705d6 0x79602c81a703ca) (w 0x69c0f4826d0c4d 0x256419c439780b2 0x1e6422f828d08de 0x117c552465390fe)))) (q (q (q (w 0x2b22329c3090ca6 0x15fc146846f0bb6 0x22f443a87a11566 0x217a329c6530f86) (w 0x194c3dc8857166e 0x1c4e4b282b68ca7 0x1ca619c899d0595 0x2f406680cf0ca5)) (q (w 0xd2c1ad83eb002e 0x2bbc49a84450772 0x2a4116823905fe 0x70c24f8137065a) (w 0x13243138361034e 0x834312840b0712 0x2b141cb85e703ba 0x1641a4854b0a92))) (q (q (w 0x22d45698860841b 0x132410687c510ee 0x179c1b081c30c4a 0x502106c54b016a) (w 0x41406f82cb122e 0x13cc3ff887710c2 0xfae504860a872f 0xc240e183970c49)) (q (w 0x13cc31243978c4e 0x8341cb87c50ca7 0x2afc05a854b0bce 0xa24464420d8a96) (w 0x8ec0d68ac11342 0x69c0f083291092 0xe5e463826d0612 0x37c1cb8ad310ed))))) (q (q (q (q (w 0x127c4aa88b510c2 0x102c1c4838f0746 0x179c31386250992 0x70c10685fd0586) (w 0x152402c834906c2 0x2a4a106c0b50a96 0xb0e35787730d76 0x179c4364397921a)) (q (w 0x1f4444183970747 0x2d40f2820d0386 0x2b621cbc5490a96 0x17f424f88b306a2) (w 0xfa450e81fa922f 0x17542e688f304ee 0x2d9c45941fb88a2 0x1a5458f88e703f6))) (q (q (w 0x37c15e86af0ee6 0x245c47185f5035a 0x78442a85e710da 0x8343e888cd072e) (w 0x15241b081c303ca 0x21520f2c0b50a96 0x18d447381c31202 0x7ee0f280b5119a)) (q (w 0x23040868a9b0591 0x220c15281c306f6 0x11ba106c1fb03c2 0x1c1c1cbc60b0bb6) (w 0x1ad43b4872b0eea 0x37c48683510d62 0x220c10688b30afe 0x18d447381fb03c2)))) (q (q (q (w 0x7ee0f280b5119a 0x2b42106c1c30585 0x3ec4fe88c108be 0x6440ae8157010a) (w 0xadc06780e30fd6 0x78444182a5041a 0x128c2f7890110aa 0x69c0e181fb0fa2)) (q (w 0x18d4473834906c2 0xe8c0f280b5119a 0x1844567846a83f7 0x2182161c351041b) (w 0x23240e185e71202 0x7ec31880b50c5e 0x19dc0a243a383ca 0xcea34cc6990eb2))) (q (q (w 0x2dc43b846af9212 0x1dc63bf872e8d63 0x176453985330d72 0xd4418986b10c16) (w 0x15fc1bd88a70ffe 0x70c08c8ad08d63 0x1ffc22f82a506c2 0x21dc0e186b1116a)) (q (w 0x23241d1884903c2 0x18c42f388610c5e 0x79605a81e503f6 0x18320fdc4e71701) (w 0x1ac649d83a3959e 0xf962ea83e50b9d 0x16ea35cc06f0401 0x3c099490993da))))))) (q (q (q (q (q (q (w 0x36449d49178026 0x25662c78614926b 0x26860b18165135d 0x4fa4f6c7710ef9) (w 0x1da43c149fd965a 0x1c00281329413 0x2876536839e9433 0x29b62f382dd10ad)) (q (w 0x182c505ca0b0e65 0x122229cc539151f 0x13b42444a9389e2 0x2a96096848e9537) (w 0x11b255fc12d113d 0x2b2647d8ac592ae 0x2b4e03780690f3d 0x117c47d8a6f1589))) (q (q (w 0x2b66597813e958b 0x1504305899b0e75 0x18324cdc52b0afe 0x2c7e2ff8b039606) (w 0xb72597c7730e79 0x147a5b3c05700b2 0x10342d54b71898a 0x2e2658e839a9703)) (q (w 0x16662cb8599135d 0xe6a5c5c5df0a85 0x1da43aa4b8d9226 0x2e3e39f85bb0eab) (w 0x15025c8c26d03d9 0x1340ad4b8f971e 0xb6c5b38b909727 0x2e46095848f05ba)))) (q (q (q (w 0x266e2ff858f1335 0x27725cac9050b75 0x176429f49dd81c6 0x11c4567860e972f) (w 0x1cce3b487329733 0x6ac3078a0b0a69 0x158c46d4b9b8b0e 0x27342994b9d915a)) (q (w 0x2e860b28176973f 0x1cfa3bec9750ef9 0x1d643a049759412 0x1c0659787008e83) (w 0x2be42374a098a86 0x149a597c38f08be 0x4ac5004ba3887e 0x149a5c8cb91174b))) (q (q (w 0x14a25d3c43f09e2 0x148a5d4c44b097e 0x1cea5d5c4ed097a 0x21c51e46e78dce) (w 0x2ebe2c68624975b 0x2ec6264830911ed 0x2ece38286b313b9 0xb725dac9c708e1)) (q (w 0x1cd22a4c48f0a92 0xa40ab4bb78eb2 0x155c2fe4bb982b6 0x1d543714bbb8c6a) (w 0x178435a82ba8dc7 0x1cd43838a770e56 0x2ecc071875908d6 0x11f239ac1ad06a2))))) (q (q (q (q (w 0xac15f47559716 0x117c45b40298052 0x22f41b388ae977b 0x1dc63b8870a977f) (w 0xd9c1a8847d0a6e 0x9a44e04bc18a56 0x2f0e067846c9383 0x16fa5e2c04f0aa5)) (q (w 0xa5e3c6091296 0x17fc5e3464d8c9a 0x2f2e036839e9793 0x15020f3c1e705b9) (w 0x4644034bcd8e7a 0x167c0f64bcf90fe 0x2f4631382d90b4a 0x27524a1c31b1285))) (q (q (w 0x1bfc23549d58656 0xd4423d870b0efe 0x9b416e470b88be 0x265c30d4bd385b6) (w 0x2f5e295854097ab 0xb5a5ecc4f30919 0x18b25edc1c30612 0xa1c3d44bdd8b1a)) (q (w 0x1b543694bdf8512 0xb625f0c3370da7 0x10bc2df4be38612 0x2f9e4ea82da97cb) (w 0x150a5f4c4570185 0x2fb61b38beb8a56 0x139c0fd8a4b08f5 0xeda5f8c5ff17df)))) (q (q (q (w 0x11ca5f9c4510ab2 0x3409a49fd93fa 0x2dbc1cd4135826e 0x4de5f683510e76) (w 0x1cfa39dc9750c35 0xb045d2473f8ed2 0x2b2622f8ac896df 0x2e0e3c184e71705)) (q (w 0x15fc5d2cb09066d 0x17fc4eb81fa97eb 0x195c30849d78636 0x1b5434146578e0e) (w 0x1c1e2a386248d07 0x2fca4d1c49f1345 0x17fc0fd4bf386fe 0x2fe6184862897ef))) (q (q (w 0x23da5fdc5dd058e 0x14453a4bfd89ce 0x7ae0d381ea80a3 0xe322d6c57b0b59) (w 0x15ec2d4438d8692 0xe1e1a483868b53 0xe221c5c3490715 0xd1c1af43898692)) (q (w 0xd761a3835c86bf 0x7a24a4c4931291 0x69c0f741e9834e 0x7b60d381ec83df) (w 0x162a2d5c57b0b55 0x6940e0458b8af2 0x6fe0d281be8383 0x27ca4a7c1a7129d)))))) (q (q (q (q (q (w 0x6944e049f38af6 0x29d62bd8b809383 0x7524d1c6351345 0x67c0ec41d5833e) (w 0x75e0cf81d683b3 0xdc2157c1a1055d 0xd041ba43718682 0xdce1a0837286eb)) (q (w 0x16720dbc19d036d 0x15cc2cd459d8ae6 0x27c603e89f08b37 0x26e2502c83b1409) (w 0x4645a349b98932 0x27e61a389f89703 0x16625ffc0e315d1 0x179c56245998ae6))) (q (q (w 0x2e461608b90958b 0xa324c6490005 0x191c00146418c82 0x12632d80488007) (w 0x89a323c69f044d 0x1aac15742278d46 0x196e37583be855f 0xefa34fc6ed077d)) (q (w 0x1bcc1df46a38de2 0xefe37a83be8d57 0x12ca200c6f70801 0x1d7c2f244b38e2e) (w 0x1bb63b085e48dd7 0x1792378c7650bc9 0x1dfc02445e58ec6 0x10063bf84008093)))) (q (q (q (w 0x1baa259c7730965 0x1d6433346eb8ee6 0x1bb63b486ec8ccf 0x1a0233cc72b0cf1) (w 0x1b5433f46818e56 0x1b563b586d68cff 0x196a323c76b0c8d 0x1db4320465b8ed6)) (q (w 0x1a7e3b6869e8c83 0x1a32343c7670d0d 0x1d2c001468d8ece 0x89e3a582268007) (w 0x1982351c74b0d45 0x1c7436d46618e3a 0x1b6e38e86fa8daf 0x1aaa324c71d0c91))) (q (q (w 0x1b1c34846ab8e3a 0x199636386648d23 0x5a1e4c3c9002d 0x225c00b4347868e) (w 0xcf619e80168d8f 0x5a1a4c349002d 0xf3c00b43c38786 0x1bce4218016879f)) (q (w 0x5a37ac887002d 0x226c00b46f79146 0x1c5e44580168df7 0x5a38ec871002d) (w 0x1efc00b472b9126 0x1d6644780168e97 0x5a3afc85b002d 0x541e940178f3a))))) (q (q (q (q (w 0x1d8640d83d2802b 0xf4a005c00b07a5 0x20bc3b040118022 0x1b1e41686c687a7) (w 0x1bca19ec8190679 0x207c37a46f3901e 0x1bde41d86f68deb 0x1c5a37dc8330df5)) (q (w 0x205c38e47179046 0x1cae415872a8e3b 0x1d623a5c7b50e95 0x204c3af4759904e) (w 0x5e3c980168ebf 0x1d860d689bd0569 0x1ada3b1c07b17e5 0x1d82154c2a9054e))) (q (q (w 0x227a3b0c9c31206 0x237c0058011002a 0x1b2c48185348ecb 0x15fc56e833b0bb2) (w 0x48c1a34767835a 0x48c44f4769824e 0x464163476b824e 0x1b0c163476d8626)) (q (w 0x86c12581c08ee7 0x78c2b089f10eff 0x1e7619289388f27 0x1efe146857f17c9) (w 0x206e2288567076d 0x15c412183dd135d 0x218a417c5350a6e 0x173a421c85d06ce)))) (q (q (q (w 0xcb242dc55b0b3e 0xda4321487184e6 0x221e23d847f08ce 0x222e434858f10c5) (w 0x220a447c3511165 0x1db2449c31b0626 0xd241da4897854a 0x1da609181270ed2)) (q (w 0x226e27a843f0a3d 0x86c16c83291381 0x228e0f0855b043a 0x1c4e15287131271) (w 0x48c37949bd8626 0x24c447d49c1824e 0x49c091875e93e3 0x2f960f0854e95bb))) (q (q (w 0xad25f9c1051011 0xa243b34c0193b2 0x300e48d86108ecf 0x15fc584cb090675) (w 0x1822603c289180b 0x246c604c5350bb2 0x118452f4c0b9206 0x3642394c0d88c6)) (q (w 0x30465968472981f 0x305606c8c13828e 0xada374c6e9073d 0x276e4e1896f13b6) (w 0x1ada530ca6115d1 0x190a574c1c9039e 0x109c1df4c1781fe 0x7345eb4c19883e))))))))) (q (q (q (q (q (q (q (q (w 0x307626785069837 0x163460fc4c90c49 0x308e15586b69843 0x19b2612c2890675) (w 0x141a613c1210006 0xab41634c2992be 0x502616c0ff1857 0x11b2617c0d101fa)) (q (w 0x1c844b7893d11fe 0xb1a618c5070e46 0x25bc48a846d0bc6 0x4140a086730ce2) (w 0x30d618988089867 0x150a61bc4db1011 0xc4c3fe4c39839a 0x30f61bb890e9877))) (q (q (w 0x14fa371c6e3073d 0xcea61fc52b0b1e 0x26c0614c418da6 0x1bc1a8839e9887) (w 0x2c00886f6988b 0x20c0614c4791c6 0x109c2864c498136 0x17408181449897)) (q (w 0x6740d18534989b 0x305e0848c16989f 0x1bda628c06f0289 0x4141634c53825e) (w 0x24be49e892e98ab 0x315e39687210d86 0xd1462cc57f0a65 0x15dc3054c5b867e)))) (q (q (q (w 0x17fc5c24c5d8ae2 0x302e2bf8c0a98bf 0x2afa630c6030c19 0x97430b4abf825e) (w 0xcfc235425b84b6 0x196c37c4c638686 0xdec2444c65886a 0x31a62cf862498cf)) (q (w 0x31ae1a0833f15ed 0x1842636c5750a69 0xd5c3984c6f8b0e 0x2c1c3044c718b0a) (w 0x31ce0228542960f 0x31d612e825917ad 0x19603280dd028d 0x11b423983571819))) (q (q (w 0x1243384c7798c6 0x31ee1ff853e98f3 0x14ca639c04318e5 0xdec2a64c7d8a56) (w 0x32062cf855918ff 0x31b2641c52b18e5 0xc3c19a4c6d8ae2 0x321e01b8346990b)) (q (w 0xe7a644c30d0669 0x940ff4c8b885a 0x344063846c991b 0x323e1218610818f) (w 0x18a4316859f0c75 0x321e0d28c869923 0x1cc2649c4c90915 0x324a64ac3d707b2))))) (q (q (q (q (w 0x1d242cd4c9386c2 0x325e18b83388e93 0x26421a86650df9 0x181c30b4c9987b6) (w 0x326e2d186248c0f 0x23f264ec0150691 0x297a1ebc3d707b2 0x19460e8c4d185e)) (q (w 0x313461786b687b3 0x1b4c33d8c8900ca 0x26ba47ec28104f2 0x307463083d707ee) (w 0x1cb43bd850d0a0e 0xa0413c88fd0e12 0x327e17e850691fb 0x1a92650c6010c19))) (q (q (w 0x1c5a651c2790502 0x22ec00a800b0022 0x142c529839e994b 0x1b2449e861894a7) (w 0x20d447e8808994f 0x322247ec89d11ba 0x2022654cc61145a 0x1b3419d4cab899e)) (q (w 0xf664ad83d90cc6 0xf62193c6c5064d 0x227446e88351956 0xbf617e8a1707ee) (w 0x23f417e8c711661 0xbf447e8c9e85fb 0xce4501820085fb 0x17fc61b8abc87b3)))) (q (q (q (w 0x264a17ec2fd0d8b 0x4bc24748fd9852 0x2754314495b86fa 0x30de36983349327) (w 0xcd2655c46108d5 0xce2656c6630d9a 0x19ec0324bd597aa 0x24be48a892e995f)) (q (w 0x802658c67b0289 0x1b941cf46e78dce 0xd541cd4cb38cee 0x14dc59081fe996b) (w 0x14ca65bc52b039a 0xff42a14a0b9416 0x32e60e6852b1836 0x122a65dc73d0a85))) (q (q (w 0xdec1db4cbd86c2 0x2a5a660c559197f 0xfdc2834cc3945e 0xbf62f382fc998b) (w 0x1b2a663c32f05b1 0x190a664c3351616 0x31366268c2f00ca 0x332e0d585870a71)) (q (w 0x31a20e3c1c70401 0x1b0c3a24ccd8c5e 0x33465638334999f 0x133626b84cd0d55) (w 0x1a4a669c62f0c51 0x280c1984cd5934e 0x238c00a8c469407 0x335e3728af6988f)))))) (q (q (q (q (q (w 0x14ac0e686e70a85 0x33662bf85be8dcf 0x1242214c4290a19 0x15fc3984cdb86c2) (w 0x337e481853299bb 0x32761bb837d1939 0x236c00a80110df5 0x1b2448a82c699c3)) (q (w 0xcd4672c5dd19c7 0x33a61ad83b899cf 0x18043044ceb8892 0x33be2c18b0899db) (w 0xed2678c077076d 0x24ba679c9bf06be 0x9c40f4492f862a 0x2ca267ac5530a9a))) (q (q (w 0x20c6754b298cc6 0x1dc22a83b699d7 0xedc01683b099ef 0x33ee1af83b099f3) (w 0xc4c67ec1cd0e51 0x34060e683d899ff 0x25c6283897108d9 0x16a2681c93d0c2d)) (q (w 0x18a43128d0584e6 0x34264be85069a0f 0x27ee2ff89fb0671 0x342e2a18ccf0595) (w 0x34361be812f0915 0x1422687c35f0765 0x17fc30a4d11882e 0x34562d188f29a27)))) (q (q (q (w 0x345e26d831b17a9 0x23da68cc73f0d99 0x1ac645495f92be 0xe541fd850a9917) (w 0x9f464b4d1b8832 0x347e1c981449a3b 0x31ea690cc750671 0x16142994d2386ca)) (q (w 0xc4c163434f869e 0xd842444d25820a 0x34a602383709a4f 0x33964758ce51561) (w 0xb12662ccc50a19 0xb22695c31103a2 0x192460b8d2d83a6 0x14fa60bc6a50d42))) (q (q (w 0x2f5a1fcc3f907ea 0x9dc10e4d2f8b3a 0x1672698c05b0386 0xa0c19d47478e8e) (w 0x34d626c850a9a67 0x122269bc6730281 0x62c2834d3989ee 0x34ee12381b68317)) (q (w 0x11ca5a3c105168d 0x153a69ec35901ba 0x34fe309854d03ca 0x35062a3840d0715) (w 0x15c20584870711 0x351606581729a87 0x130e26383c50985 0x2532263c4390a4d))))) (q (q (q (q (w 0x1e026a3c58f0bfe 0x17fc5444d498dd6 0x246c5c24a898b1e 0xe326a6c7811a97) (w 0x17fc4844d4f8816 0x1d5c2dc49098afe 0x1e1c30d4d518e22 0x15262a48b909aa7)) (q (w 0x26343998a7f08e1 0x1efa53fc6110eea 0x2c1a371c42f0dc6 0x177c5cc4d558afe) (w 0x1ddc1cb4b998bb2 0xe5e39b8bb713c2 0x27842384d578a66 0x14cc2ed89ce9ab3))) (q (q (w 0xe2a307cb990c1e 0x123c27889cf809e 0x2c04a4d5b891a 0x25622b844b0022) (w 0x5625e2c04d1789 0x11ea6aec2dd009a 0x282c3084d5f8bb6 0x257423d4d618afe)) (q (w 0x298c3c0495d8a0e 0x176c55e4a638bfe 0x141c391896f152a 0x359603f815c9ac7) (w 0x17f26b3c12b091d 0x10c42df4d698c5e 0x35b632780989ad7 0x2572332c6650131)))) (q (q (q (w 0x10c45864d6f89aa 0x102c1c54b0d851a 0x186a6b8c48f091a 0x12c0ae4d738b1e) (w 0x308429f4d7582ae 0x1842610c36711da 0x2e2c4764d779542 0x3a407786f29717)) (q (w 0x153405a854e9af3 0x163c5428d529af7 0x13542854d5391da 0x23b44ab8ab89afb) (w 0x36060e18bec9aff 0x7b2607c351181d 0x29e42834d8380aa 0x36164b1853e94f3))) (q (q (w 0x1bba62cc52b18b1 0x150a6c3c1b70d0e 0x26b42dc4d8992c6 0x27424d6c58f12b2) (w 0x175a6c5c52b06a2 0x17fc4a04d8d88a2 0x363e4ba86169283 0x11ca6c8cb9f08dd)) (q (w 0x14ac29a4d9386a2 0x132c232895c9b2b 0x323e647833a9b2f 0xb1c61681d11845) (w 0x11442934c238596 0xb126cdc4931b33 0x11f26cec19f0342 0x7dc19c4d9f821a))))))) (q (q (q (q (q (q (w 0x1b0c56b82cb0736 0x29dc39c87370da6 0xd0444e82f31082 0x22141898345067e) (w 0x21043a08c3883ef 0x4c416382f30d7e 0x3ec1a283410626 0xa9415b4da190de)) (q (w 0x32c6d087f69b47 0x12241bd8891091a 0x21bc15284b90932 0x12e4098848c9b43) (w 0x1fdc07d81f69b4b 0x12e46d28da1091a 0x17d424680cb10de 0x1bc60a41f78972))) (q (q (w 0x1f6c2468499110a 0x12e419f816b0196 0xbbc4208da5096e 0x7dc42c82f10f7a) (w 0x5145968c6282d7 0x221403787f7020a 0x1ef4420816b0932 0x7dc42c82f105de)) (q (w 0x335c33b416b90de 0xd043fb8105028a 0x2214037886f067e 0x7de24e87bd0932) (w 0x4c2608cc110281 0x12e424680cb0276 0x335e66188a0982b 0x18a466b4da18c62)))) (q (q (q (w 0x5b417f83131b42 0x5b63fb84b902ea 0x148403f863508b5 0x6440ae8bad0a46) (w 0xf2c0b687db01de 0x5b625b84b9078a 0x339222dc96f08d5 0xc940c64cd78626)) (q (w 0x246426d87890d06 0x3ec66b87f699cb 0x12e443781f7091a 0x28f60428a3c83ef) (w 0x123407d8ce50fed 0x21bc25c815f093a 0x369606581309b43 0x1ef43fb810519c9))) (q (q (w 0x3686437815f1b42 0x368444684951829 0x369c0b687bc9b4f 0x125424680cb067a) (w 0x12e44378da1111a 0x157c1c5416d82d6 0x358444c4da18ad2 0x12246d085fd0c5e)) (q (w 0xf2c1a2833f093a 0x7dc420816b0972 0x1ef20b5c16d1142 0x5020fbc16b182a) (w 0x1b942e84c158cf6 0x216406f846f0e0a 0x179c19f83430682 0xe2c66688990856))))) (q (q (q (q (w 0x5b445084b90796 0x1264442816b0f7a 0x5b60fb8495111a 0x5ac0b68da50921) (w 0x37c0a0416b8972 0x139c498848082db 0x224461c884083ef 0x10ac44c85570aca)) (q (w 0xd1419f8341072a 0x1fda498c7410dca 0x1bfc488847d0232 0x36961a1834118c6) (w 0x21bc0b58da79112 0x16ce2d9861682d7 0x1b2c3c0876f0666 0xd0c15286eb0eba))) (q (q (w 0x36a618a85ff068a 0x36ae1a183411b3d 0x35ba6d6c4d30a0d 0x124c28f4daf8232) (w 0x115c2924db188a2 0x189417f88709b67 0x5ac44e48718c52 0xa943ae8aa282d7)) (q (w 0xe6a551c3450686 0x6440b74db580b6 0xd0c1a081f69b6f 0x2c19e41f78232) (w 0x36ee21f8db9802a 0xada5dacbb5056d 0xcfc53b4dbd81c6 0x2440ac4dbf868a)))) (q (q (q (w 0xd141a08c389b83 0x36ee2258dba9873 0x36fa67dccf919f5 0xd0c2358705176e) (w 0x11042934dc3867e 0x371e32c87389b8b 0x102c2474dc98572 0x37c59b4dcb891a)) (q (w 0x373662b8506966f 0x1fda6e7ccdf0e19 0x1ab415b41f783ee 0xc540fb4dd18eba) (w 0x27b64f6853283ef 0x2ed262ac2a518a9 0x374e19f834301c6 0x37563598bb70a6d))) (q (q (w 0x18bc6ebcabb1131 0x376e152875c9bb3 0x25bc3918dd90c49 0x12642068c63110a) (w 0x376627c848d0922 0x24f46eec9190fed 0x37644508c630dfe 0x1fdc67288a09bb3)) (q (w 0x57c4378499187a 0x2282672c0fb113a 0x377e4878ddd9bba 0x3764065849d0261) (w 0x3786446886f113a 0x5ac0b982ff0c59 0x350c2068ddd0196 0x1bfc49e8de11bbe)))))) (q (q (q (q (q (w 0x21bc6ec8ce518c6 0xcd2672c89d111a 0x37661898ce399c6 0x33944444ddd854a) (w 0x221424c8c6699cb 0x22642d4850d0856 0xbfc314862d0c5e 0x33346eb4ddf8466)) (q (w 0x124424c88850716 0x22846ef8d45091a 0x24f444487f71232 0x318c4b787230dfe) (w 0x2abc6314919911a 0x246648c84c9111a 0x2a72557c2870671 0xbc44208859039a))) (q (q (w 0x15744df4d4585e6 0x339448c4dd786f6 0x5ae44e816b10de 0xbcc42c8a771081) (w 0x18bc2b185fd0bce 0x5aa48cc345067e 0x36ea0b5c86f1b4a 0x1e1c54c4ce5912a)) (q (w 0x17fc5514da5950a 0x46451f89389547 0x13cc3fb88890626 0x36ee26483430682) (w 0x377e2ff8d491531 0xd0c2648dbb1142 0x21c26ddc2a5068a 0x21c644e816b0c62)))) (q (q (q (w 0x21624bac9750a7d 0x22845518de18bce 0x21c6437889d10e2 0x179c6f1cdbb10b1) (w 0x5ac43788711bcb 0x376c397416b913a 0xd0c2f38c5b10b2 0x25d44ac4871868a)) (q (w 0x17fc1a283410b1e 0x1d0c56b8af692eb 0x1d043c28a989bb7 0x21041778de28f0b) (w 0x1e1626487851872 0x378e386896f18c5 0xd0424a88891b3e 0xc5430b4de78686))) (q (q (w 0x31561928c549bd3 0xd141a182a50bc9 0x27a461c45e58bfe 0x37b64208c5b1bd7) (w 0xd044f38baf0a7d 0x6b46e44baf868a 0x2d1c3fb4dc99b7e 0x7343a286c31bdf)) (q (w 0x15c2464df19872 0x379424a8df38912 0x1c126f2c86f02d6 0x2162498cc631262) (w 0x37944468dc305fa 0x27846314de588ea 0x22646facc5b0e6e 0x379442085651bef))))) (q (q (q (q (w 0x37e624e8df29bcb 0x1ec04a86350a51 0x12fc0ad889900f2 0x5bc008878512ea) (w 0x13cc6db84f11142 0x1274094800d112a 0x226204ac4b90992 0x22142b185691bda)) (q (w 0x37e404a888d1262 0x228447c87f6812b 0x1cbc446893d09e6 0x22644428c5b1262) (w 0x25444885570aba 0x37943de8df90992 0x1ef204ac16b10de 0x125424e888d05fa))) (q (q (w 0x37c6e4416f88ea 0x5bc3de8859054a 0xe0c245416f893a 0x12e60d485368707) (w 0x21642f28baf1141 0x1bfc4f085e70bda 0x281a2f2cdf318c6 0x1a0436047858626)) (q (w 0x36fa340c313031a 0x24c62f388591bd6 0x1fdc08286811a49 0x1a066f084c9054a) (w 0x5640ad817b01f1 0x12742f382f300f2 0x210434087bd0252 0x14006815f1262)))) (q (q (q (w 0x5ee0b5886f0bca 0x179602a8499091d 0x78c420816f091d 0x22441c2855300aa) (w 0x5ac437809502f6 0x5ae02a848e812b 0x16e20b7c1910a45 0x2ab20bdc533120a)) (q (w 0x21c2340c3411bc6 0x2f1467948718bfe 0x2416002855d06fe 0x24c61528315058d) (w 0xcfc1a180df08dd 0x34fc2cf8df692eb 0x1cdc4f0846a975f 0x316a6dbc34314ee))) (q (q (w 0xd041ca8dc9963a 0x25d46f04de5867e 0x37b6264851e9bd7 0x25643780951b4d) (w 0x2edc6d589190f79 0x318c37f87051222 0x226414e85d49233 0x10b4215858d0f36)) (q (w 0xd041ca853f082e 0x22826d3c345067e 0x29ac525862f16d6 0xd0c1a0862f1142) (w 0x29ae06782b69497 0x228204ac0951139 0x1b0c69241f783ee 0x37e615286ea9b57)))))))) (q (q (q (q (q (q (q (w 0x33926fdc4450a41 0x3ac0664ce58022 0x13cc28f4dfd824a 0x36e60088db89bff) (w 0x339621f889519c9 0xe0a6dcc8951b71 0x13c46dc43838252 0x101c3154e0189da)) (q (w 0x374c3ed462b880a 0xeda701c4bf1ba7 0x28fc3ce4e058122 0x36a444c479d8232) (w 0x28fe31886351142 0x28fc7018dbb0a3d 0x36a6437889d054a 0x36ee2ab8c391121))) (q (q (w 0x36a644e8da91bc1 0x2102701c4bd1ba5 0xbc417787bd1be2 0x381e53b8de09be3) (w 0x132430e83250fed 0x1bb43c18e030a3e 0x167c6dc88a10bfe 0x23cc152858d0b42)) (q (w 0x22542ab85e710b2 0x1fda30ec3450686 0x13bc3cec8a10f3a 0x225626483430682) (w 0x22546dc84f50f39 0x222426483430682 0x22823cecde11c02 0x37c5da4e099546)))) (q (q (q (w 0xa9419f83430f7a 0x374a705c86f10b2 0x21641528e0b0322 0x1e742938df110de) (w 0x37d444c861d1122 0x1e76437889d1b52 0x374e39e89031c0d 0x17f42b288411872)) (q (w 0x226430e88910f3a 0x21bc1a2833f1bea 0x378230ecda9113a 0x2274437861d147e) (w 0x1b46e483988c3b 0x110444c88850f36 0xd046dc8ce50872 0x380a3cec417067e))) (q (q (w 0x179c25d8859054a 0x254437879d147f 0x7da3cec61d113a 0x10144448db909de) (w 0x1874437879d1c02 0xbbc44a885883ef 0x22562b288988f3b 0x22843ce85fd10e2)) (q (w 0x380428984ef1112 0x25451f886e8f3b 0x227430e879d113a 0x2560fb884110de) (w 0x10e444c8de51109 0x105c04a8db919ca 0x294436640958c3a 0x379444c41f78732))))) (q (q (q (q (w 0x112c2228885082e 0x21ba04ac61d012a 0x25425187bd1bce 0x2cdc3de4095913a) (w 0x1e7626a87f68c3b 0xdec67a85e50aa5 0x18bc70445e58aba 0x35143b086ba90e3)) (q (w 0xcfc17988410fee 0x28fc57587bc947f 0x2a8c4508c811122 0x179c42c88710bfa) (w 0x37d444c856310de 0x134c6ef4a3f8932 0x25444683450686 0x1872551c86f054a))) (q (q (w 0x2a8c4508919094a 0x37d444c886f0682 0x18766f08a3f1112 0xd144378dd31b75) (w 0x37d444c85651082 0x21c442c4919867e 0x37d444c886f0bce 0x21646db884090e3)) (q (w 0x21c42fe82f105e6 0x21c61a2833f1232 0x24662f38dc310b1 0x279c3728da71121) (w 0x228437f8705175e 0x159434084d318c6 0x187444289191082 0x226424e88891496)))) (q (q (q (w 0x21c404a888d1bea 0x284061409590de 0x1b94635444f889e 0x1ef46f089750e0a) (w 0x1a0630e8885012a 0x1c2433d80df028d 0x378404a87bd1bd6 0xbbc25c821e90e3)) (q (w 0x2edc2b28345067e 0xa7402d8deb0e0a 0x37ba1a2c06b0f36 0x1af40d482190386) (w 0x1e6c14e834510b2 0x1964438805b00d6 0x15946f587090d86 0x2543de86811082))) (q (q (w 0x37d444c861d110a 0x7c42b7409590de 0x12e626a8506868b 0x22722b7c38b0911) (w 0x53c5c84095812a 0x53e095898b0122 0x356a30ecd110771 0x25409582dd03c2)) (q (w 0x1af622883b88d03 0x1e6e488879d08f1 0x56a3cec1e10435 0x49c6ae486f80f6) (w 0x24661448c4090e3 0x228251fc63318d1 0x1bfc6314a4b95c2 0x1e6e1a183410f36)))))) (q (q (q (q (q (w 0xd042fe862f1495 0x2272525c8910aae 0x2ebe04a8aa385d6 0x30e604a812b05b5) (w 0x15a404887230c39 0x318c1c581ed12de 0x13242058b67016a 0x1274095848d091e)) (q (w 0x227461c826d012a 0xb743cd8889175e 0x22245d780950256 0x1a04420461d8f36) (w 0x55c0ad8901029e 0x17f431a85151132 0x187444684a3091a 0xb740e185e710b2))) (q (q (w 0x53e04a82eb0256 0x2d9c0a78da10a91 0xbac246848f09e2 0x4ac30e888d0946) (w 0x2fdc3fb414f812a 0xd0c2374549927a 0x22544204681867e 0x1f6a44acdbf18b6)) (q (w 0x33c07181570322 0x128c04a82eb0d02 0x16c1cd88848d03 0xd040c8815d175a) (w 0x38c2384901867e 0x24025d7c33f0686 0xcf45d787db01de 0x278434081270246)))) (q (q (q (w 0x128c44a873715ae 0x254175861d111a 0x1dba340c5e710b2 0x22842ff8b850a92) (w 0x17f431a86311132 0x128c0a788890d02 0x1874446809505d6 0x152604883b8829f)) (q (w 0x227230ec2870405 0xd40ac414f829e 0x13c6b3402d805a 0x188c1e284fc8d03) (w 0xe841bb85fd06be 0xb455282db091a 0x2bf21d0c2eb0256 0xc2416d47db8612))) (q (q (w 0xd76016835c912b 0x2234251826f029e 0x378c1a183410f36 0x4ac24e835c9203) (w 0x2540a789011112 0xe844dc833c86bb 0x129404a812b005a 0x268c6fb43a1829e)) (q (w 0x147a1d0c35d0742 0x30fc26488a10c62 0x1cbc48889e708f2 0xd7c62d83e707c2) (w 0xf860a783430682 0x1cbc016891104dd 0x268c44c8c5b07c2 0x12940a783430682))))) (q (q (q (q (w 0x53e1d0888906ba 0x22341d0879b1111 0x18d4446414f829e 0x17f41d088891496) (w 0x12940a788910aba 0x262a0a7cdf706ba 0x2440ad426f8936 0x2a8c0a7889c86bb)) (q (w 0x125c5ec414f812a 0x33e41f4835e8743 0x10fc68a43e18762 0xb223cdc6330782) (w 0x31435b48919266 0xb1469582c90616 0x228613585aa8d6f 0xee4206804f0719))) (q (q (w 0x7d41cd49018762 0x26ba0facbed06ce 0x75218fc31f0646 0xc8e29f854304c2) (w 0x1932525c2e912d1 0x1d2a551c0d501ca 0x1f2c0058011002a 0x10e4222801095fb)) (q (w 0x43449982c6975f 0x338261cc911122a 0xada62dc8db0016 0x91c30842a98552) (w 0x91e48d89c3056a 0xad2631c3f506e5 0x23ea635c19d0342 0x24e408c86c1150a)))) (q (q (q (w 0x20444c18c6a99c3 0x1fb418d85e71307 0x20344cf881499cb 0x6840cf82f305d6) (w 0x1e44045880c933f 0x31aa3c8c28d0512 0x179c4ecc81113b2 0x20e431788310f22)) (q (w 0x10ac50b4d1199ca 0x276268ac4a5103a 0x276668a815905e2 0x56425286551039) (w 0x2764144880d05e6 0x20e431788311a22 0x2766067819d19ca 0x267c0ac879115b5))) (q (q (w 0x18c441888390bfe 0x276441284a30c6a 0x1b241994791819e 0x27662f38810933f) (w 0x1e22337c3130cdd 0x270c6354adb986e 0xc4c16586bb186f 0x16dc2844ce5833e)) (q (w 0x209441884d50c22 0xcec41c86310c5e 0x25f4365877b17ee 0x1ad44e18659127a) (w 0x4ac4108c6b0d5a 0x3ec3f68ce5102a 0x31ac68486b48b6f 0x1e442db89d899cb))))))) (q (q (q (q (q (q (w 0x1e4622f8bc08b6f 0x5024ecc1e105b1 0xd9c2a14bc1995a 0x26c2656c1a3033e) (w 0xd4429b49b1825e 0x34460d1819d1a13 0x34560ef812705b9 0x3026a2c4db1861)) (q (w 0x11ea6adc457032a 0xc4c3f6498f931e 0x1cec2a047ed9b3a 0x357652b86168e77) (w 0x36762ff84d30c29 0x14326d0c5e71069 0x29242ce4da7885a 0x153c20683889493))) (q (q (w 0x368461b88109b53 0x313c2bf8830986f 0x31ac4084c4f8aca 0x6ec10f4db79b42) (w 0x36e62cf8d3e8377 0x2fb42ff88291072 0x2ae437f89e70eba 0x67c2fe84a5103a)) (q (w 0x68e22f81a30342 0x20a45f689e91a21 0x67c2b18557103a 0x1fb461b86ba93d3) (w 0x6740d08b7e8fdb 0x32b25bfcda11022 0x1cbc40e882913ce 0x20a662785690abe)))) (q (q (q (w 0x203261bc4a30bf9 0x27a44148831146e 0x20440d0819f0bfa 0x27a40d1419f9b42) (w 0x129440e86551062 0x20d4175819d033e 0x2dfa0cec7ed102a 0x6760ce88350b6e)) (q (w 0x67e35a89e108d9 0x368440880df1682 0x6760ce87b308be 0x1af20d0c4a11351) (w 0x128405f41a38942 0xd8420b83b0817f 0x19643a245b78696 0x1fb620285288f67))) (q (q (w 0x36e2406c31b0669 0x36844c148158aae 0x13cc6728824903b 0x207418486290992) (w 0x3684408819d1042 0x286c6c6419d8c5e 0x20863bd8a96903b 0x204463588258cb2)) (q (w 0x6760ce88391b42 0x20c2408c3610769 0x19643bd819d1426 0x4944c5419d9b6e) (w 0x6760ce88349053 0x20c60f082e705b9 0x20d60ca84570a4d 0x20e6246862305b5))))) (q (q (q (q (w 0x260e0c984531891 0x25d40a7c14f0f79 0x20a624d88288f7b 0x226a3b1c4a10ec5) (w 0x12646eb489b8c66 0x26a60068d7092eb 0x1e4a3cdc3cd0f35 0xa146774793800a)) (q (w 0x1e4e03e879293d3 0x33ca51bc4d31aa5 0x1eaa5a0c3b5006a 0x29da5bfc853011e) (w 0x29743e04c498a56 0x1c346104a5d95a6 0x13d43124ad38e7a 0x196415a4c218b4e))) (q (q (w 0x7f2635c2a5189f 0x73463a826519aa 0x3143244cad9836 0x14dc164802718e6) (w 0x270c48189150572 0x25415286950d26 0x7340d6852b0582 0x118c3784027833a)) (q (w 0x20bc01086490c02 0x10463587390a6e 0x1a9401381ff03fa 0x150c65c82c1012a) (w 0xa94656852b039a 0x67460d8573035a 0x180c60686f0804f 0x90c013819d07ba)))) (q (q (q (w 0x31ac39c85370a6a 0x15cc65c82c1012a 0x7fc02081fd1836 0x90e29581cd0a86) (w 0xe8e1a883a308d5 0x287423543dd88be 0x36ca378c45f06a2 0x271c15e4a1d8c66)) (q (w 0x1c063808bec995b 0x1b945db81f50a6d 0x2ae437f870513ce 0x22420fac52b08be) (w 0x11f2448c9151222 0x32e61b384670202 0x23ea66acdd50571 0x33960a089299252))) (q (q (w 0x2c0e2ee85e31605 0x35da538ca710a81 0x14fa677c42b0afe 0x354e2958d1186ce) (w 0x368627984971069 0x86a6d9c03f03a9 0x3e26dbc07903be 0x297a6dcc00d000a)) (q (w 0x23ec23c810106da 0x1c642744a5f833a 0xd9c23e47198d3e 0x44c15682c89b77) (w 0x18f433480e69b7f 0x3cc6b240e7833a 0x49407581568cd3 0x136c26a88c09acb)))))) (q (q (q (q (q (w 0x1ff4269880a9b87 0x1fb42914dc39b86 0x372627984908fdb 0x374e22584bf0a49) (w 0xb1c1628043023d 0x37561bd8a9a823f 0x375e30284dd0c29 0x1dea1b9c6dd06e5)) (q (w 0xa9c4854ddf97c2 0x378608381449217 0x16624d0c19d1341 0x6745744599833a) (w 0x20be0ce882e95d3 0xa31ec19d0c79 0x6743204003833a 0x30360ce8c0c8c83))) (q (q (w 0x190a326c19d0c99 0x6743244643833a 0x1a960ce86a48c93 0x1a82353c19d0d4d) (w 0x67432346a1833a 0x89e0ce82268c8f 0x31da443c19d110d 0x6746134c77833a)) (q (w 0x26be0ce89ae984f 0x3132651c19d1945 0x67460b4c4d833a 0x308e0ce8c22982f) (w 0xc7a35bc19d0d6d 0x674154431f833a 0x6760ce8aa28553 0x227a551c0370381)))) (q (q (q (w 0x75a6f1c0e901de 0x1a926f2c6490d1e 0xa0c4d74de78c92 0x45c23d428398ca) (w 0x20c609588309bd7 0x37be2b48091043d 0xefa6f8c08b0429 0x5cc0c14df5833a)) (q (w 0x60e00380330062 0x1cee295858f0e75 0x197e038863d0cbd 0x7526fbc08b02b5) (w 0x16f20eac6a10d1a 0x134c6184e018856 0x380e26589709863 0x5400580110eb1))) (q (q (w 0x19341df4e07918e 0x10641b183949c13 0x3836096848c9c17 0x3122707c1ad0571) (w 0x364c1a88705176e 0x87401582169c23 0x2e265c485328057 0x19aa5e9c2e317a5)) (q (w 0x41c672466b8c82 0x78c1c285529c27 0x285624d8a14870b 0x1bba073c0c501cd) (w 0x2d7a70ac4d10996 0x2d7e48d89c301c6 0x382270bc9d50c59 0x4341634e19869a))))) (q (q (q (q (w 0x178453b4e1b854a 0x387e0d682029c3b 0x15ec2a780590a99 0x388e09582dc9c43) (w 0x5721eec5ff07b9 0x355a712c15b0192 0x7345394d578afe 0x38a62ff89249c4f)) (q (w 0x185c47b84e10b31 0x151665e854489c3 0x238a65ec583135d 0x270c5344e2b8c4e) (w 0xb6a716c1ad0d2a 0x7d26c1c2d91b06 0x38b40fe4e2f86a2 0xdce32683729c63))) (q (q (w 0x38ce16485e31b3d 0x11ea71ac62d11c5 0x1545c94e378226 0x29cc6a586ba9727) (w 0x179c46d85ff10ce 0x18d422b85cc9c73 0x15e42bd8d7b118e 0x38f618d88049c77)) (q (w 0xd2271fc12b02b5 0x63c0aa80ef01d2 0xa7c71d88de9c83 0x38ee11a822f0542) (w 0x237a721c32d0c4d 0x8bc1508e3b0aae 0x157c46f4e3b846a 0x2f92723ce3b1c8b)))) (q (q (q (w 0x35ec46f4be58af6 0x39262bd88c71c8e 0x15ec18483151c69 0x125424f83889c6b) (w 0x392c5dd8e389c97 0x153447181c3040e 0x157c69f854f1c42 0xf342bd8e3511be)) (q (w 0x2f92710ce491c76 0x388471ac87d1c8a 0xa9452c4e219c76 0xc542f388670bfe) (w 0x153c0e188df03ca 0x3884264857b1c8e 0x154252cce3b1c6a 0x1532710c57b1c8e))) (q (q (w 0x38ec2bd8e210416 0xc4c4024a5994b2 0x194a71ac87d1c43 0x25f45a146538af6) (w 0x189418483330da2 0x38e613b857b0c4e 0x2bac71dc5e710cd 0xee2723c8df1c8b)) (q (w 0x22b425285e71546 0x2a8e11784170856 0x86c5518277142d 0x391c3e582f30116) (w 0x38e431788db0546 0x285e46f8235045e 0x1f2c551c0df1c25 0xcb417485fd0946)))))))))) (q (q (q (q (q (w 0x219c26488bb100a 0x179c31386250ca6 0x15ec50b88c70c62 0x285e46f8239046a) (w 0x189c2fe82e90659 0x8e411a857b0c62 0x24f447f88ec9c27 0xba46634e399222)) (q (w 0x2432724c239046a 0x9dc2f38867130a 0x238c724887d062a 0x2a5a724c8df142e) (w 0xc5419986cb1236 0x8e411a8cc69c9b 0x9dc7264cc785e6 0x39243e58cc710fa))) (q (q (w 0x285e50b88e311be 0xc5443e82e905b1 0x6b47184cc78612 0x9dc71d8e31839a) (w 0x39264278a5911a2 0xb943e58aeb10cd 0xb96724887d05d6 0x8e4172832f1b05)) (q (w 0x21f4309823514b2 0x15ba172ca171c92 0x193436e456f9be6 0x237a6c1c3fd06e2) (w 0xd4462442e585ca 0xf3409584fa9c93 0x18cc2e644fb87a2 0x393e2bc857b08ae)))) (q (q (q (w 0x1d525c5c3671715 0x26023aac36f0236 0x173418484c9082e 0x237c31786270c4a) (w 0xb944718e4f118e 0x8bc50b829f0542 0x9dc2bc82350af6 0xbac27d82dc85cb)) (q (w 0x8e4196857b0c4a 0x15ec11a86270a02 0x80c0d68e3a865b 0x1bc13b86cd0d2e) (w 0x260618482770672 0x189c4c0832d0f95 0x237a196c8df0af6 0xa842d7832d173a))) (q (q (w 0xb9411a822f03e2 0x1c9c3ab8cd8865b 0x236c264842b0a16 0x15a42b288ad0c4a) (w 0x15ec196884f11be 0x237a196c2e504ee 0xcb42e482a10ad2 0x260611a822f05ca)) (q (w 0x16fc50bcbe10eb5 0x22b4215857f1c9f 0x172446d82771302 0x18b24c0c2e5065a) (w 0x2f8c4c044fb89f6 0x8bc11a82a10426 0x38d4172832d0b92 0x18c446f42139302))))) (q (q (w 0x354a196c213118e 0x1d0429985d10b62 0x1c3438889030dca 0xd9c1a8845f08f2) (w 0x159445688db0a56 0x16c652c88d10ad2 0x219c23c87711c91 0x22ec1b385e708be)) (q (w 0x260608389068b93 0xa842d785c91739 0x189426485b1109e 0xcb432988bb11be) (w 0x15ec1178213118e 0xb9452c88d1046a 0x427 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(19,108202661146027513818218537),(20,846777897163235461),(21,8560118009301034123397),(22,7969880750134456926341),(36,124824173590529663033212935),(40,13825794191),(50,153934379556869),(74,1491011),(90,1121523314164293729),(95,68009493773195773224362132),(99,186918654631955),(107,1387154318519672857),(115,163423802254450953630540414980),(143,6288235297788053268561628361850898),(154,117659959230615),(155,3800421132488621211656),(167,548888),(181,972895730300936327),(182,153935184863254),(183,77379554490089514531528857),(189,4169459615997574643780),(191,9187383865151929393300),(192,175929444253713),(193,66498963705999737574629509),(197,1585320399376474135),(206,1842008535035191302),(207,20737310740),(208,77380144799410671112683673),(209,72846340934452039239540872),(219,10773132750418941878276),(221,70124486732196270763475077),(223,98967590600869),(224,98967590576260),(227,10920688690259443122183),(234,262460819745340580137078677510),(235,10847144907794660253702),(236,10847144912193109417990),(242,1121523314164293758),(243,1040432681274491015),(244,819750800968704134),(245,1035927981531660455),(246,1035923583082487942),(247,1035927981531652230),(250,463918595274473513),(251,11843170023428594368520),(253,1720444884831887391),(262,7248429124),(265,140203504574630),(275,1806001728584532012),(289,7261835529742424192538936334385156),(291,229251731570733),(301,1720444884831576111),(311,1040449724912705686),(321,152464114477142015958780081212700852887598),(340,6247244621162274576897000062631940),(343,14757656497436332810258),(353,7248429129),(370,129208186970278),(374,101715093651496),(382,815204864639705113),(385,8633927506343123763357),(399,2576128490155799620174094440783916),(401,886453927976544622506294968326),(403,120897230824728158263427102),(414,80273342496835),(418,1117020816129196073),(419,887298196832829572),(420,896305396087570564),(423,195719647043657),(430,65289410679062857581273238),(431,13691822212),(440,12027664488512367419398),(441,252563344724350999821138575364),(442,12027736550504854511622),(449,8191327264457945718919),(450,1044962121572753543),(451,1035945575865450695),(452,963883583378350214),(453,1035941177416278150),(454,1035945575865442438),(459,196270073872404),(464,1148541614467260566),(465,8187953225),(479,15053020595190753755202),(481,923326993851793540),(484,932334193106534532),(487,986377388634980484),(489,119860593524899),(491,208930026954829),(492,279249567927812104),(494,8523538505),(496,8744801644813093511366),(498,9445818464106941358256),(501,549498531724279828),(508,1612345298024800335),(512,124825649582289029129879566),(532,193520556679185),(551,72845344589573134576918664),(557,27985068100),(577,175929444253737),(601,15385134048311459332122),(604,193520556761119),(609,15034196124),(611,77379554490087314904653984),(614,122408425186410819356295234),(624,63473212966837898922990863073946206239),(637,631421359792789636060355436695),(642,187473242865744),(668,67077457608740),(674,886432171481282684980134993958),(676,70125667467947571225632921),(695,8486502191785355886792),(709,15906472108),(716,314470321470415540720478142508),(717,13503521126143398363182),(718,13503584177088541343790),(724,1080995317645164718),(725,1144046262788145326),(726,1144045712428351662),(729,115466435870717335912824881),(731,8560262138227098968133),(740,75264303204552261029666857),(744,180325276262470),(754,9187518998432269648040),(771,1720444884026376251),(775,208914457591828),(782,1333088032106094600),(789,1153061706366836926),(798,1751936540138848260),(799,27985068052),(800,1769950938648330244),(801,1787965337157812228),(802,169328347783188),(803,1751958533056086060),(804,1823994134176776196),(805,3318039),(806,1842008532686258180),(807,9924825742699498405954),(808,27984830484),(809,1153061708111814871),(810,7583899684),(811,2793580),(812,3547445),(813,14352044320389790793794),(814,1860056471401062438),(815,178283314408939000453610389508),(816,3318025),(817,3449113),(818,15089778950056423038980),(819,3481873),(820,65288783476248604302254213),(821,163424406791147737239764647940),(823,170977749499935),(826,176473294159880),(828,3514649),(829,3547417),(831,3547421),(832,7969961814377993674887),(833,3547423),(835,3252517),(838,3252519),(840,3350823),(843,3449129),(844,163279154626568),(846,3547433),(847,14499618272979467206722),(848,1783483730447679532),(849,14794766178158820032578),(850,1819512527466643500),(851,1842030525603495980),(853,14942340130748496445506),(855,26389956968468),(856,8187994132),(859,421967749342159458715783104809592705564676),(860,10920801280799883444249),(862,72846340934460285912645768),(865,3547447),(866,16644038753),(867,80273342496875),(873,3547457),(874,3187015),(875,3318087),(877,3318097),(881,508946894630821896),(882,3481929),(883,3800344561397874892808),(884,436893149219553288),(885,1878068121400131634),(886,1896082519909613618),(887,14610298737421724516418),(888,47834125115400),(889,756685010740740136),(890,900800198816596040),(891,1143994578694602878),(893,1080944183911415920),(896,1535784103621238822),(897,1873545279245434902),(899,9445881511752878506183),(901,51682885574678),(903,3449175),(905,3210012722242485739540),(907,963850593599782998),(908,2555846082366163931527589801771038),(910,819735405523927094),(916,279253416688271382),(917,1035908187637710950),(920,27985281092),(921,3449189),(922,369335305175900189),(925,4685981958111276548134),(927,3449191),(928,3481959),(931,14462814868921438027822),(932,14610325770565971460142),(933,684627416702812184),(938,108211478892374322535776263),(939,3481969),(940,1008886589873487968),(942,1860053722890649650),(943,810728206269186100),(944,229252738228265),(945,8892371098750474723463),(946,136354073264332),(947,7583735849),(948,4706053878899433496267874852995204),(949,1116993323170717828),(950,1396163716932059167),(952,2924887),(953,1950092727203282966),(958,3137845),(959,574459795457743817084587016324),(962,20871307295),(968,463918595274211350),(969,8523301086746065051783),(973,1148550411701723343),(974,70126220762173494038659208),(985,2941237),(990,22817562677),(991,202317723410449),(1005,21476401329),(1014,9445746396616225054880),(1020,80273342496798),(1030,21475876895),(1032,8560262138234817019975),(1034,140204444623079),(1037,72846082639502610793832584),(1038,96723511387633341406388425),(1040,3539071),(1042,2531455),(1044,1040449724912705683),(1047,7220780482351403536133221339480100),(1048,1040449723704877209),(1050,77380144799411771630887057),(1052,77682892722613245707739286),(1057,8486403092793753395252),(1069,77380661380311127124476073),(1079,65289410679057909309161607),(1080,7969822202789545279623),(1091,983027757818548728225922727940),(1093,8855473082259450224692),(1095,139651399532613),(1096,15237433991081509568534),(1097,139650191056927),(1098,101167351906367),(1099,1396163716932083743),(1101,9408924968811891458255),(1103,136349240836228),(1104,1144046262788145329),(1105,631422266450292380783674204296),(1141,21475287071),(1142,12618036868861838114889),(1143,12618036870511105556559),(1144,2892057),(1145,77380144857965164930662604),(1146,6936804533563372576901),(1147,210015244501054),(1148,1720444882952577055),(1149,188022797295638),(1150,572024229395677239),(1151,1720444882952806462),(1152,591805464962424588981524570308),(1153,3416421),(1154,1121523315305422983),(1155,3468379737509561810952),(1156,572019282465505328),(1157,169328750534681),(1158,169328482099225),(1159,1148536666665377990),(1160,3383639),(1161,2810185),(1162,3383607),(1163,117658684162199),(1164,29059063849),(1165,3416445),(1166,3121505),(1167,67077457846366),(1168,7564052382712138514580),(1169,1261055728110739476),(1170,14093884496544566927422),(1171,66498963579883003948712076),(1172,154487692648470),(1173,28412966863747914364272657),(1174,1396183508611162134),(1175,1860056471401062422),(1176,1396185707164639254),(1177,1540282755446104086),(1178,186922815430681),(1179,1396149973036736534),(1180,11437373172956055117855),(1181,22817726484),(1182,3383679),(1183,209465488687159),(1184,8523595838),(1185,8523538463),(1186,1540278906014588959),(1187,69824827285535),(1188,1013428127551529110),(1189,3121521),(1190,549501284329029712),(1191,1035932930072174726),(1192,196819964190790),(1193,119307280056392),(1194,119303454654488),(1195,2810197),(1196,14093884496544566927454),(1197,972895730502393991),(1198,436900846740586518),(1199,194072325898302),(1200,3121461),(1201,2941271),(1202,2548021),(1203,1153061708514517182),(1204,9445854480807251869865),(1205,195718640336932),(1206,9445705844418704375838),(1207,3416405),(1208,53332622852116),(1209,188572754493520),(1210,9187518998432538239112),(1211,1044962120432017577),(1212,8560329699926144901289),(1213,45942944668496099384033304),(1214,3514721),(1215,21542740048),(1216,3468379737509964488712),(1217,8301940153461960220805),(1218,20737146928),(1219,210562987049040),(1220,228704928907344),(1221,1040450275608436886),(1222,3449173),(1223,115465033918161135642271766),(1224,9371923354684687646792),(1225,77380661348778229930229922),(1226,9445854480807251845289),(1227,3137857),(1228,72846340934460285912662152),(1229,69826572509222),(1230,2629943),(1231,27649359920),(1232,2150128559605231334346751075393563),(1233,1121528813467541688),(1234,977380085454143540),(1235,1860020734655873062),(1236,8486475169636828758163),(1237,3557179421),(1238,38387896287284599861264464),(1239,262470492037476332793191841836),(1240,968375087236718727),(1241,118761685434463),(1242,7933005284632488460420),(1243,6936804533563641110676),(1244,1121514518205350023),(1245,963862685005815845),(1246,391843407708020756),(1247,8560262140434176327816),(1248,6752265019837868179496),(1249,3416373),(1250,101716168220726),(1251,2793781),(1252,119310501748822),(1253,119307279974472),(1254,2924885),(1255,1035941177416278153),(1256,441397848022745108),(1257,22884917328),(1258,9408893424920318804130),(1259,69824827228191),(1260,1040435979876753577),(1261,229252738228244),(1262,12545173116194677620765),(1263,53331683213332),(1264,3514709),(1265,725165861937872926),(1266,1044936279962443912),(1267,3383655),(1268,925741),(1269,1607841698397339686),(1270,210563725279300),(1271,70126220762169645747732615),(1272,4685896380920115945494),(1273,1144045712428294318),(1274,77380144857964063808397509),(1275,1040432681274646678),(1276,633896030576569881606447734944),(1277,572019281995743280),(1278,306258520033099784),(1279,689133764974657566),(1280,101166009729078),(1281,19931840560),(1282,9371635123209427206198),(1283,2547774),(1284,1535784104359411750),(1285,209464213651524),(1286,2531450),(1287,67073766359060),(1288,62125964075028),(1289,3113073),(1290,64987179116064012466552977),(1291,24763678768),(1292,117657945956485),(1293,2621617),(1294,77077913344508114605703313),(1295,69822679760934),(1296,3121495),(1297,1121498015665127448),(1298,175925551824927),(1299,1396185707164614694),(1300,3375166),(1301,21475172369),(1302,3121473),(1303,3121214),(1304,884798),(1305,2793769),(1306,2531625),(1307,314470925933356879280844906558),(1308,21475762193),(1309,7969822186295728988181),(1310,65288783422205409042309253),(1311,1148550411634614494),(1312,67073766473764),(1313,833265998702510121),(1314,1333094629981364262),(1315,83567112019992),(1316,2555860942180513008015369606545454),(1317,9445854480807251861673),(1318,1724930340168548422),(1319,175930383663135),(1320,3449161),(1321,3579091732649990455304),(1322,3449143),(1323,3137847),(1324,15772475569),(1325,684594975807307799),(1326,900803498021822473),(1327,3813571725788028250200155649666193441974960132),(1328,434196),(1329,3137663),(1330,2891898),(1331,8188076112),(1332,169328482099236),(1333,169334790332466),(1334,9187307302308324753460),(1335,98966515687445),(1336,108210298332287599078989862),(1337,1396149973036736550),(1338,1144046262788087982),(1339,1603335347977494569),(1340,572024229395677246),(1341,572024229395562527),(1342,118761684983831),(1343,7248314388),(1344,572010484359159839),(1345,27919114337),(1346,3514711),(1347,2810167),(1348,4685981960860659859504),(1349,436900846740586566),(1350,28723593329),(1351,23958863980),(1352,1396185707164639270),(1353,1013428677844263110),(1354,186922480082973),(1355,3113087),(1356,210015244501047),(1357,1013430327178879174),(1358,1396146124611698719),(1359,1585329197751713865),(1360,25569271888),(1361,423386197285658649),(1362,972895730301067411),(1363,2891838),(1364,6510329918),(1365,131953610039350),(1366,188022797295686),(1367,175926021529617),(1368,999486),(1369,187470423957529),(1370,34088417640468),(1371,34088551882772),(1372,22817685577),(1373,193521630584905),(1374,8188076126),(1375,1117010917370028164),(1376,9445818464106941382829),(1377,62125964075033),(1378,9187181161932111683606),(1379,21542944876),(1380,51682885156884),(1381,999917878961954969),(1382,69822679785510),(1383,3121493),(1384,26297162157928486757777430),(1385,1030043493346195127218651938889),(1386,208915397484589),(1387,3514697),(1388,369308914816286728),(1389,3137598),(1390,6752319063033396625460),(1391,109963377156150),(1392,69825498636358),(1393,25504153620),(1394,2531348),(1395,28253503508),(1396,2150190453584585897409895756611588),(1397,434201),(1398,9445818464107210014801),(1399,77380144857965164930400428),(1400,810717758425391156),(1401,131954817998920),(1402,1261030437330010129),(1403,12101392913613734617113),(1404,109963242938420),(1405,98967321116697),(1406,981897982155882520),(1407,6641476438213530296372),(1408,105015575691437),(1409,417812),(1410,67077457723412),(1411,208931100917828),(1412,884784),(1413,3416132),(1414,62129655521297),(1415,140203706007647),(1416,436893149219569732),(1417,62128917127238),(1418,436896997979889693),(1419,122060287959063),(1420,153940822007828),(1421,2531609),(1422,2924873),(1423,8523497492),(1424,2924841),(1425,1387137825643986969),(1426,180871340670984),(1427,180875166253076),(1428,18858098736),(1429,1720444882952634419),(1430,2793753),(1431,12544596665889076969492),(1432,3407920),(1433,3481897),(1434,1265559329550417942),(1435,391851654179627033),(1436,810701265616691252),(1437,1950087779065298969),(1438,187468410437652),(1439,45081654640660),(1440,8560262138234951344264),(1441,23624147041),(1442,279249566853939220),(1443,1396146123605008409),(1444,47830433710100),(1445,1540300898059345990),(1446,175934075297846),(1447,26389956968456),(1448,1040439),(1449,27985395820),(1450,1157562006184059030),(1451,1333094629511577608),(1452,34088551882790),(1453,62870636653085369849487502),(1454,3113011),(1455,27984830493),(1456,23689863188),(1457,3407934),(1458,34155733495849772466618390),(1459,109413756493959),(1460,54405240942865765259182102),(1461,1720444883154165815),(1462,39881383643390443131807643919503704200),(1463,968375087236669593),(1464,633893310382804295846452625564),(1465,69827176439839),(1466,8523620383),(1467,100064081748022),(1468,139650191335478),(1469,34088417640484),(1470,8523620446),(1471,1117003217700716560),(1472,1396163716931960863),(1473,14130777965448451899423),(1474,25502367857),(1475,963840145755783198),(1476,3984938112821618049032),(1477,108211478892378172974243878),(1478,1544774809060671496),(1479,34156213174254881468710950),(1480,69521204589656107308613785),(1481,7969822193993922060423),(1482,1607847196761096240),(1483,1612356293946564678),(1484,59380272234516),(1485,67076786331689),(1486,1121525515468800072),(1487,187473981096004),(1488,1279072324032897044),(1489,77380144799411771631329440),(1490,7248265264),(1491,77380144799408473029337248),(1492,77380144799408472357863581),(1493,77379554476576516559077533),(1494,65289410679057909577621637),(1495,8634089656273023344775),(1496,210021687746687),(1497,1909563628957499421),(1498,369332556396904468),(1499,3481957),(1500,7969822190145161576581),(1501,9187564043226247266488),(1502,126458199326803),(1503,8855401035659521876039),(1504,34086538362900),(1505,22818234450),(1506,127558852092039),(1507,549501284194582576),(1508,572019282331435056),(1509,12101424440460393652241),(1510,1873557925038669862),(1511,1080963973643952151),(1512,5192928280799654395763060313964678),(1513,824258249356419222),(1514,572017632124321840),(1515,196819964190758),(1516,1148541614534877334),(1517,828762946816958503),(1518,140202632265839),(1519,131951059410985),(1520,29058646064),(1521,101167352037439),(1522,1058473471284535465),(1523,77077654905422054251839638),(1524,72846082459336082153635976),(1525,196819494158374),(1526,1612345297286537254),(1527,4686022481711024300054),(1528,572004986935042070),(1529,136343133036567),(1530,7583809584),(1531,210015244443679),(1532,140754602934335),(1533,93701196901639459355156502),(1534,1720444882482872351),(1535,8187715613),(1536,29140413972516),(1537,3416172),(1538,925744),(1539,925737),(1540,208931100917796),(1541,27985322020),(1542,32039596730626465721270276),(1543,186921875906585),(1544,37385073246228),(1545,37385073229832),(1546,238045945315348),(1547,3456759802610970293228846808983953707041439748),(1548,123314603042287727034376258),(1549,1612349146650828841),(1550,193520556793887),(1551,140754603065439),(1552,1153061707843379407),(1553,421967749342159460831587756568784098344964),(1554,21475762217),(1555,212945636025492529259076435972),(1556,25703489630),(1557,1396149973036482579),(1558,1396149973036507155),(1559,153933708468243),(1560,572010484828979220),(1561,279253415547314196),(1562,16643514423),(1563,9445854489604955504793),(1564,15237433991081979469849),(1565,117653516050487),(1566,1148536666665377993),(1567,1612358493171146822),(1568,3547184),(1569,62870636594536924620849285),(1570,1477224663141916697),(1571,1144034165945630846),(1572,1603338096756564009),(1573,193521630584909),(1574,14647975838707683155993),(1575,238047824592932),(1576,1261048030589820950),(1577,76774722469722402436710526),(1578,11437553313092724842521),(1579,13023973324872827199510),(1580,195720653889604),(1581,1080983771162443888),(1582,3113067),(1583,25502408817),(1584,3113019),(1585,12027736547755672788998),(1586,2271892346101135253292025345753104),(1587,1040453574210543817),(1588,1153061708514517214),(1589,238047958835236),(1590,23891632164),(1591,3113005),(1592,3416141),(1593,1612345298024325127),(1594,196819493986351),(1595,12544263394565292081156),(1596,84929621543246900267909127),(1597,13208332681420103868486),(1598,195720318345284),(1599,1071984270166909129),(1600,1148550411634532553),(1601,196819493773319),(1602,21475876923),(1603,108312969494662),(1604,21475319839),(1605,12101501001654058819601),(1606,10920657160112907026437),(1607,25503989805),(1608,9408956497308086419646),(1609,972895727079120967),(1610,27985059917),(1611,175925082054687),(1612,277323052425788736680382013444),(1613,1153061708514443471),(1614,579421832775745762476176982148),(1615,6510329904),(1616,3113051),(1617,1819512527466668073),(1618,981902380337037398),(1619,1445725307562344510),(1620,483359),(1621,22817759300),(1622,187470289600532),(1623,238047019081733),(1624,238045945315336),(1625,1265555480655724552),(1626,1477220814649622533),(1627,3800335554198150348808),(1628,12618036865012607426579),(1629,1873554076412198950),(1630,2292182188181057955849465059819566),(1631,70126220906306276918108296),(1632,72846304000439192561197192),(1633,1040446),(1634,23623114831),(1635,9187536987539662430271),(1636,557118),(1637,67074773065769),(1638,1148554810352263390),(1639,2941239),(1640,8188166206),(1641,1148554810352189630),(1642,3615868112362147184660),(1643,3691241494),(1644,202317723467824),(1645,122060220317767),(1646,27985322052),(1647,229255422951492),(1648,3468379733113528819743),(1649,34088551858198),(1650,423386195406536724),(1651,67624126308374),(1652,70125667467949770584162437),(1653,8560262140434175893637),(1654,25502253147),(1655,7584096329),(1656,70125667467947571359654023),(1657,8560262138234951237764),(1658,8560329690579020873862),(1659,72846340893919642727358599),(1660,8560262142083443769477),(1661,8560262142083645120710),(1662,3800308532600855928854),(1663,3800277003554703794198),(1664,3800308532600855928840),(1665,1860056473280561214),(1666,1080995317645164735),(1667,9445881515601102094542),(1668,195719647010852),(1669,31133455732201210788495382),(1670,8191327264457543311495),(1671,65289669023569476798447748),(1672,13208364209366475923529),(1673,210015244632158),(1674,828762948092764295),(1675,572017632325533727),(1676,2941249),(1677,12987985061900918005828),(1678,175925014814737),(1679,10330541512984105263126),(1680,1612464595371802671),(1681,13208332681420103868489),(1682,1396146124410314777),(1683,122060287959111),(1684,12027664488512367419431),(1685,1396172513025081391),(1686,11437445226701466550279),(1687,906280312266837836900451336230),(1688,8560118005444689321993),(1689,21475205137),(1690,1585320400517718047),(1691,228700096479252),(1692,1148538315999994054),(1693,10773389459995748507652),(1694,22817218565),(1695,1148554810150944999),(1696,1076488417469587590),(1697,122608969900183),(1698,572010483151003668),(1699,572019282331623504),(1700,1724945734069534770),(1701,27985395825),(1702,25703694449),(1703,1035950524204638342),(1704,1544796801977909328),(1705,1612349146651091017),(1706,208931100958788),(1707,62128984195092),(1708,235850747641876),(1709,72846082459332233862955144),(1710,1400689311288770622),(1711,1540298698834763798),(1712,7584104516),(1713,53332622614557),(1714,65289927187903518518485139),(1715,972895730301067417),(1716,9408961006405808750776),(1717,13577312604388260708369),(1718,2150158270771006118234128973406212),(1719,436896998113927190),(1720,8486475169636828758150),(1721,14093884491596093440062),(1722,7969822190145161560199),(1723,7248552016),(1724,6198813158030546354216),(1725,1121527164670107745),(1726,1585320400987488287),(1727,463922444504809545),(1728,1612380482732482633),(1729,274848683283127074027672223748),(1730,1544795152240623686),(1731,17614096554156082120610028742137651204),(1732,1544791303614152742),(1733,463915846495141908),(1734,77380144848956865694474416),(1735,1616862093402554430),(1736,486442641329258516),(1737,22817611796),(1738,195720318345252),(1739,53332421566486),(1740,77380144799411771631280288),(1741,77380144799411771564171424),(1742,1720444884026662999),(1743,12617964804669589348377),(1744,77380661380305078736593041),(1745,169328482099220),(1746,188574767759415),(1747,193520556646417),(1748,70126220897290830721892486),(1749,1950088878576885785),(1750,193522570109015),(1751,436896998114123807),(1752,77380144799411771899830473),(1753,10846928735012546469897),(1754,1477255999223545924),(1755,70124486763719268796407943),(1756,98966516703367),(1757,12618036865013211799574),(1758,169328347856925),(1759,1396163716931960851),(1760,65289410679062857111486612),(1761,139652338819167),(1762,77379554490087314904318097),(1763,2924853),(1764,1148541614467629206),(1765,118761685901462),(1766,4685909895567288754198),(1767,188573492723780),(1768,4501446951832146821140),(1769,77380144799411770892746909),(1770,8523409192380991725769),(1771,1720444884026613847),(1772,30239925461014),(1773,13245091046183726817305),(1774,30240126787606),(1775,25568985136),(1776,1261055726500126728),(1777,1116979029519540358),(1778,252559716987521837668862312452),(1779,262463237744553761983627837444),(1780,1720444884832075831),(1781,12617996332616565121031),(1782,9445746396616225063007),(1783,75263048690887397167366297),(1784,55617081717386495296479377),(1785,122060287959175),(1786,262470492037476332792856092678),(1787,65288783422205408773849233),(1788,15385134050509878386741),(1789,68010268698602297154412704),(1790,968373436022988947),(1791,77380661308244735987212496),(1792,13577312605487772540976),(1793,436899197473144852),(1794,70125667467947571359850649),(1795,1008926177124515936),(1796,262470492037476332790507159556),(1797,12101501009351378804804),(1798,999917878961954963),(1799,1387137825644027924),(1800,463910897350680596),(1801,77078208537454788126376105),(1802,119687567288493311217205314),(1803,77077802704576066511798434),(1804,2150158270770895451292580360273924),(1805,11437373172956055117849),(1806,1603318854296428585),(1807,1333094629981364232),(1808,15771099191),(1809,968375087236694169),(1810,7969822190145161552008),(1811,11437445230550093045801),(1812,1720444884228038718),(1813,1153052362262691966),(1814,163281168146473),(1815,56630687899689),(1816,463901001746087977),(1817,846844681832268992830538719254),(1819,12617996332616565317651),(1820,124826276812127629019258942),(1821,16712032308),(1822,15771623487),(1823,65289927187904618030112904),(1824,4381493223491685054086858595696774),(1825,9445881514498637349038),(1826,16712032281),(1827,1925145),(1828,1603338097092108329),(1829,9187491977934352736390),(1830,8523276336),(1831,508966136889983024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d42e484e71009 0x2e74427821311c6 0x8d411782a10b5e 0xcb652c88d105ca) (w 0x1bc43380df1825 0xb5a2d8c35105fa 0xcbc43e82eb0256 0x8e42f388671c62)) (q (w 0x84c52c88d104ee 0xcb445d8235109e 0x1a544818e48865b 0x234413b81ad0406) (w 0xcb43e5806f14b2 0xa842d78b9d109e 0x38ec1728235045e 0x236c13b89fa865b))) (q (q (w 0x238c172832d0aca 0x38f452c88d10426 0x552109c21311c6 0x237a172c48f139e) (w 0x8240f642138426 0x1640b54209809a 0x24444f38b8a82d7 0x172602c838a865b)) (q (w 0x140a4e7c593135d 0x179c46f4b8b9c2a 0x245454e88049c63 0x219c10981c30d92) (w 0xcba50dca1b1c62 0x12745aa848d0c46 0x21f411a82390256 0x2fb2718c8df1436)))) (q (q (q (w 0xc2445683371a32 0x9dc0ac8b551682 0x8d410481c311a2 0x38c41c688bb040e) (w 0x82c1e68a5903be 0x237c50d887d0426 0x238c70984fa8413 0x82416a880513ae)) (q (w 0x84c10582770af6 0x22ec46f8a1b10fa 0x82646f85ed1c62 0x2d2c4768c1f11c5) (w 0xd4423586ff1222 0x22ec456845f06ce 0x128c24e84a5118e 0x23442bd82090bfa))) (q (q (w 0x81c10588df14b2 0x391c3e542078426 0x2bac3e54207840e 0x39245908a448413) (w 0x29644688277173a 0x213c46f82130386 0x8d411782a10b5e 0x2dd4402420b840e)) (q (w 0x18d447188c709f7 0x8bc15088058c5e 0x286e46f8235040e 0x12744568e2f1175) (w 0x286c2e685fd08aa 0x82c57587cb05d6 0x213c46885790af6 0x7ac11782a1053e))))) (q (q (q (q (w 0x29641098235040e 0x7ae46f8e3b11be 0x386a103c289133d 0xc54715420b940e) (w 0x822109c57b0612 0x213c177886705e6 0x236c2f388670ece 0x15e42bd81eb0b9e)) (q (w 0x13244b98aac8413 0xd9c51b88e30c4a 0x35ec22f842b11a2 0x129446388bb115a) (w 0x173c46d84a3093a 0x17f42bc857b03d6 0x39143e542358412 0x84e1098235053f))) (q (q (w 0x358425283511159 0x23442958aeb0f96 0x17f43b3884f17ca 0x173c46d85e710ce) (w 0x21f42bc857b03d6 0x702104c2090426 0x213c4568def0306 0xf442bf87670586)) (q (w 0x8bc11c830703d6 0x219c53080e30fca 0x2c2c7108b628307 0x18bc46d818308d2) (w 0x14041e383d10982 0x179c433820914c2 0xd2c04883b48307 0xb0c6b0884f115a)))) (q (q (q (w 0xe342bf852b0ece 0x11d422f85ed10e2 0x298406788d1079a 0x4ac41c42138412) (w 0x21f410988bb093a 0x236c2bd8d7b0306 0x179c43382090c5e 0x60c27d88e28307)) (q (w 0x317a0c1c2090bde 0x38a4109c7811236 0x70c548422f862a 0x2f942a7887d046b) (w 0x70c66342398af6 0x8e4468899b1c52 0x1dbc49e877b0d86 0x18c447185ff170a))) (q (q (w 0x18d446d85e710ce 0x8e61048183118e 0x236c11c8767109d 0x179c43382090c6a) (w 0x1a3a0c1c183118e 0x8e619182098c92 0x38a20c1c183053d 0x2e4443e429f8612)) (q (w 0x22ec06f87cb18d6 0x6b40fa8e110e72 0x15941a8884f1892 0x23440c188db173a) (w 0x1f2c6b388ba83eb 0x31141b0836710fa 0x1b456b8399196e 0x31240d687a70e6e)))))) (q (q (q (q (q (w 0xd44427841708ae 0x236c5ce85650ba6 0x60c0f585790af6 0xc1e22f846a8543) (w 0x1c8c48183510a65 0x15a4456842b0a16 0x236c2bf88d10a56 0x157c2b28d070992)) (q (w 0x2b4a1ccc3cd0306 0x231c32988bb08be 0xd4429989030732 0x23442958569115a) (w 0x159446d857f0abe 0x352c39e43998306 0x37c4ed43c78bfe 0x38a41a889ec879b))) (q (q (w 0x15fc1cc88e31c7a 0x159446d8569115a 0x60c2af88d10a56 0x14cc58e83948733) (w 0x13ee30089ae87a3 0x60c42785eb0731 0x240c7248e3a8733 0xd9c1a883950dc2)) (q (w 0x23445ce83991176 0x174c20b81830aae 0x7ac2bc88db0af6 0x12740fa886683d7) (w 0x2e742d887cb0bce 0x7ac1cc84750aae 0x219a0fac18311b6 0x231c24a85e70542)))) (q (q (q (w 0x155c46881eb03ea 0x236c402818311b6 0x179c3b3886683d7 0x27c20f5c1eb0732) (w 0x2ae20fac315021a 0xe6630482a1959e 0x30fa2bcca4d12b1 0x1cfc688457b878e)) (q (w 0x25642bc87830bbe 0xad22bcc3670b1e 0xc5468045b1835a 0x194e6ef8b848b9f) (w 0x7aa3d3c0530715 0x11ba0c1c1830be6 0x3fc0a041eb86a2 0x14dc69d85328f97))) (q (q (w 0x201615382b48fcb 0x276a427c4cb0a0d 0x361a433c0df06a2 0xd44655487d8b0e) (w 0x940628de6915b 0x231e3248ca29177 0x23460d582810405 0x236e0d783590a6d)) (q (w 0x309a0c1c18311bd 0x114c29048df818e 0x1a840e5864291c7 0x404085864c8397) (w 0x25ce301860a8203 0x25624f6c2e105b5 0x27dc1c549f18bfe 0x286e1428332940f))))) (q (q (q (q (w 0x434020803f1c65 0x28de023864c807f 0x293618c830f0d49 0x2b2a492cb971249) (w 0x17642a04a59892e 0x2c762c7895915af 0x135408c89330ed9 0xccc0f98a729267)) (q (w 0x1d560e9875483e7 0x2c8612f82650a81 0x47e08f80030cd9 0x108668e8421135d) (w 0xd725a5c1ad18d5 0xd444b54b978936 0x8625cecab912d7 0x3943214be58382))) (q (q (w 0x30fe08d864c983f 0x404326836f08f9 0x32de1ab846a98d7 0x15dc11282af0eb9) (w 0x297c1b68c7a844b 0x11e41fe8d12855f 0xabc3774a5f89c6 0x117c0018643044a)) (q (w 0x512112c9e71222 0x1fc2157c10b00ba 0x161c3054c7b820e 0x80c12c81d8998f) (w 0x11c0ff4d0183fe 0x34ee12f83329a33 0x1fca6a5c0df0fe5 0x6cc15e4d87820e)))) (q (q (q (w 0x37be65183309bbf 0x3822708c2e305b9 0x26ba709c35306c6 0x35ca0e4c36d0392) (w 0x323258ecb1d17b6 0x15d43ae4bdb803a 0x1a2c6804c8d8aee 0xfd41fe85b89a03)) (q (w 0x181630283be9c37 0x388630d861907fa 0x1a820d0c1910341 0x10da715c30d062e) (w 0x177430444378db6 0xd341b48e129c63 0x11f408b819c9c27 0x117c1a68e13077e))) (q (q (w 0x12846cc4e3381aa 0x34660208d189c6b 0x11f4021803d03fd 0x69c16c4d199a32) (w 0x139408e847c9c77 0xc1df866d07f6 0x3940a7845f033a 0x1841cd400381aa)) (q (w 0xa1c3c5411d86d2 0x30ae0898c2a8cdb 0x27e211dc1830475 0x60c57749f98306) (w 0xc0e0c1830295df 0x2752479c18311e5 0x60c5f349d58306 0x228e0c188a297cf))))))) (q (q (q (q (q (q (w 0x42005c1830015 0x60c00a40118306 0x32760c18c9c802b 0x2eba4c9c1831325) (w 0x60c70b4baf8306 0x385e155875c8307 0x38f60a780c50cd5 0x1d7a70bc6031c2d)) (q (w 0x45c0734e458016 0xc4435240e7829e 0x26bc18e87189c8f 0x5438e431f863e) (w 0x10e46234e518016 0x246c5094c47888a 0x39566fa846c9ca7 0x1af272bc9571b75))) (q (q (w 0x2b6272cc0910ace 0x447224e5b80b6 0x348c38c4e45802a 0x13a2258c5d90962) (w 0x1bca1ddc3bb077a 0x38521dec00b002a 0x37c3dd44e986ae 0x352c3d84d2390ae)) (q (w 0xc8e63983229a97 0x11f272ec5dd0569 0x4645c08c2b146e 0x28de38c83bf0626) (w 0x1832615c191017d 0xda423e4e5d9cba 0x139426f8a369cbf 0x39662508e58946f)))) (q (q (q (w 0x202a730c52b0a6d 0x37c4344e638eda 0x38c3dc4e658f9a 0x11f2733ca6f0f5e) (w 0x46c72f48119022 0x278e4f187d29cbf 0x1e3a731c2a51cc5 0xb623c7c7d3031e)) (q (w 0x22c0ae4e6993aa 0x39b60c987969cd7 0xb72737c5671b19 0x26da48bc1a7122e) (w 0x26de19589d50606 0x562738c1df1c21 0x2182739c0910942 0x25bc5694b399672))) (q (q (w 0x39de08381409ceb 0x39e607480ef0eb1 0x39ee14982990475 0x28f40488a0502b5) (w 0x38f273ec9911166 0x10343124e7f81ca 0x3a0e1c6840b1d03 0x1ee2259c6010965)) (q (w 0x2ae43fd4e859b0e 0x3a260d982b49d0f 0x3a2e0c881950f19 0xef2746c23f0675) (w 0x4472843bd8022 0x26441ae88b29ca3 0x164e2c985bc9323 0x38622dec1db0475))))) (q (q (q (q (w 0x139c3f8435386a6 0x3a3e5fb87f09c33 0x3a4606880dd0c99 0x3a4e43b80bf10e5) (w 0x32da74ac0bf0ff5 0xb9c74a4e9792de 0x38c4f181529d2b 0x96c1994e99819e)) (q (w 0x16562ca85ba84b7 0x3a6e06a80e51bcd 0x3a761b38b8d08f1 0x30aa74fce1b06e5) (w 0x3a8609a8c2b81e2 0x2554150c2a1152d 0x179c3f94ea38276 0x179c41b4ea59012))) (q (q (w 0x258c5f64ea79026 0xf1c5eb4ea99b76 0x154a755c8691116 0x3ab62af8da99b52) (w 0xe6a757ca750a9d 0x3643e74eb18dc2 0x139c7524eb38fd2 0x8ec06583009d6b)) (q (w 0xafc47a81b9113e 0xb640ed81df0606 0x23d647489b713da 0x28f456e49b78bce) (w 0x36ea4f6c1910946 0x218c421895112c6 0x2d9c2a94963871e 0xe3c4b1855f1d5a)))) (q (q (q (w 0x127c4b44eb788ea 0xb542c68eb69d73 0x3ade07d86290c4a 0x15fc2958dcf1b75) (w 0x217422f8eb69b9f 0x3ade43586311d72 0x3aee0c884a302ad 0xb7443181c31d51)) (q (w 0x3aec3dc810713ee 0x3ae442e8eb71d7b 0x21ac43687f30c62 0x3afe22f8ea7136e) (w 0x3a9c75f89b71671 0x9344ea4ec18992 0x1cf2761c2d9042a 0x16342a088e51ca6))) (q (q (w 0x18a4316852b0c66 0x70c0f082d511aa 0x2140de82bf1d86 0x2c2c39e4ec58ed6) (w 0x23540e18bed06a2 0x39cc4fb82dd1162 0x33c4748eb31d8a 0x13544044ec58bce)) (q (w 0x132476285e71196 0x17f41078a6c9d8f 0x18c42518eb702b2 0x399c43580cf0582) (w 0x3b04763886d1672 0x33c75384c91d6a 0x240c73088d49673 0x1e044fb8359004a)))))) (q (q (q (q (q (w 0x7ec07d810701ce 0x17fc0ba845f17e2 0x2fc440440e79012 0x3a8c0ac4eb581f6) (w 0x22c41a88e9d00b6 0x27dc46a85011ce6 0x3882751c45f1d6a 0x24f471e864d0636)) (q (w 0x1c8454580451d2e 0x232c6d6895d0e46 0x36407080d31d46 0x227407387e91d66) (w 0x33c59c82c108be 0x117c5f88ea481cf 0x179c0734dad81f6 0x1c3c421847881cf))) (q (q (w 0x23dc43487831346 0x70c43183090e76 0xb0453689f705b6 0x21ac59c845f1b5a) (w 0x2fc43f9470f81ce 0x29b62af89768e77 0x2ce43878b7d10c1 0xd6c1d940e781ce)) (q (w 0x22c44aa870f888a 0x78446a838d1d52 0x6f415f8ec30386 0x3ec3b58127010a) (w 0x2ae26d6c50108ea 0x188c458852b1cea 0x27dc16d8e7311aa 0x13bc06c87651b5a)))) (q (q (q (w 0x23a43f48eb309ea 0x36b6067845f0bce 0x3b12710c76b17cd 0x23bc1df4dad9b5a) (w 0x37ac451864d11aa 0x18342bf860111ca 0x1c8c48d889d0c22 0x24428387211222)) (q (w 0x11ac55c83571162 0x2024283872312de 0x3acc46580e101a6 0x179c22f88e90fd2) (w 0x34e06789b71b5a 0x98402f82091b65 0x218c4b18ea91d3a 0x34406e8a6d10b2))) (q (q (w 0x3ec4f68d430f72 0x21ac16081f108be 0x33c22f8ebd10ba 0x1fcc57c885d10d6) (w 0x33c75f86311d72 0x2572070c86d10d6 0x3702451c45f01f6 0x1c84196885d134a)) (q (w 0xb7428388630386 0x33c196c8a313ee 0x23ea451c0e110c2 0x141c39089111b0e) (w 0x38443088a30f72 0x3a9c59c80e701a6 0xb0c2bf886881c3 0x3ae42fe885d0aca))))) (q (q (q (q (w 0x399c43586310946 0x228c19688609147 0x34c43680e11cce 0x3a9c22f8b3901ce) (w 0x41c5f840d3819e 0x39e4a1880881c3 0xcb61a8806b0dc5 0x39ec451cbf511c9)) (q (w 0x27540dc821504ee 0xb6402583090652 0x3d444f81df05ba 0x23a441b88f501da) (w 0x13245ee48f581ce 0x279c5648bd712c7 0x78416a86ff11aa 0x6f4761846d0386))) (q (q (w 0x117c07d876b010a 0xdb44d049b7906e 0x150c308825d07be 0xcdc0bb817917ae) (w 0x1b4c33f89e70ef2 0x11b438486ff13c2 0x23540e183090a56 0x27dc70882db047a)) (q (w 0x227422f89b717ce 0x388212ec809106e 0x268641b81b9037a 0x26843f4825d057d) (w 0x1dac738889e84bb 0x97612e80f301d6 0xf7c00d836f0449 0x5e423e861102c2)))) (q (q (q (w 0x19fc488877902ee 0x1c2437f89e109be 0x117c2368ad91592 0x23542958809044b) (w 0x268607d889d0582 0x27540dc8e5b1d85 0x3ec4d081e105b2 0x8924dbc83708be)) (q (w 0x2354404852b020e 0xb044db822593ee 0x27644d049b7913a 0xafc0dc8be713aa) (w 0x26863f48837136e 0x11d40648a1901ed 0x9743e789a1044a 0x39c47488f50fd2))) (q (q (w 0x3de06982c1113a 0x3da112c32f1c75 0x18c475c40f78bce 0x3ec22f873a84bb) (w 0x3adc430473b81ee 0x1fcc56484c909aa 0x34c39d886d01f6 0x2e0c5fb473b81ee)) (q (w 0x268639d82dc91eb 0x2cba4dbceab10c5 0x12941ae47018e02 0x268c618886093b3) (w 0xc244db870110ba 0x34c431886b05b6 0x26840f081c30e76 0x13544b8473b81ee)))))))) (q (q (q (q (q (q (q (w 0x1c0442e825d10c2 0x1c06436845f0fe6 0x25bc39184b90fe5 0x218c39d8700936f) (w 0x34c4d081c303c2 0x21aa069c0f710d6 0x34c07bc2e905c2 0xb864a58b8481a7)) (q (w 0x1c0644089471011 0x1cee2698da511f5 0x1d92380c0d30e01 0x374c21f894b897a) (w 0x268631985270a46 0x1c4410a86e51b69 0x3aa46dd81a90386 0x156c46a83670f22))) (q (q (w 0x18cc2d2829315de 0xb0a388c35108be 0x1c4447289ed8afe 0x20dc22f8303060a) (w 0x8146a1855094db 0x167c2ad8aef18d2 0x6a43c888d50c66 0x2392102c8b101f6)) (q (w 0x6a40dc82050caa 0x4d40788a6d057e 0x22c407d88e908ea 0x1c0406984751d42) (w 0x1c440b4823a826b 0x239415f81b9019a 0x1eac08c86e314da 0x1e40458809113e)))) (q (q (q (w 0x6440a9805b010a 0x5a61a8883701e2 0x244423780dd146d 0x19c44b78c71122a) (w 0x1ac4958de10ce6 0x816086835108be 0x13d427784bf0ec9 0x115c4d085290aa3)) (q (w 0xb0a388c1930c66 0x2cb4491492b88be 0x268622f846f1247 0x2394495c57f1255) (w 0x8143d5871114db 0x5a43e784a91012 0x23a428084751162 0xffc6a88d9e82d3))) (q (q (w 0x81638c83fb07ee 0x244461c8c71146d 0x1b2436580dd122a 0x43422f88eb1782) (w 0x34c45c043ff8626 0x19c436183391bc2 0x23ec61c87150d92 0x2022254c313021a)) (q (w 0x30ac388c7cf07fe 0x254280813502d2 0x4d638080d31102 0x4346cf8d1f0a19) (w 0x1c666c48d9e82d3 0x202251bcd6f1011 0x2204577c45f1b5e 0x34c09a88cb165b))))) (q (q (q (q (w 0x1f3c491846c826b 0x2352491c45f1d66 0x36ec319827710b6 0x1b2c38688e5066e) (w 0xb0c585857d0afe 0x1c0a42dc45f06a2 0x206c1a583611616 0x1c0e048845f1cb2)) (q (w 0x26340ca8bc3017d 0x184414687750f56 0x1c0c472857f17ea 0xc4c42d88b112a6) (w 0x117c49188090232 0x34c440850111d2 0x2cb205fc1350e02 0x2fe05f88cb01a6))) (q (q (w 0x4d655c842b13a5 0x1c0e22f8e571571 0x28da40dc1191011 0xa345fa485b88be) (w 0x44e08983529247 0x15944e9c6350bf9 0x2ce626a87fa946f 0x23bc1df87550c99)) (q (w 0x3c418182be9707 0x2f763218e149787 0xf04201835f0771 0x2ce42834c2b99e6) (w 0x44a618c7231673 0x23bc6dd83950996 0x117c72f836711da 0x347e369875a8227)))) (q (q (q (w 0x1cdc698c9e11571 0xd4422f852b0a6e 0x2fe2f380be9aa3 0x2bb26cfc1c30435) (w 0xd9c6a983950b1a 0x1c242f0877295db 0x369602383728ee7 0x201a4d0c0d91341)) (q (w 0x35bc3d84dad928e 0xfe01f81449b6b 0x31ac1b781d31b11 0x32f62c08cbc9b13) (w 0x10bc0ae81950f2d 0x36441e8805b019e 0x218c421852b1712 0x128c57c885d08be))) (q (q (w 0x251c3f943d190d6 0x17f4318842f90da 0x21a42bf83d10abe 0x21ac43084a3146e) (w 0x218c215811287a3 0x21ac2b2855f10d2 0x163470088688227 0x99c0f78d7b102a)) (q (w 0x37ae10d821f04ee 0x218c700c81510d1 0x19564358d510caa 0x70c0f18bed10c5) (w 0x1bc26a8c21b1bd6 0x1bc602d808b15fe 0x21ac32a81a91aa1 0x1d5c4f383dd10da)))))) (q (q (q (q (q (w 0x244438286e50226 0x215c22f8ab90dfe 0x1ee437880d3012a 0x215c3dc83d1017e) (w 0x44e05f885d01a6 0x157c4348dcf10c5 0x10bc42b43d18aca 0x3ab400281c08cab)) (q (w 0x2e346dd46f18496 0x2bfe42e88631086 0x195605f80d30ca9 0x3aa45c6c1a91b3d) (w 0x8123c8c45f0f22 0x31c44488b47115a 0x1d4c3a886c312de 0x15fc086845f0eb6))) (q (q (w 0x105c02880c0840b 0x8142dd85b904ee 0x8723a8c57f0386 0x1d42378c21b0de2) (w 0xcb43eb87970326 0x34c42b80951342 0x163437880bf10c2 0x205469f8c2110d2)) (q (w 0xf4423a879110c6 0x34c42b8113021a 0x184c22f885d15f2 0x21ac43086550c62) (w 0x12fc00a4751817e 0x12a43f94791897a 0x1d7c3c885250992 0x16e40c98081082e)))) (q (q (q (w 0xcb410287d70f2e 0x4341e880951342 0x184c22f80d310ae 0x2fc43588610c62) (w 0x163475681c30afe 0x34fc5e28c2110d2 0x1d4402d8aff102a 0xf4423a86550c62)) (q (w 0x34c42b8113021a 0x117c435885d15f2 0x5a2102c0bf10c2 0x25bc33d89110e46) (w 0x81455c87090dfe 0x34c42b845f0226 0x10ba089c0bf10ba 0x134c5be416984ba))) (q (q (w 0xf465cf846a840b 0x164217c77f0439 0xed4201838d000a 0x14ac1e8834b0772) (w 0x15a422f847510c6 0x176454644a990d6 0x15fc23583d113c2 0x1d4c0d48c0a8a4b)) (q (w 0x105c0f285b90436 0x14941a583b9076a 0x15fc2548d7b0b1a 0x21b4317886908be) (w 0x81443585690bfa 0x2694048816910c2 0x2fc069885710d6 0x21aa254c113071e))))) (q (q (q (q (w 0x2fc42b811302d2 0xc24611411381a6 0x218c3148c8f0eaa 0x1b0c48889e70ef2) (w 0x278440a862f0da6 0x11ac43487090dfe 0x1cec43680950a4a 0x3744ae84c910d6)) (q (w 0x34c42b810d167e 0x1ee422f811310c2 0x36220b4c0bf0952 0x1c3401f46558a56) (w 0x21a472986bb0ce6 0x190c32a8863102a 0x5a41ab8e15077e 0x2cfc26880d101ba))) (q (q (w 0x25422f8d9712ba 0x218439d886d10d6 0x12a43dc810d0226 0xfe05f80d310ae) (w 0x2fe01f82ef0e01 0x1dbc361892d1709 0x43447d8c390e2a 0x25417687108227)) (q (w 0xbbc069888103e2 0x397a05fc0bf007e 0x5a622f8ab912ae 0x12a623587730a6d) (w 0x1f3c440810d10b5 0xfc17781f105da 0x83205fc0bf01a6 0x512106c58506ae)))) (q (q (q (w 0x1ac14686559652 0x75c11081b68e03 0x1a2434782cb0952 0x1c1432486c3176e) (w 0x1c0c55c81690e12 0xffa0ebc45f06a2 0xbb43dc87f309ce 0x34c04a803f10ae)) (q (w 0x3a0a110c0bf03e2 0xec41dc804f102a 0x18c423584510696 0x44c43686ff10d2) (w 0x127c11081f51872 0x3740eb885d0ad2 0x11d404a845f01a2 0x7c417687b9021a))) (q (q (w 0xfc43580d310ae 0x117c59f80bf10c2 0x7c417687b9021a 0x2fc01f80d310ae) (w 0x75e65981448227 0x44c0fac3130fe5 0x44e05f80d310ae 0x44c22f8d6f0fe5)) (q (w 0xfc17687b9021a 0x2fc069885703e2 0x2fe2518a36807f 0xf42069c9e712a1) (w 0xd442958aed0afa 0x1c1437286ff13ce 0x2352089c45f1572 0x12fc4a5422198d2))))))) (q (q (q (q (q (q (w 0x13bc27a876487ff 0xf461a883d08953 0x14da347c4a512d1 0x240c375846f0566) (w 0x116c35d42b392de 0xaf4298860a8e23 0x1d4657587ce8e77 0x1cec4ed4755807e)) (q (w 0x23a239dc9c31236 0x96a073c63301ce 0x6d4154825b8632 0x1c2432c82bd1bbe) (w 0x11bc4ed86cb0f02 0x20244de88808ee7 0x56c0ae876b019e 0x254c0488191147a))) (q (q (w 0x1dfe3a888b10a02 0x1dfa42dc6571529 0x15fc42d87e91256 0x1dfe472845f007e) (w 0x11c06a80e51d3d 0xb2415b847d0a56 0x1964488875d0eae 0x1dec3b787770d86)) (q (w 0xa942bf845f170a 0xc4470d831e9123 0xb1c744847d11f6 0x22442ec8d60863f) (w 0x1d5c18f492d9256 0x1ddc36186591222 0xa9422f877b0ede 0x180449683570c22)))) (q (q (q (w 0xc7e2bf892b1122 0x227428089c51036 0x30543bd481b807e 0x252e575803e925b) (w 0x1d524abc27f0d41 0x39c472877f1036 0x1d5607d8bf081cf 0x38c3f388071d76)) (q (w 0x117c58f845f019e 0x3a54749477f91ce 0x55c07d892b1122 0x128c280803f13c6) (w 0x22ca40dc13b029e 0x1fac0c8817f1256 0x15fc42d881b03f6 0x2e143b7893d08be))) (q (q (w 0x9fc2ca41fb807e 0x206e0678a608b2b 0x7ee01f877f03f6 0xd440ab80cf1b21) (w 0x1dfe51e8e7d140a 0xc7c07d892b1321 0x216c3f581910efe 0x17642ff88e70afe)) (q (w 0x4ec251814f03f6 0x7ee280803f08be 0x42e085805f0285 0xd4443387730ce6) (w 0x2bac3e6414388be 0x1dfe01f86350ee7 0x289c117811b1bc9 0x1f445fb87b092bb))))) (q (q (q (q (w 0x2e143b7893d01be 0x15fc22f8b05007e 0x268657587d09323 0x7ec3bf89910bfe) (w 0x1dfe01f86350c62 0x21fc105c3150415 0x22424e2c8e70f9a 0x348c49582a512ba)) (q (w 0xac40f880d501ca 0x16543bd86c3012a 0x17fc5c287770eae 0xfc530857f007e) (w 0x1f44086831e8b2b 0x2544e285951106 0xfc3bf82e905e6 0x1dfe31a86310a02))) (q (q (w 0xed41dc84030719 0x39e3bf80e69123 0x38c0bf81910fd5 0x36dc448477f819e) (w 0x365429981a90696 0xb724aec52b0122 0x38ac19b420f841e 0x276e2228764938b)) (q (w 0x1ad4546c9e11275 0x3ab257fc0df121a 0x2fc43d84b0583c2 0x3843fd4b1f81f6) (w 0x2df607087f49653 0x6743708e0b077d 0xe8c0b48b0b0c02 0x5a622f820d06a2)))) (q (q (q (w 0x2c2c15a85310c21 0x2e7e15289c31236 0x2c2c39184b91011 0x117c4278b82982b) (w 0x3692427c0e501aa 0x11f447d82c907f6 0x318c28143fb88be 0x17a2610ce15155a)) (q (w 0x308e01f85e98562 0x318e4668bf10ffd 0x288654b8a2111f5 0x318c6e18d6f1016) (w 0x220a631c45f08ea 0x5a453042a18542 0xa8622f82a11967 0x318a510c4d31441))) (q (q (w 0x258a6a8c0fb0c5e 0xcdc47d85bb0612 0x240c36989110ea6 0x230a4b1c7390e5e) (w 0x188416c495d92ba 0x258c4ae81e11a7e 0x5fc0c787a3051a 0x24ac45389550ad2)) (q (w 0x1f8409d82f308ea 0x117c01f857f10b6 0x15fc42d87e101de 0xfc22f87591192) (w 0x1294488881092bb 0xd2c3fd876f0ad2 0x149449580850c22 0x35bc40387f90afe)))))) (q (q (q (q (q (w 0x49c091895d08be 0x2322408cd5101f6 0xfea4aec877063e 0xdbc3fa83fb854a) (w 0x11b470a80d50c86 0x24444c6847d11f6 0x1dec3b787750d86 0x24ac292861106b2)) (q (w 0x53c10688070afe 0x117c01f8d6f0276 0x20444ae80fb12c7 0x39c07d8d510c72) (w 0x4ec0a7803f1846 0x24474c846c9023 0x250c3ba88a7131a 0x23342ff8a970746))) (q (q (w 0x3546179803f08be 0x26bc688826117d9 0x1cf44fb8e0b11ae 0x180c58585870dc2) (w 0xb0c2ec85ff0c02 0x117c10683a306a2 0x1dd473f8ae69a23 0x2b845ba8a97008a)) (q (w 0x70c504404588be 0x2d0416e846d06c2 0x2440ac852b019e 0x117c68888b3094a) (w 0x27dc46b813b029e 0x318c6a8804505e6 0x159409d803f0582 0xad4296860a9413)))) (q (q (q (w 0x14b64e1891b0dd6 0x87404883a3114d 0xccc51382770386 0xc5429686cb0d76) (w 0x21dc46682a50bfe 0x206c0ac46eb88be 0xbcc45984a50122 0x2a5c49f80449037)) (q (w 0xa8440d84d31442 0x1bac09d814f007e 0xfc31c85651412 0x204461182f301ce) (w 0x39e45b38b409037 0x25542b4809102b2 0x24ac179813b114e 0x23242bf885b0fc2))) (q (q (w 0x24fe317803f08be 0x2002504c5690ff5 0x11b4265800306de 0x24444c6847d11f6) (w 0x15fc308876f0eea 0xfc6b789f7100e 0xb04317813b05e6 0xe22f893f041a)) (q (w 0x27dc4698bbf0645 0x1cf470583bf0d22 0x2c2c2ec86010dc2 0xe3c1a883a30a4a) (w 0xb0431781f108ea 0x141a348c45f041a 0x247626a8611123a 0x18bc2b48a0915e6))))) (q (q (q (q (w 0x2a2c1b08b409413 0x129404884d502b2 0x289e17988af100e 0x12e43358c831001) (w 0x26344be846d01aa 0x1dbc3ba877913ce 0x15fc292861106b2 0x1a4450489f7144e)) (q (w 0xbcc01f845f0006 0xb04317813b029e 0x25541ae4003927e 0x26ac4f1892b114e) (w 0x23244ae82a50232 0x4ec0a7803f10ee 0x3a1c2528dc086bb 0x1dd44c6846d019e))) (q (q (w 0x117c403857f0c22 0x300c391466b85e6 0x19ac08c84b91556 0x18bc001835d12c6) (w 0x39c17988111036 0x252c3e240039846 0x36d2073c00301ce 0x117c01f8aeb01f6)) (q (w 0x1160228a2086bb 0x87c3e381a91b29 0x1ccc047829713ee 0x1f043ba878b0ad2) (w 0x15fc1618611161a 0x1f443178be70f9a 0xb04174835d008a 0xfc57587b508be)))) (q (q (q (w 0x190c60c8b8a86bb 0x2e0c1fd811b033a 0xad4297875d0c02 0x18443bd876f0cb2) (w 0x18bc3e6857f0a4a 0x3940b48b6b0fa2 0x1c8c39e878101aa 0x2e7c53086bb0e1a)) (q (w 0x53c1ae87bb054a 0x117c106803f15d6 0xe611800301ce 0x35fa073cb670691) (w 0x35f473f416988be 0x1c9c237847d18e6 0x1b944b7891113ce 0xd9c2e886e10dbe))) (q (q (w 0x14ac22f83510856 0x14964e38dbc86bb 0x86c133c26703dd 0xc4c67045d1843e) (w 0x36f44b086108cd7 0x23b42ec8d848d23 0x1432408c57906ce 0x14b435d481b8862)) (q (w 0xa942ff845f058e 0x38cc235452d862a 0x139426f896f150a 0x24e467086bb0d82) (w 0x24e622f89bd0626 0xa94292c5251529 0x190c36c8c20927f 0x213c1fd811b0c82))))))))) (q (q (q (q (q (q (q (q (w 0x1aec38687230e7a 0x35422f8b9f041a 0x1c8a1fdca6101ca 0x135436cc5071ca6) (w 0x25764728809109f 0x2fa282c50508d9 0x12fc57e40bf85e6 0x271e4a187b092c7)) (q (w 0x117c07087f70285 0x271c59480df0bfe 0x34da070c03f08be 0x223c06f8107079a) (w 0x3ae407087d11016 0x2fc001803f05d2 0x46429640e19846 0x2df20a1c7bb0f62))) (q (q (w 0x50e0a1845f0416 0x220c40580df1379 0xfc07081430fa2 0x3662070cc23017e) (w 0x44c3e34143893e 0xba475c88150f82 0x308c05f85650006 0x37c4338d368417)) (q (w 0x219c39e8bec879b 0x41c16e88010386 0xf3617483cd01f6 0x1fec296c107167d) (w 0xfc06f845f079a 0xc1748eb9102a 0x1fde1f08d8c879b 0x11f4198836104ee)))) (q (q (q (w 0x24542288a850d92 0x4643e089550d82 0x1ec449c876d0626 0x53c10587bb054a) (w 0x1404001803f08be 0x38461180bf0aca 0xf361e68c228417 0x37c22f852d0fe9)) (q (w 0x82c01f83cd15fe 0x17fc4c840e181c2 0xba40fd87cd0fa2 0x1f02105cc2301c2) (w 0x117c1e6c7cd13da 0x214381872a8a5b 0x55c0ae80fb0246 0x64449587e69323))) (q (q (w 0xfc07180cf1322 0x28f409186f49323 0x26443ee8ebb0322 0x128c2fe855f10e2) (w 0x3ae406780e30a5a 0xc611803f05d2 0x234c2958ad28a5b 0x27845db87791aaa)) (q (w 0xd44237870512de 0x17f42af899188be 0x1bd24f1c2e90946 0x56a504c123024e) (w 0x64451e8a09041e 0x278c579885b0fba 0x3ae422f84a30bfa 0x117c29683cd05d2))))) (q (q (q (q (w 0x308c01f82e91d72 0x82e070820b0006 0x7ee61182f303f5 0x7ec3e685950fa1) (w 0x1c0c07d8eba83f7 0x38c06788d30fce 0x3ec18f420f9256 0x21cc45787dd1d76)) (q (w 0x38c0678501041e 0x25b2107c03f05e6 0x83c4c88873137a 0x128c75c85fd0abe) (w 0x308c00181f105e6 0x296c18f420f807e 0xfc3e6814f0a02 0x53c0fd820f0f76))) (q (q (w 0x1db2070c0e10416 0x3820fdc945150e 0x1bc2070c03f15d6 0xba40f08b05178a) (w 0x1c8c25c420b8abe 0x230c107c8011616 0xe3c1a8820b0226 0x159401f82b108ea)) (q (w 0x3952089cc230006 0x1c8c1b6860112de 0x12e408b8a8b157a 0x1fec18fc4d51ade) (w 0x117c23a820b1152 0x1ec21e6c14f0562 0x1f4440a87c7063e 0x8341e6868f008a)))) (q (q (q (w 0xb0422f811312aa 0x15942fe803f029e 0x1160018c2305d2 0x44e461813511a5) (w 0x201a106c92b1191 0xd740b4831f89aa 0x44c160803f041a 0x213c3fd411388be)) (q (w 0x82c08988af114e 0x308c01f82b108ea 0x213c3d84113808a 0x25a434789550f9a) (w 0xba40018113071e 0x252c07080451846 0xacc4f384b0808b 0x3a7437086df0776))) (q (q (w 0x3a6438f805b0736 0xf7408d8bb5033a 0xa9449c852b01f6 0xbcc1a8870306ce) (w 0x1f1445388771186 0x44e01f809508be 0x21fc43c856515d9 0x15f4370873d1966)) (q (w 0xd444f682c31616 0x254611800308be 0xfec43942b3807e 0xfc08982b306bb) (w 0x1a3a089c0951846 0xfec3dd42b385e6 0xeee1c782b30f8a 0x25461180030226)))))) (q (q (q (q (q (w 0x20541064113807e 0x1f1445382f30dd6 0x21fa106c55f007e 0x27b41508cb3102a) (w 0xd7401f809508be 0xeec04a803f041a 0x25461180030226 0x38401f8aeb007e)) (q (w 0x20544414003808a 0x85a070c879008b 0x872089c1a5034e 0x8360f08977074e) (w 0xa861b7836d1c11 0xa4614b82910475 0xd760e9836f15a1 0x35aa1ddc27f0b75))) (q (q (w 0xc2c72343cd851a 0xfee18d8d7287bb 0x27da258cc410eb5 0x128c293452d85d2) (w 0x1a3e2c788108b2b 0x1faa375c4d51001 0x279c12146f181c6 0x335435683590e3f)) (q (w 0x6b42958e2d0572 0x46c1ae476d854a 0x20462168bca86bb 0x1ce4397869d0e3d) (w 0xa9429581ad0a6a 0xcfe19f83528e3f 0x21ca1a9c58d1af5 0x217242dc877093e)))) (q (q (q (w 0x24e643088691346 0x154a4a2c07b113d 0x2444f2405580aa 0x90a4b6c81f1297) (w 0x240c599874111b6 0x6b429586bb0d7e 0x3abc2a94991854a 0x2c00886f493c7)) (q (w 0x2c6c15e49e5802a 0x105c14e85d69413 0xf861f085d69443 0x389a4a2c0871289) (w 0x289e18a89919322 0x166251ec9971655 0xc3e30c8615061e 0x19ec2ccce770fe1))) (q (q (w 0xd9c0fd87f094b7 0x1d845984a879096 0x2af65ca8d949557 0x2b4e34a870d1a31) (w 0x1fd24b8c45f12e1 0x1fca573c893062a 0x1a46584aed9b5e 0x128c0c8852895ff)) (q (w 0x2cae0fd87d29637 0x36f2598c1c30d71 0x16444e74b6b854a 0x28f651e8ab4939f) (w 0xa9418a8985056d 0x2df62498dd4930b 0x36825c1c4f70921 0xbcc4ec4b8b8c66))))) (q (q (q (q (w 0x50e31a814293b3 0xdca5cac3431819 0xd0470943738682 0x8362b0820c973f) (w 0xa825dac5711979 0x15cc4e742a18682 0x2f160718d56939f 0x90a5e5c4651c05)) (q (w 0xd040e44243835a 0x30360838d6e8393 0x17f2610c18f02b9 0x251c3d84c23894a) (w 0x318e45580029883 0x318a641c865007d 0x1f240014c638ad2 0x32ce47080029963))) (q (q (w 0x32f617982e90f75 0x30da035c06b028d 0x24042e64c3785e6 0x33866ca834b0afa) (w 0x90e4f38b330485 0x344622284390015 0x131a68ccccf0a85 0x28f419a4d3789ea)) (q (w 0x1c642f08ad0947b 0x1a432a4719821a 0x35463b086948cab 0x35ba6aac45f1add) (w 0x25fc0c04d5781f6 0x1f626bfc4311afb 0x38c42e4d8581c6 0x38c3f14d898fba)))) (q (q (q (w 0x2fbe0838bee9b23 0x185a61ccc390d91 0x15dc2b985751a92 0xa1413f86a68aeb) (w 0x365e0f08e689a93 0x22ba6ccc1911b71 0xaa26cfc7cd0122 0x36866ef82bd036a)) (q (w 0x5026d2c279135d 0x69c16e48f191e2 0x2c1402b89769b6b 0x9440e04b058abe) (w 0xc9a6dbc2170056 0x9a411d4227844e 0xc9e18d8a3c84d3 0x25da51ec2851499))) (q (q (w 0x28f419d4dbd8692 0x114c1dc4a3d866a 0x370e74682bc9b83 0xd061a0834308f1) (w 0x263c44383fd0e91 0x1904680434388fe 0x11ec13288fe88ff 0x2d3a1a1c343131e)) (q (w 0x24f41a147498512 0x1bc3a443439222 0x221e50c81c08e93 0x1e52233c4671c6d) (w 0x1ffa47fc289051a 0x28d415e498f901a 0xa942d84a358406 0x24544888932969f))))))) (q (q (q (q (q (q (w 0x2c061148b009267 0x1a7432c8bdb1c1d 0x6b438f8d950e72 0x16c238fc1cd054a) (w 0x2c941ce4bdb8cb2 0xb242ef8d18964b 0x20544154ad195a2 0x1c642f18ad09a03)) (q (w 0xb2c6678c1a8e33 0x34662778c6895a3 0x379a6e7c1cd17d9 0x15847024dd58556) (w 0xd9c08687189bbf 0x10e428f4719839a 0x2f6e5ed87449bcf 0x8724c0c4e71301))) (q (q (w 0x13d42934deb853a 0x108c20c83be9c07 0x382613c83389c0b 0x1b430e4e0b8622) (w 0x24cc39084b88c3b 0x383e18c8e089267 0x15e62bc85db0d1d 0xcec19a828507b9)) (q (w 0xd042338c3e8d1f 0x1854132859a8683 0x69c6f8801688cf 0x4c004800f034a) (w 0x15cc6a988ce8b37 0x1a7c13087468ae7 0x15ce2b98d5317da 0x2bda30ac2770bad)))) (q (q (q (w 0x464497469f86ce 0x82419144e789ce 0x10ec223800a8413 0x10ee0338cb48647) (w 0x8e61b38cb90471 0x20023a3c19311c5 0x1641c448e391d6 0x8e261fc54d0a9e)) (q (w 0x1fca11cc91113ce 0xd4466e49819302 0x9be095826e996b 0x32e61bd85610aa5) (w 0x18a26a9c49d091d 0x125427985fd05a2 0x33542f189d09be3 0x11ca4e8c1ad06a2))) (q (q (w 0x179c4324e1393c2 0x6b45478c6c9c37 0x16a2636c5770ae2 0xcac2068d411346) (w 0x18a431284891be6 0x125427986310bfa 0x23745758e1a9c43 0x4ac1d04e1b8f92)) (q (w 0x15c4264891e8743 0x2314095848d0aee 0x127446e4e2d8742 0x21ec4708e1b1c5a) (w 0x132430d4e1b9172 0xb5e16b848d0612 0x38b624983770911 0x1dec369880d1005))))) (q (q (q (q (w 0x386c2bb85710c16 0x15de18d8cd08ae3 0x15325e2c3511789 0x7140e54e1b8aba) (w 0x24f43bd85b2838b 0xadc4c286ad0cb2 0x2620e5c5ff054a 0x4ac16f409987be)) (q (w 0x16ce2b28d6887bf 0xe224c2c57f0b75 0xb742d0848516ce 0xe2a6b4c54f0aa6) (w 0x178c31f4e339be6 0x202c47588828c7f 0x391e02c82de9c6f 0x31f26f3c4f11bcd))) (q (q (w 0xd4463e4e559206 0x396620685d29caf 0x131a716c4f11c59 0x3712263c49309e2) (w 0x842394dc589e2 0x1cb433d80dd028e 0xd1a72dc72312de 0x50272fc12f025a)) (q (w 0x1a8200ec145003a 0x39c66478e6998c2 0x39ce22a829b0185 0x5040a3803d18ed) (w 0x1dc44764c779a7a 0x21723b8c45f1cae 0x150a476c797011a 0x9fc6324d3d8082)))) (q (q (q (w 0xd242444e7584fa 0x1b2c40687f89cf7 0x1df430b4e7d90ce 0xc540d682b50efb) (w 0xbcc38e86f3054a 0x1bd473e874b05d6 0xdec2c685ff0ebe 0x2eec2a9854f0bce)) (q (w 0x194a73ec4950aae 0x2e92329c3150bfe 0x1bdc279863117f2 0x82a5d2c57f0ca6) (w 0xd4c689420b8bce 0x354c05a82dc86a7 0x344e2518bba97f3 0xa1c0368a030405))) (q (q (w 0x21c46cc8b929407 0xb6c16e826d03da 0x2e4e17584a3017e 0x15ca5b2c36716c9) (w 0x279c1a78dbb095e 0x19c41fb89031222 0x241c0a28b250ce6 0x12be1b3852b0a76)) (q (w 0x1e72483c0c90265 0x28da3cec2e90abe 0x177c0f54b25892a 0x69c2a94d9993a2) (w 0x3a1e411837b1cff 0x3a3627c84f71c89 0xa94749c1ad16f5 0x44a74cc3151d2b)))))) (q (q (q (q (q (w 0x158c6114e9d8aca 0x3a7e566871c9847 0x3c2f3875f16de 0x3a7a750c0130012) (w 0x179c3af8ea105d6 0x3a7e00780090026 0x8dc118862f1c85 0x3a863b388329c87)) (q (w 0xbac379875f1c86 0x2400982f305e2 0x32e42e84ea3801e 0x1d9c40785690122) (w 0x20cc2f3875f1d4b 0x6947518b6f1c86 0x3c0048013034e 0x203c2af8e869c87))) (q (q (w 0x3a1e2c787671056 0x3a8e4b68e990de5 0x1c7474386fb0ac6 0x3c004801316de) (w 0x3a7a743c38f08ea 0x179438e872b039a 0x4c17982eb0de6 0x1d7a74fc00f0012)) (q (w 0x20ec74f85e71d0e 0x24009858d1c86 0x3a7437d4e43801e 0x16c45c28277101e) (w 0x1b4c32c891b0666 0xa9430b87890f02 0x179c38e875f062a 0x4c2ff8e4316de)))) (q (q (q (w 0x389a743c00f0012 0x1c7439583151aba 0xbac37985e50ebe 0x17fc74382f305e2) (w 0x390c00780090026 0x2f6c60d4d5d9076 0x1c742f282a50e56 0xbc417586f30ebe)) (q (w 0x3c004801305e6 0x3a1e3178c2297b7 0x1d7c7438ea51065 0x35745ed8b6f0bce) (w 0x4c0d381a51c86 0xa8a5edc00f0012 0x8ac10b85d10116 0x8c40d381a5001e))) (q (q (w 0x390e3b386f29abb 0x6b42d88dc71a11 0x16cc68086f30a56 0x371e00780090026) (w 0x393c74fc3130fdd 0x4c5d288270856 0x2e962bf800f0012 0x166e13b828d0b35)) (q (w 0x20cc3b3880f174a 0x2dbc38e82a51b8e 0x2f6c37a85e70ebe 0x3c0048013093a) (w 0x1bcc6808ea096df 0x2dbc178875f05e6 0x2e960098009001e 0x2a7435d89c30b61))))) (q (q (q (q (w 0xa945d281cd0ff2 0xbac379875f0e3a 0x4c5b782f305e2 0x1bca5b7c00f0012) (w 0x1bec05f8ba5944e 0x3c2f3875f045e 0x278a5edc0130012 0x1c745ed882b1cfa)) (q (w 0xcbc5ba83df104e 0x8dc11881a70ff2 0x240098b6f1076 0xbac500432f801e) (w 0x3c00480130e3a 0x24009871d0256 0x15945d243df801e 0x24009822f0df6))) (q (q (w 0x3a8437949e3801e 0x20ac2ab855f17b7 0x3c004801313c6 0x278c2f3881293c7) (w 0xf7c5b7883b065e 0x389c6678dce865f 0x134c71c899e87bf 0x2fc74e882704ee)) (q (w 0xc541ef880f05e6 0x1c74175822487bf 0x8c400780090026 0x4c7514225846e) (w 0x207c2b1800f0012 0x8dc1798ba4846f 0x3c004801307be 0xcbc411883b044a)))) (q (q (q (w 0x2400785e70ebe 0x38bc37943df8026 0x20b474386f50006 0x267e0098009001e) (w 0x161c53487b3004d 0x1c7c0d689910616 0x24007875f004f 0xbac379871d0026)) (q (w 0x208c1ef899f05e6 0x2400785e7065e 0x1df453443df8026 0xbcc37981ad0bfe) (w 0x16841c4838f046e 0x154c2a783150b1a 0x34042ab883b044a 0xcbc0d383df1056))) (q (q (w 0x3c41b85e70ebe 0x89211bc0130012 0x20cc41b8613045e 0x8dc7504225846e) (w 0x1ed441b85e70ebe 0xf7e00780090026 0x3a24305897309f5 0x246c212841b1a56)) (q (w 0x1b2c72789151386 0x2064199857f0d92 0x1bd474f82a5105a 0xbcc2cd8d5d0ad2) (w 0x1d7c16083df101e 0x14ec11b88330bce 0x2400780130f6a 0x2f8438a43df906e)))))))) (q (q (q (q (q (q (q (w 0x106e22f836708fa 0x2400982b31c85 0xa243794425801e 0x109437a841b0006) (w 0x20b400780090026 0x36d407d8e3b0612 0x15a44b6441b85d6 0x2d9440f8767101e)) (q (w 0x106c318882709aa 0xbac6da87f901f6 0x89437b83df0e3a 0x179c3af832f1046) (w 0x4c004800f106e 0x8963da82371066 0x3ab4179855f1295 0x20ac5ed81a7001e))) (q (q (w 0x179c3af8237044a 0x4c3da8837065e 0x1c72112c00f0012 0x3c6d442379d3e) (w 0xa24329432f834e 0x106e1b2839487bf 0x12fc6fd442587f2 0x354072811e89f7)) (q (w 0xc2c19a411f854a 0x1c7e06a8c1e8b37 0x12423bec4c91a4d 0x100c1c547b38716) (w 0x4c004889e8f6b 0x2a9c55d4819801e 0x3ec3a486f29057 0x4c71d82df05d2)))) (q (q (q (w 0x8940d3800f0012 0x3c0098009046e 0x8de41583091032 0x1d262158cb51311) (w 0x1242415c0df1b31 0x163c68b494b8262 0x1504694853e92db 0x44c04782a292e7)) (q (w 0x69c0d2822b0436 0x90c35941138462 0x1d7a0d2c2a50d5a 0x15a408982ef15d6) (w 0x207c40c8c07101e 0x3c00485af046e 0x4c2089c2250026 0x17f4314848d05a2))) (q (q (w 0x154c53a863109e6 0x8c40d385af0a9e 0x89409d800f0026 0x8ae0898827092a) (w 0x4c2f387670ebd 0x148a11bc00f0012 0x8dc379424387c6 0x8ac151c55f046f)) (q (w 0x8ae00780090026 0x18c453a85eb1cfd 0x44c41382310b5e 0x2400982368463) (w 0x26f43f74237801e 0x292c3af871d01be 0x89411b8ead0bce 0x69c118822b1046))))) (q (q (q (q (w 0x8c600780090026 0x8c424f85f1065d 0x8ae1158113104e 0x69c11582a30a9d) (w 0x69e00780090026 0x163c2ff82e10b75 0xc24303422b8afe 0xba471d81d5127a)) (q (w 0x96414280470ede 0x8ac4a88b850e3a 0x163c2ff822f1336 0x69c395882d078e) (w 0x240098767101e 0x34943f741d5801e 0xa9448686ad122a 0xba471089168457))) (q (q (w 0x75441d822b0e3a 0x179c3af8767101e 0x89409d8113104e 0x3c0048013034e) (w 0x69e03786f48227 0x4c0048113113d 0x12542444113801e 0x70c2aa872a83ab)) (q (w 0x13cc0ea889e8457 0xed2118c1130692 0xa946714237811e 0xf242f3876484b3) (w 0xa8e08983c3079e 0x1274170caeb0e95 0xcbc5a18488865f 0x1d7c19a86d112fa)))) (q (q (q (w 0x8c470383490546 0xf0c1e783c90eca 0xc4c3fc42318226 0x17ae2f3889e8547) (w 0xd24247812b05c1 0x17c62f5875f0226 0x1d7c2f8832f113d 0xa8c38e432f8bd6)) (q (w 0x1bca118c231065e 0x16346bd855f188a 0x29441fd861b0e56 0x142c3908725127a) (w 0x39ec24c86f50856 0xf3c28084db09fa 0x1fe418d81130792 0x1bd2151c2310dee))) (q (q (w 0x1a5c70d85551662 0x2f54366872b0b1a 0xd24144833913f6 0x157c6de432f8226) (w 0xe461c885328a17 0x142c3958d4d07f5 0x13242ff832f0de6 0xc6c1518e0703aa)) (q (w 0xf241a483cf0ff2 0x8c437b81130786 0x35cc2c6822a8547 0x44c1a48bd50cba) (w 0xc5419c86c9127a 0x12640d381448457 0x13242488e7b01f6 0xce436686630456)))))) (q (q (q (q (q (w 0xc5408983490512 0xa8c38e82310dee 0xb1c02f8dd4834f 0x29540a2801d185a) (w 0x13244a5401d8cc6 0xa8c09d81130692 0x1cac2af854c865f 0xd2430d8d730b1a)) (q (w 0x3ec00e44918226 0x125454f8e068a17 0x8da285c50b091e 0x142c4f284990ad2) (w 0x12443c1878712fa 0xa34142827f002e 0x69c379832f0456 0x1b1c151871d062a))) (q (q (w 0xd241a383cf067a 0x1bdc08983c30792 0x227a00bc89f0462 0xf0c00b8afd093a) (w 0x69e08983cf0792 0x4ac38e892f1451 0x1bdc1a4848f01f6 0xf0c00b8afd0462)) (q (w 0x69c08983cf0792 0x69c244422b8992 0x8ae11581130692 0xc6c4ff81a7091d) (w 0x1bdc00b8afd0456 0xf241a483cf0462 0x5e23a81130786 0x69e06880dd0c91)))) (q (q (q (w 0x154c2a682710b55 0x2d5c519882a8457 0x13cc0ea423180de 0x9c62ae8cf4846f) (w 0xec41da808f08b9 0x32943638002850b 0xf3c1e183c9002e 0x179c3af8e430226)) (q (w 0x3452197c89f0547 0x13b46f9434785ce 0xf262ed847c8787 0x18242ed85d907a1) (w 0x3ac079871687a3 0x48c09387168923 0x1fc03987168a17 0x32541b58b9480e7))) (q (q (w 0x17ae1a8839f0736 0x17c62958b211a41 0x5462d800b0545 0x14a42778445175e) (w 0x127c31885230fda 0x181e5168c248547 0xde62ae837919f5 0x1964304c91b1cb9)) (q (w 0xaea32ec72d0e46 0x16c23c3cae51606 0x1fbe4e1891b16ba 0x11aa304c9c30c11) (w 0x20664b7890312d6 0x8e240fc9151701 0x27ba11cc06700be 0x1a64101482d80ea))))) (q (q (q (q (w 0x20ee211850c8d33 0x2e248bc4b91015 0x7f2204c0c30812 0x25fc51541fd8512) (w 0x17745c2492f885a 0x2edc32c8777056a 0x252e2bf8d950e72 0x10462a684110911)) (q (w 0x33d24b5c12d18a5 0xe04549405580aa 0x267e276848c92ff 0xf041e284fd0919) (w 0x324065817c89fb 0x5ce25b817293c7 0x143428383f70869 0x12de1608e36886b))) (q (q (w 0x17424f2cca10ddd 0x27aa0b5c21b02d6 0x27ae2958c49039a 0x16c44f583550349) (w 0x1c1c2444355854a 0x13cc24a86311c42 0x2f624f5c5f30e0f 0x12544f589ef9be2)) (q (w 0x38ac70449eb8c62 0x32246478c4d0d42 0x1c8c369867b1236 0x132428387f30e5a) (w 0x12324fdc86510b2 0x27fe31482d185a2 0xba4511883d13f6 0x27ac43082c10bfa)))) (q (q (q (w 0x26bc6518c969453 0x307421184190d56 0x1cb46308c8f0a1a 0x19e433d891b0da2) (w 0x10644f24a338ce6 0x27124f2c91b0846 0x143439686d3191e 0x246c6308ca313ca)) (q (w 0x143460e8e04938b 0x192432689c50e46 0x30bc0328c510206 0x35524e2ca33189a) (w 0x133435249e5820e 0x38bc41e4a339c1e 0x175c2b1856510ba 0x112c2e9859f10c6))) (q (q (w 0x23c3cb4a5590d6 0x32741bb800a94eb 0xf042038378954f 0x3912572ce1b0456) (w 0x101625a840507c6 0x1fca590c61f0c71 0x298c54c4b3197ee 0x2d7609d8a2314c7)) (q (w 0x1d4a5b2ce2f10c5 0x11047224b6f9806 0x1b42e74ba5889a 0x24f4598885e975f) (w 0x182c42b876f0256 0x17fc2bf82890ca6 0x1fcc512885697ab 0x2f6e598885f0256))))))) (q (q (q (w 0x1e5c019819502b9 0x21413b828d043e 0x1b4c49e8bda9807 0x15fc305877b0ede) (w 0x20f41768c030bfe 0x26125eac4a317aa 0x288c14481f5142e 0x34fc2fe858d05da)) (q (w 0x2f540fac86d0c62 0x7da50bc4a30276 0x1e5c20b8aaf00da 0x217457c88350b2a) (w 0x4e41b085e5090e 0x288c0a4831319ea 0x344c41e87f305d6 0x285c43480bf0c6a))) (w 0x1400384a30276 0x3ef 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,11342266455),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,968354193227153521),(14,69952773394358380187960934883754450966),(19,56628540252201),(20,846777897163235461),(21,8560118009301034123397),(22,7969880750134456926341),(31,92915846799412),(34,9187564043223360847926),(36,124824173590529663033212935),(40,13825794191),(42,8560329690579020873879),(50,153934379556869),(53,1261048029516038161),(57,7895895594564756512854),(74,1491011),(76,9887945740058032709636),(90,1121523314164293729),(95,1121528813467279513),(99,186918654631955),(105,227056533954630),(107,1387154318519672857),(112,9187564016281567674422),(115,7342632904284024488068),(123,101717107875892),(128,15089828501747556081668),(133,10330568534578782437383),(137,1335409),(142,12101455965657785245703),(143,51509329287318229683933761470952808454),(154,62128917200969),(155,3800421132488621211656),(161,9187564039927510933664),(167,548888),(180,56631157776457),(181,4706088545755186001186284773867656),(182,153935184863254),(183,77379554490089514531528857),(185,121508518387858),(189,4169459615997574643780),(191,9187383865151929393300),(192,175929444253713),(193,9408911456361258516642),(197,1585320399376474135),(206,1842008535035191302),(207,20737310740),(208,77380144799410671112659097),(209,72846340934452039239540872),(210,11400551738554248929284),(211,1823994134646661126),(219,10773132750418941878276),(221,70124486732196270763475077),(223,98967590600869),(224,98967590576260),(226,2150098843603716459575852614696964),(227,10920688690259443122183),(228,17614360255194815450199064448174727207),(229,4685981935568670859284),(234,1121520017173307590),(235,2951807851951399550984),(236,10847144912193109417990),(242,1121523314164293758),(243,1040432681274491015),(244,819750800968704134),(245,186922480246804),(246,1035923583082487942),(247,1035927981531652230),(249,96725502829749450922336293),(250,338959789750926228919685384638839598252056),(251,5050894465311262280320478602108980),(253,391851654179602463),(254,1333127614860410916),(258,8523620439),(259,226506979131433),(260,487301465229079083184048181301482392436740),(261,9187518997882446733481),(262,69823472874997517238272169),(263,1035883995898503236),(265,25703735409),(272,9445881519999886803046),(274,1335320),(275,311992928758686608703401328670),(277,9372026980913873797318),(279,69826572509239),(280,328791912607957017),(282,1396207702229049397),(283,1148554809278390470),(284,68623484613248002590745760145132953609),(285,102266259734690),(289,77379554490087315038904480),(291,229251731570733),(300,34088551882774),(301,1720550988039798831),(302,9408960997607635091625),(307,1035927981732978822),(308,860289795288826018),(311,1040449724912951449),(312,75264155572105108906115206),(321,152464114477142015958780081212700852887598),(322,39881545947237950569739523907477078185),(328,837766848812695697),(335,1720480069539733607),(336,262474421489161483201370275844),(337,77078208559968937636864160),(340,6247244621162274576897000062631940),(343,1261055727171215367),(345,1153058407294771353),(353,7248429129),(360,8191327264456872239287),(363,7748415323678461416582051009650798),(368,684627416702812213),(370,4665489063924219245439207366377620),(374,101715093651496),(382,815204864639705113),(385,851279847053607069),(387,22817726532),(391,7748194942240954539450896461873196),(399,1080925489730412631),(401,1085487370991116421),(403,572008833279582228),(406,62127306121233),(407,80273342496881),(414,80273342496835),(415,32039854985041848588976134),(416,123625283051928447866822660),(417,68623971425745345577507974570825662468),(418,1117020816129196073),(419,100616656593031),(420,896305396087570564),(423,195719647043657),(425,115461603296707909207728222),(426,3800358080443564073001),(430,3800421137435417001991),(431,13691822212),(440,12027664488512367419398),(441,30830486416546749686530052),(442,12027736550504854511622),(444,75264155639664602552828105),(449,8191327264457945718919),(450,1044962121572753543),(451,1035945575865450695),(452,963883583378350214),(453,1035941177416278150),(454,1035945575865442438),(456,13134568223122462941255),(459,196270073872404),(460,67077457723465),(464,1148541614467506329),(465,8187953225),(477,1657386792662171695),(478,981897982156013608),(479,15053020595190753755202),(481,1013430327178879111),(483,24093122673),(484,1540298698364862486),(486,1657386792527863825),(487,986377388634980484),(488,25502253129),(489,119860593524899),(491,208930026954829),(492,279249567927812104),(494,1819512527802261548),(495,69826572116009),(496,633898146455008624239571419312),(498,9445818464106941358256),(501,549498531724279828),(508,1612345298024800335),(509,14093884491596093440031),(511,1117016417478754461),(512,124825649582289029129879566),(514,1004424226965717044),(516,7637744768020833730696),(520,8560329700476840435910),(525,12101528027100852330564),(528,435579043897361968613270922093486078681105),(530,108210962383546307593183300),(532,193520556679185),(535,70124486750208470048374916),(538,106397868842561389873135632),(539,122407871739043814562168848),(541,1477220814649761797),(551,72845344589573134576918664),(557,27985068100),(563,7748786679091591283086777245089855),(575,49183504813245866964854251157456994308),(577,175929444253737),(584,7896021699202881994838),(596,1148554259522642124),(599,2555860939761960315943516136194056),(600,3022896),(601,1878052727767580698),(603,175938907127863),(604,193520556761119),(609,15034196124),(611,9445746393866841956512),(614,122408425186410819356295234),(624,63473212966837898922990863073946206239),(627,1860056470931300383),(628,119687567288493311217147970),(637,68010268680581851062206621),(638,9371954914522669097110),(642,436900846405025812),(645,7896030706402270937174),(658,45083533918237),(662,1121523313090568342),(668,67077457608740),(674,886432171481282684980134993958),(676,70125667467947571225632921),(680,9408956494009484419229),(695,8486502191785355886792),(696,7181353014),(697,487322567291523635772969481760228808138818),(698,572015982051573810),(699,69827176529951),(700,4685981958111276752969),(701,69826572509254),(709,15906472108),(713,13577312601638340788271),(714,77380439947316950446899353),(716,10330933333846187515924),(717,21475319863),(718,13503584177088541343790),(724,1080995317645164718),(725,1144046262788145326),(726,1144045712428351662),(728,169328347856937),(729,9408961006404734746793),(731,8560262138227098968133),(734,6863013048721104756898),(740,1035941177416278183),(743,4685936895723636596744),(744,574473698252265855907775185030),(754,9187518998432269648040),(756,2031669),(757,8458576925428852399154849833353220),(760,196834057052207),(770,123315119627687931564097602),(771,25569402921),(772,27984830500),(775,208914457591828),(778,9445818463007429754929),(782,1333105624627838993),(789,1153061706366836926),(798,1751936540138848260),(799,27984814100),(800,1769950938648330244),(801,1787965337157812228),(802,169328347783188),(803,1751958533056086060),(804,1823994134176776196),(805,3318039),(806,1842008532686258180),(807,9924825742699498405954),(808,27984830484),(809,69826572116016),(810,2287612460463764455441),(811,2793580),(812,3547445),(813,14352044320389790793794),(814,23689863204),(815,178283314408939000453610389508),(816,3318025),(817,3449113),(818,15089778950056423038980),(819,3481873),(820,65288783476248604302254213),(821,423386197420056607),(822,684626311486185496),(823,170977749499935),(826,176473294159880),(828,3514649),(829,3547417),(831,3547421),(832,7969961814377993674887),(833,3547423),(835,3252517),(838,3252519),(839,1819630178902294583),(840,59377185079325),(843,3449129),(844,1771072098453726347272),(846,3547433),(847,99135717629532080812924953),(848,1783483730447679532),(849,14794766178158820032578),(850,1819512527466643500),(851,1842030525603495980),(853,14942340130748496445506),(855,26389956968468),(856,8187994132),(859,421967749342159458715783104809592705564676),(860,10920801280799883444249),(862,72846340934460285912645768),(865,3547447),(866,16644038753),(867,80273342496875),(873,3547457),(874,3187015),(875,3318087),(876,7584096350),(877,3318097),(881,508946894630821896),(882,3481929),(883,3800344561397874892808),(884,436893149219553288),(885,1035883995898568791),(886,1896082519909613618),(887,14610298737421724516418),(888,1144000075715223573),(889,756685010740740136),(890,900800198816596040),(891,1143994578694602878),(893,1080944183911415920),(896,4169292957517695074321),(897,56630687899670),(899,77078208528443739909587127),(901,51682885574678),(903,68010047270111171421732997),(904,20871528516),(905,3210012722242485739540),(907,963850593599782998),(908,3800421132487614603289),(910,819735405523927094),(911,1787965339506745350),(916,279253416688271382),(917,1035908187637710950),(920,27985281092),(921,3449189),(922,369335305175900189),(925,229256362106900),(927,3449191),(928,3481959),(931,68010268698602296885616785),(932,62128917299273),(933,684627416702812184),(936,16644243509),(938,680113368560451615),(939,3481969),(940,1008886589873487968),(942,1860053722890649650),(943,810728206269186100),(944,229252738228265),(945,8892371098750474723463),(946,136354073264332),(947,7583735849),(948,4706053878899433496267874852995204),(949,1116993323170717828),(950,463901001746030612),(952,486445390913790025),(953,131951596798005),(958,118761684983879),(959,5152348601476582112692482028773397),(962,20871307295),(963,3557064724),(967,725163654659670032),(968,1013431426018943123),(969,8523301086746065051783),(973,1148550411701723343),(974,9187518980837935972488),(979,1035941177416278159),(985,69521425950597087591841926),(986,1035942826683719814),(990,22817562677),(991,202317723410449),(997,1261038133911388179),(1005,21476401329),(1010,107605171285631193294635012),(1014,9445746396616225054880),(1015,27984830505),(1019,5192893615759762727196541350101168),(1020,80273342496798),(1026,169328750534692),(1030,21475876895),(1032,12101501001654058950673),(1034,140204444623079),(1036,229253073895460),(1037,193521630584849),(1038,96723511387633341406388425),(1039,1860034478551121951),(1040,3539071),(1042,2531455),(1044,1040449724912705683),(1045,1531264009037488153),(1046,70126220762169645747806343),(1047,7220780482351403536133221339480100),(1048,1040449723704877209),(1050,77380144799411771630887057),(1052,77682892722613245707739286),(1053,193520556679241),(1057,8486403092793753395252),(1063,62128917241887),(1069,9187455929888497270838),(1075,229253073772569),(1079,65289410679057909309161607),(1080,7969822202789545279623),(1086,18112881600840249774432609724950421508),(1091,7896017206049688977559),(1093,8855473082259450224692),(1095,139651399532613),(1096,574473699433001609407595872390),(1097,139650191056927),(1098,101167351906367),(1099,1396163716932083743),(1101,9408924968811891458255),(1103,136349240836228),(1104,1144046262788145329),(1105,136355548479536),(1110,22817759305),(1117,2150098843603384418180325745795078),(1123,262463237744567271133242507268),(1128,162730741145608),(1133,195719646748677),(1135,6896232210877593436672424360853508),(1137,175937296318519),(1141,21475287071),(1142,6641516992599805034512),(1143,12618036870511105556559),(1144,194065480204308),(1145,9445818464106941382860),(1146,572004986935361567),(1147,210015244501054),(1148,1720444882952577055),(1149,188022797295638),(1150,572024229395677239),(1151,92368641335345),(1152,591805464962424588981524570308),(1153,3416421),(1154,1121523315305422983),(1155,963853893275656326),(1156,572019282465505328),(1157,169328750534681),(1158,169328482099225),(1159,1148536666665377990),(1160,3383639),(1161,2810185),(1162,3383607),(1163,1585406715267653719),(1164,29059063849),(1165,3416445),(1166,59380138172447),(1167,67077457846366),(1168,7564052382712138514580),(1169,7583809553),(1170,945894393560868001294238400574),(1171,66498963579883003948712076),(1172,154487692648470),(1173,7584014409),(1174,209458642993172),(1175,53331213230097),(1176,1396185707164639254),(1177,53332152868895),(1178,186922815430681),(1179,1396149973036736534),(1180,75262421483539303261339700),(1181,22817726484),(1182,3383679),(1183,45083668160541),(1184,8523595838),(1185,8523538463),(1186,1117003218775326857),(1187,69824827285535),(1188,1013428127551529110),(1189,62129319616548),(1190,549501284329029712),(1191,1035932930072174726),(1192,196819964190790),(1193,119307280056392),(1194,119303454654488),(1195,14610330271413866733612),(1196,14093884496544566927454),(1197,972895730502393991),(1198,136355548766295),(1199,194072325898302),(1200,3121461),(1201,68010231796101449700802584),(1202,2548021),(1203,1153061708514517182),(1204,9445854480807251869865),(1205,9371914363979785339006),(1206,4685981958111477760031),(1207,3416405),(1208,53332622893076),(1209,886463599641378489965073776712),(1210,9187518998432538239112),(1211,1044962120432017577),(1212,8560329699926144901289),(1213,45942944668496099384033304),(1214,3514721),(1215,1040455223477985487),(1216,54406347747504689065959432),(1217,8301940153461960220805),(1218,202317723713584),(1219,210562987049040),(1220,228704928907344),(1221,1040450275608436886),(1222,3449173),(1223,175936893870176),(1224,463904850171043881),(1225,9445881505702342918306),(1226,9445854480807251845289),(1227,3137857),(1228,72846340934460285912662152),(1229,69826572509222),(1230,2629943),(1231,1013430327178879126),(1232,139648178307125),(1233,1121528813467541688),(1234,977380085454143540),(1235,1860020734655873062),(1236,8486475169636828758163),(1237,3557179421),(1238,38387896287284599861264464),(1239,262470492037476332793191841836),(1240,968375087236718727),(1241,118761685434463),(1242,7933005284632488460420),(1243,1535826435490111540),(1244,1121514518205350023),(1245,963862685005815845),(1246,391843407708020756),(1247,8560262140434176327816),(1248,6752265019837868179496),(1249,3416373),(1250,32040113216937032216207385),(1251,83571407249432),(1252,119310501748822),(1253,119307279974472),(1254,2924885),(1255,279808000370424893023302664236),(1256,441392899213828116),(1257,9187564043776003080376),(1258,1148522920622260386),(1259,69824827228191),(1260,9187383865151929393302),(1261,9150598490336890831049),(1262,12545173116194677620765),(1263,53331683213332),(1264,3514709),(1265,6936696433976968110220),(1266,53332152672281),(1267,3383655),(1268,925741),(1269,1148554809278390455),(1270,7583973449),(1271,633902378322638640888701182135),(1272,1720444884228038750),(1273,1144045712428294318),(1274,77380144857964063808397509),(1275,1040432681274646678),(1276,77379554463061318557016224),(1277,8228058558137190653977),(1278,306258520033099784),(1279,77380661294731738014490807),(1280,101166009729078),(1281,328796860410265617),(1282,9371635123209427206198),(1283,510091749819190309001668771974),(1284,154484940767252),(1285,209464213651524),(1286,2531450),(1287,67073766359060),(1288,62125964075028),(1289,3113073),(1290,64987179116064012466552977),(1292,117657945956485),(1293,175929444253741),(1294,77077913344508114605703313),(1295,69822679760934),(1296,77380144848956861935919185),(1297,1121498015665127448),(1298,175925551824927),(1299,572013781216305193),(1300,5192928283219055705627291534393396),(1301,21475172369),(1302,3121473),(1303,3121214),(1304,884798),(1305,53171695959888906963146080612499423273),(1306,1955571067137730707464),(1307,9187564039927108141225),(1308,21475762193),(1309,7969822186295728988181),(1310,1819630179841876074),(1311,1148550411634614494),(1312,67073766473764),(1313,833265998702510121),(1314,1333094629981364262),(1315,83567112019992),(1316,2555860942180513008015369606545454),(1317,9445854480807251861673),(1318,1819524075560099884),(1319,175930383663135),(1320,3449161),(1321,3579091732649990455304),(1322,42540468476324672969748658161502052404),(1323,3137847),(1324,1013431976378949785),(1325,15975637020401310310420),(1326,900803498021822473),(1327,14094852773211485651023),(1328,434196),(1329,8523595831),(1330,2891898),(1331,8188076112),(1332,169328482099236),(1333,169334790332466),(1334,136355548684361),(1335,98966515687445),(1336,108210298332287599078989862),(1337,1396149973036736550),(1338,7416401858482093326352),(1339,1603335347977494569),(1340,572024229395677246),(1341,572024229395562527),(1342,118761684983831),(1343,7248314388),(1344,572010484359159839),(1345,27919114337),(1346,3514711),(1347,69519433125703247401992232),(1348,4685981960860659859504),(1349,436900846740586566),(1350,28790415380),(1351,23958863980),(1352,1396185707164639270),(1353,1013428677844263110),(1354,186922480082973),(1355,3113087),(1356,210015244501047),(1357,1013430327178879174),(1358,1396146124611698719),(1359,1585329197751713865),(1360,25569271888),(1361,423386197285658649),(1362,972895730301067411),(1363,8043748802220925706402),(1364,6510329918),(1365,37386952507433),(1366,188022797295686),(1367,175926021529617),(1368,999486),(1369,187470423957529),(1370,34088417640468),(1371,34088551882772),(1372,22817685577),(1373,193521630584905),(1374,4169459615997909925924),(1375,1117010917370028164),(1376,9445818464106941382829),(1377,62125964075033),(1378,9187181161932111683606),(1379,21542944876),(1380,51682885156884),(1381,999917878961954969),(1382,69822679785510),(1383,3121493),(1384,33249260347934902690562070),(1385,15348082927576656674823),(1386,208915397484589),(1387,1612356293946564646),(1388,369308914816286728),(1389,3137598),(1390,6752319063033396625460),(1391,109963377156150),(1392,69825498636358),(1393,25504153620),(1394,628948804444726307817105465542),(1395,139650191581247),(1396,2150190453584585897409895756611588),(1397,434201),(1398,6641264763533552705588),(1399,136345952116791),(1400,810717758425391156),(1401,131954817998920),(1402,1261030437330010129),(1403,12101392913613734617113),(1404,109963242938420),(1405,98967321116697),(1406,981897982155882520),(1407,1950081180317696017),(1408,12819284141),(1409,417812),(1410,75264155630653003640676503),(1411,208931100917828),(1412,884784),(1413,3416132),(1414,62129655521297),(1415,140203706007647),(1416,436893149219569732),(1417,62128917127238),(1418,436896997979889693),(1419,122060287959063),(1420,153940822007828),(1421,77380439947315850935247001),(1422,7748766889280406320438368174661726),(1423,5608490311776264142872),(1424,1157557061670404319),(1425,1387137825643986969),(1426,9187564039927041032361),(1427,180875166253076),(1428,7379269634470756024345),(1429,5755776002651559706652),(1430,136351656452183),(1431,12544596665889076969492),(1432,1720474022225567796),(1433,3481897),(1434,1265559329550417942),(1435,391851654179627033),(1436,1585377026507464776),(1437,1950087779065298969),(1438,187468410437652),(1439,45081654640660),(1440,8560262138234951344264),(1441,23624147041),(1442,279249566853939220),(1443,1396146123605008409),(1444,47830433710100),(1445,238047958835241),(1446,175934075297846),(1447,169328482099241),(1448,1040439),(1449,27985395820),(1450,1157562006184059030),(1451,1333094629511577608),(1452,34088551882790),(1453,62870636653085369849487502),(1454,9187311798759583367220),(1455,27984830493),(1456,23689863188),(1457,3407934),(1458,8486312969672975613993),(1459,109413756493959),(1460,54405240942865765259182102),(1461,169328482099229),(1462,39881383643390443131807643919503704200),(1463,3022956),(1464,633893310382804295846452625564),(1465,69827176439839),(1466,8523620383),(1467,100064081748022),(1468,139650191335478),(1469,34088417640484),(1470,1040455223679312073),(1471,1117003217700716560),(1472,1396163716931960863),(1473,1148538315932745878),(1474,25502367857),(1475,963840145755783198),(1476,3984938112821618049032),(1477,9408924968811555397777),(1478,8560118005450527793189),(1479,34156213174254881468710950),(1480,69521204589656107308613785),(1481,616566985831266842747486806166),(1482,3911083585281550499844),(1483,64987179224159200287596694),(1484,59380272234516),(1485,67076786331689),(1486,195735887355940),(1487,32039855025574245369946130),(1488,1279072324032897044),(1489,77380144799411771631329440),(1490,8302016732799110881332),(1491,77380144799408473029337248),(1492,77380144799408472357863581),(1493,77379554476576516559077533),(1494,65289410679057909577621637),(1495,38387195130836673053925393),(1496,210021687746687),(1497,1909563628957499421),(1498,34156176199688194714189870),(1499,3481957),(1500,7969822190145161576581),(1501,9187564043226247266488),(1502,126458199326803),(1503,8855401035659521876039),(1504,34086538362900),(1505,55617266207344130883035289),(1506,508960638862008349),(1507,549501284194582576),(1508,572019282331435056),(1509,53332421566484),(1510,1873557925038669862),(1511,1080963973643952151),(1512,5192928280799654395763060313964678),(1513,824258249356419222),(1515,196819964190758),(1516,1148541614534877334),(1518,2150175607069896720337864199553028),(1519,131951059410985),(1520,29058646064),(1521,101167352037439),(1522,574458586384327731867599044740),(1523,9408668240540165488790),(1524,72846082459336082153635976),(1525,196819494158374),(1526,1612345297286537254),(1527,4686022481711024300057),(1528,572004986935042070),(1529,136343133036567),(1530,7583809584),(1531,210015244443679),(1532,616563962963130836376729337953),(1533,93701196901639459355156502),(1534,1720444882482872351),(1535,8187715613),(1536,29140413972516),(1537,315819425421468435584052458063115225301041),(1538,925744),(1539,925737),(1540,208931100917796),(1541,27985322020),(1542,436896998113927193),(1543,186921875906585),(1544,37385073246228),(1545,37385073229832),(1546,136345952116804),(1547,3456759802610970293228846808983953707041439748),(1548,123314603042287727034376258),(1549,1612349146650828841),(1550,193520556793887),(1552,65288783368158364619120776),(1553,9445854494551147217049),(1554,21475762217),(1555,212945636025492529259076435972),(1556,25703489630),(1557,8560262141533687447684),(1558,1396149973036507155),(1559,153933708468243),(1560,1873607402659176520),(1561,279253415547314196),(1562,16643514423),(1563,9445854489604955381913),(1564,11843233081519421972505),(1565,117653516050487),(1566,1148536666665377993),(1567,8781695141207252517064),(1568,684616968187600920),(1569,62870636594536924620849285),(1570,1477224663141916697),(1571,9371959419221405409406),(1572,1603338096756564009),(1573,193521630584909),(1574,14647975838707683155993),(1575,238047824592932),(1576,1261048030589820950),(1578,11437553313092724842521),(1579,13023973324872827199510),(1580,195720653889604),(1581,1080983771162443888),(1582,3113067),(1583,25502408817),(1584,3113019),(1585,1121524411662000200),(1586,2271892346101135253292025345753104),(1587,1040453574210543817),(1588,1153061708514517214),(1589,8296352310013454361379438493581316),(1590,7181082665),(1591,3113005),(1592,3416141),(1593,1612345298024325127),(1594,196819493986351),(1595,12545047036297509806100),(1596,84929621543246900267909127),(1597,756652568838610967),(1598,195720318345284),(1599,1071984270166909129),(1600,1148550411634532553),(1601,98967388610612),(1602,21475876923),(1603,108312969494662),(1604,21475319839),(1605,12101501001654058819601),(1606,227056332455986),(1607,25503989805),(1608,9408956497308086419646),(1609,972895727079120967),(1612,277323052425788736680382013444),(1613,1153061708514443471),(1615,6510329904),(1616,3113051),(1617,1819512527466668073),(1619,1445725307562344510),(1620,483359),(1621,22817759300),(1622,187470289600532),(1623,238047019081733),(1624,92918933807128),(1625,139649319157847),(1626,27985322057),(1627,22817685581),(1628,1040449724912836774),(1629,1873554076412198950),(1630,1121498023382663192),(1631,70126220906306276918108296),(1632,72846304000439192561197192),(1633,1040446),(1634,23623114831),(1635,25502367789),(1636,557118),(1637,67074773065769),(1638,1148554810352263390),(1640,8188166206),(1641,1148554810352189630),(1642,3615868112362147184660),(1643,3691241494),(1644,202317723467824),(1645,122060220317767),(1646,27985322052),(1647,229255422951492),(1648,3969881134529877421746290168572401139000582180),(1649,34088551858198),(1650,423386195406536724),(1651,67624126308374),(1652,70125667467949770584162437),(1653,8560262140434175893637),(1654,25502253147),(1655,7584096329),(1656,70125667467947571359654023),(1657,8560262138234951237764),(1658,8560329690579020873862),(1659,72846340893919642727358599),(1660,8560262142083443769477),(1661,8560262142083645120710),(1662,3800308532600855928854),(1663,3800277003554703794198),(1665,1860056473280561214),(1666,1080995317645164735),(1667,9445881515601102094542),(1668,195719647010852),(1669,31133455732201210788495382),(1670,8191327264457543311495),(1671,65289669023569476798447748),(1672,1013429776953188485),(1673,9187564043226247004313),(1676,9445881516150925041883),(1677,12987985061900918005828),(1678,175925014814737),(1679,3023169),(1681,819754098428919829),(1682,1396146124410314777),(1685,1396172513025081391),(1686,11437445226701466550279),(1687,906280312266837836900451336230),(1688,28790374473),(1689,21475205137),(1690,1585320400517718047),(1691,77380661308242536359862432),(1692,1148538315999994054),(1693,175925082054695),(1694,13208332681416278089735),(1695,1148554810150944999),(1696,1076488417469587590),(1697,122608969900183),(1698,572010483151003668),(1699,572019282331623504),(1700,1842034377115516977),(1701,98966247292949),(1702,25703694449),(1703,1035950524204638342),(1704,163282040561705),(1705,1121514518004048022),(1706,53332152672278),(1707,680096875886034975),(1708,235850747641876),(1709,72846082459332233862955144),(1711,1540298698834763798),(1712,7584104516),(1713,53332622614557),(1714,65289927187903518518485139),(1715,972895730301067417),(1716,596757225156464094129975386278),(1717,13577312604388260708369),(1718,2150158270771006118234128973406212),(1719,436896998113927190),(1720,8486475169636828758150),(1721,14093884491596093440062),(1722,7969822190145161560199),(1723,7248552016),(1724,6198813158030546354216),(1725,1121527164670107745),(1726,508960089576030225),(1727,62128917037073),(1728,1612380482732482633),(1729,274848683283127074027672223748),(1730,819740897712709653),(1731,810695765172363287),(1732,900818891990171669),(1733,463915846495141908),(1734,77380144848956865694474416),(1735,1616862093402554430),(1736,1035913683047718933),(1737,22817611796),(1738,195720318345252),(1739,77077544224957611994587298),(1741,77380144799411771564171424),(1742,1720444884026662999),(1743,8855198339041673674776),(1744,93091199117336788429078534),(1745,169328482099220),(1746,2150158270771006118241827769647145),(1747,193520556646417),(1749,1950088878576885785),(1750,1080933737074188343),(1751,436896998114123807),(1752,77380144799411771899830473),(1753,10846928735012546469897),(1755,71637414930178279128506534),(1756,98966516703367),(1757,12618036865013211799574),(1759,1396163716931960851),(1760,70125999545369695016329352),(1761,1441321209106374676),(1762,77379554463065167384281233),(1764,1148541614467629206),(1765,118761685901462),(1766,4685909895567288754198),(1767,13208332675371313324073),(1768,4501446951832146821140),(1769,77380144799411770892746909),(1771,1720444884026613847),(1772,30239925461014),(1773,13245091046183726817305),(1774,30240126787606),(1775,69823436013043914066174105),(1776,1261055726500126728),(1777,1116979029519540358),(1778,252559716987521837668862312452),(1779,77379554481080116186833097),(1780,1720444884832075831),(1781,72846340749786860317974664),(1782,9445746396616225063007),(1783,14906410421716353761321),(1784,633902378322638640888633811095),(1785,122060287959175),(1786,262470492037476332792856092678),(1787,65288783422205408773849233),(1788,15385134050509878386741),(1790,968373436022988947),(1791,77380661308244735987212496),(1792,9408961000904760098868),(1793,77380661308242536427020448),(1797,175925551816745),(1798,999917878961954963),(1799,175930383654953),(1800,824258248752439446),(1801,28790259732),(1802,119687567288493311217205314),(1803,1860040527677186103),(1804,756674562762661928),(1806,1603318854296428585),(1807,1333094629981364232),(1808,77078208514932941027475639),(1809,968375087236694169),(1810,7969822190145161552008),(1811,11437445230550093045801),(1812,1720444884228038718),(1813,1783483730783207455),(1814,123709488226505),(1815,56630687899689),(1816,25502253107),(1817,69521425955105635424600263),(1818,77380144799411770624311449),(1822,16321605477540953281576964),(1823,65289927187904618030112904),(1824,4381493223491685054086858595696774),(1826,981897982156111924),(1827,896320791733518471),(1828,1603338097092108329),(1829,9187491977934352736390),(1830,8523276336),(1832,981897982156128310),(1833,3416177),(1834,229255422992452),(1835,195720318345289),(1836,77380144848943670346965168),(1837,23689633797),(1839,7932987261437885997188),(1840,195719982514212),(1841,11438125309280345579573),(1842,1080962876816883733),(1843,98966516727829),(1844,1783634366761910316),(1845,65288783422205408773832849),(1846,8301845569623447470096),(1847,77380144848953015792959657),(1848,1783634381123698734),(1849,72845197002109745213046920),(1850,2150158271677774314972788484874287),(1851,1261055726500126740),(1852,8264848494286016135264),(1853,67103352950414751847989380),(1856,1153061707239252167),(1857,9445881510102470025350),(1858,810731501649297431),(1859,9408961006403728113817),(1860,169328347856941),(1861,1013398437112283152),(1862,9408843898519966613556),(1863,1720467425155801128),(1864,1842008533156143110),(1865,34088417640489),(1866,34088551882793),(1867,27985068109),(1868,69822679785513),(1869,262463237744585288282276012038),(1878,75264155630653002701127814),(1880,1873537581858717704),(1881,136349912072213),(1884,9445854485755054194857),(1885,75263934134592488791523476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139c54c89b310bd 0x13245ae44e7927a 0x1b245578797106a 0x288c436831309ce) (w 0x344c40a883d0fe6 0x128c09d80bf0c6a 0xf7c51144e783ee 0x275a1efc13b05da)) (q (w 0x1e5c3f9885f051a 0x2ee428a8195091a 0x7dc25183df0bfa 0x5520fbc4e710d2) (w 0x7dc0fa43df81de 0x128c09d84e710d2 0x217404389be83eb 0x353c722885f0ee2))) (q (q (w 0x132427784f309ea 0xa245c7858d0c4a 0x218c29580050afe 0x16c4cc885c83ef) (w 0x2ccc3a082011b9e 0x217c7418b810d7e 0x366a273c863039a 0x8dc5ec838b0292)) (q (w 0x8de31884a309e6 0x175413ac2750151 0x1e5c22b807f1ab6 0x8dc2738277050e) (w 0x7dc434879b0fe6 0x17f41768a23039a 0x14251813b0c62 0x9d20fbc1f510c6)))) (q (q (q (w 0x1fc6ad85d50826 0xa1c3cb8457106a 0x306a11bc00504ee 0x53401c44139b1e) (w 0xfa41f683f10a52 0x23cc56085cd037e 0x1e5c5d7885c829b 0x14a20dfc45708a2)) (q (w 0x17340a683ed02a2 0x128c11b81bf11e6 0xc54209858d05e6 0x17fc176813b1446) (w 0x7d443181f710da 0xc54209888b0c6a 0x218c09d82ed1446 0x7dc43685ff03ea))) (q (q (w 0x215c5f18908829b 0x2f5c0e181cd0512 0x17f431a8869078e 0x6a455e41518946) (w 0x20f40428c030436 0xf1c5eb81c302a2 0x18d4434888b0afe 0x7dc436814d0bfa)) (q (w 0x5360fa88630946 0xbc06141518be6 0x65403f845702ba 0x2fc41e82870f2e) (w 0x395a017c2770946 0x30e30887750e66 0xa2441e855f10c6 0x53401788690afe))))) (q (q (q (q (w 0x33c57c8a7e805f 0x1e5c25887be837f 0xbc251815d00fe 0x15fc0df885d02a2) (w 0x1e5c5b787be805f 0x21742bf802f032a 0x6fe244885e805f 0x128c3128e2f1a82)) (q (w 0x18d442e814d000a 0x344c43180bf107a 0x7de18d8cc283eb 0x38bc42f42378fe6) (w 0x21b40fa84f30827 0x344c41e8863046e 0x21740178869017e 0x353447c402f82a2))) (q (q (w 0x301c41e41518bfe 0x158c434856903eb 0xe62017c14d005e 0x1dd439985330bbe) (w 0x2e4a0a6c5ff170a 0x1b4373885715ba 0x158c431884310ba 0x2fc41e802f0aae)) (q (w 0x73440f86c888af 0x205418988630662 0xa1c22b85fd1446 0x20f429481950f2e) (w 0x128c09d80bf0896 0x339c66844b18c62 0x21a23b8c57f09cf 0x217c258881f980e)))) (q (q (q (w 0x217c641883d10da 0x295413b84568963 0x217222bc631103e 0x155c2b188631c5e) (w 0x2ec029838c9117 0x2174476855d0766 0x1e5c44588691256 0x14e42f84a308ae)) (q (w 0x21742e688151201 0x4643b8870b10d2 0x14c2fe8a230626 0x217c31884a30276) (w 0x2ee01f883c80a7 0xf9c1f783ed00a6 0x217c25884050a22 0x13cc27a87f31c8a))) (q (q (w 0x1324432886d09de 0x353454c4053846e 0xa1c4eb43ef8bfe 0x12c66898b9288af) (w 0x3012288c1490919 0x222e3cb870b851a 0x157457c48ed832a 0x14cc31484071a0a)) (q (w 0x21b42ec89030c4a 0x16fc5e48bc70ea6 0x105c434857f051a 0x165425185fd0f2e) (w 0x16fe029886911da 0x18944958547037d 0x110425185fd1a0e 0x16542df845310ba)))))) (q (q (q (q (q (w 0x6fe029886911da 0x218c2af82891079 0x6fc4368bc91a8e 0x17f44768595082e) (w 0x21a42bf80530946 0xa241898bf4837f 0x1fcc0df82ed1446 0x1d7a0dfc8690276)) (q (w 0x12346f98547824a 0x14c01784a30b7f 0x24e468988630826 0x2fc41e85af0a02) (w 0x7345684413837e 0x31a431288630b1a 0xc4c05f883d00a6 0x288c0df87f30232))) (q (q (w 0x21b2476c13b0826 0xa1c3f988ed13ae 0x128c02988350f2e 0x23b60df80bf107a) (w 0x70c43185570a9d 0xa1c03683d90b9e 0xfb447945cf907a 0x158c228851f0b9a)) (q (w 0x185c2c685cf10ba 0x17fc19c86c9127a 0x50a2e6c83d050e 0xe2a288c4a30a22) (w 0x12246348df30f36 0x21b428885cf8be6 0xc4c476885f0b9a 0x1fcc3cb84131446)))) (q (q (q (w 0x4ec0df80bf106a 0x151a0dfc0530946 0x35345fe44138252 0x16fc42f85ff0636) (w 0x18d4434863110da 0x128c0178053037e 0x315c284402f8fe6 0x6fe139823a80a7)) (q (w 0x29c2288c5e31571 0x150a2a3c6c30e7e 0x39122dfc52b1bb6 0x2e922e6c43f0896) (w 0x17ce291852909da 0x12f46e284bf1c89 0x303a2f9c1930be6 0x1f5c733860f159e))) (q (q (w 0x2be419687970be6 0xe3c01787b90afe 0x1f5e27985ce8e7f 0x1f5c11bc23710d9) (w 0x1f5e1c7873f10d2 0x217a476c815103d 0x157c01f85fd0fae 0x18c443288ed107a)) (q (w 0xddc1bd8d0691db 0x124c31884f30912 0x127c2d78ae49213 0x24e642e837b0aba) (w 0x175c2ea8255037d 0xe444a841bf85f6 0x1dbc3ba89e70e66 0x340c37f42558a56))))) (q (q (q (q (w 0x1cc40e18bcc8723 0x175c2c6857d1b6e 0x140a4ccc52b0baa 0xaac0e249b394ca) (w 0x275e40a8b64838b 0x217c22f8e67167d 0x151c3c14a178f72 0x22b22a3c6170f12)) (q (w 0x177c505478392de 0x2be42bf8ab9170a 0x15742fe4a0b871e 0x3a342464a55893e) (w 0x29c67198d3894cb 0x190a13ac41504e9 0x2b2a20ac06700be 0x2a043f94a7f8936))) (q (q (w 0x15fc5e34abd882e 0x2e944348797051a 0x2b462ff84170b9a 0x2b4425e8e670d61) (w 0x1ac643585ff005e 0x399c07d892d0c19 0xbc3dc84bd091a 0x100c244492d8bfe)) (q (w 0x1ac442f892d1c8a 0x145c43583e3080a 0x41c1e4860c8d63 0x218401787b90fe6) (w 0x27843bc86ff1222 0x1e5a1e4c45f08da 0x50c22988691246 0x21b431483090a36)))) (q (q (q (w 0x21ac28c84050d62 0x21a42bf860e8a37 0x146c421881515f2 0x11b44f087790792) (w 0xbc25e8e6708be 0x21ac43086b110da 0xc246c387008793 0x18ac434879710ba)) (q (w 0x39142e68ba50872 0x1ee428c83e30792 0x2184358886d005e 0x100c48743c990d6) (w 0xe3c47687b48a33 0x173428d885c8b9b 0x14647228df31a72 0x1ac443683c910be))) (q (q (w 0xf8c20288610a2e 0x34c39043c990d6 0x105c1bd88630a1a 0x1014312858d0792) (w 0x1ed2069cd3906c2 0x34e40698459199a 0x14041f184051be6 0x34e43583cb0792)) (q (w 0x2da407d8e411d09 0x11741d289050986 0x105c409881508b2 0xf24280886b07c6) (w 0x9f435343a586c2 0xefc19c8c61191e 0x9f6369891b18e2 0x2a2c396872309a2))))))) (q (q (q (q (q (q (w 0x1e5c22ec45f0a1a 0xe94683838708aa 0x105c432885906c2 0xc2425683cb0792) (w 0x34c42f84050c52 0x217471780ba870f 0x341c22e879708aa 0x105c432885910c6)) (q (w 0xc2425683cb0792 0x1ee205dc4050c52 0x215c138810d05e6 0x15744828553059e) (w 0x205422c8b6904e3 0x14041f184170176 0x101431483cb0792 0x34c42f886b070e))) (q (q (w 0xb2c1a587108177 0xb3c0f48857050a 0x157413885530386 0xf8c40a8459120a) (w 0xc2443583c90a02 0x9f439141e988be 0x11543cb850d0e5a 0x218c4218d0706da)) (q (w 0x219442c80bb03d2 0x12b41e583c9082e 0x18a431282730612 0xe1c069885f080a) (w 0x11642ae8d068177 0x17f2069c6250b82 0x14041e580d30176 0x10141f1886b0792)))) (q (q (q (w 0x34e641883c8177 0x127422c885f13ae 0x21ac1f189a5094a 0x1fca0f4c3c90a02) (w 0x2c2a138c45f181a 0x9c442f849915f2 0x7a43dc850d0e46 0x21ac1e484170176)) (q (w 0x257c28440bb8796 0x1fca0f4c4db0636 0x17fc1e4841714f6 0xf8c26080bb10da) (w 0x365a05dc3c90a02 0x25f4286427d8496 0x31f41ab89ce850b 0x1b2c4f389030a7e))) (q (q (w 0x20f21b6c52b0d92 0xce413b8289043a 0x70c2c6862d0612 0x21a21c3c5430a7e) (w 0x7a4436862f1426 0x2ec3f98aa110d6 0x37da05dc4170792 0x24f449241e9832a)) (q (w 0x15221d2c58f13ce 0x31cc69643c98ace 0x1166553848a880b 0x186222ecc870769) (w 0x1041ba446788ce 0x140a020c395073e 0x310a1bac4d70832 0x2ec29144c38102))))) (q (q (q (q (w 0x2e5423544d78a4e 0x4b416e451781ba 0x15fc72a87528a33 0x133c4d7451b8f7e) (w 0x15261e389508a7f 0x39122e0c4db1b99 0x21f22e6c4ed09e2 0x14dc57b843b1a36)) (q (w 0x240c372872d18fa 0x14ac33986770cf6 0x14860c985208877 0x16aa29bc4191a69) (w 0x1584679427384e6 0x1be22d5c09106f6 0xa3421983710daa 0x26b4544804707ea))) (q (q (w 0x163c1e385410a92 0xdc62bf85ff0a56 0x126c414837b08b9 0xbec12682688867) (w 0x117629d857284d3 0x152604582f31bd5 0x3ab40028079085d 0x157c252849d0bce)) (q (w 0x3f40818642885f 0x15ce19786fa81fb 0x79a089c1131065 0x19d4527460f825e) (w 0x26ac0718b028c57 0x217c4d587de8c5b 0x22f422f85248ceb 0x2f40cc45258fce)))) (q (q (q (w 0x1ac60c98a1c8cef 0xd4464781b71031 0x281c55246d59236 0x11ca37cc9b1025a) (w 0x9fc2c945178a2e 0x32b423746fb9ce2 0x26612480988e03 0x379a124c12b0a15)) (q (w 0x4ac6a9450b8926 0x20ce24c898a8e23 0x10422a4c5650a91 0x9a40df44118702) (w 0xde61e08378837f 0x195240cc3511031 0x88c73a4655850e 0xb966e582e48447))) (q (q (w 0xa0a11cc06f0471 0x53c08f42238446 0xa0e31885ce823f 0x173e04884a1076d) (w 0x3a3a43ec6331a31 0x31741df48ed927a 0x27d447949058202 0x24b60058572924b)) (q (w 0x1d3c1df84dd08cd 0x359c38e44678c0a 0x42474844dd8692 0x1f2a302c147028a) (w 0x19c02f864d1d22 0x16a40c140678c0a 0x1eca0c1c22d0466 0x5ba006c00d025a)))))) (q (q (q (q (q (w 0xbac258416f897a 0xc5456d8de88467 0xc6c653880c8963 0x18c424a89ee8b53) (w 0x12544cf84c48c0b 0x148c1f185268f67 0x7ae22f81ea87c7 0x39aa3e5cc2b0719)) (q (w 0x16346f4495f832a 0x240c68449a58a9e 0x27be2ef8d58935b 0x33ea1efc08707bd) (w 0x1a7a4fac3b107ce 0x2cea34fc45f164e 0x20ac4e887090bc2 0x1af2415c0df035a))) (q (q (w 0x13ec55349f993f2 0x1b0c36981f2940f 0x6ee04481ba83e7 0x29ee0f0820d1ad1) (w 0x1c22544c09f1ce5 0x33d2545c101195e 0x167c6bd4aa18712 0x1345a0887095a3)) (q (w 0xb7413681ed16ce 0x2b7625282eb16aa 0x39a581c5590719 0x31fa073c0f301d6) (w 0x33e410f85c78b8e 0x1742593c5670ba2 0x2c9e2b38b2706f6 0x11b42308463067d)))) (q (q (q (w 0x126c437433f88e6 0x4945ec44638252 0xe4c4ef486f892e 0xd946ed895093bf) (w 0x34943fe45978b2e 0x217c2f388be9677 0x17463c82ae96bb 0x40606e8e910202)) (q (w 0x4042368a8b167d 0x328c19c825f04c6 0x117c1df86ab135e 0x32da080c4cb09a2) (w 0x97e42f845f136e 0x23bc43189851c01 0x1d5c25986ef10d6 0x1c8439381671222))) (q (q (w 0x21b418b82650e46 0x385470783390a0e 0x190c3528ca30cfa 0x19ec64782af034e) (w 0x97c42c88650da6 0x11b406e80d101b2 0x59e42f8c6108be 0xce44d782651309)) (q (w 0x33343688869191e 0x328c15788630cf2 0xefc355864318d6 0x132c70a886b10da) (w 0x141c26484d309a2 0x59c38a872d0eb6 0x97c42c886518c2 0x117c23680dd01a2))))) (q (q (q (q (w 0x2f74283416790be 0x1de433d897d055e 0x34406e81670ef6 0x117c42c886508da) (w 0x5020b3c25f10be 0x132c23b83bf1d22 0x141c630810109a2 0x1c8c3bc8c8f055e)) (q (w 0x25bc4f086d30cf6 0x219412f81670e12 0x215a080c85f10b2 0xc2c0b3c62f1452) (w 0x1b4c642833510da 0x97e4358c610ef6 0x98e14085871611 0x383c188816710d9))) (q (q (w 0x59e13c886b0672 0x31dc748805d038d 0x25f4283850d07ee 0x1b444b786970cc6) (w 0x9e40b386cb0d9a 0x98c42c88650d4e 0x1264434856304be 0x17642e810110d6)) (q (w 0x59e12b83f10b15 0x71e722838b1535 0x95e279849318cd 0x38aa132c37f19e1) (w 0x15c2b942af989a 0xc460ad8bad1c4a 0x126424f810110c1 0x2be45c4437f90ba)))) (q (q (q (w 0x14ac4f5885f06ce 0x37457443f1871e 0x1a7c2c385bf01a2 0x2054431884307e2) (w 0x216443289eb10be 0x21a41c78af900de 0x1c6442f43f1980e 0x20542fe8863092a)) (q (w 0x7c41f8885705ea 0x21a443586350276 0xd842df43f1980e 0x13cc24a8af90912) (w 0x215c0e6871910be 0x12ba236c86b071e 0x11b44f5885f1b0e 0x184c1f8855710c6))) (q (q (w 0x21a4435806f10b2 0x210c4c043f1980e 0xfc4436806f071e 0x25bc28b446d8a76) (w 0x161437081cf08ef 0x1bc5c48af70b7e 0x10dc0eb41cf8a56 0x1fcc31582871946)) (q (w 0x123c2e680fb07aa 0x165c0e7836103aa 0x11b442f849515f2 0x1404037838f10ca) (w 0xfc44368c0710d6 0x12543eb8bba839f 0x22b46d241d78c6a 0x25bc35c88d1086f)))))))) (q (q (q (q (q (q (q (w 0x1bc3c487810d3a 0x2a3434d88d088db 0x375c7488319135e 0x70c23684670c2e) (w 0x1bc2a685530b1a 0x21941b483610bfe 0xc664318c0710b2 0x2412236c5850731)) (q (w 0x22b4597847d01ba 0x1b7c4b7891b1222 0x216418c8af70dc2 0x117c236838f15f2) (w 0x244c23c43198bfe 0xc641b184e315ee 0x2be40eb885f08be 0x21b40e788630aae))) (q (q (w 0x301c434886b07e2 0xaac67141cf871e 0xc6664181f48557 0x17fc1b1cbef0fe5) (w 0x84473743f190da 0x17fc22f8362895f 0xbc3dc881510da 0x37821b1c31910d2)) (q (w 0x117c3f98107166a 0x20f401787b900de 0xd8c1c788431906 0xf9c25e801086c7) (w 0x27d44808a17071a 0x39b2271c51f0c4a 0x12fc33d852915ea 0x2b1423d8e450e2a)))) (q (q (q (w 0x41c27184c909de 0x11d440a879b0fe6 0x20f43dc837f08a2 0xbc641845f0c6a) (w 0x217418c88690ac6 0x1ee422f83f106c6 0x10344794319805e 0x12542b2848906c7)) (q (w 0x2c5c32a437f8c6a 0x217c24a802f0f72 0x21b21f8c31b0632 0xdfc41e83f11936) (w 0x12f43cb87f31c8a 0x18d42e6851f0be6 0xdfe18c885f092a 0x173428f83cb0989))) (q (q (w 0xc6442f84950c6a 0x75c0e343f186fe 0x125472283c310ba 0x8da0e3c31910be) (w 0x268c2b182f51be2 0xc6442f802f038e 0xa7473742378c6a 0xa0c58081970b16)) (q (w 0x215c5a8886d0c52 0xfc411b8b2505d2 0x135c28f837f0f66 0x217c24a802f0b9a) (w 0x1af211bc6350632 0xdfe1f383ed095e 0x1fcc18d8adb1531 0x147c26484f310da))))) (q (q (q (q (w 0x8dc31a849506fe 0x2c9417488570aca 0x21721e1c31910be 0x125459283c30fae) (w 0xf0e31a831910be 0x73c47b89971911 0x13cc43687f30636 0x21740eb856f0992)) (q (w 0x217c24a802f0f72 0x20f411b83c10632 0x16a43f941cf8786 0x65a0ebc5ff0992) (w 0x383425f875f19d6 0x21b40eb84d70a3e 0x158c17a89eb12b6 0x8dc1e181cf1346))) (q (q (w 0xc6442f8495005e 0x10fc0e341cf8c6a 0x71e0e784510896 0xc6442f84950e7d) (w 0x1dc20e7c1c710d2 0x292c42b8313020a 0xbc3dc81cf10ba 0x21a418c885f092a)) (q (w 0x21a40fa87f3038e 0x69c352402f838e 0x282c5678c5e839f 0x71c434885d0bfe) (w 0x75e017863110da 0x391426483d506e1 0x15ec1b08a9b03aa 0x21b424a85011c5a)))) (q (q (q (w 0x21a41c7893910c6 0x18c418c885f038e 0x36aa017c1d7005e 0x141c48f872d0bba) (w 0x74c6058cba838f 0x6dc43183610a56 0x1a143218975076e 0x34432d86ef011e)) (q (w 0x1364267879701ba 0x71c6bf8c3313d2 0x15a40f8885910ca 0xbc43083d50afe) (w 0x7bc10e41d58626 0xd6c0e0824b0452 0xedc1dc816b06fa 0x15a404882f312ea))) (q (q (w 0x7be0448ce883af 0x75c3dc81d50fe5 0x112444541d58582 0x1cf41c341d583aa) (w 0x5ac0d48c0b0d96 0x15ec436852b0bde 0x21b47468d0710c6 0xddc1bd88630af6)) (q (w 0x16bc2b482c106c2 0x1cda0ebc08903aa 0xbc4308c7d050a 0x34e400542378afe) (w 0x218c6bd8ae50b4e 0xedc1a58417046e 0x218404481d7076a 0x7542d78569005e)))))) (q (q (q (q (q (w 0x1224746822a83af 0x16bc2b4837b0822 0x3a340a8886c8457 0x60453a41518992) (w 0xaac1af836d0772 0x3ec25d80bb13d2 0x5c256848d0196 0x12241b0837d154e)) (q (w 0xc4c115886302a2 0x15fc0ea81d70fe6 0x5462b488591026 0x2ec2eb82110771) (w 0xd7c58084bb0b16 0x3a3453286290196 0x2ee2b4862f0b66 0xc5407d85c10fe5))) (q (q (w 0x29e20eac02f10c2 0x75424681d78992 0x2ec43685ff062a 0xbc4308813154e) (w 0x1d7c0a888690582 0x75427e40bb86fa 0x8ae05d802f10da 0x634067815f0199)) (q (w 0xc4c0828c330d06 0x121c5a187f30e5a 0x57e01788610992 0x66c2eb816713c5) (w 0x24841dc808f0422 0x6fc3f98c3314de 0x18a406480cb0612 0xacc3dc815f091a)))) (q (q (q (w 0x111c115862f0b66 0x204c1be875f0176 0x5444348569005e 0x84422383e08177) (w 0x16cc2448cf31d1a 0x23f2064c5690c5e 0x21b40afc5ff15e2 0xbc43080bb0192)) (q (w 0x33e205dc15110d2 0x3260178861157a 0x218418a85ff03ad 0x105c1e4418d805e) (w 0x5ac3f980371502 0xbc43082c105e6 0x21a404480c906f6 0x4c405d856902a2))) (q (q (w 0x1400382c1091a 0x7ba064c0bb031a 0x29920c6c00b0646 0x30f40c683c50262) (w 0x324436862f0566 0x21a405d8007000a 0x2ee160856902a2 0x2182064c4db14f1)) (q (w 0x35c20a8c02f02be 0x20542d982f30262 0xbc677886082bf 0xb040af8869031b) (w 0x1400380bb10ba 0x1fca0a8c15110da 0x21b40afc5ff16e6 0xbc43085fd0c5e))))) (q (q (q (q (w 0x33bc434856505d2 0x54442b802f10c2 0x172c10f419b90ba 0xed474680370c72) (w 0xbc67c89bf0912 0x21820dfc0890ad2 0x16f20afc02f02be 0x60c148821d0376)) (q (w 0x2c343cb8ceb1d1a 0x21b42d988690afe 0x25e40df837702be 0x204c2b480891496) (w 0x215c174802f10c2 0x21b20a8c19b02a2 0x132418486231282 0x1d7c0968e0d16aa))) (q (q (w 0x2ec42b8a4b12b6 0x102c37c40bb82a2 0x26c43af8aa51c1a 0x60e05d815105d2) (w 0x66e3a4877d1625 0x20543178c9b0add 0x215c24681d510da 0x21740cd88690306)) (q (w 0x6ee01788610176 0x1c8c34486d30da9 0x141c0d380dd0e5a 0x1ee401d83131866) (w 0x2054179838b0fe6 0x215c0f888590b66 0x21740cd88690306 0x132401788610176)))) (q (q (q (w 0x23f20d3c1bb0816 0x21840d3886d0bfe 0x13240c18857005e 0x17c400e41a78376) (w 0x161c43186d313ce 0x205439687210e4a 0x21b428381c70626 0x104c0ea87b90fe6)) (q (w 0x13240d3848f01f6 0x215c0cd88690376 0x54405d885d0306 0xbc430885910ca) (w 0xbc55488608177 0x54626487f30626 0x1ee401789fb10c1 0x215c5118b908307))) (q (q (w 0x301c434881502a2 0x60c05d883d0276 0x39020a8c0bb107a 0x21b20c1c37d011a) (w 0x342a0a8c15102be 0xdec431852b039a 0x1fcc189848906c2 0x123407d812b10ae)) (q (w 0x69e0a880bb107a 0x1d0c638897d0869 0x6ee3a28aff0e7a 0x3440dd8ae917d5) (w 0x21644328c1101ba 0x16bc02e86fd04c6 0x123407d802f10c2 0xe3c0a8883d04be))))))) (q (q (q (q (q (q (w 0xd2c0d387b90176 0x207c1bd886306c2 0x54424480bb107a 0x2ec40f883c81a3) (w 0x1cb407d8afe8377 0x11542868797091a 0x54441e83b9082e 0x218405d81bb01a2)) (q (w 0x3460d387b9005e 0x1954436830919a5 0x1cb428384351466 0x19e433d8c710da2) (w 0x216443281450ce6 0x16bc02e86fd04c6 0x2c5c1c7802f10c2 0x6ec12f80d100b6))) (q (q (w 0x1ee405d8151107a 0x158c40f405d834e 0x17605d883d00ba 0x4ac42b8cff0fe5) (w 0x27143f940d181f6 0x7e421285ea834f 0x206437287411572 0xb2c35d86bf12de)) (q (w 0x643f981cd0626 0x4ac20980d110ae 0x346295886501f6 0x13020ddc1510919) (w 0x21b20dfc3c10796 0x21a44318ccd16ea 0x1fcc57c8c0701a2 0x2ec41e87b90376)))) (q (q (q (w 0x218402e885d02a2 0x17442e81a7005e 0x216443280bb107a 0x40402ec02f10c2) (w 0x217a05dc02f10c2 0x20f401fc05d007e 0x70205dc8650176 0x87410d824b0066)) (q (w 0x3462b48b41016a 0x218201fc865007d 0x217c22f802f15da 0x30a4598410180ba) (w 0x288c743886d09a6 0x20f460388690202 0x217c0178861007e 0x40605d87b900ba))) (q (q (w 0x217c2d989d71079 0xfc0fa415180ba 0x57c436815110d2 0x40442e80bb1446) (w 0x17442f845f15da 0x1cb201fc02f10c2 0x207a02ec50d1232 0x127442f885d13ae)) (q (w 0x57c43680d3007e 0x2ee01f849d10be 0x1c842ab893d06a5 0x21843a4850710d2) (w 0x1c8c41d40d3805e 0x218457880d28203 0x34e42e886d005e 0x34c40a8cef10d1))))) (q (q (q (q (w 0x34e017886110ba 0x1e5a080cc710201 0x15f4645850d1442 0x25bc1cc86e50e46) (w 0x180445684610e0a 0x17e42fd802f10c2 0xd945884151807e 0xdac61341bb8832)) (q (w 0x314457b8c13018a 0x1bc4e282c100ca 0x20f417a867b0dca 0x22b40a887090e0a) (w 0x21843dc885910ca 0x277c6094065805e 0x141a0a8c36b1d22 0x2bdc27586e50e4e))) (q (q (w 0x215c174883d138a 0x1c6c0a8843b00ce 0x6ec03283bf0d46 0x6344348af90202) (w 0x1ee442c886508ea 0x217401788610176 0xfc25380d310c6 0x11da032c02f0176)) (q (w 0x1434374872300be 0x159414e899880cf 0x5440d3883c82a3 0x19c20b842d0f2e) (w 0x2be4080862f0376 0x21b4032818d10d2 0x1ee442c886502be 0x217401788610176)))) (q (q (q (w 0x1ee2032c0d310c6 0xbc43084a504e2 0xfc032849910be 0xfe2798a3e805f) (w 0x3a42032c2790d41 0x10540a381450206 0x14dc61783bf0dde 0x3192033cc1d1076)) (q (w 0xf2c68340bb87ae 0xbe017886a81a7 0x2a9a0a8c40f0f4d 0x57e207815107a6) (w 0xba0c6c4f51745 0x7563b381a78bce 0x30ec0ebc57f1461 0x7d62ff8cd083df))) (q (q (w 0x305a115c96f08e1 0xc4c55b423781fe 0x9c6575802e84bf 0x7ce32c81f314d1) (w 0x299a0e2c2ad0389 0x1c8c4b78a950bb6 0x13dc06942858a1a 0x315452b88f88523)) (q (w 0xc6627b848c855b 0x2e42191ccc518ed 0x2e5c5dc85731052 0xd4e095849b08c6) (w 0x13602c804d0765 0xdb6097812d0ae5 0x162a1b8c4f31325 0xdec67c437787da)))))) (q (q (q (q (q (w 0x131428543878ab2 0x1c3a1ccc3c10796 0x128404386bd1606 0xd6e1ad83c1000a) (w 0xf0e29384b50a51 0x4b472f83490761 0x2b1c19943b1825e 0xf4e1388cbc8793)) (q (w 0xf862528aeb0f75 0x23041f3cb750ff9 0xfc632e850687db 0x1faa207c2d3091d) (w 0x103472544139ac6 0x11de4a187fe8877 0x22d222bc4570f15 0x9f43ce447b88ee))) (q (q (w 0x83420683a71142 0x157c08989770a9e 0x9ca089c1e105d2 0x44c20689690c42) (w 0x157c16c89770a9e 0x17f2089c1e105d2 0x2c1413984850c42 0x25dc2a789f7081a)) (q (w 0x784174855f05b2 0x2b3c1e841138226 0x21cc6918d93041b 0x9ce2bf8499093a) (w 0x117c4f683e110e5 0x179c017827310ea 0x21d2139c11310fe 0x2c84244427d8006)))) (q (q (q (w 0x2bac3dd82b31af6 0x157c2f3837b005e 0xf46089887704e6 0x2a5425c881b0f1d) (w 0x26344be80d102ba 0x1eec3ba87790122 0x179c0178aeb0c22 0xf4a068c45f0afe)) (q (w 0x21d406883d385de 0x21dc139887f07a2 0x66c43a40d18226 0x21ec06888730006) (w 0x44c43b827310fe 0x348c56f846e81a3 0x42e0858da087a3 0x9f21f0c2ef04e1))) (q (q (w 0xf8412e8ae506f6 0x344139887b0abe 0x2fdc3fa43e18226 0x21d462f876f127a) (w 0x974572888306f6 0x21fc2af83e1197a 0x976068811304e6 0xf444af80cf1731)) (q (w 0x14cc3df85df0f32 0x1ddc4c687330eae 0x220c56f8c5f0eea 0x17f42f386310afe) (w 0x9741e988730abe 0x44c43f827301a2 0x44e226852881a3 0x20fa12ec2b105e9))))) (q (q (q (q (w 0x9ce43f80d103aa 0x27845db8779160d 0xc240fa43d18e0a 0x4ac5ec82db10aa) (w 0x7d613982eb01a2 0xf4e62f88ed0edd 0x21141a883d103d5 0xf4c42a863114aa)) (q (w 0x15fc06881f5108e 0x7d63b3827305d6 0x21143ca83510dc5 0x270402d8bad00fe) (w 0x1f540c88ebb02ba 0xbac0fa80cf01c6 0x9cc06887670f6e 0x181c54b41f5834e))) (q (q (w 0xf4e0ea87b687a3 0x7d606881f50946 0xf862f185db07d5 0x2b921f5ce31056d) (w 0x7d2206c37b1212 0x303a0fac1a715d6 0x2d8a106c57f041a 0x239c18d84858ec2)) (q (w 0xbac4288707094f 0x12b430284a6895b 0x387a253c851100e 0x1fc3d482871aa2) (w 0x574091805b0ae6 0x33c0c88ebb1aea 0x117c39a87010fce 0xbac25184a7117a)))) (q (q (q (w 0x22bc41583510f9a 0x129e428802f035a 0x239c256c943100d 0x12be1758a550c62) (w 0x39940cfc19f0579 0xbc0d6845f095e 0x12bc20688bc895f 0x2144253855d093e)) (q (w 0x129e4068806881b 0x179c20644af8d96 0x7d613980d103ea 0x135428387ef0e45) (w 0x232425ac807081b 0x7d42f3802f10a2 0x34c435a44bb81a2 0x1acc5db8b9c8983))) (q (q (w 0x55a26bc6b513c2 0x1ea43f384e3831e 0x1e1c497862d019e 0x6b43b9849d0256) (w 0x232425d88bd10a2 0x9cc0fa85e7005e 0x1c443b944eb81a2 0xbc27588af06f6)) (q (w 0x12ec45e82730bce 0xbac3b9802e8977 0x12ee13985e70976 0x157424c837b15c9) (w 0x13d641587dc89d7 0x13aa27ecaeb034d 0x35ec24485fd0c3e 0x13ae2ae849906f6))))))))) (q (q (q (q (q (q (q (q (w 0x4ac419819b1089 0x34427e87b7093a 0x12ea139c4bb04e6 0x22ca139c27303aa) (w 0xbf4138450b8336 0xcba17ec47504e3 0x5746ba812300fe 0x1d9c25d407f82ae)) (q (w 0x27442ef87008a67 0x16f640c89888b2f 0x211c2bf891d0fe1 0x9cc25d80d10a66) (w 0x7544244273834e 0x9cc0fa80d10976 0x5ce0b9817c81a3 0x33dc22a8cf90eb1))) (q (q (w 0x270c3658a2b0f46 0xdec24c8aa5057a 0x155c41580df114e 0xd44242417d835a) (w 0x20cc5aa88a70612 0xbac24e812b0bfa 0x5f62ab817d0f8a 0x21da0fac6cb131d)) (q (w 0x23320bec0d102fa 0x34440a827388ee 0x7d20bec17d116a 0x229a0fac7c510ce) (w 0x78441881f51972 0x233423d8815119a 0x21dc0be8849102a 0x23ca0bec1a701a2)))) (q (q (q (w 0x7d672583c1087e 0x2eec31a85570a9a 0x13d43d7447781a2 0x1254099447b97fe) (w 0x140038d131776 0x20ac3e144bb81a2 0x10ec0fa44f5914a 0xbac50c41f58c6a)) (q (w 0x374c005443b8976 0x51433645339756 0x2084369867b0676 0x350c299819314ba) (w 0x10ec24a85530822 0x3442ab863501f6 0x104625d82d305d6 0x114424f83870265))) (q (q (w 0x14ce00280070877 0x153625f84bd0015 0xbac06885330821 0x17fc23d44118976) (w 0x104421d85e7005e 0x1c06884bb05d6 0x27bc53b4411800a 0x2ecc15e8bb70d6a)) (q (w 0x27e221dc1ad01c6 0x10fc2a6447b88a2 0x10ec2ca85230fb2 0x52423d8adf1a86) (w 0x7d42fe8a430296 0x10442f3802f19ea 0x1406885570c6a 0xc6c5e0441183e2))))) (q (q (q (q (w 0xba43db80df0fe2 0x179c01780fb05d6 0x2cf40f544bb8822 0x1edc422884701be) (w 0x2eec4d184950416 0x179c01784bb1a26 0x82e068841101f6 0x82c41f80bf0261)) (q (w 0x1400380d10822 0x82c02280d08417 0x2eec4d18d688823 0x205442a82e903c2) (w 0x82c06884bb8aae 0x20ac3e845bf8822 0x14cc45945c19166 0x205417587d11056))) (q (q (w 0x1702299c5e7005e 0x20542998d131346 0x10442f3802f0b7e 0x39da105c0d10416) (w 0x1f4440580df1412 0x25ac50281ad1182 0xbc10584bb102a 0x2152208c0d10bce)) (q (w 0x104407045338b82 0x7d2208c0d10a76 0xc17a41f580ae 0x224c5e045bf90f6) (w 0x1eec2f38d230fea 0x5f4208861301f6 0x350c21f85948b83 0xd2423d81251542)))) (q (q (q (w 0x52c0a4805500ae 0x170405f84a31a26 0x34431a8557102e 0x298202ac17d0416) (w 0x4cc01787911cce 0xbac31a85e70a3e 0x4ce02b838908a2 0xc6c33d813d0f61)) (q (w 0x182c6688e670ef6 0x2dc0c98d8d0afa 0xd7c1dc805b0126 0x4cc27f83c50786) (w 0x184c07d838908a2 0xba417586350bce 0x1bd2049c5ff00ae 0xdec379874b1056))) (q (q (w 0x15c2d08093025a 0x82c2fa85530a9e 0x155c2f3802f0822 0xb4c17482eb01a2) (w 0x2de22f8b1e8127 0x2fc43f882310ff5 0x2dc096c9a308be 0x13d442340b781f6)) (q (w 0x2c142a981c3016e 0x2eec4d181f5092a 0x179c01780931a26 0x3442ab841100aa) (w 0x20ac3fd405582fa 0x70c09681070127 0x14b429984f51ad2 0x8cc5dd8495102a)))))) (q (q (q (q (q (w 0x179c01789a300aa 0x2de068855702fa 0xd4430b87610f01 0xb6c18480b712aa) (w 0x205429685330bfe 0xbc4d182331776 0x79c23b858d0bce 0x2de0be80d100aa)) (q (w 0x211406f839103d5 0x163405b88470f6e 0x14cc23b83090bfe 0x125429681e705b6) (w 0x8cc5dd88151346 0x5f42f3802f00aa 0x19cc2cc40b781a2 0x37c423884510ce))) (q (q (w 0xbc40a8532825b 0xaf2099c0d10bce 0x4b409981ad104a 0xbc02a823301be) (w 0xba4068817d0bce 0x15f440e412d816e 0x1964365877b0c16 0xba099c5ff1386)) (q (w 0x250c3f8414981be 0x52415e81ad1376 0x18d42ab802f0266 0x19e458c414981a2) (w 0xaf41a586b50772 0x6b406f845f0e02 0x20540a484bb1182 0xbc0968451093e)))) (q (q (q (w 0x3442ab817d0bce 0x1fc2096c0b705d2 0x37c29983270126 0x18144c5848d0992) (w 0x154119812d092a 0x155c0be85e7005e 0x24e05b82e901a2 0x1edc1a88485005d)) (q (w 0x8cc3d8831b05d2 0x3440be85e700aa 0x674233412d816e 0x258c294414994be) (w 0x64c22b414b8786 0x399c3e1814b1a96 0xde409982bd1316 0x4b44aa87c108a2))) (q (q (w 0x1edc0d688150fa2 0xbc02a82330126 0x155c0be86350bce 0x24e05b82e901a2) (w 0x21d405bc9430fe9 0x127c40a88831316 0x5f4068809300aa 0x79e2df8874825b)) (q (w 0x1fd424684c9064d 0xbc69181e7092a 0x34402a80450276 0x42a022c09302fa) (w 0xbc43d809504b6 0x19ec32c893d0bfe 0x7ac38486ff0da6 0x1140708b2510ea))))) (q (q (q (q (w 0xbc691882b107e 0x4b4439813b0a76 0x179c0be80d10126 0x1e045698148808b) (w 0x1c043b0846d0e1a 0x117c2ff81ad06a2 0x112c25f8b1a8217 0x21d44bf899f1ca2)) (q (w 0x2b7c21d810b0fb2 0xbc441812d10e6 0x128c2f3883f102a 0x21ec02287bb017e) (w 0x18d402a8093012a 0x3442d7853b02fa 0x14ec5bb80e0808b 0xbd202ac04501a2))) (q (q (w 0x221c3ce40938bce 0x27dc1bd83a70532 0x10bc2a98a7b1ad2 0x179c17481e10bfa) (w 0x386068855700aa 0x6b46ce86090f01 0x1f44096c7c30217 0x179c0178aeb0f6e)) (q (w 0x35ec2c6881501c2 0x5260688557008a 0x2114459810b1395 0x5f628885b08217) (w 0x24f44c68d9d108e 0x1dec3b787750cb2 0x201446341e7952e 0x1b8426b811d148a)))) (q (q (q (w 0x215458581ad0d2a 0x79c470888f1182 0x42c53080d501ca 0x35a40e1813b029e) (w 0xbc2fe8149094a 0x205407080550bce 0x155c0228d7b0b1a 0x4b43db410b81a2)) (q (w 0xbac57587d105d6 0x1542f3802f0216 0x35ec2c6881501c2 0x42e0688557008a) (w 0xdd44028585086d 0x332c29c898d148a 0x1dd434a872309ae 0x2a5c3f781ad06a2))) (q (q (w 0x2bac0a787b70f82 0x35a40e185330bfe 0x1142fe8499093a 0x155c02a85e7005e) (w 0x15c4068881501c2 0x103a08ec10b08ea 0x2d602a8045016a 0x4b65758b750f61)) (q (w 0x2d42a9837b0a66 0xbc08e82eb0bea 0x205407080550bce 0x42c0688557008a) (w 0xd440d68596816b 0x1140958bf881c3 0x1ff2085c05505d6 0x17fc16c83090192))))))) (q (q (q (q (q (q (w 0xbc2c681e68193 0x3240f085e71af6 0x15417580d10aae 0x42c452810b008a) (w 0x4762f38afa8193 0xba0a4caeb0f61 0x32402285e7025a 0x39471e83428193)) (q (w 0x183453083690ede 0x14ec575814f15c2 0x32426980d10b5e 0x1fec0228b750bfe) (w 0x3260d3804516ea 0x1ff2096c3b11315 0x18343b7893d1b3a 0x4b42c685ff16ea))) (q (q (w 0x1146bd85c3044a 0x15406480b50bda 0x2e1a096c0d10aae 0xe1c67c836116ea) (w 0x170c2f680c9025a 0x3442ab80451af6 0x179c0178aeb016a 0xbc206880a8193)) (q (w 0x14b40158a04825b 0x1714096885503c2 0xbac0858d7b1182 0x1542f384fd0fa2) (w 0x18bc06480450aae 0x245a022c0d1016a 0x32cc46040558e46 0x1ab448a8e62816b)))) (q (q (q (w 0xa942d888548193 0xbc46080c9008a 0x2d605a85e7008a 0x22cc0d684d70b61) (w 0x1b2a064c045054a 0xf2419985d919be 0x223c405857f0626 0xf844f640d1808a)) (q (w 0x12da085c0df0afe 0x79e4e1812d8d96 0x7d6466850b0169 0x14040fa849d1341) (w 0xcc00b41f5816a 0x257c416821f1c4a 0x157c179808b032a 0x79c4864017892a))) (q (q (w 0x233400b87d103cf 0x2d414687ad03ea 0x9dc0648855008a 0x22c610401781a2) (w 0x33c3918da70f5a 0x26ac5308b0b0fd6 0x1f44179849d111e 0xa9445980b515d6)) (q (w 0x3460648855008a 0x37c4868e130d69 0x233405f888f0fa2 0x215400b88e701a2) (w 0x5e0d380450192 0x1e4c2758433164d 0x1f4417980910b56 0x157402282c109fa))))) (q (q (q (q (w 0x2d400b84990bce 0x202c082813c8193 0x243406f86b50cf2 0x377c1db87d100b6) (w 0x3244668b7d188e 0x157402285e7005e 0x2d400b837b0932 0x5c02282c10bca)) (q (w 0x1b446474017816a 0x2d633986791236 0xa064c30b0555 0x1ec2068c81511b2) (w 0x26ca0fac0451266 0x24f44d2420b8c02 0x2a5c50f876f0386 0x70c56642318bfe))) (q (q (w 0x46c012864885a7 0xad415b8e8907ba 0x196453982c91b7e 0xa9416080950d86) (w 0xaec2978b988617 0x1dec3b786590eba 0x344a1a1c0e30c1a 0xdd63e188bd05e6)) (q (w 0x344c3188dad11cd 0x157c02282f3186e 0x1ffa1bac3751962 0x22d440a8017128e) (w 0xdd602283751192 0x37621bcc8c50005 0xda46fa43898232 0x7ec4de84df09ca)))) (q (q (q (w 0xa9416080950cd6 0xda61bc88b483f7 0x18c41bcc231002d 0x114152855f0bfa) (w 0x30dc1c487b08723 0xe262af80450c62 0x5c18a85750005 0x114152845f0712)) (q (w 0x257c3d04389805e 0x194c0e5828d019e 0x128c3188017062a 0x157c3e182f3186e) (w 0xdd41b48389008a 0x22f21b4c5e7005e 0x8c400b881503de 0x179c01782a50abe))) (q (q (w 0x2c343c741ef808a 0x4d42bf87fb02fe 0x36bc4d58a61019e 0x18e4068845f054a) (w 0x179c0178501008a 0x7bc179855f0bfa 0x1b0c11a40d186d2 0x36741b087890aa6)) (q (w 0x34440a801715c2 0x35ec017858d03de 0xda42af80450bce 0x4d662e800281a3) (w 0x1dbc0f7cc8d0005 0x117c02282a5026a 0xa3445e4135834e 0x5c36988150676)))))) (q (q (q (q (q (w 0x1146d38b510e5a 0x152416980168463 0x29a211ac045102a 0x1aec32c82c9171a) (w 0x11a43068b0b0ef6 0x27b453082a50bb6 0x63c0a988bd01f6 0x8c43d0808b046a)) (q (w 0xa9433a8a61019e 0xbcc2af8045005e 0xda409a89cb0bce 0x10c08f40d181a2) (w 0x1f0c0fa8368823f 0x295c49840d181a2 0x123c26480fb0c36 0x287a09ac3150912))) (q (q (w 0x177c6b041f58386 0x1f041a882c30463 0x20543e689090afe 0xa942af837901a2) (w 0x8d602285e7005e 0x1dec361811f1261 0xc545668b75152e 0x15fc40a87cc823f)) (q (w 0x47c00b8a2f0c22 0xbc53082350f8a 0x11406884750bce 0x300211ac045148e) (w 0xac10d82770352 0x7940928573010a 0x34fc30f8489091a 0x1141528017102a)))) (q (q (q (w 0xe1424e82f30bfa 0xe4431c41e58abe 0x184c2af85fd005e 0xa940fa854e8593) (w 0x7d602281e50abe 0x132430d8c4f0f11 0x6a41a48125091a 0x4d42a582170056)) (q (w 0xb240fa858d0b8a 0x17f41c281e5062a 0xa9411a82f3093a 0x157c02285e7005e) (w 0x23e2015c22501a2 0x1aec3c082cd14fa 0x49424640d1864a 0x7960948572826b))) (q (q (w 0x1f1424a8c410f85 0xb0404985fc83eb 0x24e31a8557008a 0x24c0fa8815002d) (w 0x24e3e2802b008a 0x1edc04981d50f99 0x71416540938056 0x7161608095058e)) (q (w 0x7d60228315002d 0x8d625182430b29 0x90e51c8d1f0f7d 0xbc3f88767100d) (w 0x11440a83130bce 0x23220fac02b03ea 0xb26424881503aa 0x7ec35d834d08b5))))) (q (q (q (q (w 0xb220fdc45f112e 0x7cc41042c98056 0x7d42f3802f03e7 0x5c022802b1092) (w 0x2f7c19842c98592 0x100c2aa42cb832a 0x267c29242cd8b4e 0x8d41668c5b02de)) (q (w 0x2f3c45e42358b2a 0x70c07d823509e6 0x1b2c1658a73058e 0x2d3c35689c3122a) (w 0x205431882a50582 0x1140fa81f3002e 0x24e04982c90946 0x21442ab881506f1))) (q (q (w 0xac02282a50126 0x7960f2848c8127 0x3342049c093034d 0x10c45d42358afe) (w 0xb1c15a82b704fe 0x19641998a1b14e6 0xb0404a86d30d86 0x1dec3084043854a)) (q (w 0x15fc11a86030086 0x1142f3802f109a 0x24c2f3802f0ece 0x792021c02b03ea) (w 0x20643704093826a 0x7cc3f841359022 0x179c74a802e83cb 0x7d6423831303e7)))) (q (q (q (w 0x11418a8ad1002d 0x1fc211ac5570086 0x201c0d3802b0ece 0x11418981d68593) (w 0x7cc42841d78592 0xac164831303ae 0x7ce40a81d7808a 0x7cc00b8b7503c9)) (q (w 0x11401585e7005e 0x5e0eb82350086 0xd22015c3511089 0x33e2021c54d0f22) (w 0x4449640459a22 0x12fc3c884bd03af 0x75e00a81d683cb 0x1482089c1930225))) (q (q (w 0x15fc0a641f3889a 0x8d60828144829b 0x211a0a6c3510299 0x3792164c8450932) (w 0x2dec07f80db035a 0x25418a8ce3156a 0x5a06dc2a50582 0x75a00bc1a715d6)) (q (w 0x23c428642cb888a 0x2edc3bd8c08859b 0xb4e15a86b30cb2 0xcce07d831504b1) (w 0x1ae06f867300d5 0x36a1a4c5ff0961 0xc5467182610212 0x36e1528349159a)))))))) (q (q (q (q (q (w 0x98630589611b45 0x75a1a4c4150289 0x44c29187ed09de 0x24340f786ac86d3) (w 0xbc0f7c45f054a 0x2c041bb43758bce 0xc2419882771b1a 0x18c4174851f0c52)) (q (w 0x2cea1bbc49f08a2 0x1254141437989e6 0x1b2c1bc8377114a 0x243435689c3122a) (w 0x179c0178375054a 0x23c14e8be48507 0x253c0cb8b01000e 0x36c431480430262))) (q (q (w 0x12246cd837d17b2 0x14741404389e6 0x24044fa837f06be 0x4c622886250a3e) (w 0x21ec3cd804304f9 0xa0c439885b102e 0x179c61b8501002e 0x1202141c2e90c62)) (q (w 0x37e454286010542 0x35407286bb0d82 0x4644de889707aa 0x132427787b115fa) (w 0x10c3e1813108be 0x1f043e4879b0a56 0x1f1c3dd8955044a 0x140400b82e90506)))) (q (q (q (w 0x18c42f3802f186e 0x4c600188a48087 0x2c9475c82839156 0x4c2021c6310086) (w 0x2292098c8ab0c0a 0x4c4439849503de 0x179c0178c370f82 0x3a04683435f8c62)) (q (w 0x7bc45284f30912 0x1f04098887306be 0x179c0178c37002e 0x2fea098c0430c62) (w 0x24541bc8d2b046e 0x6cc0da86030d5a 0x15fc1698261121a 0x22e445b88bd01be))) (q (q (w 0x32c211bc2a50f86 0xba404a823703de 0x30dc02189091d72 0x18c42f3802f002e) (w 0x34dc0f241ef8262 0x8de24f86310546 0xba40f7887b04f9 0x10c0988eb91212)) (q (w 0x4c663180438c62 0x7be2448e810add 0xa8e24a827d89e6 0x18c400b8131114a) (w 0x2dc2021c0430ad2 0x341c31283c1080e 0x317c459413181a6 0x25643c0891b0086))))) (q (q (q (q (w 0x22bc02188b30bfe 0xb4e26480171152 0x1eb21afc2ef005d 0xd2c1dc808f1472) (w 0x15fc289837598fa 0x5c46b88831496 0x1e921bbc49f0ad2 0x25ea1bcc08f1472)) (q (w 0xe3422f80d706a6 0xd2c5b3840b08e2 0x38c1bc83b9076e 0x179c2898515005e) (w 0x27c443c82e91496 0x24f44c6873306ee 0x1dbc3ba86d30cb2 0x15a40f88a130ef6))) (q (q (w 0x10c26482d3093e 0xc6c40340d7802e 0x10c06b88e71282 0x84c4f840d78992) (w 0x1f9c3f187eb05a7 0x1324021801701ae 0x35c2648a6281af 0xbc5af812c86ef)) (q (w 0x10c1bb87eb0bce 0x144c2e740d781ae 0xbcc15981910622 0x127c2b487cd1b3e) (w 0xc9c403412d915e 0x4b42f3802f01be 0x35c264804311ce 0x2002096c21301af)))) (q (q (q (w 0x4b44ac857f0aee 0x17fc06b84c9002e 0x1b4c3998374825b 0x84e308877b0eea) (w 0x144c09688d70afe 0x10c06b80171d72 0x2d32096c49f0ad2 0x220c4f887890da6)) (q (w 0x5c09682e910f2 0x4b602180d70992 0x5c45482d31165 0x35c09684c90086) (w 0xa0e24a8282825b 0x243415b877f0fa1 0x284c3bd865906eb 0xdd21bbc3ef054a))) (w 0x34944054375854a 0x10c1ba8965054a 0x4b41bb81a686eb 0xdde02184c901ae))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,11342266455),(5,119860593524869),(6,69521425950597087592112275),(8,119860593524871),(10,119860593524883),(11,2040039),(14,69952773394358380187960934883754450966),(19,56628540252201),(20,846777897163235461),(21,109962437632040),(22,7969880750134456926341),(23,1474612),(31,1148550411634614487),(32,812187196989031197201966637124),(33,1148554809278013512),(34,70125999554385140944257157),(36,124824173590529663033212935),(38,7969930299079092658311),(40,13825794191),(41,38386973864497125549072406),(42,1873637091419365463),(46,62128917184553),(50,14610298719827592052777),(51,871594416375427370498096619545),(53,1873537580717514769),(57,7895895594564756512854),(63,534845714311215542739106144369),(73,8855437073259546484868),(74,1491011),(76,1207024624592855044),(90,2301997),(91,100064081666102),(93,63145226096379354185798714402609315856),(95,1121528813467279513),(97,7248601161),(99,186918654631955),(100,3959873558),(104,1030031402612367517779214254111),(105,9445881515601102094555),(107,75264487721598569757409352),(109,572013231460491289),(112,40135731519508),(115,60150848751905175040630933),(123,101717107875892),(126,14647012049144898576388),(128,6510190665),(133,62127306350617),(137,77379554481080115515334801),(142,136900472274969),(143,38386973828454584030527509),(150,75264487721598569757081654),(152,633902377990588240363077173404),(153,93398965383690911682732159),(154,3578997150458598162449),(155,3800421132488621211656),(161,9187564039927510933664),(164,10200981534),(165,5192853996842175082208334248607768),(166,8523751497),(167,548888),(168,126457260597391),(175,8486484176836352336015),(179,1941645),(180,56631157776457),(181,4706088545755186001186284773867656),(182,153935184863254),(183,77379554490088964775714969),(185,547226323740569426758552666252),(189,4169459615997574643780),(190,1531393202996027433),(191,9187383865151929393300),(192,175929444253713),(193,4381532849361518494536726897410193),(197,1585320399376474135),(198,77380661380305078804144288),(205,972895724596109385),(206,1842008535035191302),(207,45083533803540),(208,77380144799410671112659097),(209,72846340934452039239540872),(210,11400551738554248929284),(211,2039860),(219,10773132750418941878276),(221,463924093235306564),(223,15034196175),(224,98967590576260),(226,767554863178799545422083964932),(227,3984933620765855834137),(228,17614360255194815450199064448174727207),(229,4685981935568670859284),(231,262463237744553761984097722374),(234,16711032873),(235,131956026753228),(236,10847144912193109417990),(242,1080987620459790493),(243,1143983578276077593),(244,68010047175517984041123985),(245,186922815791124),(246,1035923583082487942),(247,77380661330763833635692744),(249,68010268698602297154052241),(250,9187442411392362536991),(251,1040415),(253,3911101596929872011295),(254,1333127614860410916),(258,8523620439),(259,226506979131433),(260,487301465229079083184048181301482392436740),(261,53332622925904),(262,62127306154009),(263,1035883995898503236),(265,42207694920052094682490764644787781735),(272,9445881519999886803046),(273,18611342099260499994968271632409772081),(274,1335320),(275,311992928758686608703401328670),(277,229253677875220),(279,69826572509239),(280,7583981636),(281,75264524615064727682490518),(282,1261038134314082312),(283,77078208559968936361459869),(284,8376890211578125316253144548843529),(285,102266259734690),(289,7583899665),(291,229251731570733),(292,824242854582845526),(298,14056914439506229862473),(299,1148544913673740489),(300,34088551882774),(301,1720550988039798831),(302,833265997897203765),(303,30240126787604),(304,549498531858522132),(305,368681),(306,70126220906302428157190279),(307,1035927981732978822),(308,105016045478050),(311,1040449724912951449),(312,53332085645337),(313,139653009899607),(314,16040190086),(318,77380661330765482903134408),(321,9187491977933949837384),(322,53331683090461),(328,9445881515601102069975),(335,1720480069539733607),(336,262474421489161483201370275844),(337,77380661416336625206223048),(340,6247244621162274576897000062631940),(341,34088820334614),(342,4685896363327325724697),(343,693278460969286710314831962137),(345,1153058407294771353),(353,7248429129),(356,9187455922191244787752),(357,8855450585157538005193),(358,436893145997950996),(360,8191327264456872239287),(361,69826572509278),(363,7748415323678461416582051009650798),(368,684627416702812213),(370,569517707998534876020811677844),(374,101715093651496),(382,118204009881625),(385,851279847053607069),(387,22817726532),(389,15975357797225420202022),(391,7748194942240954539450896461873196),(392,4868313155729237254552852064575624),(396,1148538315999994006),(399,1080925489730412631),(401,106398017173123666159018004),(403,572008833279582228),(406,62127306121233),(407,80273342496881),(409,83021651173429),(414,80273342496835),(415,12544263394568848965638),(416,123625283051928447866822660),(417,4501491987828420526109),(418,1117020816129196073),(419,100616656593031),(420,119996218102232281298157586),(423,195719647043657),(425,72543482182154138043023513),(426,3800358080443564073001),(429,72846082630497610763542661),(430,3800421137435417001991),(431,136901614182452),(433,77380144830929271837524167),(436,5192928280498714375092290679185553),(438,1080982120351064196),(440,77380661308241984993198242),(441,30830486416546749686530052),(442,5050877125081702359311739192254489),(443,75264487721598571905359944),(447,42540184500303976445697538473367904425),(449,8191327264457945718919),(451,72846304000439192561197189),(453,1035941177416278150),(454,1035945575865442438),(459,196270073872404),(460,9445746393866841956508),(464,1148541614467506329),(465,8187953225),(466,15237582624166085443646),(472,4706053883131596377779641322233988),(477,1657386792662171695),(478,981897982156013608),(479,15053020595190753755202),(483,24093122673),(486,1657386792527863825),(487,986377388634980484),(488,8523751465),(489,1121488676393459736),(491,208930026954829),(492,279249567927812104),(495,65289410570969868984828037),(496,59379198369812),(497,9445746397715736666272),(498,9445818464106941358256),(499,117656267792470),(501,1711537190439657492),(502,139652338819158),(504,53332622614564),(508,1612345298024800335),(509,14093884491596093440031),(511,1117016417478754461),(512,124825649582289029129879566),(514,108210298300759652438523911),(516,7637744768020833730696),(521,9371648620262064898101),(522,14647043593583743614985),(525,12101528027100852330564),(528,435579043897361968613270922093486078681105),(530,108210962383546307593183300),(532,193520556679185),(538,106397868842561389873135632),(541,37386952450077),(551,72845344589573134576918664),(556,549711271869839665271319838870),(558,59485508672314747383504830901214847042),(561,7933005276386017091719),(575,49183504813245866964854251157456994308),(577,175929444253737),(584,7896021699202881994838),(595,175937967612016),(596,1148554259522642124),(598,131949919076439),(599,228714525745264),(601,1878052727767580698),(602,8854941611871003123753),(604,193520556761119),(608,20737310793),(609,62870636635070971340005509),(611,9445746393866841956512),(614,122408425186410819356295234),(619,20737237028),(622,534855082711522775972787028022),(624,63473212966837898922990863073946206239),(625,65288783368158364753363089),(627,59377789100054),(628,119687567288493311217147970),(637,68010268680581851062206621),(642,436900846405025812),(648,22817611827),(651,102762605728309663215329286),(652,968375087236694163),(653,508963387641200657),(667,1585320400450560031),(671,17614238573113873849913672600012554271),(674,886432171481282684980134993958),(675,38387896273771049448300582),(676,9187564009137426866321),(680,9408956494009484419229),(695,8486502191785355886792),(696,7181353014),(697,131951194325124),(700,4685981958111276752969),(701,69826572509254),(709,15906472108),(713,13577312601638340788271),(717,21475319863),(718,13503584177088541343790),(724,69827176415263),(726,1144045712428351662),(729,9408961006404734746793),(731,8560262138227098968133),(734,436900846270750756),(739,72846340961481334457966769),(740,1035941177416278183),(743,70125999509340898131779737),(744,574473698252265855907775185030),(756,2031669),(760,196834057052207),(770,9408961001457536655543),(772,27984830500),(775,1040449723772100743),(778,9445818463007429754929),(782,1333105624627838993),(790,434205),(798,1751936540138848260),(799,27984814100),(800,1769950938648330244),(801,1787965337157812228),(802,169328347783188),(803,1751958533056086060),(804,1823994134176776196),(805,3318039),(806,1842008532686258180),(807,9924825742699498405954),(808,27984830484),(810,279245718563242001),(811,2793580),(812,3547445),(813,14352044320389790793794),(815,178283314408939000453610389508),(816,3318025),(817,3449113),(818,15089778950056423038980),(819,3481873),(820,65288783476248604302254213),(821,423386197420056607),(823,170977749499935),(827,554660008236449403129098764424),(828,3514649),(829,3547417),(831,3547421),(832,7969961814377993674887),(835,3252517),(838,3252519),(839,1819630178902294583),(840,59377185079325),(843,3449129),(844,1771072098453726347272),(846,3547433),(848,1783483730447679532),(850,1819512527466643500),(853,14942340130748496445506),(855,26389956968468),(856,77077913344508114605678737),(859,421967749342159458715783104809592705564676),(862,72846340934460285912645768),(865,3547447),(866,16644038753),(867,80273342496875),(873,3547457),(875,3318087),(876,7584096350),(877,3318097),(882,3481929),(883,3800344561397874892808),(885,1035883995898568791),(886,1896082519909613618),(887,14610298737421724516418),(888,1144000075715223573),(889,756685010740740136),(890,900800198816596040),(891,1143994578694602878),(893,980563372645129419752213373008),(897,56630687899670),(901,925713),(904,1121514518004293785),(905,3210012722242485739540),(907,963850593599782998),(910,819735405523927094),(911,1787965339506745350),(916,279253416688271382),(917,1035908187637710950),(920,27985281092),(921,3449189),(925,229256362106900),(928,3481959),(931,68010268698602296885616785),(936,16644243509),(938,680113368560451615),(939,3481969),(940,1008886589873487968),(944,229252738228265),(945,8892371098750474723463),(946,136354073264332),(947,7583735849),(948,4706053878899433496267874852995204),(949,1116993323170717828),(950,463901001746030612),(952,62126568169494),(953,131951596798005),(961,27985141833),(962,20871307295),(963,3557064724),(967,725163654659670032),(973,1148550411701723343),(986,1035942826683719814),(990,22817562677),(991,202317723410449),(997,4706088545755149184268674654060676),(1005,21476401329),(1010,107605171285631193294635012),(1014,9445746396616225054880),(1015,27984830505),(1019,5192893615759762727196541350101168),(1020,80273342496798),(1026,169328750534692),(1030,21475876895),(1036,27984994340),(1037,193521630584849),(1044,1040449724912705683),(1047,7220780482351403536133221339480100),(1050,77380144799411771630887057),(1052,77682892722613245707739286),(1053,193520556679241),(1063,62128917241887),(1075,229253073772569),(1079,1148541614467260563),(1080,7969822202789545279623),(1086,1148550411634614491),(1095,139651399532613),(1096,574473699433001609407595872390),(1097,139650191056927),(1098,101167351906367),(1099,1396163716932083743),(1101,9408924968811891458255),(1103,136349240836228),(1105,136355548479536),(1123,262463237744567271133242507268),(1133,195719646748677),(1135,6896232210877593436672424360853508),(1137,175937296318519),(1141,21475287071),(1145,9445818464106941382860),(1146,572004986935361567),(1149,188022797295638),(1151,92368641335345),(1153,3416421),(1155,963853893275656326),(1156,9408961005855583166665),(1157,169328750534681),(1158,169328482099225),(1159,1148536666665377990),(1160,3383639),(1162,3383607),(1165,3416445),(1169,7583809553),(1170,9445818464106941382853),(1171,66498963579883003948712076),(1172,154487692648470),(1173,7584014409),(1175,53331213230097),(1176,1396185707164639254),(1178,186922815430681),(1179,1396149973036736534),(1181,22817726484),(1182,3383679),(1183,45083668160541),(1185,8523538463),(1186,1117003218775326857),(1188,1013428127551529110),(1189,62129319616548),(1190,549501284329029712),(1192,196819964190790),(1193,119307280056392),(1194,119303454654488),(1195,14610330271413866733612),(1197,972895730502393991),(1198,136355548766295),(1199,68010047175517984041107601),(1200,3121461),(1202,2548021),(1203,1153061708514517182),(1206,4685981958111477760031),(1207,3416405),(1208,53332622893076),(1209,886463599641378489965073776712),(1214,3514721),(1215,1040455223477985487),(1217,8301940153461960220805),(1219,210562987049040),(1222,3449173),(1224,463904850171043881),(1225,9445881505702342918306),(1226,9445854480807251845289),(1229,69826572509222),(1230,2629943),(1232,139648178307125),(1233,1121528813467541688),(1235,1860020734655873062),(1236,8486475169636828758163),(1238,229254751658020),(1239,262470492037476332793191841836),(1242,7933005284632488460420),(1244,1121514518205350023),(1245,963862685005815845),(1246,391843407708020756),(1247,8560262140434176327816),(1249,3416373),(1250,32040113216937032216207385),(1251,83571407249432),(1252,119310501748822),(1253,119307279974472),(1254,2924885),(1255,279808000370424893023302664236),(1257,9187564043776003080376),(1258,1148522920622260386),(1260,9187383865151929393302),(1261,9150598490336890831049),(1262,12545173116194677620765),(1264,3514709),(1265,6936696433976968110220),(1266,53332152672281),(1267,3383655),(1268,925741),(1270,7583973449),(1273,1144045712428294318),(1274,8560284664480096919750),(1278,306258520033099784),(1279,77380661294731738014490807),(1280,101166009729078),(1281,328796860410265617),(1283,37389040616189916651943964324111057053),(1286,2531450),(1287,67073766359060),(1288,62125964075028),(1289,3113073),(1290,64987179116064012466552977),(1293,175929444253741),(1294,77077913344508114605703313),(1298,175925551824927),(1299,572013781216305193),(1301,21475172369),(1302,3121473),(1306,1955571067137730707464),(1307,9187564039927108141225),(1308,21475762193),(1309,7969822186295728988181),(1310,1819630179841876074),(1312,67073766473764),(1314,1333094629981364262),(1316,2555860942180513008015369606545454),(1317,9445854480807251861673),(1318,1819524075560099884),(1319,175930383663135),(1320,3449161),(1321,3579091732649990455304),(1324,1013431976378949785),(1325,15975637020401310310420),(1328,434196),(1331,8188076112),(1332,169328482099236),(1333,169334790332466),(1334,136355548684361),(1336,631418941461512557183219908808),(1342,118761684983831),(1343,999917328266616985),(1345,27919114337),(1347,69519433125703247401992232),(1348,72845197002109746018394248),(1351,23958863980),(1352,1396185707164639270),(1353,1013428677844263110),(1354,186922480082973),(1355,3113087),(1358,1396146124611698719),(1359,1585329197751713865),(1361,423386197285658649),(1362,972895730301067411),(1363,8043748802220925706402),(1364,6510329918),(1365,37386952507433),(1366,188022797295686),(1367,175926021529617),(1368,999486),(1369,187470423957529),(1370,34088417640468),(1371,34088551882772),(1372,22817685577),(1373,193521630584905),(1375,1117010917370028164),(1376,9445818464106941382829),(1377,62125964075033),(1380,51682885156884),(1381,999917878961954969),(1385,15348082927576656674823),(1386,208915397484589),(1387,1612356293946564646),(1388,369308914816286728),(1390,5213195832404227363577883562025110),(1391,109963377156150),(1392,69825498636358),(1393,25504153620),(1395,139650191581247),(1397,434201),(1399,136345952116791),(1401,131954817998920),(1402,1261030437330010129),(1405,98967321116697),(1412,884784),(1413,3416132),(1415,140203706007647),(1418,436896997979889693),(1419,122060287959063),(1421,77380439947315850935247001),(1422,7748766889280406320438368174661726),(1425,1387137825643986969),(1428,7379269634470756024345),(1429,5755776002651559706652),(1430,136351656452183),(1433,3481897),(1435,391851654179627033),(1436,1585377026507464776),(1439,45081654640660),(1440,8560262138234951344264),(1442,279249566853939220),(1443,1396146123605008409),(1444,47830433710100),(1445,238047958835241),(1447,169328482099241),(1448,1040439),(1449,27985395820),(1450,1157562006184059030),(1451,1333094629511577608),(1452,34088551882790),(1453,62870636653085369849487502),(1454,14362001460),(1456,23689863188),(1459,109413756493959),(1461,169328482099229),(1462,39881383643390443131807643919503704200),(1465,69827176439839),(1466,8523620383),(1468,139650191335478),(1469,34088417640484),(1470,1040455223679312073),(1471,1117003217700716560),(1473,1148538315932745878),(1474,25502367857),(1477,9408924968811555397777),(1479,34156213174254881468710950),(1482,3911083585281550499844),(1484,59380272234516),(1485,67076786331689),(1487,32039855025574245369946130),(1488,1279072324032897044),(1491,77380144799408473029337248),(1492,77380144799408472357863581),(1493,77379554476576516559077533),(1494,65289410679057909577621637),(1496,210021687746687),(1498,34156176199688194714189870),(1499,3481957),(1500,7969822190145161576581),(1502,126458199326803),(1503,8855401035659521876039),(1505,55617266207344130883035289),(1506,508960638862008349),(1509,53332421566484),(1512,5192928280799654395763060313964678),(1513,824258249356419222),(1516,1148541614534877334),(1519,131951059410985),(1520,29058646064),(1523,9408668240540165488790),(1524,72846082459336082153635976),(1526,1612345297286537254),(1528,572004986935042070),(1529,136343133036567),(1530,7583809584),(1533,93701196901639459355156502),(1539,925737),(1541,27985322020),(1543,186921875906585),(1545,37385073229832),(1546,136345952116804),(1548,123314603042287727034376258),(1550,193520556793887),(1552,65288783368158364619120776),(1553,9445854494551147217049),(1554,21475762217),(1557,8560262141533687447684),(1558,1396149973036507155),(1559,153933708468243),(1560,1873607402659176520),(1561,279253415547314196),(1562,16643514423),(1564,11843233081519421972505),(1566,1148536666665377993),(1567,8781695141207252517064),(1570,1477224663141916697),(1572,1603338096756564009),(1573,193521630584909),(1574,14647975838707683155993),(1580,195720653889604),(1582,3113067),(1583,25502408817),(1584,3113019),(1586,2271892346101135253292025345753104),(1587,1040453574210543817),(1590,7181082665),(1591,3113005),(1592,3416141),(1593,1612345298024325127),(1594,196819493986351),(1597,756652568838610967),(1598,195720318345284),(1600,1148550411634532553),(1604,21475319839),(1607,25503989805),(1608,9408956497308086419646),(1609,972895727079120967),(1612,277323052425788736680382013444),(1615,6510329904),(1616,3113051),(1617,1819512527466668073),(1620,483359),(1621,22817759300),(1626,27985322057),(1627,22817685581),(1630,1121498023382663192),(1631,70126220906306276918108296),(1632,72846304000439192561197192),(1633,1040446),(1635,25502367789),(1636,557118),(1640,8188166206),(1642,3615868112362147184660),(1643,3691241494),(1644,202317723467824),(1645,122060220317767),(1646,27985322052),(1648,3969881134529877421746290168572401139000582180),(1649,34088551858198),(1650,423386195406536724),(1653,8560262140434175893637),(1654,25502253147),(1655,7584096329),(1657,8560262138234951237764),(1661,8560262142083645120710),(1662,3800308532600855928854),(1668,195719647010852),(1670,8191327264457543311495),(1671,65289669023569476798447748),(1677,12987985061900918005828),(1678,175925014814737),(1682,1396146124410314777),(1685,1396172513025081391),(1687,906280312266837836900451336230),(1689,21475205137),(1690,1585320400517718047),(1692,1148538315999994054),(1693,175925082054695),(1694,13208332681416278089735),(1698,572010483151003668),(1699,572019282331623504),(1700,1842034377115516977),(1704,163282040561705),(1706,53332152672278),(1707,680096875886034975),(1711,1540298698834763798),(1712,7584104516),(1714,65289927187903518518485139),(1715,972895730301067417),(1717,13577312604388260708369),(1718,2150158270771006118234128973406212),(1719,436896998113927190),(1721,14093884491596093440062),(1722,7969822190145161560199),(1723,7248552016),(1724,6198813158030546354216),(1726,508960089576030225),(1728,1612380482732482633),(1729,274848683283127074027672223748),(1730,819740897712709653),(1732,900818891990171669),(1733,463915846495141908),(1734,77380144848956865694474416),(1736,1035913683047718933),(1737,22817611796),(1738,195720318345252),(1741,77380144799411771564171424),(1744,93091199117336788429078534),(1745,169328482099220),(1747,193520556646417),(1752,77380144799411771899830473),(1753,10846928735012546469897),(1756,98966516703367),(1757,12618036865013211799574),(1760,70125999545369695016329352),(1761,1441321209106374676),(1762,77379554463065167384281233),(1764,1148541614467629206),(1765,118761685901462),(1768,4501446951832146821140),(1769,77380144799411770892746909),(1774,30240126787606),(1777,1116979029519540358),(1782,9445746396616225063007),(1783,14906410421716353761321),(1790,968373436022988947),(1791,77380661308244735987212496),(1793,77380661308242536427020448),(1797,175925551816745),(1798,999917878961954963),(1800,824258248752439446),(1802,119687567288493311217205314),(1803,1860040527677186103),(1804,756674562762661928),(1806,1603318854296428585),(1807,1333094629981364232),(1808,77078208514932941027475639),(1809,968375087236694169),(1810,7969822190145161552008),(1811,11437445230550093045801),(1812,1720444884228038718),(1813,1783483730783207455),(1815,56630687899689),(1816,25502253107),(1818,77380144799411770624311449),(1823,65289927187904618030112904),(1827,896320791733518471),(1828,1603338097092108329),(1830,8523276336),(1833,3416177),(1836,77380144848943670346965168),(1837,23689633797),(1840,195719982514212),(1842,1080962876816883733),(1843,98966516727829),(1844,1783634366761910316),(1852,8264848494286016135264),(1853,67103352950414751847989380),(1859,9408961006403728113817),(1860,169328347856941),(1861,1013398437112283152),(1864,1842008533156143110),(1865,34088417640489),(1867,27985068109),(1868,69822679785513),(1869,262463237744585288282276012038),(1880,1873537581858717704),(1881,136349912072213),(1885,75263934134592488791523476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc540e580df0f8d 0x8bc09641cb845e 0xddc45980171152 0x33ea06bc0d70086) (w 0x4b622883c10816 0x9ac114858b1b19 0x114467d88f313e6 0x17fc5738cd086ef)) (q (w 0x220c1ba87d086f3 0x10c52580bf06f2 0x18d424f8995005e 0x9ac6c6857d01ae) (w 0x5c021863513e6 0x1af21bac0d70aca 0x11442ea89250422 0x9ac1ba87f68423))) (q (q (w 0x5c09682110b5a 0x268c24f86350aca 0x4b602180d708a2 0x21cc01782ad0ff5) (w 0x132451b82e905de 0x2fc3e080431166 0x2ca2108c12d01ae 0x1254452826b88be)) (q (w 0x4b445987c10422 0x35e02180d7017e 0x4b6021826b1165 0x16ec36b823f1499) (w 0x1d5c4b98e291b2a 0x1ddc1fc893d0e66 0x317c4a6876f0eea 0x15fc2c783c70a56)))) (q (q (q (w 0x18d445782118bfe 0x9ae00b88a91156 0x22a445788ab0421 0x4b402188b3002e) (w 0xf0421f8362855b 0xab42b284890ade 0x5c09688a504d6 0xa0c02188b301ae)) (q (w 0x12241b0857a825b 0x9ae00b88a9114a 0x147c29381910989 0x9aa156c3cb0782) (w 0x1f0405f88af0006 0x22cc45580d7025a 0x5ea001c2830086 0x173c1da84170696))) (q (q (w 0x8bc3e3412d8122 0x24f414f417b802e 0x2e140e1876f05b2 0x5ec65e87bb1336) (w 0x5ee2ff80170f8e 0x15fc2bd83610259 0x127c2b4858f0a56 0x2d040bf412d8006)) (q (w 0x127c2b481910622 0x2242135c2f30122 0x24c401a887906a6 0x38946dc80fb01f2) (w 0x15a400b817f13b2 0x3e6158809105e6 0x1e94400828d149d 0x1b4c36180f9032a))))) (q (q (q (q (w 0x69c1358a970ef6 0x127c00b817b025a 0x5aa07cc5af0006 0xbc4ee81a91596) (w 0x1dd42f38659131a 0xd2c54b88bd0ef6 0x1f9c40383b91286 0x15a400b81910a3a)) (q (w 0x2fc1598091093e 0xcc73d412d85e6 0x5c1a984630ba2 0x244712817f0ad2) (w 0x250c45e403385e6 0xc24f812d0066 0x2fc40380bf01ae 0x28dc5a88cbc825b))) (q (q (w 0x127c07c812d0f9a 0x358207cc003044a 0x5ae1a5812d8a56 0x127c2b4851d0772) (w 0x239c048801711ae 0x22420bdc2b3017e 0x5c1a38769006a 0xba01ac0910ad2)) (q (w 0x202c44985e7156e 0x220c0bd817f019e 0x5fc4ec8033006a 0x3e43e880bf02f6) (w 0x127c06b8043044a 0x79c01740338006 0xd602180330bce 0x28e43d684530425)))) (q (q (q (w 0x239c2bf8e530d96 0xd444182e9146e 0x15a4021801711ae 0x16e201ac003093e) (w 0x163c2bd8c7d0b6e 0x2e143ba87331002 0x20343a985ff0afe 0x15a424f84af0d96)) (q (w 0xdfc28f40f9802e 0x18d451b845106ee 0x5ee24f8569002e 0x17fc06f873b01f1) (w 0xc06b804302f6 0xe0d38033006a 0x17f201ac1cd03f9 0x2a1a021c0170ada))) (q (q (w 0x1c0a06bc2a5002e 0x10c11980f981f6 0x128c06b883f05d6 0xac400b884b071e) (w 0x214470c85788087 0x10c318863510aa 0x10e0d380171096 0x31ec23e8a5b0e29)) (q (w 0x5c425836708be 0x35c06f81a681af 0x12fc08940d78f6e 0x37145d583bd0227) (w 0x13b41de417b892a 0x124c2948523088a 0x13bc069417f898e 0x6d466a41e7802e)))))) (q (q (q (q (q (w 0x134428141fd86b2 0xd942004213883e 0xa0e07d893684d7 0x73e0e881d3039d) (w 0x2d6c05c804f0f69 0x214a027c151013e 0x41c5a44151893e 0x181442387f1053f)) (q (w 0x179c01782f501be 0xace3db89a30ac6 0x2aa20bdc19302f5 0xa941898ce314fa) (w 0x1edc175883f0fe2 0x179c2fe802f15f6 0xbbe31784990ac6 0x12745858a8303dd))) (q (q (w 0x179c57d87b70056 0xbbe31782ef002e 0xbbc42a8b750fe1 0x3f4617834885df) (w 0x246c3ab86fb0fe2 0x1c9c72d86d30cf6 0x10ac55d872d0e46 0x210424e82c90f6e)) (q (w 0x11d400b884b109a 0x73c5a342c990a2 0x1fa17ac3131866 0x23fc41f818f05d6) (w 0xc465548c9f0626 0x2b2c07d8ddd107d 0x1fc418884c9091a 0x18b453087d5019e)))) (q (q (q (w 0xb2442885e7005e 0x47608e87b705de 0xbd2078c0f1005d 0xaac33880b5122a) (w 0xbd205ac1050626 0x1b4c361891b191e 0x2d4033872d0e46 0x2d618981050556)) (q (w 0xaae1e584f714e1 0x327c1f8823f1c55 0x35bc08b871f1552 0x13540d38a6108be) (w 0x211c42688410fe2 0x6c324411d823a 0x51c0bc810901fe 0x19ec33f868f0282))) (q (q (w 0x1dec57140ff8da6 0x61c11341098e12 0xcd40a0827f05f2 0x1b4c4f480ff0676) (w 0x3fe33f81770cf6 0x61e084867f02f1 0xba113c305005d 0xbc401741b98372)) (q (w 0xafe15f802e847f 0xba07ac0f5005d 0x3ac01740ed81da 0x3ce079802e81d7) (w 0xba0dec1bd005d 0xac417b42c985c6 0x70615881c085c7 0xba177c303005d))))) (q (q (q (q (w 0x37f401740298052 0xbd66b2802e85e3 0x36e217bc669005d 0x2f4c01742f98562) (w 0xc16708802e8607 0x3992188c2b11ccd 0x2f0c01743498562 0xd8e1588d8886a7)) (q (w 0xba119c2b10465 0x124401740e781ce 0x11bc2f18b22805f 0x54a158c021003e) (w 0xaaa1bac2e70492 0xbe46ba4379892e 0xe3c00183d285f3 0x33f21bfc7cf0f9a))) (q (q (w 0xa7c40343858512 0x5c098429f917a 0xb2a098c49f0c62 0x2a8c42342cb8872) (w 0x37c14f8ac30fe2 0x69c09884c909e6 0x4c61bf838f0006 0x1ea40d680691469)) (q (w 0xa7e06f8bdf0ece 0xa7c428870b0f29 0x4c411b8193034e 0xe1bf838f0006) (w 0x33b44d7835719b9 0x214a098c57f1236 0xa7e00188e5180e 0x284a1bfc493197d)))) (q (q (q (w 0xe262ee82b712c2 0x1a3409e8db31a79 0x242c6d086a118e6 0x984305877b0cb2) (w 0x15fc19d827f0712 0x252c0d9852b01be 0x394c39e86730d96 0xe464ce8b4684c3)) (q (w 0xe9e34281610c79 0x366c1658b7d01a5 0x14a2069c4f30a4e 0x124c1ff8bab13b6) (w 0x6cc4a543c3898e 0x13bc25e86b0878f 0xe5e1cb8c7c8793 0xfaa1e9c2c905b5))) (q (q (w 0x259a1eec9c31236 0x17fc27043eb8c66 0xfc65538a9287df 0xbda200c49317b1) (w 0x5cc0c242f7832a 0x18d43b388bc82e7 0x108c26786aa880f 0x146a206c50d0a0e)) (q (w 0x103e4af87a106a2 0xbc3ef852b1789 0x2fc45e800501de 0x5c45b813b0066) (w 0x257c12187a08823 0x2fc17988bd0822 0x90e251813b0066 0x2294208c3510875))))))) (q (q (q (q (q (q (w 0x75445e89a3034e 0x128c0ae81910fbe 0x2d3a217c243108e 0xbac11f8875034a) (w 0x6400b88b7085e 0x22f2217c243108e 0x39243b388a51346 0x1acc43a8bb705d6)) (q (w 0x33c01786450eda 0x22dc1218847085e 0x2302017c005002e 0x280c184831b17a2) (w 0x1ff44dd8407117a 0x1441181a70ece 0x229400380730f42 0xbc0428847010e))) (q (q (w 0x3a2435b82b88487 0x222445c89bb054a 0x24540d38847039a 0x1a54349836b1386) (w 0x6414382010dce 0x1c03987a100b6 0x21d40e68087114a 0xbc04288470486)) (q (w 0x29a2003c017116e 0x8fc43a89bb034a 0x214423800705d6 0x5c45b8019005e) (w 0x7fc0108c48800f 0x1acc0d28b33176e 0x22f2010c1cd169e 0x21d412487670466)))) (q (q (q (w 0x22dc42389bb0042 0x1e82010c007002e 0xf743a987bf03d2 0x9242bf840f019e) (w 0x1c2518017116e 0x22f4179813b0066 0xe246e84007817e 0x15fc20780cf07c2)) (q (w 0x4ec019852b0946 0x22dc05f88bd05e6 0x1c43a82a5002e 0x22fc0d388bf0042) (w 0x151c3a08ad6800f 0xc54548858f0d7e 0xbe08f8a608043 0x1ce00383e71169))) (q (q (w 0x308205fc57f0185 0x19643d0809114d6 0x1dec1e688a51396 0x18443a983510fbe) (w 0x15fc7298d610d22 0xbcc00b88b70a56 0xa9400388b5117e 0x70c69740c396ba)) (q (w 0x1e840ce85490e9e 0x34ac6d38405084a 0x1aec37087230e7a 0x29841a8852b1616) (w 0x30c45e85b31396 0x1cc4608b5d054a 0xbcc00388b51112 0x1ce45f8017116e))))) (q (q (q (q (w 0x4b445e85b307d9 0x2441a388910696 0x22dc45289cb0ad2 0xbcc00388b5002e) (w 0x30e45f807310ea 0x1e1a08fc42b0509 0x159414e821f0352 0x47e071811f117a)) (q (w 0x130c05c844300a1 0x1e1c06783750062 0xa742a4821f0352 0x47c3ef818f0aca) (w 0x1cc43a80c30116 0x22fc00388b505e6 0x5c05f88b68063 0x30c01888bd117e))) (q (q (w 0x1ce4b78ab88063 0x299c6d385db0e46 0xc43d080b9885a 0x69c00388b50186) (w 0x2edc7304031917e 0xc40ea88468187 0xc40fa411f917e 0x103465141d5917e)) (q (w 0x2aac26b88050e46 0x6ec0d389bb0fde 0xbac74388a506a2 0x47c45e81d510ea) (w 0x5c45b88891172 0x211c00388b5117e 0x1c45a83ed0062 0x2784288411f8ffa)))) (q (q (q (w 0x6ee26b8737056a 0xbac74388a51c92 0xc44238017116e 0x9c43a41d5917e) (w 0x26ec3b388bd03aa 0x211c45f8017116e 0x1c45a83e71182 0x9ec2c940078062)) (q (w 0x75602b8e468063 0x15ba0f4c96d1011 0x261c1fd41f589da 0x8ce31888548403) (w 0x1fc0ad86811af1 0x8bc41f812b05d6 0x35c021885280ff 0x5c4294043908a))) (q (q (w 0x12540fa40d79096 0xd34211839483eb 0x5c1e581f48487 0x3fe07f810883eb) (w 0x214a01dc03b067d 0xfc41de4249823a 0x126c40784bf097a 0x2eb42f7885284f7)) (q (w 0x5fc24d81250de6 0x20fa142c19104f6 0x18d456e8851045e 0x5fc1d488531096) (w 0x20a44378855091e 0xa141ef81550de6 0x9ec0c8849b1af2 0x33cc2fb8852850b)))))) (q (q (q (q (q (w 0x141be807b08c6 0x64413d817f050a 0x14c4304417f8936 0x9ee48d86111616) (w 0x5fc142c2491091 0xc9c25f8dec82ff 0x158c31a80df06ee 0x1edc4298017034e)) (q (w 0x2124228849302fe 0xae63f888550492 0xef4193caa7121d 0x18cc28f84bf097a) (w 0x124c22882b909e6 0xae640782491092 0x5fe15c817f053d 0x5fc08ec11d1091))) (q (q (w 0x69c429417f90a6 0x213410880d6853f 0xae4428838f08ea 0x8ca06bc17f10aa) (w 0x1e540c8817b00fe 0x1254085851b0f6e 0x5c425802b108a 0x47414f885301ae)) (q (w 0x2ea41de402b90a6 0xac4288635174e 0x212424a80d703ea 0x219c035407f8492) (w 0x6443db81a7108a 0x18d40bd879500fe 0x924424802b10a2 0xdda015c85301ae)))) (q (q (q (w 0x5c31a85630f36 0xddc277851e80d7 0x1fe22883c5097a 0x13fa035c06b0779) (w 0x12fc0d0851f0566 0x158c03f806b0782 0x18d400b815108a2 0x214a035c02b10a6)) (q (w 0x10e01588470086 0x21044268261034d 0x214442980171096 0xb4a03fc04300d6) (w 0x64411b88551c32 0x1ac428807f0f6e 0x214c00b884b0086 0xae142802b108e))) (q (q (w 0x1f54429862d034d 0x30c382402b8056 0x122a021cd9306a2 0x124c3a3406b940e) (w 0x141c29b853e80ff 0x388427982d08187 0xe6a06bc017092a 0x87c0154047808e)) (q (w 0x118c17a889e823b 0x4a444f41518936 0xd4409a417b824a 0x1e603c802a826b) (w 0x26a209ac1ad0269 0x5fe24e8017024a 0xce01987670055 0xf920fac21b0055))))) (q (q (q (q (w 0x2f9a10dc6270fb6 0x5ca10fc12b0592 0x8b4113809f13c6 0x13dc27c81d682e7) (w 0x8b63198dfe844f 0xb2a119c5670055 0x18c40f3424988a2 0x7ce25f81f283cf)) (q (w 0x34a142c4f918cd 0xb2407340d38926 0xa7e319837081cf 0x60a159c0171921) (w 0x64c1b441838936 0x7f607281fc8573 0xac212dc5ff04b5 0x28045f340dd81ba))) (q (q (w 0xbcc01542b18582 0xaa168c5fd0597 0xa5c01542d38aca 0xa6614c802a852f) (w 0xaa0dcc1b90055 0x156c01542f38ad2 0xd1e2b0802a867f 0xaa174c2e90055)) (q (w 0xa4c015429d853a 0x22e045802a8527 0xaa047c08f0055 0x21401540918122) (w 0x206040802a810b 0xaa03ac0750055 0x6f4015407d80fa 0xb9e173802a837b)))) (q (q (q (w 0xaa07bc0f70055 0x77401541db83b6 0x78e0f1802a83bb 0xaa0f0c1e10055) (w 0x77c01540898112 0xd361af802a83bf 0xaa10bc2170055 0x8740154215842a)) (q (w 0xae10c802a843b 0x15b20f6c1f103d9 0x7c42b5421983e2 0x9760f8825c86bf) (w 0xc8a0f8c1f105c5 0x2441da40d981b2 0x129467942e38936 0xda603088c68647))) (q (q (w 0x1bdc2ff8b730ff1 0xdc61a88b0a86d7 0xb2c16984a313a5 0x17f4317836a86eb) (w 0xdd43ac82cb05a6 0x11721b5c573113e 0x1cf426884cb0486 0x2b841b881690dc2)) (q (w 0x129438b86f506ce 0xdd43ac836b093a 0x1cac2b9832f067a 0x1bd2197c89f002e) (w 0x127425287171c5e 0xcbc44f80170e56 0x8fc013871c86d7 0x227c00b872b05d6)))))))) (q (q (q (q (q (q (q (w 0x201474d4371865e 0x96c22f8ad31276 0x1c5c5cd8659131a 0x1dec3ba86cb0f02) (w 0x1fbc26e81ad0a56 0x1b1c19e8a27152e 0x18bc37b85ff065e 0x4ec00b82250e56)) (q (w 0x15cc1b583710bfa 0x96e44f81a7113e 0x1caa19ec1a7113d 0x158c37a80171c5e) (w 0x227c2b9825b065e 0x2d3c0fe81a484b7 0x96c00384dd054a 0xcbc1b5852b067a))) (q (q (w 0x227c00b82250e56 0x9f2003c2e10276 0x8e475842258c66 0x1c19e425b8dfe) (w 0xb860c98be884fb 0x388a197c45106fd 0x3acc07f433d85ce 0x3fe3e788dd0fd2)) (q (w 0xdae3f48eb31741 0xdc614c82930475 0xda65ab83691489 0x1a54030804703fd) (w 0x130415a40478dc2 0x108c1fa82a7172a 0x387c1cf839b1946 0x39432481ad06a2)))) (q (q (q (w 0xad2030c0e101aa 0x7fe0d682a709ae 0x7621bfc1ad09ad 0xd941bf8b4f1a76) (w 0x328c320868b0d96 0x11c0ff83690c92 0x39434a8351035a 0x53c46e80e101aa)) (q (w 0x6ec62441d98276 0x1b741c981d90082 0x11c03080e1033a 0x1a543708351035a) (w 0x10609d814f11ba 0x19645db8e1d0569 0x2e5423587090e0a 0x1041ca82430832))) (q (q (w 0xd4446e86e1008e 0x9ec07080e5035a 0x125c46589cb0083 0x272c22c4061823e) (w 0xf0423a88371162 0x19bc71341bb8796 0x359a0ecc3130512 0x4ac0ac8de306fa)) (q (w 0x7fe17380910936 0xeda121c41f1a69 0xe5a15ac0910466 0x227407f436986a2) (w 0x56c093827c81ff 0x1e413e437f9c4a 0xe4e074827c8713 0xe4a1cac08b02b5))))) (q (q (q (q (w 0x4ac0ad81570d02 0x9f21cfcbb90727 0x7b21d4c1270246 0x20a428c82db0656) (w 0x21c048807b04fa 0xcf203dc12b02b2 0x2d9c1c5408783c2 0x5c09582eb091e)) (q (w 0x26e473c438b9b96 0x1b2461243b582b2 0xf0631782d0877b 0xa7408e43c585a6) (w 0x9863b3826087bb 0xb5c26481c30a89 0x163c4f3893d163a 0x35cc64983a485af))) (q (q (w 0x102c2e443a5927a 0x2b2c19e871107bf 0x6f415f433d802e 0x9b40f643e181e6) (w 0xb740e1813684db 0x1e404287590246 0x230c1b382cb00b6 0x2140ae4123802e)) (q (w 0x47413381f4826f 0x5c07c88c284cf 0x46438140f9914e 0xf9600b88c3114e) (w 0x1cbc07289e70411 0x6a40dc8d091b16 0xa6408e42098a56 0x23221f6c2d307cf)))) (q (q (q (w 0x44410483ed13da 0x2f9c0918703022e 0xf9443b88f5119a 0xb2c413888d0ffe) (w 0x5c46188a706ce 0x23ea07cc0f908be 0x2e3c488858d161e 0x232462c857f0e5e)) (q (w 0x1ffc5f888cd1d0e 0x14ac0e182d504ee 0x3ec0fa811d04ce 0xd2c016803708be) (w 0x230c23a80051122 0xbcc04882cb002e 0xc8a016c0f9094a 0x24400b81df0f96))) (q (q (w 0xc8a01bc4a505e6 0x99c02c82f30122 0xb2c00b81f5006e 0x69a01bc2f30122) (w 0x16410e824b0382 0x5c6798c2b071a 0x129417980910596 0x11d407c802d006e)) (q (w 0x23247438272805b 0xde01681a70ece 0xc2c0d2873911b5 0x14ac0e688c5169e) (w 0x8fc43b80171186 0xde016803705d6 0x229a07cc36706a9 0x230c01680371c5e)))))) (q (q (q (q (q (w 0x22c0a9402d802e 0xb601688ca806f 0x48e16c8269042d 0x67a0d2c08107b9) (w 0x820cfc45f035a 0x6cc29a4021839a 0x161c54781c18b0e 0x85e2018e588413)) (q (w 0x8fe55283df1c19 0x2c008801504f9 0x8c32780988017 0x460bb817902ca) (w 0x175200ac43f0559 0x26621f85a3068a 0x1a125c43f0015 0x47203cc079010a))) (q (q (w 0xb72127c24f04a2 0x4be07b81df025e 0xefa139c02d1169 0x164413542ad9a92) (w 0xc8e1738e3e84d7 0x2a1a2c4bf0015 0xde400a819107c6 0x562798633092e)) (q (w 0xd5627986330c51 0x4c004800f04f9 0x197c68e86a08013 0x374617810301fa) (w 0x37c6e1890b0f7a 0xb9c5d6837e801f 0x6e41f340138122 0xdfe2798aca86f3)))) (q (q (q (w 0x328437785810c21 0x12f4193800a87bb 0x36c42498009097e 0x2b8a193c4f30c66) (w 0x8521efc96f1236 0x99a16ac2d504d2 0x1f1202cc1f500b2 0x26fc0eb427384e6)) (q (w 0x24424d8d39050a 0x153a0ebc37b068e 0x112c00543e383c2 0xcfc2cf83e287cb) (w 0x1f040cd87cc87c7 0xa4c0ee821c87cf 0xbdc04941dd867e 0xaa2049c2ed092e))) (q (q (w 0xc6403542938e3e 0xe046e4406b89e6 0x30e41d80c28553 0x307441d85370d55) (w 0xf4e09583d28703 0x2a1a2c4bd0689 0x64c1e48dd30132 0x26614d8633064e)) (q (w 0xf265128c890559 0x1bda1f6c18f089d 0x235a077c0e901de 0x20621f8c8b31c92) (w 0x4ac1c543f5835a 0xb9c3e7438b893a 0xa9c55a43fb85d2 0x198c4be8066854f))))) (q (q (q (q (w 0x51a033c6cd0da2 0x270c4b7866301ba 0x2d1436586cd01fa 0xa9c37782ad066a) (w 0x6c415d42a781be 0x1b2c07e89c30c7e 0xab44d7833b0d5e 0x3f606f841f0dde)) (q (w 0x22020d8c6c511d1 0x26fa15dc0cf04be 0x20e41b684870112 0x126417982e90bfa) (w 0x18545554227844e 0x17f21f4c34b07d2 0x63c50a440393fe 0x102e1898990880f))) (q (q (w 0xe7e24e82eb073d 0x764405440d8256 0xc5c18680fc881f 0x47207ec41f054e) (w 0x2441da42a784ee 0x4ac165849d067a 0x6a44d680d08847 0x1e410e811d0386)) (q (w 0x230c29588a702fe 0xb2c24e82a5002e 0x24419983b481a3 0x2334726827701a2) (w 0xb2c3ff82d30782 0x3462118877093a 0xcce220844d0015 0x16a21dac76711a5)))) (q (q (q (w 0x132427988e90bfe 0x3a6444043c19012 0x148c31988e914b2 0xf0624b81910782) (w 0x2ee409d83fb0725 0xe4e09d83fb0256 0x554211c0fb04b1 0xe560ca839482ab)) (q (w 0x112c005887d0555 0x8b6116889b08a2 0x109624c82f30bf9 0x141a216ca0d1b45) (w 0x1cb451e8c4b099a 0x10be33c867b0da2 0x1c44b787231035 0x192c0908001018e))) (q (q (w 0x237a000c03d0cc2 0x1b2c4e1896f01ba 0x5b401e8001147a 0x606f842f028e) (w 0x37c000831b1a89 0x143460e80fc8003 0x3c0a3403d9896 0x19ec32c896f02da)) (q (w 0xf439687230da6 0xf60b28d6c801f 0xbba038c0090475 0x244ea40c78012) (w 0x3f600483ce81bb 0x9a2090c00906a5 0x244c9416d8012 0x60e00481828477))))))) (q (q (q (q (q (q (w 0xec2073c00901cd 0x2414f42698012 0xbbe00489b4853f 0xb5210fc009043d) (w 0x241b842d58012 0x48e004812286a7 0x2f2004c00900d5 0x13e40dd406b8536)) (q (w 0xa6e5a888808377 0x1fa21b8c4190835 0x225466143b18c5a 0xc6c0b183ee879f) (w 0x10be0d888ca8837 0x23a440484db0401 0x232c472842b11aa 0xec6f142019162))) (q (q (w 0xe7201dc8dd019e 0xec0a9805b19b6 0x1d441d883f309f2 0x1c94528872312de) (w 0x29426c826a873b 0xe744b78b6d0076 0x10ac1d887230e42 0x54c45888cb11ca)) (q (w 0x1e201dc7510116 0x2960ad815701d2 0x143439686d311d5 0x35f2074c8e50856) (w 0xa5c01d41578856 0xee3a883b1031e 0x232c472889502ad 0x1eac3a8812b05ce)))) (q (q (q (w 0x4ac17382b10076 0x1d4428680e91102 0x22c4472842b11aa 0xee46582011012) (w 0xea074c42b00b9 0x232c472842b00ba 0x9ec365403b9162 0x1d9202ec313066a)) (q (w 0x27c2278b830812 0x1eac045818f009e 0xb9c15882990172 0x202402e88810256) (w 0x1d440d888b10762 0x1d4423a8061009f 0x4ac0c782e480c3 0x24bc44080cf0f56))) (q (q (w 0x13c404805d14c2 0x1d44458803b00c2 0x220201dc8cb0762 0x1d440ff804f845e) (w 0xa240f440618762 0x239446588e900c2 0xefc00d864c80c3 0x62426780b30162)) (q (w 0x90c28481d3021e 0x199c4be8a9d058e 0x1b2436786d1122a 0xa9414681810862) (w 0x60c247409f8626 0x1d941ea809f0f56 0x237444e81bb0632 0x7fc440849b071e))))) (q (q (q (q (w 0xc4c21187510762 0xec40ff88811012 0x2ed204fc8e50ea2 0x90c0188509099e) (w 0xc614584311ad6 0x27c47281d91011 0x1eac63080308163 0x101c48d875712fa)) (q (w 0x33c36586cf0da2 0x4ac4048a110676 0x27c14480b11102 0xec444e88e500c2) (w 0x1d4401d88cb11aa 0x45408786428063 0x246c1238e6880c3 0x940e886cb00c2))) (q (q (w 0x2d6412c8335156a 0xa94404831316f6 0x237444e81ff1102 0xfb2012c3b10ea2) (w 0x28ac19d87ab04ee 0x1b2a04fc7ef0d96 0x2343d58a2b0fde 0x27e3a883b1013e)) (q (w 0x2c60dd83190ec9 0x102c440809f0256 0xc4012842f1012 0x1d4401d838f0936) (w 0xe4c027402591aa 0x1d440128191092e 0xc646a88e50762 0x64424b83930575)))) (q (q (q (w 0xc4c0aa83b10ea2 0x23a443780791012 0x125c1c988810062 0xec43a880250322) (w 0x6441c9829a8063 0xee1d88751092e 0xc401d801511d1 0x13e3a883b1004a)) (q (w 0x202418d83a5040d 0x23a401088810256 0x23540128751092e 0x220204fc04f11ca) (w 0x27c40481d906fe 0x9424b88d511ca 0xb9204fc04f0ea2 0xc6c71388810256))) (q (q (w 0x2a5c3bd86c31012 0x13c41c188e91bc6 0x27c1e083ff002a 0x64424b88d5009e) (w 0x13e3a883b1004a 0x13c0c886370785 0x27e3a883b1004a 0xc9c01dc03b11d1)) (q (w 0xec4012804f0062 0x4ac0ec88808063 0x2354472809f0012 0x13c4048191092e) (w 0xc43a883b1004a 0x5ec0f88bac8013 0xf041ff89490256 0x64402780310012)))))) (q (q (q (q (q (w 0xec43a88025092e 0x9647588808013 0x2022018c4db00a5 0x1d44043888100ba) (w 0x11d4020404f8012 0x232c458804f0ea2 0xd4411889ec8083 0x120a027c8e51162)) (q (w 0x14e18d8a97145a 0x13c004803f0075 0x25fc1ff403b8082 0x125c027803b0782) (w 0x241d887510082 0x232c5be82488077 0xedc474880916ea 0x126c1a3809103ae))) (q (q (w 0x2401d837b0ea2 0x1043b388e48083 0xc420b83868083 0xc9424780fb02f6) (w 0x126c474826f1102 0x24020880906f6 0xc646587510076 0x2df43b18045113d)) (q (w 0x1042ac8c810062 0xec24d882906f6 0x1f12004c7510012 0x2d8455d403195d6) (w 0x1f1a01dc0df0ee6 0x2400b8041817e 0x1fea022c03b0f9a 0x22bc4558885001e)))) (q (q (q (w 0x3e02287c101be 0xd4423989cd18b1 0x12540078030808b 0x3a43b9400f8012) (w 0x21e57587c0809f 0x12540078031009e 0xec1f3400f8012 0x351a018c087001e)) (q (w 0x15fc62f858f04aa 0x1dec36984a68077 0x53446b404f952e 0x21c06f8044810f) (w 0xec3e84087802e 0x2400b80870f8e 0x2bac02040878ee6 0x2acc43f4041802e))) (q (q (w 0x18a41a880d708e6 0x2324279863101be 0x2404380410f9a 0x11d410840418062) (w 0x22bc00b88a91156 0x18c40f740879166 0x229c043809f89e6 0x3c00480170082)) (q (w 0x14c400400f8062 0x14c3fd403191ae 0x14e51d8ce28083 0x201a043c49d0335) (w 0x19fc00840b380ba 0x1f9c0218109072e 0x63c06788070202 0x21fc095832302b2))))) (q (q (q (q (w 0xdc46d387a90166 0xd4458586e10e46 0x5c04388d311b2 0x5fc03c813b029e) (w 0x2322008c2cb093a 0x5c00888c3017e 0x572008c00f0012 0x1efc1a180cf1d16)) (q (w 0x1d4c2f085df1732 0xd4465a857f1ac2 0x4b2021c8d70bfe 0xee021803b111e) (w 0x33c3f3841b02ed 0xc8c0ac8191100e 0xd3c5a8887f0256 0x1dd433f893d0e66))) (q (q (w 0x1834104877b0ede 0x234c47385ff0a56 0x4ec0a780170076 0x1274165817f00f2) (w 0x127400b8011013e 0x3082008c00f0012 0x2dac6d187dd019e 0x5e401e81768077)) (q (w 0x33c3fd87dd0486 0x4ac1918159031e 0x1e7c1ab803b10e6 0x7046ca83cd036a) (w 0x19fc399875712fa 0x1ddc3bc88a70cb2 0x1844019877b0eea 0x22bc2958af3025a)))) (q (q (q (w 0x1e400888ab1152 0x5fc24e80170596 0x3c09d814f0012 0xee010840e8023) (w 0x4ac17582d70779 0x230c466802110ee 0x8600b849d01d2 0x4401d80170061)) (q (w 0x1bc450840318012 0x2ee42b9403b8322 0xbac01d839f05f2 0xc41e888830256) (w 0x44010817f093a 0x239a010c009001e 0x201a010c021009e 0x17f2018c8d30816))) (q (q (w 0x4ac17582191072 0xc201dc49d002e 0x1d9c01d887f002e 0x44004800f0042) (w 0x22bc02088b28043 0x22a40ec87fa8063 0xec43988af002e 0x3c00880210062)) (q (w 0x36c46b400f8012 0x8bc4d040118f8e 0x4600480170022 0x1eec441800110ed) (w 0x18e421282e9012a 0xe3c23a80110ae2 0x3702000c009001e 0x1eb41a58011811e))))))))) (q (q (q (q (q (q (q (q (w 0x176c51c84710043 0x270c21689e10d96 0x1f4448680df0d6a 0x8443d240318396) (w 0x178c238834b0022 0x5c51c80df056e 0x19643698571071e 0x2a5c3ba898d0ef6)) (q (w 0xe3c019403b85e6 0x4b451c8020807b 0x235c06f86510d96 0x4018803d0076) (w 0xbcc24c801708ea 0x12ba000c00f0012 0x239c010c3490ca2 0x385c35040018002))) (q (q (w 0x19646d1829308d2 0x1dec3b78d2b080a 0x7f430886bb0e7a 0x15fc09683c71ca6) (w 0x2bac3e487c70a56 0xb0404a82a5002e 0x6a415340318012 0x1d5c20b853519b2)) (q (w 0x1dd43bb83b90e66 0x4b404486110696 0x38342b9852b0afe 0x1eec17482271a1a) (w 0xbcc00b8aeb0f8e 0x3c00080310932 0x1d9c000c7730012 0x284447340218042)))) (q (q (q (w 0x401087d101be 0x1d9c00188c88043 0x1d9c3e6403185fa 0x3c00080210062) (w 0xa0c43f40018012 0x18642648a7f091a 0x1dec3b786c3127a 0x201c2ff8a970636)) (q (w 0xe3c31c803311ce 0xb2c24c84250276 0x6a402c82e28043 0x24462c8d950696) (w 0x89c53f40318afe 0xa94029825e8077 0x238c43c403d8626 0x1dd436987330062))) (q (q (w 0xc62bf86110ef6 0xc4403803d10fd 0xb2c17980210076 0x8624c80170122) (w 0x84018c0170769 0xf63b380208077 0x106004800f0002 0x21fc09582eb079d)) (q (w 0xec02088e7144e 0x2400780010042 0x10601380208077 0x2edc41783f91a69) (w 0x1804301833b0be2 0x1b2c391873d0d66 0x33c3f782bd141e 0x21fc175807b100e))))) (q (q (q (q (w 0x4ec0a784990082 0x1062958021035a 0xf402089091191 0x4010803b0062) (w 0x1ec2000c009001e 0x3e57587d103ee 0x8631780170545 0x2a018c05d0f61)) (q (w 0x3403a808101fa 0x175c2d1824f0b12 0x132420b823b0c4a 0x1eec17485070a1a) (w 0x369c3c5829d0062 0xb4c1a88b0b0e46 0xc63e080170c5e 0x1cdc32c89e102f9))) (q (q (w 0x1f1c0188e490e72 0x1f12018c7c1002e 0x3c57580310042 0xb7a010c0010012) (w 0x169467581ed04d2 0x86c22383090f16 0x1b2c00583351456 0x256c20187ef09ee)) (q (w 0x1ec402e87bb07f6 0x18bc2fe8c3d15d6 0x842b18499001e 0x3e0008009002e) (w 0x865ba802f0fe9 0x220c018c05d1015 0x127423a833d0042 0x178c520403b8276)))) (q (q (q (w 0x22a42ff81ad0746 0x106205880a807b 0x1dd43fd87331c91 0x5c54b8b75007a) (w 0xbac271403d8076 0x33c37887ad0256 0x174530892f1106 0xec01e88b31016)) (q (w 0x2d4443b403b893a 0x12741ba88cd067a 0x7dc400403d8076 0x39243fd4043802e) (w 0x1dd4399804303ee 0x1a021c03d152e 0xbac1cf82f91772 0x1eb444181950256))) (q (q (w 0x6b434e861d1696 0x22cc46683f10e72 0x5c01d803d0086 0x3a4a01dc17f093a) (w 0x21e440082a50626 0x36440c7840d007b 0x22a409a80e10f4a 0x127401d83c5002e)) (q (w 0xec01383c48087 0x249a027c043093a 0xf5404d800b037e 0x32ac09483bf000e) (w 0x27840ce82e506e2 0x1cdc023818f0dc2 0x33c6c2879907ea 0x4d456f8e49035a)))))) (q (q (q (q (q (w 0x4ec0a7887301c2 0x140400b82ab02fe 0x10c24e803b078a 0x1e02784750ae2) (w 0x230c00a84110fc5 0x12741e280171152 0x104400a87d88087 0x10c013887710e6)) (q (w 0xec1e2838b000e 0xc2003c49d002e 0x5609d8475005e 0x8609d84750041) (w 0x4ac5aa8bb114fd 0x2a5c3b7893d0042 0x1c24e856305a2 0x132407784128043))) (q (q (w 0x4ac4ad8a7f02b2 0xb2c00a80211106 0x86003849d0122 0x26e45aa826d05b9) (w 0x5c09582eb1846 0x3a6402088d6805f 0x545bc4031802e 0x560038021005e)) (q (w 0x29fc0d984c9061d 0x21dc3c3846106ae 0x2d440718a9508e6 0x1dd43f0893d131a) (w 0x17fc54b80d10ede 0x5c1ba88cd1186 0x1c00a813b029e 0xfba018c0310043)))) (q (q (q (w 0x1fd44028b9b0636 0xf540d6852b0f02 0x17fc1bb81330fde 0x21dc44188790c6a) (w 0x54010802f0062 0x4ec0a7849d002e 0x2a00ac0070ac6 0x115427b83b907d2)) (q (w 0xc243cc8629011a 0x1fbc36583351456 0xbac61e803d004e 0x54743862f078a) (w 0x3c24e80070ac6 0x600480170002 0x93c01582cf0c51 0x8cc14c8d8d04a2))) (q (q (w 0x42003c6330476 0x389409c40098466 0x357c306400f84ca 0x1c8c390891b1222) (w 0x84c1ee4011953e 0x2c2c4f087230ef2 0x18043764015860e 0xc2c1b98c190a7a)) (q (w 0x1dec3ba811b0682 0x23ec55682130a06 0x15fc38687230c22 0x35422f82a504f6) (w 0x12ca010ca6101ca 0x3542013c4df02ca 0x38d2015ce1f06a2 0xbe0c881a10aa2))))) (q (q (q (q (w 0x1f0a018c4d50fa5 0xee000811f15d6 0x306401182450cc9 0x61c3c38431084e) (w 0x8e0718b151796 0x10625282f305a1 0x8c4f0877918b9 0x8e0a780e31276)) (q (w 0x8c071831f12e1 0x1b62011c03b15d6 0x1f9c00087df0062 0x18b43f040238046) (w 0x47c3e140238046 0x1f8c1b38b2a8063 0xa01dc2a5002e 0x18c401d87dd0082))) (q (q (w 0x1f8c3f3822f0fd6 0xe543c6403b802e 0x1c0c1a880fb0a36 0x1f8c08587af0946) (w 0xca021c2e9002e 0xec3ec804315d6 0x8c2f480010fbe 0x1f9c3b3862d0fce)) (q (w 0x10f400540238c5a 0x10e00b86ea8077 0x2c2c4888b9f08f1 0x14143918721018a) (w 0x10c54f80110416 0x233c5de88a90856 0xc413985e9002e 0x2ce2008c00115d6)))) (q (q (q (w 0x2fc308877912fa 0xc413980110afe 0x2002008c00115d6 0x18443bc897d0972) (w 0x82021c0170afe 0xd7438f801509d2 0x5622f838f054a 0x1fd4093816b1121)) (q (w 0x1294165809102b2 0x33c17980170292 0x17a40218a61002a 0x53c00082730062) (w 0x213c401801115d6 0x2bac00082730062 0x1e3c01b40118ece 0x12e46d380fb0f52))) (q (q (w 0x117c38687231b76 0x22bc53080cf00e6 0x5c469802302ea 0xb2c00088bd08be) (w 0x4446487730bd2 0x5646ab8806802b 0x12940488a61019e 0x117c2f482cb002a)) (q (w 0x23243b98001117a 0x22f446484b50022 0x982008c0010022 0x5c45b88b91112) (w 0x17a4000811f0f86 0x860fd87b0802b 0x2bac019892b0029 0x79200ac0110bd2))))))) (q (q (q (q (q (q (w 0x64c15c83331c06 0x425688bc8067 0x8e41cd4037802a 0x219c12d81ea8087) (w 0x22bc59b852b06a2 0x226400b88d3177e 0x5400088bd01be 0x239c09d80030bd2)) (q (w 0x442f48015006e 0x5c38188d28007 0x33c3898806809f 0x24443f815d062a) (w 0x3ec02788af0026 0x4e3e682cb014a 0x239c11b8703115d 0xb2c05280fb0026))) (q (q (w 0x644251801711a6 0x1b401540138f9a 0xcc45787a917be 0x239c31881e7046e) (w 0x128c0c88013006e 0x5445e80030f9a 0x17a400080230022 0x4656080dc8007)) (q (w 0x4e4818ce10ec1 0x20045a78965112d 0x2bac01885e9002e 0x9744d140158002) (w 0x17a40018aeb0f82 0x5c1a8820e8047 0x457580310bd2 0x161439e845c8057)))) (q (q (q (w 0xb0c58584cb09a2 0xd9c570835102d2 0x53c00185af0056 0x4575803108be) (w 0xdd43e480208057 0x17a4001802b04e6 0x860008aeb0062 0xce5f680730e79)) (q (w 0x1eec17482dd0386 0x1f1c38180fb0042 0xc422f801706ea 0x4575802b04e6) (w 0xf92010c0030bd2 0x128c31a8b1b0fda 0x8407c8014806f 0x560008aeb0062))) (q (q (w 0x17a400b8e2f0f8d 0x840008aeb0062 0x57402d847e809f 0x1d8402381910d2a) (w 0x33c06a80e51b22 0xbac0708351035a 0x840a7801710f2 0x17a402784a3002a)) (q (w 0x4575802b04e6 0x148c2778036802b 0xd140c884a30c6a 0x52015c191031a) (w 0x2bac01880211c5e 0x12e43d840158002 0x385428340218e46 0x161432b8306806f))))) (q (q (q (q (w 0x9ec010404786ae 0x860008aeb0062 0x13e0008aeb04e6 0x1c7c4b78cb70ddd) (w 0x26f426f84e50d76 0xd743d8866b112e 0x268c17487bb054a 0x1f1c22f814f009e)) (q (w 0x543e087c9002e 0x2bac01885e90006 0x271c3e8404f8002 0x5c000801280a7) (w 0x6b42f480030ac6 0xedc0ea838c8027 0xcc4101830900b6 0xa1c00986cb0d2a))) (q (q (w 0x1e6c0a581930f16 0x18d4011845100a6 0xc44010827312aa 0x158c02781ad033e) (w 0xc400b87c70f82 0xc00a800115d6 0x81401640138bd2 0x457580310026)) (q (w 0xb413d80548043 0x457580310026 0x31b401b40218042 0x30c2011cad30e3e) (w 0x18bc020802d04f6 0x5400980030042 0x457580310bd2 0x298439180228043)))) (q (q (q (w 0x11c01081ad04f6 0xc422f814f005a 0x86009800115d6 0x17a40098e9906e9) (w 0x1fea011c0210006 0x67c0678ebb0eaa 0x1f74011887305d6 0x5422f88b30c5a)) (q (w 0xc2f4801306ea 0x457580310042 0xc401180b6805b 0x308c175800115d6) (w 0xc0108635005a 0x202a011c5e90026 0x6440a184c90cd6 0x117c441893f0fd6))) (q (q (w 0xbac0008aeb0062 0x8431a802d1846 0x8c2f480130006 0x308c175803c8047) (w 0x18d400a80171152 0x4c2f4802106ea 0x18d401540178006 0xd8c0cf402b8946)) (q (w 0x2bac0188375002a 0x84011802b0002 0x562f480030026 0xb649f840b0fa5) (w 0xbac0168d85033d 0x5c01580151846 0x8431a83750046 0xc2f4845f0026)))))) (q (q (q (q (q (w 0x60008aeb0062 0x92a001c1db05b1 0x112401d40138896 0xcfc048832e802b) (w 0x78c02b8552802f 0x8e00081a68043 0x2d1a013c465004d 0x99a015c8090f0a)) (q (w 0x2c2016c27d010a 0x269a018c49b071e 0x23ac55886c90bba 0x360c2a040378626) (w 0xd42f0801f0a86 0x24544f38697058a 0x1b243668115021e 0xc4c5128cfd07b2))) (q (q (w 0x1ca200fc1cd0512 0xefc1118e9103a6 0xc4c60e80c91866 0x141c28683f7020a) (w 0x107c5da8b52806b 0xc7433985db08c2 0x50459f82cd0642 0x9f201dc1051866)) (q (w 0x7201ec0770106 0x23ac27386cd0b06 0x23aa00ec1050626 0x415f404180ce) (w 0x13e00080ea808f 0x6da029c00101e5 0x406340558002 0xa6000802880af)))) (q (q (q (w 0xbd202ec00105e1 0x418140678002 0x1ce000830480db 0x1f9203ac0010241) (w 0x407340778002 0x20600080ec80f3 0x3c2041c0010591 0x407a40878002)) (q (w 0x26e00082f6811b 0xbb204fc0010699 0x40a840a58002 0x2ce00081728163) (w 0x87a05bc0010379 0x407b40b98002 0x31e00081b8818b 0xde2068c00107c1))) (q (q (w 0x409740d58002 0x24e000809281af 0xba000c00107a5 0x1840e2402f8c66) (w 0x150c1fe8a4880c3 0x9f206dc5d915ae 0x73c59f408d811a 0x1924031813c81bf)) (q (w 0x177456a86a5039e 0x246c33182c7185a 0x1b340e881d3122a 0xce439486c90d96) (w 0x72031c0c9051a 0x255a00ecb4703a2 0x8d450d8a25082a 0x245433c86c9185e))))) (q (q (q (q (w 0xc4c064801d0d82 0x237446a8809020a 0x202408c8cd6803b 0x4ec7598b3e81c3) (w 0xe12071c8bf08be 0x19419c40e5962e 0x1961578c4d1912 0x1cb428683d70869)) (q (w 0x19cc33d896f1236 0x328c35086db189a 0x2714143828104f2 0x10a421040e79952) (w 0x19ec396850d183a 0x2bd2032cd3300ca 0x1b44331897d0316 0x19618680650d9a))) (q (q (w 0x141c60e83f70175 0x25bc48d897d0a1a 0x19419d86cb0da2 0xbbc5a04065938a) (w 0x2440ac804f00a6 0x330205dc49b0466 0x2dc016811d0b8e 0x8cc094812502f6)) (q (w 0x126c05280910176 0x198c4be80d8805b 0x1b2c36686d112de 0x13c029827c81b3) (w 0x4ac24d809102b2 0x1c2074c0d7018a 0x17402382ff018e 0x176068827d009e)))) (q (q (q (w 0x232075c0b704f9 0x49407540818102 0x24405d837d00b2 0x125c22882b50466) (w 0x2ee41c44059814a 0x5c02c408d82b6 0x8c0fb8808802f 0x8d4585867280b3)) (q (w 0x31c428b40bb86a2 0xd4460940eb92de 0x3ac20e8c4481db 0x1b2c366810314a2) (w 0x3ae1a88aaf0caa 0x3b609d8eb301d9 0x4ec759835113f9 0x3c60e4895081df))) (q (q (w 0x4da079c9290289 0x19c046817b00a6 0x191c342805480cf 0x27c05287ce80ab) (w 0x27e27d8d0e811b 0xd845fa85b512a1 0x35dc40483b30626 0xf341a587ab002a)) (q (w 0x279c399875718b2 0x18443b787750eee 0xa442bf80911102 0x272401688e50c76) (w 0x22fc3e788e90a76 0x31ba00ac0590a02 0xa3c2ce858704aa 0xcdc354874d18ea)))))))) (q (q (q (q (q (q (w 0x143440483130702 0x1c8c39e83711b4e 0xd4458586cb0dc2 0x25400a88b1017e) (w 0x5602c888111ba 0xc4c00b892311c9 0x239200bc8091102 0x22c41a8851b044a)) (q (w 0x19c0ca87ab002e 0x22fc00a88cb092e 0x14ec04688e90f9e 0x25f401a401580b2) (w 0x5e35d86c118e2 0x2d1c0e7858709cd 0xc4c61980c9002e 0x237404a8809020a))) (q (q (w 0x5e00a8881071e 0x9fc5a381310d75 0x71c51281cf09b2 0x166c4f4857f0076) (w 0x3240e78390805b 0x2024082803b005a 0x237404a801713d2 0x57a00bc0151102)) (q (w 0x1fc060809f097a 0x260c0c9845303e6 0x18c13b87ab16fe 0x237404a8313144a) (w 0x2fcc24984f30a76 0xc9c47280151102 0x22fc47480171196 0x38c4692402d80b2)))) (q (q (q (w 0x1b2436589151236 0x23942bf8809005a 0x23a400b88cb064e 0x16400a8881117e) (w 0x6c1fb8c98802f 0x143428382410156 0x19cc391833b028e 0xf7c0c380d901fe)) (q (w 0x1fa409d8eb311ba 0x59c05e401b80b2 0xa7449285d704ea 0x8cc0cb808f0012) (w 0x27d4069837d08a2 0x8cc3198451045a 0x3fc47240098926 0x5c00d88cb0012))) (q (q (w 0x23a400a813b071e 0x2022004c059117e 0x220446e8095016a 0x5e00a80091162) (w 0x2fec2f18cc701bd 0x245448d8d25168e 0x32401286c90d96 0x220446e8095020a)) (q (w 0x18cc00a88bf09e6 0x5c46588e911ca 0x220400e880900b2 0x2445880150a76) (w 0x1dc44724009812a 0x22040708008802b 0x31419580028013 0x22c41a88cc88007))))) (q (q (q (q (w 0x1f3c00080e90612 0x2afc15840178012 0x23a406280c7016e 0x15c023401b80b2) (w 0xab4632401d8102 0x13641ed80af02c6 0x141c60e850d02ee 0x1b2c391867f066e)) (q (w 0x961ef8109030e 0xe3c01284011195 0xa6410b800c804b 0x23942798dc90c66) (w 0xda402284ab0afa 0xc2401288b1047e 0x9f416e82db0562 0x202444e88dd157e))) (q (q (w 0x1fa400b813b1d66 0x31406b801b003a 0x244748003117e 0x92006c0590a76) (w 0x3acc404889d11ba 0x743f480170276 0xc45f80d70036 0x23a406282db0612)) (q (w 0x122012c0590012 0x29c1b2810300be 0x1a1c350865b0c7a 0x1dc0b081630d0a) (w 0x19fc5db836b02ee 0x1c2437f87050b0a 0x22c41a88c0f06d2 0xac40e1823d004a)))) (q (q (q (w 0x14ac44e88dd05ba 0x5c09d8eb31012 0x35c00d801d0fd2 0x23a400188bf018a) (w 0x16400680190012 0x1544e783ba804b 0x5e429a8163048a 0x1ccc3ab836b02ee)) (q (w 0x1dd43bb83570cfe 0x15fc30883970ef6 0x14ac44e88dd11ca 0x5c09d8eb31012) (w 0x35c00d801d0fd2 0x23a400188bf018a 0x16400680190012 0x4fc056850c805b))) (q (q (w 0xf7c0c386730e46 0x3543d5829f1196 0x3acc0448233034a 0x743f480170276) (w 0x22fc06280d70036 0x3400488e90006 0x164016802501f6 0x5dc1d38076805b)) (q (w 0x1c1402f867f176e 0xd4460780ef0e12 0x9407d802d1162 0x1fa4759800d0032) (w 0x5c09d801b003a 0x31445f80d71012 0x23a4001852b113a 0x19da006c0590012)))))) (q (q (q (w 0x54c08e84a1075a 0x22c200bc09102b2 0xf2c05480170066 0x334126825302e2) (w 0x9f403a804f008e 0xca40e181df018e 0x1dac16d80730562 0x23a422f8003018a)) (q (w 0xeac01c401780b2 0x5640b68253023a 0x21402982db0562 0x6e05b80c501a2) (w 0x23a4003835b0951 0x2392012c059010a 0x26c01287ab0e16 0x3ec6b788cb12a6))) (q (q (w 0x117c23a838f0036 0x1f3c06280171012 0x16400488e9001a 0x1cc4f38d80802f) (w 0x1c0c55c80fb0dfe 0x117c3e780171162 0x7200bc009001a 0xac416e80c703be)) (q (w 0x228a00dc003018a 0x31c10a827706a6 0xb64184832901ba 0x22c406281df00fa) (w 0x24474800d0e06 0x2580b2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118210252169369),(1,140200014897192),(3,631422266118210464406104506408),(4,136351656501288),(5,14631420108),(6,136346354761768),(7,21194349771408048688743261454445641158048378658952),(8,633902378027517761154866208951),(9,132506252427473),(10,1117024653144416278),(11,136346354384920),(13,1148518520830738472),(14,828757999954927750),(15,279805581891515294967239352351),(16,1044962117277507624),(17,249),(18,1116966931535298582),(19,1878051078231285789),(20,103366442164357),(21,136343133143065),(23,77078171670984388569702553),(24,77078171553879253385945238),(27,3691298847),(30,110510717673609),(31,1148550411634614487),(32,32040113216937033155731481),(33,562200970590548374912936012309507575562265),(35,103366442385556),(38,7969930299079092658311),(39,10268876947),(40,13825794191),(41,10268876933),(43,12685000861),(44,127),(46,532371950037404646463723585576),(48,65969227100266820102851095985805058052),(50,2271892348216201967726025460932633),(53,72845455256518530608234632),(54,100617059246230),(56,12483674284),(57,100616455266454),(60,109413689139349),(61,631414709962808406561548083348),(65,12416639129),(66,84121834528808),(67,10537345173),(69,84122371432488),(70,12415467544),(72,110511187370024),(73,72543851211628244825677864),(74,1491011),(76,347129225215856800033094640757669719318569),(88,74961333821383394848874628),(89,6383294111765681569937),(91,11074052136),(92,1148536114761793689),(93,328793011448389640),(97,7139670653092861137406694479200287),(98,12416639016),(99,11611185192),(104,846777895284154408),(105,9445881507353758081184),(106,8892375579808234537000),(107,118209782013992),(109,487305287266731203962840714563190438346790),(110,140200551833772),(112,16643711031),(113,1117010365801242646),(114,549710667369576947112655380521),(115,277330608913110584066379603993),(117,32039227723668153690169361),(118,1116978474394001416),(120,487302628465916383112015735567851152810023),(121,423386195406536712),(128,6510190665),(137,9445746394416463192209),(145,70124671235671302234996776),(183,77379554490088964775714969),(209,72846340934452039239540872),(221,77078171553880899432136776),(227,3984933620765855834137),(235,77077876478037715384999976),(238,8892371076208741384232),(240,127005875298344),(241,127004801294376),(246,1035923583015108649),(250,8560118003803140194344),(262,62127306154009),(266,6789194543930004275240),(269,96723511450686485371355341),(270,8560118009300832550952),(272,9445881519999886803046),(277,229253677875220),(285,1153061707239055532),(289,1585329197751590943),(299,1148544913673740489),(305,368681),(312,53332085645337),(318,9798992004),(322,9408879927867479810249),(331,97318390079528),(334,132503030603816),(335,9408924968811555643564),(336,262474421489161483201370275844),(340,9408879932815282135190),(345,1148544913606688958),(353,7248429129),(362,472950223541218124266982146088),(368,72846082459334432886194312),(387,22817726532),(403,9408924968811555791005),(406,62127306121233),(415,132506789404712),(419,128108608430120),(426,1148550411231879358),(429,72846082630497610763542661),(431,1117024664621465641),(437,10478867612346721460255),(438,1080982120351064196),(448,122416726221243987178045471),(458,68010047175509187746734120),(460,9445746393866841956508),(464,1148541614467506329),(468,100615582834820),(484,6490650879657268016648745268994079),(497,1148550411634270248),(501,1148550411634614462),(511,1117016417478754461),(596,1148554259522642124),(604,193520556761119),(734,436900846270750756),(775,1040449723772100743),(804,1823994134176776196),(810,279245718563242001),(815,178283314408939000453610389508),(831,3547421),(844,1771072098453726347272),(856,77077913344508114605678737),(873,3547457),(882,3481929),(887,14610298737421724516418),(897,56630687899670),(920,27985281092),(949,1116993323170717828),(961,27985141833),(973,1148550411701723343),(1005,21476401329),(1036,27984994340),(1050,77380144799411771630887057),(1080,7969822202789545279623),(1086,1148550411634614491),(1141,21475287071),(1145,9445818464106941382860),(1155,963853893275656326),(1160,3383639),(1162,3383607),(1165,3416445),(1169,7583809553),(1170,9445818464106941382853),(1178,186922815430681),(1186,1117003218775326857),(1194,119303454654488),(1198,136355548766295),(1207,3416405),(1214,3514721),(1239,262470492037476332793191841836),(1253,119307279974472),(1264,3514709),(1266,53332152672281),(1267,3383655),(1268,925741),(1270,7583973449),(1289,3113073),(1294,77077913344508114605703313),(1298,175925551824927),(1301,21475172369),(1320,3449161),(1321,3579091732649990455304),(1334,136355548684361),(1348,72845197002109746018394248),(1380,51682885156884),(1387,1612356293946564646),(1388,369308914816286728),(1399,136345952116791),(1402,1261030437330010129),(1412,884784),(1413,3416132),(1419,122060287959063),(1430,136351656452183),(1440,8560262138234951344264),(1474,25502367857),(1477,9408924968811555397777),(1520,29058646064),(1533,93701196901639459355156502),(1539,925737),(1541,27985322020),(1545,37385073229832),(1546,136345952116804),(1562,16643514423),(1564,11843233081519421972505),(1567,8781695141207252517064),(1573,193521630584909),(1584,3113019),(1592,3416141),(1600,1148550411634532553),(1604,21475319839),(1616,3113051),(1621,22817759300),(1626,27985322057),(1650,423386195406536724),(1654,25502253147),(1655,7584096329),(1662,3800308532600855928854),(1670,8191327264457543311495),(1677,12987985061900918005828),(1685,1396172513025081391),(1692,1148538315999994054),(1706,53332152672278),(1747,193520556646417),(1783,14906410421716353761321),(1797,175925551816745),(1798,999917878961954963),(1815,56630687899689),(1867,27985068109),(1881,136349912072213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x31c06e830100e1 0x9413e801d0196 0x41c00180570036 0x2406288e91012) (w 0x6e02c800d002e 0x1de40038a1311c9 0x2b644f084c900b6 0x1fa475989351592)) (q (w 0x232c38188b10036 0x117c40489e5020e 0x2447480170276 0x197a003c059001a) (w 0x11f4150836f012e 0x41c1b5816115b2 0x244422f889d11ba 0x19fc0bc81770dfe))) (q (q (w 0x3acc3f489350e12 0x641c788090276 0x1c00280b7003a 0x2447480c50006) (w 0x6602c8017001a 0x22c41b383510085 0x1bfc38286e50032 0x2dc00e87e9126a)) (q (w 0x3400b8007000a 0x2274474852b0006 0x16400482c1018a 0x78c17d805c800b) (w 0x35410e80710566 0x1324045829d03ba 0x1c8c6d385070f56 0x232c45883511616)))) (q (q (q (w 0x235419f803f1902 0x23445f88e9000a 0x2392003c0590f9e 0x1c0eb88b119de) (w 0x23a445f800511aa 0x248a004c0590f9e 0x24c40487ab0626 0x239400488cb09e6)) (q (w 0x220447487cf000e 0x2022003c059117e 0x25464088b10082 0x232c003888111ba) (w 0x22fc00288d5007e 0x1c8a004c05911d2 0x2e12006cc4b18e2 0x1b2c48a891b17f6))) (q (q (w 0x133c26c83c90d92 0x15fc08281c70992 0x25431d800d1012 0x1404474888111ba) (w 0x164003800911ca 0x23ac65a86ca800f 0x232c12b88b11012 0x235444088e9000e)) (q (w 0x2447288bf000a 0x26596800780b2 0x249461f80910345 0x18cc43e80130f36) (w 0x23a446a833f0b3e 0x11d400280091196 0x3602c87cf000e 0x654229800f0729))))) (q (q (q (q (w 0x128418989230f56 0x22041a380911012 0x1400488cb11aa 0x1f3c046800708ea) (w 0x1a007c00d11ca 0x3c458800d14da 0x86c2648c38801b 0x4c61a88f30c4a)) (q (w 0xcfc2cf863310fa 0x2446588e911aa 0x1c0028881001a 0xc4c00a400980b2) (w 0x2204006810d1012 0xa2003c009000e 0x31405b81f50246 0xb54068400983c2))) (q (q (w 0x3606283a9010a 0x1fa41a3820d1161 0xdb400e8009001f 0xf8c472800301ae) (w 0x374063800d0f9e 0x78416e82d911d2 0x2602c80c511aa 0xa5c458832d0f55)) (q (w 0x12c0108215068e 0xf8c4728047120e 0x31c00680090f9e 0xb7416c88e901ba) (w 0x1c06288d503c2 0x3a004c059000a 0x1f3c004812300ae 0xb6406e80c7001a)))) (q (q (q (w 0xf8c0f088e505ba 0x31447488d50006 0x8c02c8005000e 0x73469580da8007) (w 0x1600180590bba 0x232a003ce0b0005 0x23a2004c00304e2 0x73401b400d80b2)) (q (w 0x320446a88090006 0x3e00688b11102 0x6bc00ac0610ddd 0x302c4f4824319da) (w 0x1b2448a83130afe 0x1b444be86cb1236 0xf540018289144a 0xdec1428d390016))) (q (q (w 0x227446e801f11aa 0x22c43e789cb1102 0x202400188e5117e 0x2400688bf001e) (w 0x22044658aef1196 0x26bc3c187228017 0x98c64480070186 0x7e452940078006)) (q (w 0x1c26c84190b7a 0xc0808351144a 0x6bc68d8014800f 0x2064528897d1956) (w 0x1b34368891512de 0x40400386c90d96 0x227446e831304c6 0x2204404800306a2)))))) (q (q (q (q (q (w 0xd7a003c00b1196 0x2d04051844900d6 0x2c44a2860f0332 0x1e4027805104fa) (w 0xc40dd808700a6 0x4ac05c807b05ba 0x243e789cb0106 0x344588007117e)) (q (w 0xc246f7400b8006 0x45c08882db0c92 0x31841ac8d5501f6 0x1b4c4b7891b060e) (w 0x202425c872d0e46 0xc44e88dd0106 0x1cb40328be0801f 0x202400184b901ce))) (q (q (w 0x23742d7800f0f9e 0x232c0058007113a 0x2e465800b12ba 0xe040018c891bdd) (w 0x237458586cb0e46 0x20244658351113a 0x243e780010612 0x30540058007117e)) (q (w 0x6465800b06a2 0xa1c1898b1719f9 0x23545c587ab1012 0xc27984931902) (w 0x1c01587ce800f 0xc64088d5039a 0x13cc18980e4800f 0xc00388e50926)))) (q (q (q (w 0x22c412b88d51012 0x1e00680011102 0x2a404e803d00d5 0xe6411480d3032e) (w 0x1144193829f0c66 0x3434706827d0742 0x4249800d09e6 0x2e60388e48013)) (q (w 0x1c004800f8006 0x38445f40079162 0x12a429340099102 0x26ba00ac1930226) (w 0x139426f81ab1d2e 0x1a64339830d062e 0xa1c57a865501e6 0xc083845f00d2))) (q (q (w 0x2a241d7879a802f 0x64c358823b07fe 0x662288633002a 0xb840c2829500ad) (w 0x3394050805b019e 0x1324254850f01e6 0x1eac0c980150032 0x114444e88dd002e)) (q (w 0x22fc40481070c66 0x4200ac02f0f9e 0x11441f5859f0ab2 0x3c456b40118c66) (w 0x318430686250b1a 0x16144f3891b004e 0x28ac58486c90d96 0x237441a87ab050e))))) (q (q (q (q (w 0x1fa413188bf0c66 0x22c400888d5002a 0x400680070012 0x8ac36540178006) (w 0x21c41a58335019e 0xb6c0f6804d0612 0xd6c3b5806d00e6 0x117c04180170952)) (q (w 0x240088451117e 0x3400380011162 0x41c07140118006 0x25540084017917e) (w 0x5428080170f9e 0x445880070012 0xc0058809001a 0x5bc0098526800f))) (q (q (w 0x2ea004c4970322 0x1f3c404800300de 0x18cc27980070012 0x2600688810002) (w 0x18342c280050441 0x279c48d87311942 0x237436486cb122a 0x3b2002c5af113a)) (q (w 0x1eac5c587cf00de 0x220400480051456 0x18cc279800706a2 0x16001800d0002) (w 0x2600188dd01d5 0x26405982a907fd 0x1eac0678193143a 0xd5418480091826)))) (q (q (w 0x1f3c03780ed1012 0xd4400283a1053e 0x3400084f3000e 0x189a002c00f0006) (w 0x18cc00985d30fb6 0x2394365887d0b3e 0x27b4585857d11aa 0x22fc22f82c31c5e)) (w 0x340038351000a 0x1180030002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h30 h32 h42 h44 h46 h50 h52 h58 h59 h62 h64 h79 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3974 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1014 u28 28) u52 52),Z1983,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z179,(R Z4062 u60 60),Z179,Z179⟩,(R u32 Z1193 32),(R Z2196 u59 59),Z3465⟩,⟨Z516,(R (R Z1496 u89 89) u125 125),Z2435,Z3708⟩,⟨Z720,Z1808,(R u62 Z2767 62),Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3997,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),Z2020,Z3246⟩,⟨⟨Z288,Z4101,Z288,Z288⟩,(R Z1230 u96 96),Z2267,Z3521⟩,⟨Z538,Z1570,Z2483,Z3758⟩,⟨(R u21 (R u1 Z847 1) 21),Z1847,Z2838,Z3908⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4020,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1079 21),Z2046,Z3319⟩,⟨⟨Z404,Z4132,Z404,Z404⟩,Z1341,(R (R Z2376 u106 106) u126 126),Z3578⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u52 52) u59 59),Z3789⟩,⟨(R Z934 u114 114),(R u101 Z1889 101),Z2891,Z3928⟩⟩,⟨⟨⟨Z151,Z4041,Z151,Z151⟩,(R u21 Z1142 21),(R u57 (R u42 Z2070 42) 57),Z3357⟩,⟨⟨(R u42 Z477 42),Z4160,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1422,Z2398,Z3653⟩,⟨Z619,Z1765,Z2683,Z3837⟩,⟨Z971,(R u101 Z1932 101),(R u57 Z2927 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3978 u60 60) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1021,(R u101 Z1988 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z183,Z4083,Z183,Z183⟩,(R u32 Z1200 32),(R (R Z2217 u105 105) u123 123),Z3495⟩,⟨Z520,Z1553,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3715⟩,⟨Z742,Z1813,Z2795,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4003,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),Z2026,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4107,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 Z1245 57),(R Z2273 u106 106),Z3550⟩,⟨Z547,Z1592,Z2487,Z3762⟩,⟨Z883,Z1854,Z2855,Z3914⟩⟩,⟨⟨⟨Z113,Z4025,Z113,Z113⟩,(R u21 Z1086 21),Z2050,Z3325⟩,⟨⟨(R u65 Z434 65),Z4137,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1365 u28 28) u59 59),Z2382,Z3614⟩,⟨Z597,(R u101 (R u65 Z1698 65) 101),Z2630,Z3821⟩,⟨Z943,(R u101 Z1894 101),Z2903,Z3934⟩⟩,⟨⟨⟨Z158,Z4046,Z158,Z158⟩,(R u85 Z1157 85),(R u42 Z2126 42),Z3412⟩,⟨⟨Z486,(R Z4166 u60 60),Z486,Z486⟩,Z1429,Z2406,Z3660⟩,⟨Z650,Z1774,Z2693,Z3861⟩,⟨Z983,(R u101 Z1937 101),(R (R u122 (R (R Z2998 u106 106) u114 114) 122) u126 126),(R Z3958 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,(R u101 Z1998 101),(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z187,Z4089,Z187,Z187⟩,Z1214,(R (R Z2222 u105 105) u123 123),Z3506⟩,⟨Z525,(R u32 Z1558 32),Z2465,Z3721⟩,⟨Z816,Z1819,Z2812,Z3898⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4009,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1065 85),Z2031,Z3296⟩,⟨⟨(R Z377 u16 16),(R Z4111 u60 60),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1288,(R u37 Z2290 37),Z3566⟩,⟨(R Z559 u79 79),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R u50 Z2560 50),Z3776⟩,⟨Z900,Z1865,Z2862,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4030,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),Z2054,Z3331⟩,⟨⟨(R u42 Z463 42),Z4149,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1373,Z2387,Z3618⟩,⟨Z608,(R u50 (R u42 Z1726 42) 50),(R Z2643 u113 113),Z3826⟩,⟨Z954,(R u101 Z1901 101),Z2908,Z3939⟩⟩,⟨⟨⟨Z164,Z4052,Z164,Z164⟩,(R u85 Z1168 85),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3432⟩,⟨Z497,Z1436,Z2413,Z3666⟩,⟨(R (R Z668 u69 69) u79 79),Z1787,(R u37 (R u21 Z2710 21) 37),Z3874⟩,⟨Z989,(R u101 Z1941 101),(R u122 Z3092 122),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3991,Z35,Z35⟩,Z1038,Z2016,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z270 u5 5),Z4095,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1221,Z2257,Z3512⟩,⟨Z531,(R u32 Z1562 32),Z2475,Z3752⟩,⟨(R (R Z827 u79 79) u96 96),(R Z1841 u52 52),Z2824,Z3902⟩⟩,⟨⟨⟨Z87,Z4015,Z87,Z87⟩,(R u85 Z1073 85),Z2042,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2317 101),Z3572⟩,⟨(R Z564 u79 79),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3783⟩,⟨Z920,Z1870,(R (R Z2880 u52 52) u64 64),Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),Z2058,Z3339⟩,⟨⟨(R u42 Z472 42),Z4154,(R u42 Z472 42),(R u42 Z472 42)⟩,(R (R Z1389 u89 89) u123 123),Z2391,Z3644⟩,⟨Z615,(R u50 (R u42 Z1732 42) 50),Z2679,Z3830⟩,⟨Z962,(R u37 Z1908 37),(R u57 Z2923 57),Z3945⟩⟩,⟨⟨⟨Z175,Z4058,Z175,Z175⟩,(R u32 Z1187 32),(R (R Z2191 u44 44) u59 59),Z3437⟩,⟨(R Z510 u106 106),(R u21 Z1461 21),Z2425,Z3689⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z1797,(R u101 (R u85 Z2736 85) 101),Z3878⟩,⟨Z1001,(R u37 Z1961 37),Z3097,(R Z3968 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3975 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1985 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z180,Z4064,Z180,Z180⟩,(R u32 Z1196 32),Z2201,Z3467⟩,⟨Z517,Z1532,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3710⟩,⟨Z722,Z1809,(R u62 Z2768 62),Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1052 21),Z2022,Z3247⟩,⟨⟨Z289,Z4102,Z289,Z289⟩,(R Z1232 u96 96),Z2268,Z3522⟩,⟨Z541,Z1571,Z2484,Z3759⟩,⟨(R u21 (R u1 Z849 1) 21),Z1849,Z2840,Z3909⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4021,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),Z2047,Z3321⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,(R Z1362 u28 28),(R (R Z2378 u106 106) u126 126),Z3579⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R (R Z2618 u52 52) u59 59),Z3791⟩,⟨Z936,(R u101 Z1890 101),Z2893,Z3930⟩⟩,⟨⟨⟨Z152,Z4043,Z152,Z152⟩,(R u21 Z1143 21),(R u57 (R u42 Z2074 42) 57),Z3372⟩,⟨⟨(R u42 Z478 42),Z4161,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1423,Z2399,Z3654⟩,⟨Z621,Z1770,Z2690,Z3840⟩,⟨Z972,(R u101 Z1933 101),(R u57 Z2928 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3980 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,(R u101 Z1995 101),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z184,Z4084,Z184,Z184⟩,Z1201,(R Z2218 u105 105),Z3500⟩,⟨Z521,(R u32 Z1554 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3716⟩,⟨Z743,Z1814,(R (R Z2804 u114 114) u126 126),Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4004,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1061 85),Z2028,(R Z3261 u125 125)⟩,⟨⟨Z365,Z4108,Z365,Z365⟩,(R u57 Z1248 57),(R Z2275 u106 106),Z3559⟩,⟨Z548,Z1597,(R u57 (R u50 Z2490 50) 57),Z3763⟩,⟨(R u50 Z896 50),Z1858,Z2856,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4027,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),Z2051,Z3326⟩,⟨⟨(R u65 Z443 65),(R Z4138 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1366 u28 28) u59 59),Z2383,Z3615⟩,⟨Z599,Z1712,Z2639,Z3823⟩,⟨Z944,(R u101 Z1895 101),Z2905,Z3935⟩⟩,⟨⟨⟨Z159,(R Z4047 u60 60),Z159,Z159⟩,(R u85 Z1159 85),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3424⟩,⟨Z488,Z1430,Z2408,Z3661⟩,⟨Z651,Z1775,(R Z2695 u114 114),Z3866⟩,⟨Z984,(R u101 Z1938 101),(R u122 Z3089 122),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1033,(R u101 Z1999 101),Z3211⟩,⟨⟨Z188,Z4090,Z188,Z188⟩,Z1215,Z2254,Z3508⟩,⟨Z528,(R u32 Z1559 32),Z2469,Z3722⟩,⟨Z818,Z1825,Z2813,Z3899⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4010,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),Z2033,Z3298⟩,⟨⟨(R Z378 u16 16),Z4113,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1296,(R Z2299 u46 46),Z3568⟩,⟨(R Z560 u79 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3778⟩,⟨(R u50 Z901 50),Z1866,Z2863,Z3920⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4031 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),Z2055,Z3333⟩,⟨⟨(R u42 Z466 42),Z4150,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1375,Z2388,Z3619⟩,⟨Z612,(R u42 Z1727 42),(R (R Z2644 u113 113) u123 123),Z3827⟩,⟨Z956,(R u101 (R Z1904 u69 69) 101),Z2909,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z172,Z4053,Z172,Z172⟩,(R u85 Z1170 85),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3433⟩,⟨Z499,Z1440,Z2414,Z3668⟩,⟨(R (R Z670 u69 69) u79 79),Z1788,(R u37 (R u21 Z2716 21) 37),Z3875⟩,⟨Z990,Z1958,(R u122 Z3093 122),(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3992,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1039,Z2017,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z284,Z4096,Z284,Z284⟩,Z1224,Z2258,Z3514⟩,⟨Z532,(R u32 Z1563 32),Z2476,Z3754⟩,⟨(R (R Z828 u79 79) u96 96),(R (R Z1842 u44 44) u52 52),Z2829,Z3904⟩⟩,⟨⟨⟨Z88,Z4016,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),Z2043,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2325 u105 105) u125 125),Z3574⟩,⟨Z565,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2594,Z3784⟩,⟨Z921,(R u37 Z1873 37),(R (R Z2881 u52 52) u64 64),Z3924⟩⟩,⟨⟨⟨Z141,Z4037,Z141,Z141⟩,(R u21 Z1131 21),Z2060,Z3340⟩,⟨⟨Z473,Z4155,Z473,Z473⟩,(R (R Z1390 u89 89) u123 123),Z2392,Z3649⟩,⟨Z616,Z1751,Z2680,Z3832⟩,⟨Z967,(R u37 Z1909 37),(R u57 Z2924 57),Z3947⟩⟩,⟨⟨⟨Z176,Z4059,Z176,Z176⟩,Z1189,(R (R Z2193 u44 44) u59 59),Z3439⟩,⟨Z512,(R u85 Z1475 85),(R Z2430 u79 79),Z3694⟩,⟨Z698,Z1799,(R u101 (R u85 Z2742 85) 101),Z3879⟩,⟨(R Z1010 u28 28),(R u37 Z1969 37),Z3098,(R Z3969 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3976 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1016,(R u101 Z1986 101),(R u57 Z3117 57)⟩,⟨⟨Z181,Z4079,Z181,Z181⟩,(R u32 Z1197 32),Z2205,Z3488⟩,⟨Z518,Z1543,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3712⟩,⟨Z723,Z1811,(R u62 (R u50 Z2770 50) 62),Z3884⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3999,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1057 21),Z2023,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z300,Z4104,Z300,Z300⟩,(R u57 Z1239 57),Z2269,Z3524⟩,⟨Z542,Z1572,Z2485,Z3760⟩,⟨(R u85 (R u65 Z862 65) 85),Z1851,Z2841,Z3911⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4022,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1082 21),Z2048,Z3322⟩,⟨⟨(R u1 Z408 1),Z4135,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2380 u106 106) u126 126),Z3610⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),(R (R Z2619 u52 52) u59 59),Z3792⟩,⟨Z941,(R u101 Z1891 101),Z2894,Z3931⟩⟩,⟨⟨⟨Z155,Z4044,Z155,Z155⟩,(R u21 Z1144 21),(R u57 Z2076 57),Z3380⟩,⟨⟨(R u42 Z479 42),(R Z4162 u60 60),(R u42 Z479 42),(R u42 Z479 42)⟩,Z1424,Z2400,Z3656⟩,⟨Z622,Z1771,Z2691,Z3841⟩,⟨Z980,(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3981,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u101 Z1996 101),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z185,Z4085,Z185,Z185⟩,(R u32 Z1202 32),(R (R Z2219 u105 105) u123 123),Z3501⟩,⟨Z522,(R u32 Z1556 32),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3718⟩,⟨(R Z747 u16 16),Z1817,Z2806,Z3896⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4007,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),Z2029,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z366,Z4109,Z366,Z366⟩,(R u57 Z1251 57),Z2276,Z3563⟩,⟨Z554,(R (R Z1600 u79 79) u96 96),(R u50 Z2548 50),Z3764⟩,⟨(R u50 Z898 50),Z1861,Z2858,Z3917⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4028,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),Z2052,Z3327⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4140,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R Z1367 u59 59),Z2385,Z3616⟩,⟨Z603,(R u42 Z1723 42),(R (R Z2641 u113 113) u123 123),Z3824⟩,⟨Z945,(R u101 Z1896 101),Z2906,Z3936⟩⟩,⟨⟨⟨Z160,Z4049,Z160,Z160⟩,(R u85 Z1166 85),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3427⟩,⟨Z491,Z1434,Z2409,Z3663⟩,⟨(R (R Z665 u69 69) u79 79),Z1782,(R Z2696 u114 114),Z3868⟩,⟨Z985,(R u101 Z1939 101),(R u122 Z3090 122),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3985,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1036,(R u101 Z2000 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z190,Z4092,Z190,Z190⟩,Z1218,Z2255,Z3509⟩,⟨Z529,(R u32 Z1560 32),Z2471,Z3724⟩,⟨Z821,(R (R Z1839 u44 44) u52 52),Z2815,Z3900⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4011 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1068 85),Z2034,Z3307⟩,⟨⟨Z391,Z4124,Z391,Z391⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2304 101),Z3569⟩,⟨(R Z561 u79 79),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3780⟩,⟨(R u50 Z903 50),Z1868,Z2869,Z3921⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4033,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),Z2056,Z3335⟩,⟨⟨(R u42 Z469 42),(R Z4151 u60 60),(R u42 Z469 42),(R u42 Z469 42)⟩,Z1384,Z2389,Z3620⟩,⟨Z613,(R u50 Z1728 50),(R (R Z2646 u113 113) u123 123),Z3828⟩,⟨Z957,Z1905,Z2910,Z3943⟩⟩,⟨⟨⟨Z173,Z4055,Z173,Z173⟩,(R u85 Z1171 85),Z2170,Z3434⟩,⟨Z502,(R Z1441 u96 96),Z2416,Z3670⟩,⟨Z671,Z1791,(R u37 (R u21 Z2719 21) 37),Z3876⟩,⟨Z992,(R u37 Z1959 37),(R u122 Z3094 122),(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3993,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1040,Z2018,(R Z3237 u59 59)⟩,⟨⟨Z285,(R Z4097 u60 60),Z285,Z285⟩,Z1227,Z2259,Z3515⟩,⟨Z533,Z1565,Z2481,Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1843 u44 44) u52 52),Z2830,Z3905⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4017,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,Z2044,Z3317⟩,⟨⟨Z402,Z4129,Z402,Z402⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2359,Z3575⟩,⟨(R (R Z586 u16 16) u28 28),Z1659,Z2610,Z3786⟩,⟨Z923,(R u37 Z1875 37),(R (R Z2884 u52 52) u64 64),Z3926⟩⟩,⟨⟨⟨Z149,Z4038,Z149,Z149⟩,(R u21 Z1133 21),Z2061,Z3341⟩,⟨⟨(R u42 Z474 42),(R Z4156 u60 60),(R u42 Z474 42),(R u42 Z474 42)⟩,(R (R Z1391 u89 89) u123 123),Z2394,Z3651⟩,⟨Z617,(R (R Z1762 u106 106) u114 114),Z2681,Z3833⟩,⟨Z969,(R u37 Z1911 37),(R u57 Z2925 57),Z3949⟩⟩,⟨⟨⟨Z177,Z4060,Z177,Z177⟩,(R u32 Z1190 32),(R (R Z2194 u44 44) u59 59),Z3445⟩,⟨Z513,(R u85 Z1481 85),(R Z2432 u79 79),Z3696⟩,⟨Z718,Z1800,Z2753,Z3880⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1970 37),(R Z3103 u123 123),(R Z3971 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3977 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1020,(R u101 Z1987 101),(R u57 Z3118 57)⟩,⟨⟨Z182,Z4080,Z182,Z182⟩,(R u32 Z1199 32),Z2214,Z3491⟩,⟨Z519,(R (R Z1548 u96 96) u126 126),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3713⟩,⟨Z736,Z1812,(R u62 (R u50 Z2771 50) 62),Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4000,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2025,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z320,Z4105,Z320,Z320⟩,(R u57 Z1242 57),(R Z2271 u106 106),Z3525⟩,⟨Z546,Z1579,Z2486,Z3761⟩,⟨(R u85 (R u65 Z868 65) 85),Z1853,Z2849,Z3913⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4024,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),Z2049,Z3323⟩,⟨⟨(R u1 Z421 1),Z4136,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2381 u106 106) u126 126),Z3613⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z2626,Z3820⟩,⟨Z942,(R u101 Z1892 101),Z2895,Z3933⟩⟩,⟨⟨⟨Z156,Z4045,Z156,Z156⟩,(R u85 Z1156 85),(R u57 Z2080 57),Z3395⟩,⟨⟨Z480,Z4164,Z480,Z480⟩,Z1428,Z2401,Z3658⟩,⟨(R Z639 u5 5),Z1773,Z2692,Z3854⟩,⟨Z982,(R u101 Z1936 101),(R u122 (R u121 Z2976 121) 122),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,(R u101 Z1997 101),(R u62 (R (R (R Z3183 u30 30) u46 46) u58 58) 62)⟩,⟨⟨Z186,Z4086,Z186,Z186⟩,Z1205,(R (R Z2220 u105 105) u123 123),Z3505⟩,⟨Z524,(R u32 Z1557 32),Z2462,Z3719⟩,⟨Z814,Z1818,Z2811,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1064 85),Z2030,Z3295⟩,⟨⟨Z369,Z4110,Z369,Z369⟩,Z1256,(R u37 Z2287 37),Z3564⟩,⟨Z558,(R (R Z1603 u79 79) u96 96),(R u50 Z2551 50),Z3775⟩,⟨(R u50 Z899 50),Z1864,Z2859,Z3918⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4029,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),Z2053,Z3328⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,Z1372,Z2386,Z3617⟩,⟨Z605,(R u50 Z1724 50),(R (R Z2642 u113 113) u123 123),Z3825⟩,⟨Z946,(R u101 Z1898 101),Z2907,(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z161,Z4051,Z161,Z161⟩,(R u85 Z1167 85),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3428⟩,⟨Z496,Z1435,Z2411,Z3665⟩,⟨(R (R Z666 u69 69) u79 79),Z1785,(R Z2697 u114 114),Z3873⟩,⟨Z988,(R u101 Z1940 101),(R u122 Z3091 122),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3986,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,Z2011,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z262,Z4093,Z262,Z262⟩,Z1220,Z2256,Z3510⟩,⟨Z530,(R u32 Z1561 32),Z2472,Z3735⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1840 u44 44),Z2823,Z3901⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4012 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1069 85),Z2035,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨Z396,Z4126,Z396,Z396⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2311 101),Z3570⟩,⟨(R Z563 u79 79),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3782⟩,⟨Z904,Z1869,Z2875,Z3922⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4034,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),Z2057,Z3337⟩,⟨⟨Z471,Z4153,Z471,Z471⟩,(R Z1388 u89 89),Z2390,Z3642⟩,⟨Z614,(R u50 (R u42 Z1729 42) 50),Z2678,Z3829⟩,⟨Z959,(R u37 Z1906 37),Z2911,Z3944⟩⟩,⟨⟨⟨Z174,Z4056,Z174,Z174⟩,Z1182,Z2188,Z3436⟩,⟨(R Z507 u106 106),(R Z1442 u96 96),Z2420,Z3680⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z1796,(R u37 (R u21 Z2720 21) 37),Z3877⟩,⟨Z995,(R u37 Z1960 37),Z3096,(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3994,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1041,Z2019,Z3245⟩,⟨⟨Z287,(R Z4098 u60 60),Z287,Z287⟩,(R Z1229 u96 96),Z2266,Z3517⟩,⟨Z534,Z1566,Z2482,Z3757⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1844 u44 44) u52 52),Z2837,Z3906⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4018,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),Z2045,Z3318⟩,⟨⟨Z403,(R Z4130 u60 60),Z403,Z403⟩,(R Z1335 u89 89),Z2370,Z3577⟩,⟨(R (R Z587 u16 16) u44 44),(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u52 52) u59 59),Z3787⟩,⟨(R Z931 u114 114),(R u37 (R Z1888 u5 5) 37),(R (R Z2885 u52 52) u64 64),Z3927⟩⟩,⟨⟨⟨Z150,Z4040,Z150,Z150⟩,(R u21 Z1140 21),(R u57 (R u42 Z2067 42) 57),Z3351⟩,⟨⟨(R u42 Z475 42),(R Z4157 u60 60),(R u42 Z475 42),(R u42 Z475 42)⟩,(R (R Z1393 u89 89) u123 123),Z2395,Z3652⟩,⟨Z618,(R (R Z1763 u106 106) u114 114),Z2682,Z3835⟩,⟨Z970,(R u37 Z1915 37),(R u57 Z2926 57),Z3951⟩⟩,⟨⟨⟨Z178,Z4061,Z178,Z178⟩,(R u32 Z1191 32),(R (R Z2195 u44 44) u59 59),Z3458⟩,⟨Z515,(R u85 Z1487 85),(R Z2434 u79 79),Z3707⟩,⟨Z719,Z1801,(R u62 (R u50 Z2764 50) 62),Z3881⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1972 37),(R u62 (R u57 Z3106 57) 62),(R Z3972 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
