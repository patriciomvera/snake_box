import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (lf 29140078338053) (lf 12752224432) (lf 15101313232)) (node (node (lf 110510650499205) (lf 92369446043676) (lf 110510650499205) (lf 110510650499205)) (lf 483373) (lf 44535120453641) (lf 909419)) (node (node (lf 7748434236364146507923) (lf 116559507521576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 53331750412361) (lf 16980549813)) (node (node (lf 10404369013426366930962) (lf 15772319828) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228341811) (lf 1108003719927611542) (lf 17249050873))) (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (lf 8412526040113556504708) (lf 46734412161093) (lf 59380406698020)) (node (node (lf 112710479093893) (lf 10940039198) (lf 112710479093893) (lf 112710479093893)) (lf 4094042157) (lf 745551) (lf 139104127590573)) (node (node (lf 10537312389) (lf 126455917625396) (lf 10537312389) (lf 10537312389)) (lf 12148170899) (lf 123709085556881) (lf 141303956283625)) (node (node (lf 103914386186381) (lf 126459138850916) (lf 103914386186381) (lf 103914386186381)) (lf 68723570810909) (lf 8389353557) (lf 3244301))) (node (node (node (lf 1105927) (lf 3162479) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 117111747289221) (lf 60480052543558)) (node (node (lf 927837190414786694) (lf 11274616867) (lf 927837190414786694) (lf 927837190414786694)) (lf 8707709976289488437388) (lf 7315497029) (lf 60480387940400)) (node (node (lf 47830836371463) (lf 138550679928886) (lf 47830836371463) (lf 47830836371463)) (lf 99517816152213) (lf 14698602707) (lf 2072701)) (node (lf 87421577519247) (lf 103915996946589) (lf 1826911) (lf 3277089))) (node (node (node (lf 13356032135) (lf 92368640737296) (lf 13356032135) (lf 13356032135)) (lf 26391030841352) (lf 98531217785703672605851654) (lf 128108608659657)) (node (node (lf 936845489248256140) (lf 15033720928) (lf 936845489248256140) (lf 936845489248256140)) (lf 12819226791) (lf 5302181903) (lf 2023651)) (node (node (lf 100615985488007) (lf 16912449603) (lf 100615985488007) (lf 100615985488007)) (lf 30239925518358) (lf 1761367) (lf 17248936127)) (node (lf 1297089471455658000) (lf 12819292319) (lf 15101321375) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (lf 88255274414894044026257412) (lf 17181425840) (lf 17181712592)) (node (node (lf 11342585993) (lf 13087506460) (lf 11342585993) (lf 11342585993)) (lf 1433773) (lf 43985364631560) (lf 1958123)) (node (node (lf 46732801122323) (lf 126455112319016) (lf 46732801122323) (lf 46732801122323)) (lf 11879653521) (lf 5436448841) (lf 2040055)) (node (node (lf 120407060603027) (lf 125358687682646) (lf 120407060603027) (lf 120407060603027)) (lf 4501284810151336230938) (lf 778331) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 55530236715013) (lf 128108474179749)) (node (node (lf 17043571204103) (lf 10603749406) (lf 17043571204103) (lf 17043571204103)) (lf 7315365933) (lf 1794253) (lf 1135037413930401964)) (node (node (lf 14295408773) (lf 138550545711156) (lf 14295408773) (lf 14295408773)) (lf 6863008549520194945170) (lf 1008921229322190992) (lf 136905708437736)) (node (node (lf 103364630364300) (lf 138553766936676) (lf 103364630364300) (lf 103364630364300)) (lf 12685107381) (lf 8389402709) (lf 3227925))) (node (node (node (lf 4764852231) (lf 3309935) (lf 4764852231) (lf 4764852231)) (lf 127005338427527) (lf 8412634141899923931268) (lf 131407277777095)) (node (node (lf 44531361898505) (lf 12214255651) (lf 44531361898505) (lf 44531361898505)) (lf 3288719375) (lf 15906513101) (lf 1007699)) (node (node (lf 10256777031044682629126) (lf 14228676692) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 846776247694688404) (lf 1744981) (lf 8389500989)) (node (lf 122606218043535) (lf 9298010295745849426076) (lf 53332690001951) (lf 3260709))) (node (node (node (lf 40133315338247) (lf 109960827043856) (lf 40133315338247) (lf 40133315338247)) (lf 97318121824393) (lf 113812943986823) (lf 128108608430249)) (node (node (lf 1543675923) (lf 15436374118) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 14027448519) (lf 2056403)) (node (node (lf 10134659209) (lf 123158724870216) (lf 10134659209) (lf 10134659209)) (lf 105015642742935) (lf 52232641372183) (lf 1153058960071049438)) (node (lf 417827) (lf 1564831) (lf 14967038159) (lf 3326257)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 581699) (lf 15504023779)) (node (node (lf 7379454313395251101828) (lf 123155772080156) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433763) (lf 128106595147913) (lf 8389501029)) (node (node (lf 46732801122309) (lf 100067638165556) (lf 46732801122309) (lf 46732801122309)) (lf 3959857203) (lf 5436416017) (lf 2023655)) (node (node (lf 981886983952621714) (lf 136353804124246) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550824091) (lf 8255168603) (lf 3260675))) (node (node (node (lf 13221568645) (lf 3195235) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 97926681115943859833552900) (lf 9003056068993060733092)) (node (node (lf 87420906365063) (lf 117658348077086) (lf 87420906365063) (lf 87420906365063)) (lf 11879686285) (lf 1925327) (lf 13503516619794991923246)) (node (node (lf 117110136348821) (lf 116560447045686) (lf 117110136348821) (lf 117110136348821)) (lf 29140480991253) (lf 5839167571) (lf 8389615707)) (node (node (lf 34636831121431) (lf 138553901154406) (lf 34636831121431) (lf 34636831121431)) (lf 139100906021045) (lf 8389402653) (lf 3227927))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (lf 8486322024707295297670) (lf 56630151028807) (lf 131407143297191)) (node (node (lf 44533509529617) (lf 1597603) (lf 44533509529617) (lf 44533509529617)) (lf 7449468967) (lf 15906480269) (lf 679987)) (node (node (lf 10671546503) (lf 15033983072) (lf 10671546503) (lf 10671546503)) (lf 9002857884217955877012) (lf 46734747664404) (lf 1153060609606975676)) (node (lf 999903581552459918) (lf 1432179320012849198) (lf 12913153249393756454942) (lf 3227943))) (node (node (node (lf 40134926016521) (lf 125353990062096) (lf 40134926016521) (lf 40134926016521)) (lf 128104984289445) (lf 127008023109831) (lf 136904835670185)) (node (node (lf 3422740499) (lf 16644333688) (lf 3422740499) (lf 3422740499)) (lf 26941189333009) (lf 14966972615) (lf 1728691)) (node (node (lf 10067542152) (lf 15772221512) (lf 10067542152) (lf 10067542152)) (lf 1107986125593821334) (lf 51682885550102) (lf 1153056760510791870)) (node (lf 1466531) (lf 105015642808479) (lf 8265145767599913156766) (lf 3244349)))) (node (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 1630403) (lf 59930162520101)) (node (node (lf 112709673787525) (lf 15771861020) (lf 112709673787525) (lf 112709673787525)) (lf 1925307) (lf 1044949476249747592) (lf 8389500973)) (node (node (lf 12147925139) (lf 116560312827956) (lf 12147925139) (lf 12147925139)) (lf 3959840787) (lf 114912858284177) (lf 16577781943)) (node (node (lf 2214830101) (lf 15033262176) (lf 2214830101) (lf 2214830101)) (lf 33539064504349) (lf 1126021967331868826) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (lf 88859811120685952352403462) (lf 125908377215173) (lf 61029808365639)) (node (node (lf 96217938911367) (lf 10604077086) (lf 96217938911367) (lf 96217938911367)) (lf 15906218149) (lf 1679437) (lf 1076488969238724782)) (node (node (lf 30238650327059) (lf 126456051843126) (lf 30238650327059) (lf 30238650327059)) (lf 29140413874196) (lf 5839151123) (lf 16980599003)) (node (node (lf 2287540397372235497486) (lf 16913358972) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 16980091061) (lf 8389238813) (lf 3326235))) (node (node (node (lf 11208351879) (lf 3342715) (lf 11208351879) (lf 11208351879)) (lf 26940786663433) (lf 56629748359175) (lf 9076843046387410583718)) (node (node (lf 114910844559497) (lf 14228414548) (lf 114910844559497) (lf 114910844559497)) (lf 11879702695) (lf 6376005711) (lf 2007267)) (node (node (lf 14429642887) (lf 1925187) (lf 14429642887) (lf 14429642887)) (lf 30239992635415) (lf 134154714497172) (lf 17249034479)) (node (lf 53328528793617) (lf 12819325111) (lf 123710025162959) (lf 3162411))) (node (node (node (lf 11342520455) (lf 138548129792016) (lf 11342520455) (lf 11342520455)) (lf 1044928033423917192) (lf 8486466157489704943750) (lf 1117020816129196200)) (node (node (lf 12013707411) (lf 100066832859176) (lf 12013707411) (lf 12013707411)) (lf 3288703017) (lf 14966972559) (lf 16712114389)) (node (node (lf 32437673631771) (lf 123159530176596) (lf 32437673631771) (lf 32437673631771)) (lf 4228358203) (lf 122609976533143) (lf 17249018081)) (node (lf 55528357437477) (lf 12819341489) (lf 53332689952801) (lf 3244351))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 140750240579760) (lf 17181712606)) (node (node (lf 11342520453) (lf 98966515908636) (lf 11342520453) (lf 11342520453)) (lf 483375) (lf 44535120437257) (lf 876643)) (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (lf 11879702673) (lf 5436465225) (lf 16443547861)) (node (node (lf 87421711769747) (lf 136353669906516) (lf 87421711769747) (lf 87421711769747)) (lf 4228341787) (lf 1108007568553853078) (lf 17249050849))) (node (node (node (lf 4630585349) (lf 3178845) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 55530505183301) (lf 55531914428452)) (node (node (lf 112711552966797) (lf 92369580261406) (lf 112711552966797) (lf 112711552966797)) (lf 7315267629) (lf 12175328519692063703106) (lf 130307497500845)) (node (node (lf 12147990677) (lf 12080472116) (lf 12147990677) (lf 12147990677)) (lf 12550856883) (lf 123709085524113) (lf 1153058410315284712)) (node (node (lf 846763051944411276) (lf 15301697636) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723570745373) (lf 6107602973) (lf 3244303))) (node (node (node (lf 1543577607) (lf 3211631) (lf 1543577607) (lf 1543577607)) (lf 127005875314855) (lf 125907840311429) (lf 60480052543526)) (node (node (lf 927837191354310790) (lf 11275624488) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433647) (lf 893005) (lf 7382630448)) (node (node (lf 47832447049751) (lf 13422362691) (lf 47832447049751) (lf 47832447049751)) (lf 103915996881045) (lf 14430134419) (lf 8389615725)) (node (lf 122606218076311) (lf 139100905971885) (lf 53332690034775) (lf 3326241))) (node (node (node (lf 7305658333200028598407) (lf 98965710602256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26391030824968) (lf 98531217821735768159698950) (lf 128108608659625)) (node (node (lf 936845489248256136) (lf 15301640227) (lf 936845489248256136) (lf 936845489248256136)) (lf 11745419407) (lf 7449862223) (lf 2023635)) (node (node (lf 118209782210711) (lf 16913031292) (lf 118209782210711) (lf 118209782210711)) (lf 34088551759894) (lf 52232641470535) (lf 17248805055)) (node (lf 1335331) (lf 1564855) (lf 14967070935) (lf 3326251)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 17181409456) (lf 1859683)) (node (node (lf 13490069641) (lf 109961632350236) (lf 13490069641) (lf 13490069641)) (lf 1417379) (lf 43985364615176) (lf 1925347)) (node (node (lf 29139004465157) (lf 11275165736) (lf 29139004465157) (lf 29139004465157)) (lf 797232803100295312) (lf 6510223437) (lf 16712130791)) (node (node (lf 981871590655615122) (lf 126458199326806) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819341499) (lf 745555) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (lf 30239321546759) (lf 55531042021381) (lf 9003074085041039229124)) (node (node (lf 25840603766799) (lf 13087522846) (lf 25840603766799) (lf 25840603766799)) (lf 3984766962290204639244) (lf 1925325) (lf 1957999)) (node (node (lf 14295670933) (lf 12214362166) (lf 14295670933) (lf 14295670933)) (lf 1482805) (lf 1008921229322158224) (lf 140754200477928)) (node (node (lf 103364630315148) (lf 15435915366) (lf 103364630315148) (lf 103364630315148)) (lf 12685107357) (lf 6510256157) (lf 3277077))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (lf 127005875298439) (lf 8412670172895966150788) (lf 131407277777063)) (node (node (lf 44533509398543) (lf 12215148598) (lf 44533509398543) (lf 44533509398543)) (lf 7449485359) (lf 14027432077) (lf 1007667)) (node (node (lf 10671546515) (lf 14362001475) (lf 10671546515) (lf 10671546515)) (lf 1098981675319574692) (lf 5704933445) (lf 68727664902204)) (node (lf 855771350710796430) (lf 1564735) (lf 53332689936415) (lf 3309861))) (node (node (node (lf 40134925950983) (lf 116557896908816) (lf 40134925950983) (lf 40134925950983)) (lf 128104984289447) (lf 127008023060679) (lf 136904835899593)) (node (node (lf 1812111379) (lf 1925155) (lf 1812111379) (lf 1812111379)) (lf 16040452239) (lf 14966989007) (lf 2056371)) (node (node (lf 10067542152) (lf 125357748158536) (lf 10067542152) (lf 10067542152)) (lf 855784546461073558) (lf 51682885648454) (lf 1153058960071049406)) (node (lf 811043) (lf 105015911309471) (lf 122609976598687) (lf 3277107)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 680003) (lf 8634112179769926238370)) (node (node (lf 9887797121271134789636) (lf 125354795368476) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1532079) (lf 1044949476249747652) (lf 7315693645)) (node (node (lf 10182836931262867980292) (lf 12080144436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3557187603) (lf 6510223377) (lf 2023639)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 16845856923) (lf 6376087579) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3228003) (lf 10000375941) (lf 10000375941)) (lf 56628540137479) (lf 117111747322053) (lf 9003074083391570215076)) (node (node (lf 96216999387271) (lf 123155906297886) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 1794243) (lf 16040911055)) (node (node (lf 117110136283269) (lf 117659958689846) (lf 117110136283269) (lf 117110136283269)) (lf 33538661720085) (lf 6107603027) (lf 8389615675)) (node (node (lf 52229017165847) (lf 16643981419) (lf 52229017165847) (lf 52229017165847)) (lf 139100906021021) (lf 8389304397) (lf 3277079))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 43435608825863) (lf 9076870068535266394310)) (node (node (lf 2951695233922430500872) (lf 13422362659) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 4228243471) (lf 1062963875027648652) (lf 67076786634802)) (node (node (lf 12282224791) (lf 15301640259) (lf 12282224791) (lf 12282224791)) (lf 1098981675319459988) (lf 117112149942421) (lf 1153060609606910140)) (node (lf 999903581552427150) (lf 1432179320012849182) (lf 12913148743045081579550) (lf 3260711))) (node (node (node (lf 9740061023700435124228) (lf 126453501706256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 128104447385737) (lf 127008023044231) (lf 1117020816129425608)) (node (node (lf 3025491222364862709779) (lf 16912449571) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719401) (lf 16040714439) (lf 9224480056518695862450)) (node (node (lf 1228936) (lf 136352864600136) (lf 1228936) (lf 1228936)) (lf 1107989974220062870) (lf 122609976631447) (lf 1126035162746568894)) (node (lf 1859747) (lf 12819292335) (lf 1843297) (lf 3277117)))) (node (node (node (node (lf 873787397950718084) (lf 3293515) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436549) (lf 1728707) (lf 55531981545509)) (node (node (lf 95118293082253) (lf 136349911810076) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064430754) (lf 1044949476249731208) (lf 68726792429613)) (node (node (lf 14295408787) (lf 117659824472116) (lf 14295408787) (lf 14295408787)) (lf 92484965266054652776169490) (lf 123709085573265) (lf 16577650871)) (node (node (lf 4093911069) (lf 15772418144) (lf 4093911069) (lf 4093911069)) (lf 68723570860085) (lf 6510305365) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3260781) (lf 13221666949) (lf 13221666949)) (lf 100617059377319) (lf 117111478853765) (lf 61029808365607)) (node (node (lf 113810124955783) (lf 15771877406) (lf 113810124955783) (lf 113810124955783)) (lf 12684992653) (lf 5436448837) (lf 7315529777)) (node (node (lf 47830836371475) (lf 12214689846) (lf 47830836371475) (lf 47830836371475)) (lf 32988905898004) (lf 14430150867) (lf 16980598971)) (node (node (lf 3468267126628559306774) (lf 138555109113976) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12684992669) (lf 12839366270349736509468) (lf 3178785))) (node (node (node (lf 13355835527) (lf 85771570872336) (lf 13355835527) (lf 13355835527)) (lf 26940786647049) (lf 56630687948871) (lf 9076870068535266164902)) (node (node (lf 792713258540826760) (lf 14362001443) (lf 792713258540826760) (lf 792713258540826760)) (lf 12819243183) (lf 7449747535) (lf 2007251)) (node (node (lf 14429905047) (lf 1925315) (lf 14429905047) (lf 14429905047)) (lf 34638307581975) (lf 1098995421161226388) (lf 17249034463)) (node (lf 53328528777233) (lf 12819325087) (lf 15101321431) (lf 3195179))) (node (node (node (lf 13490004103) (lf 86871887822876) (lf 13490004103) (lf 13490004103)) (lf 1044931881915957384) (lf 1646665) (lf 1117020815994978472)) (node (node (lf 14161191059) (lf 11274838056) (lf 14161191059) (lf 14161191059)) (lf 3288670225) (lf 16040714383) (lf 16712114357)) (node (node (lf 50029859676187) (lf 125358553464916) (lf 50029859676187) (lf 50029859676187)) (lf 4094124083) (lf 1108007568553951430) (lf 2105593)) (node (lf 29139809902597) (lf 17248542909) (lf 6510223393) (lf 3277119))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (lf 55528894275589) (lf 17181425852) (lf 140752589668560)) (node (node (lf 13490004101) (lf 100066027552796) (lf 13490004101) (lf 13490004101)) (lf 876603) (lf 43985364631620) (lf 1007723)) (node (node (lf 29139004465171) (lf 123156577386536) (lf 29139004465171) (lf 29139004465171)) (lf 11879686313) (lf 6510223439) (lf 16443547829)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 8254906427) (lf 9076798001593970114710) (lf 17249018081))) (node (node (node (lf 2483200005) (lf 3277149) (lf 2483200005) (lf 2483200005)) (lf 30239724216359) (lf 55531042054213) (lf 59380406452260)) (node (node (lf 918828891648401540) (lf 98966650126366) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094009381) (lf 1695949) (lf 139104127393965)) (node (node (lf 14295474325) (lf 15772057652) (lf 14295474325) (lf 14295474325)) (lf 12282388627) (lf 1008921229322191048) (lf 1153058410315284712)) (node (node (lf 86321998758028) (lf 15772450916) (lf 86321998758028) (lf 86321998758028)) (lf 11658617006051033448476) (lf 8389353501) (lf 3326223))) (node (node (node (lf 2617319431) (lf 3244399) (lf 2617319431) (lf 2617319431)) (lf 127004935774343) (lf 125908377182341) (lf 56631426072614)) (node (node (lf 1187857) (lf 12080021539) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 630797) (lf 7248412720)) (node (node (lf 47832446984199) (lf 13423370312) (lf 47832446984199) (lf 47832446984199)) (lf 134702859460773) (lf 14698569875) (lf 68727732019261)) (node (lf 122608365592731) (lf 139100905971869) (lf 53332690034719) (lf 3178789))) (node (node (node (lf 1122313) (lf 100065222246416) (lf 1122313) (lf 1122313)) (lf 97318121824421) (lf 118211393167559) (lf 136904835915977)) (node (node (lf 936845489248239752) (lf 15302156388) (lf 936845489248239752) (lf 936845489248239752)) (lf 16040452263) (lf 6375989263) (lf 2023603)) (node (node (lf 118209782145159) (lf 116561655005256) (lf 118209782145159) (lf 118209782145159)) (lf 279253416822489110) (lf 52232641470487) (lf 16577716415)) (node (lf 303139) (lf 12819226783) (lf 122610245099679) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 1597507) (lf 6913040483)) (node (node (lf 110512261177481) (lf 116558702215196) (lf 110512261177481) (lf 110512261177481)) (lf 1532077) (lf 128106595147973) (lf 2056427)) (node (node (lf 46731190509573) (lf 15771959336) (lf 46731190509573) (lf 46731190509573)) (lf 1466419) (lf 6510223433) (lf 16712130775)) (node (node (lf 981886983952629915) (lf 14362173526) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685107355) (lf 1007707) (lf 3227907))) (node (node (node (lf 10000343173) (lf 3342687) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 97926090784102505085681668) (lf 9003074085041039229092)) (node (node (lf 43432789811215) (lf 109961766567966) (lf 43432789811215) (lf 43432789811215)) (lf 11879686309) (lf 1695939) (lf 7449927759)) (node (node (lf 99516339626117) (lf 13087719478) (lf 99516339626117) (lf 99516339626117)) (lf 33538661834789) (lf 1008921229187940496) (lf 140754200461544)) (node (node (lf 1302559) (lf 15772467302) (lf 1302559) (lf 1302559)) (lf 16980091067) (lf 8389402701) (lf 3326229))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (lf 6715398561535624495238) (lf 1630279) (lf 135805324288167)) (node (node (lf 26940249612297) (lf 1597475) (lf 26940249612297) (lf 26940249612297)) (lf 4228243495) (lf 15906480325) (lf 811091)) (node (node (lf 12282159251) (lf 14362894422) (lf 12282159251) (lf 12282159251)) (lf 1098981675319574676) (lf 5704933397) (lf 1153060609606975724)) (node (lf 999886538786652302) (lf 34638576148511) (lf 52232909938719) (lf 3326245))) (node (node (node (lf 22541129293829) (lf 117657408552976) (lf 22541129293829) (lf 22541129293829)) (lf 128104447402121) (lf 118210990497927) (lf 136904835899561)) (node (node (lf 3422724115) (lf 1335403) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715618958) (lf 16040730831) (lf 1859795)) (node (node (lf 10067542152) (lf 126457259802696) (lf 10067542152) (lf 10067542152)) (lf 1107989974220161190) (lf 51682885648406) (lf 1153058960070918334)) (node (lf 1351843) (lf 12819325111) (lf 14967038111) (lf 3309875)))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 811075) (lf 1876069)) (node (node (lf 86321394720901) (lf 126454307012636) (lf 86321394720901) (lf 86321394720901)) (lf 1925295) (lf 936859236700815496) (lf 7315693613)) (node (node (lf 10182981046450943836164) (lf 13087703092) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3959873587) (lf 101553310987325458780586000) (lf 2023607)) (node (node (lf 1946378261) (lf 125359358771296) (lf 1946378261) (lf 1946378261)) (lf 9224227824150620029082) (lf 14967070875) (lf 3318163))) (node (node (node (lf 11074117765) (lf 3309923) (lf 11074117765) (lf 11074117765)) (lf 88858040197222780681601030) (lf 125907840344261) (lf 9003074085041038983332)) (node (node (lf 96217938927759) (lf 125354929586206) (lf 96217938927759) (lf 96217938927759)) (lf 12684992677) (lf 1925339) (lf 16040911023)) (node (node (lf 7822230220957683957892) (lf 123157516910646) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 32988906012708) (lf 5704933395) (lf 13946297033705294348346)) (node (node (lf 52231030431771) (lf 16644923512) (lf 52231030431771) (lf 52231030431771)) (lf 12685058221) (lf 5704884253) (lf 3293463))) (node (node (node (lf 13355786375) (lf 3277179) (lf 13355786375) (lf 13355786375)) (lf 26940786663461) (lf 56630687899719) (lf 9076870068535266394278)) (node (node (lf 2951695242168969052172) (lf 13423108168) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 7449600047) (lf 1695823) (lf 2023669)) (node (node (lf 14429708439) (lf 15302418532) (lf 14429708439) (lf 14429708439)) (lf 1499191) (lf 134154714497220) (lf 1139548161054703804)) (node (lf 18144022470673) (lf 1432179320012783646) (lf 123710025195735) (lf 3309863))) (node (node (node (lf 9740205138888510980100) (lf 15771762704) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 792726454291169416) (lf 7896134315035445444742) (lf 1117020816129425576)) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (lf 3288719377) (lf 13893165199) (lf 16980582645)) (node (node (lf 1212552) (lf 138551887888456) (lf 1212552) (lf 1212552)) (lf 9076653868811560468630) (lf 118211661586583) (lf 17249050849)) (node (lf 1351717) (lf 12819292319) (lf 6510338129) (lf 3326269)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 6641602578041397330052) (lf 1859779) (lf 59930162274341)) (node (node (lf 112710479126669) (lf 138548935098396) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 647245) (lf 110016824868412175078228012)) (node (node (lf 117108525670547) (lf 123157382692916) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 123709085556937) (lf 2039929)) (node (node (lf 1946329101) (lf 136354475212896) (lf 1946329101) (lf 1946329101)) (lf 33538661785629) (lf 8389402715) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (lf 96218610196615) (lf 125907571875973) (lf 56631493189671)) (node (node (lf 113811198828687) (lf 136350046027806) (lf 113811198828687) (lf 113811198828687)) (lf 15906349229) (lf 663629) (lf 7382859856)) (node (node (lf 47832446984211) (lf 15772074038) (lf 47832446984211) (lf 47832446984211)) (lf 103915996995749) (lf 14698586323) (lf 2056411)) (node (lf 3468267126628559306766) (lf 16980091053) (lf 12839492374438240419868) (lf 3211553))) (node (node (node (lf 11208417415) (lf 86871082516496) (lf 11208417415) (lf 11208417415)) (lf 26391030841380) (lf 56630687883271) (lf 9076870067985174806694)) (node (node (lf 936828446616682632) (lf 14362632278) (lf 936828446616682632) (lf 936828446616682632)) (lf 11879702671) (lf 6375989319) (lf 2007219)) (node (node (lf 118208171532435) (lf 16643981379) (lf 118208171532435) (lf 118208171532435)) (lf 34088551858214) (lf 1098995421161226388) (lf 17249001711)) (node (lf 1297054836638056464) (lf 1564859) (lf 123710025162911) (lf 3244331))) (node (node (node (lf 110512261111943) (lf 10469269532) (lf 110512261111943) (lf 110512261111943)) (lf 1044931881915941000) (lf 44535120453701) (lf 1925227)) (node (node (lf 10403111059) (lf 13087604776) (lf 10403111059) (lf 10403111059)) (lf 11215841098488869093392) (lf 8781650092566125265038) (lf 16980549861)) (node (node (lf 10404368998033204142098) (lf 126458065109076) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094124059) (lf 999917328870719638) (lf 2105569)) (node (lf 55528894308389) (lf 17248542897) (lf 53332622835744) (lf 3326271))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260741) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274378863047984037892) (lf 140750240579760) (lf 140752589668560)) (node (node (lf 110512261111941) (lf 10469531676) (lf 110512261111941) (lf 110512261111941)) (lf 10994736881380318609442) (lf 40136872591368) (lf 1941739)) (node (node (lf 46731190509587) (lf 125355600674856) (lf 46731190509587) (lf 46731190509587)) (lf 11879686289) (lf 53331750395977) (lf 16443416757)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 8254873627) (lf 1794139) (lf 3162371))) (node (node (node (lf 4630683653) (lf 3342685) (lf 4630683653) (lf 4630683653)) (lf 25841275035655) (lf 46734143692805) (lf 125909316706469)) (node (node (lf 918828892453707908) (lf 100066161770526) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315234853) (lf 1679555) (lf 1067481769849749676)) (node (node (lf 12147925125) (lf 136351522422836) (lf 12147925125) (lf 12147925125)) (lf 12550824083) (lf 941365585509941392) (lf 140754200477940)) (node (node (lf 103364630364308) (lf 136354743648356) (lf 103364630364308) (lf 103364630364308)) (lf 11658900734477227884572) (lf 6510256205) (lf 3178773))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (lf 127005875364007) (lf 7822338331541218279556) (lf 60480052314150)) (node (node (lf 26939175854089) (lf 12080930868) (lf 26939175854089) (lf 26939175854089)) (lf 4228259887) (lf 14027432133) (lf 1007715)) (node (node (lf 10256632915856606773254) (lf 14227767363) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 134702859460757) (lf 8043744303020015894674) (lf 8389615677)) (node (lf 105014031999119) (lf 139100905906333) (lf 53332690001999) (lf 3227941))) (node (node (node (lf 22541129293831) (lf 13087408144) (lf 22541129293831) (lf 22541129293831)) (lf 92919941079177) (lf 127007486189767) (lf 136904835915945)) (node (node (lf 1204243) (lf 15435874339) (lf 1204243) (lf 1204243)) (lf 12819226767) (lf 4058707078566841466894) (lf 2056419)) (node (node (lf 7896026205551422750854) (lf 117661166649416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 100617327796375) (lf 47834326425623) (lf 16040845503)) (node (lf 319523) (lf 1564847) (lf 14967070879) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 565315) (lf 106993846205060452603936802)) (node (node (lf 13490266249) (lf 117658213859356) (lf 13490266249) (lf 13490266249)) (lf 1925293) (lf 110514274869385) (lf 1941613)) (node (node (lf 46732801187861) (lf 138549740404776) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 53331750363153) (lf 16712130743)) (node (node (lf 981886983818403986) (lf 15772336214) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819325083) (lf 745499) (lf 3252619))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (lf 56627600613383) (lf 97926681079912863791333380) (lf 8707908163813707907236)) (node (node (lf 9961593105863934074886) (lf 116558836432926) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685025453) (lf 1794255) (lf 7449927727)) (node (node (lf 117108525670533) (lf 109963377180726) (lf 117108525670533) (lf 117108525670533)) (lf 33538661834773) (lf 1728595) (lf 2056315)) (node (node (lf 18144022421519) (lf 136354877866086) (lf 18144022421519) (lf 18144022421519)) (lf 103916399665309) (lf 6510190621) (lf 3211543))) (node (node (node (lf 4765048839) (lf 3162491) (lf 4765048839) (lf 4765048839)) (lf 8486285992611741450374) (lf 47834058006599) (lf 128108608413863)) (node (node (lf 44532435656713) (lf 1335363) (lf 44532435656713) (lf 44532435656713)) (lf 3154436111) (lf 13758931085) (lf 811059)) (node (node (lf 14429642899) (lf 15033172035) (lf 14429642899) (lf 14429642899)) (lf 1098977826827436180) (lf 5704818709) (lf 9445872513900345131196)) (node (lf 999903581552459926) (lf 34638307647519) (lf 52232641437727) (lf 3211559))) (node (node (node (lf 40134925950981) (lf 123154966773776) (lf 40134925950981) (lf 40134925950981)) (lf 97318121808009) (lf 127007083520135) (lf 128108474212521)) (node (node (lf 1812127763) (lf 1925283) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 14027448463) (lf 1859763)) (node (node (lf 1228948) (lf 13422649416) (lf 1228948) (lf 1228948)) (lf 1107989974220161174) (lf 47834259308566) (lf 1153058959534047422)) (node (lf 1368227) (lf 12819325087) (lf 14966972575) (lf 3178813)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (lf 125906229502117) (lf 1614019) (lf 59930162520133)) (node (node (lf 95117487743109) (lf 10469859356) (lf 95117487743109) (lf 95117487743109)) (lf 1532067) (lf 1044945627757707400) (lf 8389501005)) (node (node (lf 10537312403) (lf 109963242962996) (lf 10537312403) (lf 10537312403)) (lf 3691405331) (lf 123709085573321) (lf 16577781975)) (node (node (lf 4093878299) (lf 126458870415456) (lf 4093878299) (lf 4093878299)) (lf 1548349) (lf 14698569883) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3342691) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 112713432342661) (lf 1892455)) (node (node (lf 113810124972175) (lf 126454441230366) (lf 113810124972175) (lf 113810124972175)) (lf 11611185293) (lf 1053962173398220994) (lf 16040714415)) (node (node (lf 1237015) (lf 125356540198966) (lf 1237015) (lf 1237015)) (lf 32988906012692) (lf 6107619411) (lf 2072827)) (node (node (lf 52231030431767) (lf 16912449643) (lf 52231030431767) (lf 52231030431767)) (lf 12685058205) (lf 8389304349) (lf 3244315))) (node (node (node (lf 10134610055) (lf 3309947) (lf 10134610055) (lf 10134610055)) (lf 22542605918217) (lf 47833655336967) (lf 8781695141208057757862)) (node (node (lf 97316511015053) (lf 14227767331) (lf 97316511015053) (lf 97316511015053)) (lf 4058562945784431820814) (lf 5436465223) (lf 2056437)) (node (node (lf 12282159239) (lf 15436636262) (lf 12282159239) (lf 12282159239)) (lf 34638307680279) (lf 117112082825364) (lf 1153060609204256956)) (node (lf 53328528793629) (lf 1432179319744348190) (lf 15101321435) (lf 3326247))) (node (node (node (lf 9731907719) (lf 136349106503696) (lf 9731907719) (lf 9731907719)) (lf 1044931881915957412) (lf 8486430125394151096454) (lf 1049465172316979368)) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 26941055115281) (lf 16040845519) (lf 16712114405)) (node (node (lf 17044376608787) (lf 117661971955796) (lf 17044376608787) (lf 17044376608787)) (lf 1531963) (lf 135804653068487) (lf 2105597)) (node (lf 29140078370853) (lf 12819226783) (lf 6510338081) (lf 3211583)))) (node (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (lf 8412490009117514285188) (lf 1613893) (lf 59380406698052)) (node (node (lf 95118293049477) (lf 10603487262) (lf 95118293049477) (lf 95118293049477)) (lf 3288703013) (lf 745549) (lf 139104127590605)) (node (node (lf 117110136283283) (lf 125356405981236) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 114912724066449) (lf 141303956300009)) (node (node (lf 103914386186389) (lf 138553498501216) (lf 103914386186389) (lf 103914386186389)) (lf 68723570810925) (lf 6510305309) (lf 3178765))) (node (node (node (lf 7231862348606289805445) (lf 3342701) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 125908377247941) (lf 61029808136231)) (node (node (lf 927828394321764486) (lf 138549069316126) (lf 927828394321764486) (lf 927828394321764486)) (lf 15906218125) (lf 630853) (lf 7382859824)) (node (node (lf 30238650327047) (lf 136351656640566) (lf 30238650327047) (lf 30238650327047)) (lf 103915996995733) (lf 14295916691) (lf 2056379)) (node (lf 3468267126628559273998) (lf 16980091037) (lf 12839492371139302883356) (lf 3244321))) (node (node (node (lf 13355901063) (lf 10939924496) (lf 13355901063) (lf 13355901063)) (lf 22542538801160) (lf 98530627489893313900199942) (lf 136904835916005)) (node (node (lf 7674638247921714299016) (lf 15033172003) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 7449731143) (lf 2056439)) (node (node (lf 118209782145171) (lf 16644595832) (lf 118209782145171) (lf 118209782145171)) (lf 34088551858198) (lf 134154714382484) (lf 17248936159)) (node (lf 1297089471455674396) (lf 12819292335) (lf 15101321423) (lf 3260715))) (node (node (node (lf 9731907717) (lf 10940022812) (lf 9731907717) (lf 9731907717)) (lf 385069) (lf 40136939708425) (lf 893035)) (node (node (lf 12013723795) (lf 109962437656616) (lf 12013723795) (lf 12013723795)) (lf 11879702697) (lf 1712209) (lf 16980549845)) (node (node (lf 10404369013426501156891) (lf 14227955796) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8254890043) (lf 1108007568553951382) (lf 141304224751841)) (node (lf 55528088969221) (lf 17248526513) (lf 140752589668560) (lf 3350935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15aa39ac6850e69 0x171c2b549bd88aa 0x1b941b949bf88b6 0x1b741a9436b86d6) (w 0xc741b743498692 0x4b4108834886e7 0x270e298856c9383 0x271615a82b70345)) (q (w 0x271e34884250c49 0x27261ee83e70535 0x2924e5c77d0c11 0x1b5c3a949cd899e) (w 0xedc1a647538eae 0x1c4c2f4857a8eaf 0x19143678360939f 0x274e22a857093a3))) (q (q (w 0x18be31786d90c69 0x100231ac22506b9 0xbac06049d584d2 0x6ac1c6819093af) (w 0x1b442b649d9834a 0x157c36d855693b7 0x157e37485588aaf 0xd7a4eec6ff0e9a)) (q (w 0x27860a189df861e 0x278e37f87370e99 0x5544f2c7130afd 0x52c0a8801a93cf) (w 0x27ae0a1856e93d3 0x1b8c2c149ed8a62 0x1b541a6457d8afa 0x4cc21d855a8b07)))) (q (q (q (w 0xc94191818e93df 0x1f4e42387d293e3 0x27ce3c08785133d 0xf961ed83e50535) (w 0x1d424fac60d0c81 0x15624fbc7370eee 0x1b5439549f98256 0x214c40a472b8e5a)) (q (w 0x20ee423883a8e5b 0x1d424fdc3e90395 0x1c044fb49fd8e6e 0x1df430149ff8772) (w 0x2792501c5e11403 0x229448c853b0bda 0x1ddc4dd4a059236 0xfd41b54a078ef6))) (q (q (w 0x282e338872a9413 0x188a506c93f125e 0x283447c4a0f8d9a 0x1c541fa836e941b) (w 0x284e337862a9423 0x1c9a50ac46b0b01 0x10cc2aa4a178dea 0x286e39b874e9433)) (q (w 0x27f24fcc70713f1 0x1ebc0a34a1d8eea 0x220c095888c943f 0x288e182829a9443) (w 0x289646c89811391 0xb4e16982cf06b9 0xce2513c4330aad 0x4ac47b4a29861e))))) (q (q (q (q (w 0x4ac48b4a2b9202 0x1bd44944a2d92ca 0x1e543da4a2f8df6 0x1ed609581708f2b) (w 0x28c637a86ff1305 0x128c3f0882b1035 0x1c343934a33850e 0x28de3878726946b)) (q (w 0xd2251cc46d0035 0xee43a84a3b8416 0x102251fc701147b 0x1e643f14a4187d2) (w 0x14ec2ac47e3850e 0x291638a836e9487 0xf84523c24106d5 0x292e1f481d29493))) (q (q (w 0x1012526c32506dd 0x1b3c3114a4f87c6 0x294e39d829a94a3 0x1ec24f3c5ed13cd) (w 0x49448c47b1909a 0xd32510ca210246 0x131c24c4a55863a 0xab414d4a57892e)) (q (w 0x23c44af801a94b3 0x296e236858092bf 0xa6a52ec3c50699 0x106451c43ed87da) (w 0x297e37885809473 0x29860f681ef04f1 0x1542531c68f0ea5 0x1bc41b84a658a62)))) (q (q (q (w 0x1c541b84a678dc6 0x29ae368855094d3 0x1c9a3f0c7e1050d 0x17843034a6d8e12) (w 0x19a4122827a94df 0x15140c4859894e3 0x292e2f08a4a8a8b 0x6a539c12302e9)) (q (w 0x53c455c8a11156 0x22c253ac15502b2 0x29d446e894d13d2 0x23644f488ae94eb) (w 0x1c6c1b849e99292 0x7bc0f888cb14ef 0xc743808a5c94f3 0x29ee045816c94bb))) (q (q (w 0x5ca53ec06502e9 0x1be43944a7f8116 0x2a0e348897a9503 0x2a1617082d90801) (w 0x4dc543c10302e1 0x2a2e09081749513 0x1da2546c4390c61 0x21343c64a8f8e6e)) (q (w 0x2a4e00387dd1523 0x18ac31882b90d51 0xec41e1829a952b 0x1c54888168763) (w 0x111454a4a918946 0x2a661878334952f 0x188254dc84d102d 0xc3c1ae4a9d8d8e)))))) (q (q (q (q (q (w 0xecc1e3829a953f 0xf1e0fe86228767 0x4023cbc7990f2d 0x1b3430f47998642) (w 0xfac15a829a9543 0xc741b9834f069a 0x2a8e19186f287d7 0xa6a552c1fd04b9)) (q (w 0x7d419c4aa78646 0x2aae34889369553 0xa6a556c5310ad5 0xeec1f24aaf8e7e) (w 0x17f2558c40b0812 0x1e340034ab38a26 0x6140e7478d8f1e 0x2ad6348896a8f1f))) (q (q (w 0x2ade48b8425123d 0x7bc1238aa706dd 0x2aee18e834a9573 0x122255ec23f0535) (w 0xc240724abf8a1a 0x10ac213896a9583 0x2a4e54982869587 0x1212562c2171575)) (q (w 0x1f741434ac78a1a 0x2b26367835c8fbb 0x128a565c6c70c3d 0xea414d4817902e) (w 0xf041d7829a959b 0x2b3e2128484875f 0x1cf42f381870b31 0x2b4e535833895a3)))) (q (q (q (w 0x21a256ac2b50699 0x6aa56bc50d0a26 0x1e1c0034ad9812a 0x60c0e747878f12) (w 0x28bc0fe89a88f13 0xe5c2004adb8dee 0x2b7e1f1876a95bb 0x1dca557c68d155d)) (q (w 0x1cdc3b54ae18bce 0x2b962d5888495c7 0xd82573c30f06c1 0x18c2574c56f0da2) (w 0xfd43b94aeb888a 0x2bbe0c181a695db 0x1572578c4450aad 0xc943794af38206))) (q (q (w 0x1b2c19b4af58a7e 0x38c04e852495ef 0x1fc06e4af981b6 0x2bf609b816a95f7) (w 0x5ba57fc1830395 0x4dc0b94b018206 0xe8408783369607 0x2c1e29d857e960b)) (q (w 0xe461c983910de5 0xe4e34c839f0e95 0x4dc584c06502d5 0x128c39688289617) (w 0x25457d45d38ba6 0x2c3617180c08e5b 0x2b32587c08f02e9 0x13343164acd876a))))) (q (q (q (q (w 0x13a43004b118c62 0x2c5629d855a9627 0xce458bc6cf0c41 0x2c6e17180c29633) (w 0x15bc58ec6cd0c81 0x10141818acc963f 0x1b8c2aa4b218812 0x102c18389c89647)) (q (w 0xab41a54b25880a 0x2c9e159874f0dd6 0x38a594c0bd03a1 0x5ec5194b2b816a) (w 0x1be4393417b82f2 0x2cbe04d81aa965b 0xc2a598c6b50535 0x101416f8b33855e))) (q (q (w 0x1e1451a4b358812 0x15ea59cc6fb166f 0xeac14d4b3b8bb2 0x2cf62048405055e) (w 0x2cfe2a085d50af5 0x1c6c0af85430b01 0x109450785509683 0x102c1568348941f)) (q (w 0xf8c2ed876c9687 0x26e45664b458e36 0xeec14d4b478772 0x17843b64b498756) (w 0x2d3620f86329697 0xd2a401c8531005 0x2d3e146831f043e 0x2d4602f806106e1)))) (q (q (q (w 0x1ca25a9c6cd0c89 0xb841274b558cca 0x2d66029817296af 0xdc41b78b5116ad) (w 0xd3a5abc15b0b02 0x2d6e0938175005e 0x2d225aec7850e55 0x2d7e204840b07be)) (q (w 0x1b0a5b0c51d0c11 0x56c53c4b638902 0x17543014a7996ae 0x2d9627f860896af) (w 0x7bc16c8157049d 0x2a2a5b3c36d06de 0xb7c3b54b69810a 0x5ee055817a96d7))) (q (q (w 0x5dc05480ab1525 0x7540dd81bf02f2 0x5e6348874a8153 0x1aac5b6c44d0cb9) (w 0x1dac325836c96df 0x1a443124b7187c6 0x5cc016816e96e7 0x1ca637b872896eb)) (q (w 0x122a5bbc70b0cbe 0x2dee0388b798a22 0xf945bec2d90811 0xf925bfc3b5159a) (w 0x2e06202840b060e 0xc0c5c1c0b505d9 0xed45668b7f07ca 0x2d4c2b74b7f9702))))))) (q (q (q (q (q (q (w 0x2e1e0c28394970b 0x2e2638a83e306d9 0x2e2e016802f0691 0x2d625a2c77d1689) (w 0x1c541b94b5980ba 0xda402e824c971b 0xb6c52c436985c2 0xd341a9831f14b3)) (q (w 0x4ac2ad43538816 0x2e461da89c8971f 0x1daa5c9c65d0cf1 0x2e56388865d0dce) (w 0x2e5e36c86ef0695 0x2e525ccc7110cb1 0x1bbc1a74b958d6a 0x1c5c32e4b9b8db2))) (q (q (w 0x1c1c29d8b8e973b 0x27245b58408973f 0x2e8e26486089743 0x19523cbc797000d) (w 0x18ca5d2c6110e22 0x1c42454ba78566 0xe5c1e584049753 0xf7c5be836c9757)) (q (w 0x1b5c36a8ade975b 0x2ec61258370975f 0x21aa5d9c3e30811 0x11542b74bb585f6) (w 0x2ee622a8646976f 0xd3a5ddc3f307d9 0x1daa5dec7050436 0xb941b64bbf8d56)))) (q (q (q (w 0xdcc17083709783 0x18343214bc3863a 0x2b5656a834e978b 0x59a5e3c5db13c9) (w 0x1dca5e4c00b0012 0xb8c0e94bcb8d56 0xdaa1f8c3f106d6 0x2eec1b94bcd85b2)) (q (w 0x2f463068644979f 0x1c545e74bd388aa 0x2e361f18b8c979f 0x1daa27ec0b709f9) (w 0x10e410f4bd5955e 0x21e25ebc34f0ab6 0x16406d4bd985f6 0xbec4344bdb80a6))) (q (q (w 0x2f7e17d887097bb 0x2aba5f0c78514d9 0x17043014be385be 0xef41d6829a97cb) (w 0x2fa627f86c497cf 0x2fae14482930791 0x2fb65f382df15c5 0xb7c5f7c6eb0ed5)) (q (w 0x2fc61f18409175a 0x2fc42028b330811 0x2f342044b3387c6 0xc42ad4bcd87be) (w 0x2fce324876897e3 0x2a6e2518a9b1009 0x54c5084bf5885e 0x18ca5fcc31d17ef))))) (q (q (q (q (w 0x1db25fdc74d0dce 0x2ff6557829b07de 0xd4c37586870e9d 0xd4e1dc8405069a) (w 0x1dbe3b786df0ee1 0x1dc64ba84251351 0x2ffe18e832102cd 0x300601a82b7043d)) (q (w 0x27324ebc4fb13ad 0x16458d49cd806e 0x2c3602c8b0c9637 0x30021b4c1ef06d1) (w 0x7c41944c0183da 0x11e620c84788653 0x11da35cc6890d71 0x107430944778832))) (q (q (w 0x11d620c8474883b 0x112a2a3c41b0a8d 0x105c223444b882e 0x112620b8448888f) (w 0x942126c1ef0499 0x7bc127425183de 0x184e34386a6849f 0x87a353c6870d51)) (q (w 0x7b410e421f83da 0x8860f68220843b 0x2962354c6f515b5 0x48c3ab4a5983da) (w 0x1a7633f869c8eaf 0x8d22c1c6e50b05 0x79c11c423583ce 0x8de0f382368473)))) (q (q (q (w 0x10c218dc1e90635 0x103c2174431881e 0x117e208845e885f 0x1182231c41108c5) (w 0x103c21644618822 0x1ac634086b0885b 0x81a307c6830c1d 0x794104420783ca)) (q (w 0x29260b08a488413 0x2a32538c07d14e1 0x1c0c5754a8d8e06 0x2bae3858b5495b7) (w 0x2fea5aac707171d 0xf0c5934b8f8dfa 0x2ae638c8ab8964f 0x2a5a5a7c297169d))) (q (q (w 0xffc5f64a978e06 0x2dc638a8b7097db 0x29e21f5cbc307d5 0x1e4c0034a7986aa) (w 0x1e2e3c580068f27 0xa1a003c791000d 0x1f6c14347918fb2 0xa1e3ef82868fb3)) (q (w 0xc6a3edc7eb0635 0x204c251431b8fda 0x1fae40a84a28fbf 0x128a3f6c8190945) (w 0x207425148139036 0x2056419860e8947 0x183a40cc8370c1d 0x20d4307481b9062)))))) (q (q (q (q (q (w 0x183e417860e903b 0x1cd2417c8550e69 0x215c39a483190b2 0x1cd642787349067) (w 0x1e4241ac8511081 0x21443ef479190a2 0x183e428860e8fbf 0x1e2a39ac8510e69)) (q (w 0x214c3ec478b90a6 0x1fae42987ea8fb3 0x1ea240dc8531035 0x21343e347a9909a) (w 0x1f4642687d08f8f 0x203a402c84d1009 0x213440a480f909a 0x1f2642387c8902b))) (q (q (w 0x1a403c847100d 0x211c1434007908e 0x1fb642387ec850f 0x1e4a404c82b1011) (w 0x20ac40947939056 0x1ff63ff87fc9027 0x1f323d2c7ff0f49 0x1ffc3dc47cd8ffe)) (q (w 0x1f5e3ff87d68f73 0x1fd23d6c7ff0f59 0x1ffc3e147f58ffe 0x1fa63ff87e88f87) (w 0x6a3ffc95b0035 0x106c00d44ad895a 0x105e20b801a8837 0x6a415c8cd0035)))) (q (q (q (w 0x106400d440d881a 0x129e253801a8833 0x6a259c4b30035 0x255400d483791fa) (w 0x211e4a2801a9083 0x6a426c9490035 0x253400d484f92c6 0x214e496801a90a3)) (q (w 0x6a42ac9570035 0x245400d485792a2 0x219e433801a90b3 0x12da00dc8890035) (w 0x234425b40198032 0x3e00784b69113 0x222200ac015096d 0x23bc3ff44b791de))) (q (q (w 0x10760f9841c8fff 0x1032415c1e31055 0x7ac40c440d919e 0x20760f5881c9033) (w 0x206a307c1eb0c1d 0x7ac40a481b83d6 0x20de4618836902b 0x211a420c8e51081)) (q (w 0x2364426484791aa 0x213e47a884e909b 0x214a428c8dd10a1 0x23a442a48539196) (w 0x215e470885690ab 0x219a42cc8c710b1 0x21fc00d485f90be 0x219e3808b268037))))) (q (q (q (q (w 0x2fb2444cab906d5 0x1c6c53c48cd87f2 0x23f60fe8b1891a3 0xcd248ac1fd0c49) (w 0x2a4a496c1fd14a2 0x7ec4a2c3130622 0x87a4a4c33b066e 0x25361a78ad5005e)) (q (w 0x3c00a801912bd 0x10f424d4951936a 0x55c0a6841692ab 0x256e38c865892af) (w 0x258e2eb85df0029 0x184c53cc2bd0ea1 0x155c26686e91573 0x27764ee86ff0ab2))) (q (q (w 0x29c413c82ad0441 0xcda538c2450cd2 0x2eec5224b19861e 0x245c22a8920964f) (w 0x14e422b878c97db 0x204a5fdc56d0ae2 0x1d32601c5cf0b9a 0x14fc20b4ab99572)) (q (w 0x2ae24fcc55713f2 0x6fa602c555099a 0x6fc05681bb02f6 0x55c0a68836815b) (w 0x55c0a6885882f7 0x6fe28886c48377 0x1dbc5f1c2af17c5 0x1024202876d180f)))) (q (q (q (w 0x302638985ed07d2 0x1022605c1fd0669 0x23365f388cd07ce 0x1014181830707d9) (w 0x107c2ae43ed8816 0x23364668404981b 0x303e0bc86cb1815 0xc7c608c0390695)) (q (w 0x219c16d829b169e 0x2d3e1a9840b080a 0x6aa609c8010859 0x2a4260ac3491802) (w 0x122a548c5350a66 0x7d43114c178a1a 0x29ae53583369833 0x1d4c3a882b314a5))) (q (q (w 0x306e3868b2c94a7 0x3076114822f1525 0x2d3a60fc7370ed9 0x87a5a7c3b90e02) (w 0xd2c1a680390572 0x30863a987510dd6 0x7d4611c22304b9 0xc1c181829a984b)) (q (w 0x30a61e58400984f 0x30ae282850b0945 0x1af2077c0ef02f9 0x1ba42c04c2d8d26) (w 0x30c61168bc4985f 0x1da2619c31f170d 0x1afa61ac6ab0b82 0x97261bc67f0d02)))))))) (q (q (q (q (q (q (q (w 0x128a61cc1e703ca 0x309c43b4c3b8b36 0x197261ec8f1136a 0x20f434e4c3f88d6) (w 0xc5c1af483d9026 0x310e08185509883 0xf5a622c713183d 0x229a1e9c3d30506)) (q (w 0x25421ebc3e307d2 0x1b441af4c478bc6 0x312e30b86d29893 0x1ddc2f683e91889) (w 0x313e26780a6989b 0x273a628c22d0c89 0x17944a84c5388ca 0x4dc2bf4c558bd6))) (q (q (w 0x3166115836098af 0x1af262dc777183d 0xfa42034c5d8d1e 0x19fc34086bc98bf) (w 0x318e0c881a898c3 0x2584632c6910c3d 0x319e207841512a6 0x19fc342874b136d)) (q (w 0x31ae3f783a498d3 0x1fea636c3e30801 0x31be1bc83d5050e 0x1122638c3e30ee5) (w 0x1dca639c4cf006e 0x1c1c4f74c758e26 0x31de3bb8a1a93df 0x15ea63cc0270c49)))) (q (q (q (w 0x202a63dc71708d6 0x103c013842d0f2e 0x31fe1fa8c1e98fb 0xd8a640c6830c41) (w 0xd72641c2c7058a 0x79412f4c85858e 0x1343224c8783ce 0xb2c1628bc49913)) (q (w 0x323630686209917 0x323e26e84e30c81 0x32461dc83b71139 0x324e38083b914a9) (w 0x22fa644c04b1911 0x12ec2164c958bda 0x32661e5835c992f 0x6f264dc60d0c3d))) (q (q (w 0x7fc63c4c9d8302 0x327e1dc8a1a98f3 0x328638083b91575 0x328e25f84c30c49) (w 0x31f2652c9ff136d 0x1c1c4c24ca78a9e 0x32ae23586529953 0x1892656c5ed114d)) (q (w 0x19fc6404caf8d36 0x1a6c150874a9903 0x2b2e565874a9963 0x105a659c5010911) (w 0x18343694cb5807a 0x32761648c9c996f 0x32c634d8a9d1961 0x210265cc02504bd))))) (q (q (q (q (w 0x32ee0078019002a 0x32a265ec53b1429 0x1c6c1b94ca98e02 0xee447a8b46997f) (w 0x330608181a6968f 0x106265ac1ed1969 0x203c40b4cc38032 0x2142663c463198b)) (q (w 0x263c00c800f002a 0x332e37387729993 0xc8408f8ad517ad 0x188a5ebc9ef0e0e) (w 0x4c452a4ccd8c1a 0x97a667c707076e 0xc541af4cd1845a 0x31ee29d8c7a99a7))) (q (q (w 0x121a66ac11f0ab1 0x17b44574cd7883e 0x336e0b18a1099b3 0x1b1266ec6b10d7d) (w 0x13cc3b94cdf8d22 0x2c841748acc99c3 0x1da25bfcb8116fe 0x7b41a54ce38d1a)) (q (w 0x1a246714ce583e2 0x339e375834e99c7 0x6a674c5a91281 0x3392675c1310266) (w 0x330a676c87f076e 0x1062661c46508da 0x14ec4f74cef823e 0x33ce235857c99e3)))) (q (q (q (w 0x33d652b844b092d 0x932675c11f19d5 0x33de32c865305ca 0x124a20ec68b0839) (w 0x124a67cc4990062 0x30441a64cfb8896 0x33f617486b89823 0x1252622cc45151e)) (q (w 0x20604084370a3e 0x6aa67fc5430835 0x2d40704d01813a 0x341611686b09a07) (w 0x106a647cc8f0bf9 0x8cc1b04d0788da 0x136c26b86409a13 0x172c2fe44db991e))) (q (q (w 0x342e2f1857a991f 0x1924686c4f308ed 0x13c42bc84748c93 0x3f40c84d0f80be) (w 0x344e095834c9a23 0x29a68ac439043d 0x345e07080e30056 0x346604580a701c9)) (q (w 0x285a68dc1230699 0x22c0ba477f8efe 0x34762788478942f 0x21468fc12702e9) (w 0x27241da8b429a43 0x1c041a94b438efa 0x20da691c78306a7 0x15aa692c14b02a2)))))) (q (q (q (q (q (w 0x1c544664d278b82 0x1c645d848cd87c6 0x34a60ad816e9763 0x1df41f18bcd1679) (w 0x2f362128486967b 0x29b2695c05508ed 0xf8c1b54a6d8ef6 0x34be37c8a6c9a5b)) (q (w 0x1c9a698c05302e1 0x56c2bf4d338f02 0x34de2e4856c9a6b 0x2b8a466c7771199) (w 0x14342fe4d398eee 0x34f603f81749a77 0x2dc40ab82e5049d 0x1b74395836f06da))) (q (q (w 0x29b43bd8baf0dae 0x1bd46994d3f8e1e 0x56c53385809a67 0x350637a8a6c94cf) (w 0x2d226a1c5130d89 0x106a5d0c3bb1742 0x19ac3944d4580f6 0x15fc27884768e53)) (q (w 0x351e38685430b02 0x1dc6a4c15102e5 0x35360ac81729a97 0x270a6a7c5c91385) (w 0x4640b74d518286 0xf4314821e9aa7 0x355e0ac81709aab 0x35660b7805102e9)))) (q (q (q (w 0x10ba68ac43b1a29 0x1dca6adc7871002 0x2b5410f4d5d93ae 0x22026b0c34f1abf) (w 0x76c69d4d63877e 0x35763758d5c9acb 0x10026b3c7070699 0x2d4c4de4d698776)) (q (w 0x35b61f484049ad7 0x5aa6b7c6110c59 0x35ce0908d7180fe 0x16025e0c2e91781) (w 0x13dc35c4d758a76 0x1ad45f78b889aef 0x1741274bef848e 0x35ee28686c49af3))) (q (q (w 0x35f61d58c271561 0x1afa6bfc3bf13ed 0x197c3924d8185de 0xacc2014d838e16) (w 0x36163068c648567 0x2e026c3c53b0aa9 0xb7c5a44b819afa 0x2ac41f484050ede)) (q (w 0x35f661384009563 0x1db26c4c9ff121d 0x10e42aa4d8b8ef6 0x363e16f876e9b1b) (w 0x2ef26c8c3c11589 0x7a41ae412d825a 0xe3c52c4d9383ce 0x180a6cac40b080a))))) (q (q (q (q (w 0xec2ac4d978f0a 0x366e37c8d998aaa 0x32d26cec0831515 0x367e1a4834d0642) (w 0x2b1a6d0c0f70819 0x74a6d1c40f0822 0x36961f3876f05d6 0x15646d0c1291b41)) (q (w 0x221c2d58da7928e 0x7645594da9877e 0x165c6d489f69b57 0x104c2a84da992c2) (w 0x184c3a94dad881e 0x6ac206809f0eee 0x43c4438189077e 0x251c4898dad0206))) (q (q (w 0x36a437f86fd0e02 0x319a6d4c4a912c2 0x251c3818c678e82 0x16a46d34dad8b52) (w 0x165e2cb8da91b5a 0x253a6d3c0fd02dd 0x165e2ca85971402 0x36a620a840f0c3d)) (q (w 0x27ae209841113d5 0x1c4435984670ca5 0x36be10983489b5b 0x2c4a6d8c53b13cd) (w 0x2844ec4b138bb2 0x176428b86009b67 0x32ae38b8caa8bb3 0x10446dac065090d)))) (q (q (q (w 0x99432a4db7881e 0x36ee2ef876e9b73 0x22a26dec5db0c0d 0x63a6dfc94b13d6) (w 0x254a1c6c38d076e 0xd240fa821b0c46 0x1054207840d071a 0xe366d08da71b42)) (q (w 0x121a6d3cdb71285 0x16026e0c40f0822 0x103c1e34dc38e2e 0xae410e4dc5882a) (w 0x371e1df87528573 0x121a6e4c13702dd 0x3684207841114fa 0x373604781709b97))) (q (q (w 0x10346e280fd11f6 0x250c21c843b12a6 0x155c1c689131b96 0x2140ba438d9b42) (w 0x5d407e8da7081a 0x1c5c50a4da182de 0x369e2ed8a00942b 0x1ddc37e83bf0ea1)) (q (w 0x251c6218da09b97 0x165c2078413071a 0x165e6ca8348871b 0x156a621c4450ab9) (w 0x17843b74d958872 0x373e37f87549b43 0x1d3a67cccf919f5 0x1a8437e8737077a))))))) (q (q (q (q (q (q (w 0x374637f855899f7 0x1054209872f0da5 0x6ac015816c9ba7 0x13c42c04dd58242) (w 0x10442b74dd78afe 0x1bd451a4dd98826 0x2240b547818f02 0x377604181749bb7)) (q (w 0x15fa391c77b0e45 0x184a6efc57b00be 0x150400a4de1899a 0x295c2c0857d09d6) (w 0x14c02e870d0932 0x378e02e85808933 0x1db26f2c07902e5 0x18aa67ec76919fa))) (q (q (w 0x1ec6a44de78872 0x37a608185569a93 0x40c19b4deb866e 0x37be03c827a9bdb) (w 0x36526f8cb031bb1 0x1bfc50c4d958e06 0x1b2c1af4df38a76 0x1bfc09285589beb)) (q (w 0x37e603d81729bef 0x5c26fdc3a1066d 0x1e40b54dfd824a 0x38063c186029bff) (w 0x104c2088d270c05 0x380e5d187529a4f 0x252a702c30f0da5 0x381e09b81591bb2)))) (q (q (q (w 0x5ca704c30f1bf5 0x36fa703cdb71c0e 0x1ec0b9815902a2 0x24ac1c68e071286) (w 0x36fe21c8556871b 0xafc3534e078256 0x383629f8d949c17 0x5ca51ec7831479)) (q (w 0x43c2a84e0f80ca 0x35fa708c40f0826 0x13b43b74e138dfe 0x369c4a54e1589d6) (w 0x181a693c77d1a4e 0x1ba43a64e178efa 0x1bfc26384c90aaa 0x386e04284949c33))) (q (q (w 0x377a70ec6fb0e4d 0x368c4a74e1f8a82 0x150c50a4e219a4e 0x33dc24c86589c47) (w 0x1266332846b0e1a 0x17f2712c12302dd 0x13ac24a4e278b82 0x5640a7840c9c53)) (q (w 0x404236840c9c57 0x38b61c68e2b0b02 0x69a717c3e9039d 0x1b747164e318246) (w 0x14ec2ab85590876 0x4dc2e08e2e9c5b 0x27ac6ec856b1152 0x38ac52d840c9153))))) (q (q (q (q (w 0x250c71681290236 0x16a44a3853b1c42 0x27ae693894f12c2 0x1b542aa843918cd) (w 0x16a44a3853b13d6 0x250c693894f12c2 0x22a44a549eb9c42 0xe34209841113d6)) (q (w 0x104445449eb9256 0x22a6495838d0826 0x36a252dc13706c1 0x1bfc5214c678d1e) (w 0x40c2d589471b53 0xe5c1df8b19110e 0x252c4f58d27129e 0x221a6ecc92b1152))) (q (q (w 0x251c70885511982 0x104c6ec87550dfe 0xc3c6e9838d081e 0x24ae633892b13d6) (w 0x319e69385ab129d 0x38c2660c12b1485 0x244c4f5838d078a 0x16ac4434dd39256)) (q (w 0x1c0466089471ba6 0x253c4a9892b1226 0x22a44a589eb1a4e 0x254e21c8d869257) (w 0x154408183bf034d 0x103c2098e11110e 0x250c4a98947071a 0x1bf4693894f1b46)))) (q (q (q (w 0x22a44a5892b13d6 0x38c463388869ba7 0x254c4a3838d0772 0x349c4a78da31286) (w 0x252c49589eb0dfa 0xe366e989131152 0x221e1c6815b02e5 0xc942a18a1511a1)) (q (w 0x221c047807b081a 0x15fa454c38d02b6 0x2140b9492b8a82 0x22a61c6815b1152) (w 0x27ae5e386e91689 0x22a44a18db7110d 0x18c415c862a910f 0x2aa215cc6db0dda))) (q (q (w 0x37044a148a98206 0x2f1e206807b168b 0x221e4438df11295 0x15444a3811b178d) (w 0x104c0b78b750206 0x2f1e4438065081e 0x53420680851689 0x221c0328bc700a2)) (q (w 0x46c7064887871a 0x2f1e0ab8df8968b 0x1b12633c1031b91 0x13fc3024d278d1e) (w 0x36de11186449b47 0x5ca6e0c2431a59 0x1e143934dd3811e 0x37c637f85549bb3)))))) (q (q (q (q (q (w 0xd3a706c77513c5 0x299a708c12b0e0e 0x5cc38d805300aa 0x38ae3328b5c9c43) (w 0xc4716c03b02e9 0x38ce38d8b069c5f 0xd3a159c2b31435 0xd3a50dc31d0e0a)) (q (w 0x38d638282130232 0x8e271bc5db0ed1 0xadc10e4e398fa2 0x2bb638a8aec9c77) (w 0x21e334808704f1 0x213271ec9db06c1 0x260400a800f0032 0x30ce1f78c329c7f))) (q (q (w 0x390608c81271099 0x15f42bf847319fd 0x4844264cff8e2e 0xc7c1a54e43822e) (w 0xbfc5114e458426 0x391e38c836c9447 0x194a724c5310add 0x1c5c23a4e4b8e22)) (q (w 0x128a726c6550cae 0x32f2727c4c30b12 0x1c645514cbd8e2e 0x394601e821c9547) (w 0x1e5a27ec51909f9 0x1e62729c1090222 0x63a08fc53f023e 0x147400a4e55871e)))) (q (q (q (w 0x276c1af4e578a2e 0x396e1c5829a9cb3 0x39763a8874d057a 0x1d2c01287971c9d) (w 0x2fa72fc335066e 0x2c341b5805702a6 0xd40158274817f 0xe401682748057)) (q (w 0x25164a283369cc3 0x342a4a9c70312a5 0x5b2685c7130a82 0x39540e64e6382a2) (w 0x143c0ec85fc9cab 0x399e35186329ccb 0x31641034e698886 0x1f743c987c7028a))) (q (q (w 0x16444184e6b8fc2 0xbac27d86b88b23 0x2e843758bac9cdb 0xf8c3be84051692) (w 0x13c2b74ba18e2a 0x1182737c14506c2 0x11342b84e7189ae 0x39d60938bbc9ce7)) (q (w 0xc740ab814d1056 0x79c22a86449cef 0x56c2c04e7983d6 0x39f621286229cf7) (w 0x237c73fc77d0809 0x56c44f88db1a9e 0x2e3409b83e317f2 0x55c0a6882a9d03))))) (q (q (q (q (w 0x464093882a9d07 0x27bc4e188d69d0b 0x3a0c0f38bd311a6 0xf7c1b6824711ce) (w 0x56c46d8e7711c6 0x27be18e8bc3026e 0x17243b7877d11bd 0xf7c5e089ef0b82)) (q (w 0x227c0ad88db063a 0x227e38a8bc302a6 0x237e3b985c10ad9 0xf7c44f86e90a5e) (w 0x236c09b831d1782 0x227e38a8bc302b6 0x1c6412383df06d9 0x1c1c74088d693df))) (q (q (w 0x55c7428acd14aa 0x227c47581e3171a 0x2f0e378834e913f 0xd8273bc1371c1d) (w 0x3652740c1e903ce 0xee42014e858a76 0x364c1e58c3905de 0x327a743c89f1192)) (q (w 0x7ac0f286210d1e 0x391451141eb8e02 0x7ac47183b90806 0x364c1e58e871182) (w 0x232438088eb03c6 0x28d20f1c777113e 0x17043b741eb8df6 0x133422348e38d56)))) (q (q (q (w 0x327e374858491d7 0x1dec3954d938ee6 0x3a26388876c9d0f 0x48c46b85b710f9) (w 0x78e0f188f30256 0x5ba43ec53f17ad 0x79c1b0813703c6 0x78e44f88c903d2)) (q (w 0x227e38283a91c89 0x20aa46bc1571bfd 0x5ac1b88083064a 0x20ae38c824311ae) (w 0x20ac032825f1181 0x20ae0f281e702d6 0x2302479ca7d190d 0x20ac74188f31bba))) (q (q (w 0x1c8a415ce7911ce 0x30e446047238e12 0x100446982ef161e 0xd8446483e31056) (w 0xce408181e71b92 0x7a40f28335072e 0x18aa0f3c1e3118a 0x39dc1b0482b8992)) (q (w 0x234e37b8a6c9183 0x1b4a473c32306d9 0xe5c53148f38e8e 0x134415f861297af) (w 0x321e40684609873 0x15726ffc1dd0bf9 0xe5c2024e778dd2 0x2241808b2a9cf3))))))))) (q (q (q (q (q (q (q (q (w 0x3a0e27586089657 0x34e22dfc4bd0b7d 0x2322745c71507c6 0x5bc09b815b1d02) (w 0xce408181e711b6 0x78c46281e503d2 0x7960a78e2283c7 0x31ca0f3c2ef080d)) (q (w 0x15640d585570e06 0x5b4032848a83d3 0x23261f18a44918b 0x207246dc5c11a75) (w 0x105440a481d882a 0x206620a8818902b 0x206a307c4150c1d 0x1344705481b882a))) (q (q (w 0x290e37c8a4298e7 0x390267dc77719f5 0x1c1c6604e0b8256 0x36463828d909983) (w 0x362a711c7031b19 0x1c0451e4d8b8e12 0x38c61db8e30947b 0x3912720c67f1c9d)) (q (w 0x1c1c66a4e458e0a 0x21f600b887c99ab 0x351a533c71b14cd 0x245384d478022) (w 0x27e609589f894e3 0x20f2727c6ff13f9 0x1c4c622483d8cfe 0x30863808c20988b)))) (q (q (q (w 0x32c25f7c71917dd 0x12942954cb1853e 0x1b8432d452b8a5a 0xc8471a452d8cae) (w 0x196e29f8cd48caf 0x2fba538c07d14e1 0xec67a4bef87e6 0x7f45144cd5892e)) (q (w 0x1ac7298c3a99eb 0x121424385070a02 0x169c2514c3b83c6 0x18341e34e358b36) (w 0x24b45eb89149d03 0x30e661c81aa9d1b 0x32245494e8f8ea6 0xcd4163837901d2))) (q (q (w 0x2a7c1b0825d0672 0x2a4e0f1822d061e 0x2a4c12e82a10669 0xce2549c22d061e) (w 0xe341878a93003e 0x30c43408a9386aa 0x3a46306822d04be 0x78c34086950fb9)) (q (w 0x3a5610283389d27 0x1c926adc1e31ab5 0x8b41b047258e1e 0x3a6626687529d2f) (w 0x78c2a88e531c69 0x31fe38a8c7e9d37 0x3a761bc837b06b9 0xb2c1638ac90c85))))) (q (q (q (q (w 0x253403c841a9593 0x25360f686f1005e 0x183474fc4550c81 0x12142978c0c9d43) (w 0x1ddc7444ea38ad6 0x269465d4e898e6e 0x371e3bb8dc69977 0x22fa11ac0450469)) (q (w 0x3a96494894117f2 0x3a9e00880090269 0x3aa63f588290ba1 0x1b3421186930c3d) (w 0x15640998cee9d57 0x1c4c2a085848267 0x4f418b836099df 0x3abe16886b09d5b))) (q (q (w 0x78c3c387a70225 0x3ace14f82089d63 0x354a69ec1271a79 0x357c7084d53829e) (w 0x37726afc12b0e0e 0x31cc01f4eb58256 0x157275bc4450c66 0x75c69d4eb9882e)) (q (w 0x3af62e48d3a9d77 0x4ac383894d1d71 0x1ad4296494d83da 0x1d743ac86f29d73) (w 0x216c2d888788eb3 0x3afe35a87728ebb 0x5e2760c14d10ad 0x215a54ec691153a)))) (q (q (q (w 0x1562761c1510296 0x1c1c1a68ec58de2 0x9cc0ba4ec78256 0x37bc4a642738256) (w 0x25361098eb504f6 0x25326f7c26f02e9 0x196e0958def0cb6 0x9cc32d826702e9)) (q (w 0x3b141a742678256 0x99e095870704ce 0x9ce42e81db10f5 0x9cc0eb81d910b5) (w 0x19743448b3084e7 0x309c434465b8e22 0x2536286851312e2 0x54007801910bd))) (q (q (w 0x3a0c3014b3190ea 0x4f40a28eb09d07 0xb1416886c29d6b 0x145c2ef86049d8b) (w 0x2d2e1f48b4a9d93 0x180c5b085d71991 0x3b2e4b389870eee 0x1a4447e854f1229)) (q (w 0x1b0c151883c9d9b 0xfdc594483d8d7a 0xb9c15d8e5a9653 0x73c0e681a5034e) (w 0xd7402581489cb7 0x1542be4ecf86be 0x11ac59f4ed180a2 0x20442304ed38e2e)))))) (q (q (q (q (q (w 0x1dd63ba8c7e9dab 0x31fe36c86ed0ab9 0x2a276bc4bd0bf9 0x78c4a440a983c6) (w 0x30760f18c1c9293 0x1a3c3c1e30f0d 0x78c3c5400783c6 0x2a460f18a908f17)) (q (w 0x1e323cbc1e30f2d 0x78c3c9478d83c6 0x1f860f187e08f27 0x1f8a056c1e30159) (w 0x78c3ee47e383c6 0x1e460f187908fbb 0xa1a3ecc1e30fb1 0x78c5fd428783c6))) (q (q (w 0x28ce0f18a3297f7 0x31f2653c1e3194d 0x78c6374c7d83c6 0x25160f1894498df) (w 0x394a72fc1e31cbd 0x78c7354e5383c6 0x39ae2808a3283c7 0x3b6651984230c3d)) (q (w 0x3b6e08b812112bd 0x3b763c987d5046d 0x16fe2df87ed1049 0x191276fc7930fc1) (w 0x2bc0de4ee188b2 0x26240fe89029dc7 0x3b9e04482749dcb 0x21e2774c22304e9)))) (q (q (q (w 0x1e6a775c9750a1e 0x1e4c3e5479b8f0e 0x1edc64e4eed840e 0x32763c9878d0fc2) (w 0x1b4a777c50d0d85 0x5442b4ef1905e 0x3bce4cd8019001e 0x102a77ac7970945)) (q (w 0x7f419c4ef79692 0x2b8c36a874c9df3 0xaf40d54efb8e6e 0x7bc55e42bf857e) (w 0x564768816c957b 0x1b8c0ad836e9dfb 0x56c7194eff8de2 0x1f7c41185ba9c67))) (q (q (w 0xcdc0128eec8b77 0x25c06d4f01866a 0x2062781c07f184e 0x3c1622a84571ca6) (w 0x196250fc78b143d 0x3c1e38b824508e6 0x205a784c0e91d61 0x2a9a785c5c70b86)) (q (w 0x2a9e1b58b270476 0x338a786cbbb0ee5 0x3bd2787c00f0e26 0x38bc2234f118842) (w 0x10ec09485569c5f 0x155c01684949e27 0x7f44e3402d8876 0x2db61118b6c938f))))) (q (q (q (q (w 0x3c564b889c71219 0x26e278bc6870ea5 0xfe41fe8f171d9a 0x3c6e29386089e33) (w 0x11ec78c890d0612 0x3c661fe84b10956 0x22c07e80a50345 0x35640ba816f0ffe)) (q (w 0x40c087889916d2 0xd9278ec4ab051e 0x263c0a1830f0446 0x176c45d893d0caa) (w 0x19a41f483e30eca 0x180c30485230616 0x1a2c14a8689051e 0x3c644b883fd0796))) (q (q (w 0x3c66291860886cb 0x1b5432a4f1f87fa 0x107c317862b04ca 0x14c478f830b0aa2) (w 0x198478e8cab131e 0x1a1c14a8689051e 0xd944d283f90d16 0x319e63389c286cb)) (q (w 0xd9425884ab1e35 0x343c6714f1b87fa 0x1a240b983690cba 0x2c0c1af4f1f8d16) (w 0x3c7c38c893d061e 0xc2430483cb01b2 0xd961fe83651e36 0x1a1c2d487531371)))) (q (q (q (w 0x12c425583651de6 0xd961fc83fd096a 0x1a1c38186611bcd 0x1bfc3a74de78d16) (w 0x226278dc6870d1a 0x15423a4f1f8742 0x49478f8b189e43 0xd7c09b816f0206)) (q (w 0xf2c1f1893d061e 0xd944c08f1b1372 0x20021b2c3fd07f2 0x153c64b82d10f22) (w 0x189436286bf0046 0xe6c552826311fa 0x7f43488c0f073e 0x5ac0818a289e37))) (q (q (w 0xd7c54f813704ae 0x98a791c065061e 0x1bc45aa4f2583fa 0x1a241388db89e4f) (w 0x1843294db98d16 0x36e46aa8f298caa 0x1bc4190855b196a 0xa3c1a4834d0dca)) (q (w 0x32d6383868b0d12 0x3cae34586891e51 0xd9449283f91d8d 0x92c5a8865c9d8f) (w 0x5ca5a8c68b0d12 0xe943a54f2d80be 0x15440fc85b70c3a 0x40c3f88cbb1372))))))) (q (q (q (q (q (q (w 0xd243c687050e02 0xc5c0fa80210696 0x98436586d1062a 0x9ac486835d04ba) (w 0x12c425582ef0446 0x24f44928959096a 0x22642db89b89e5f 0x5ac37981230e02)) (q (w 0x11cc02a805f0a8e 0x3cac5a88f2f0cba 0x1a2434680110082 0x24941e5868b096a) (w 0x2d942424b519302 0x1c044dc85a91336 0x12d43828cbb084a 0x11344b884b10956))) (q (q (w 0x263c5818e489e5f 0x1134797849108d6 0x1bcc07d87fe9e5f 0x1a2c3468c11069a) (w 0x1974135824c81f7 0x1a2c14a86891e5e 0x29cc44c4f2f86aa 0x195412682690b6e)) (q (w 0x1a2c14a86891e5e 0x26e4763898107fa 0xd541b289250e02 0x16dc09188989e5f) (w 0x2d4479780fa9e63 0xd9449283f91d8e 0x2d461f1893c81f7 0x203c23040fb81f6)))) (q (q (q (w 0x3cc44dc4f2f902e 0x3ec36a874f069a 0xfe41fe86870d1a 0x3b1c4c08365124a) (w 0x1974111835c81f7 0x24f4345868908e6 0x3ccc6a8898e9e67 0x338c1f485c11176)) (q (w 0xc3476389810796 0xd94492831d127a 0x338e07d86e507fa 0xfe468fcb8b1a3d) (w 0x3ec1908ce30ffe 0x304207dc365124a 0x1d3a1b2c6d50dca 0x1d3e343868d0e02))) (q (q (w 0x30460958f311301 0x87a671cd511175 0x30441a4817504de 0x1d3c4dc8d1f051e) (w 0x1ffa137c3f907fa 0x35640b7834d01fe 0x347c13787051822 0xfe41fe874f1372)) (q (w 0x9be116826081ff 0x3b1e187822d06b9 0x24f2798c3cb16a2 0x4dc0ab8f3393be) (w 0x3cc4486807902e6 0x249407d89ad0796 0x3c7c19b40fb81fe 0x4dc0b78103022e))))) (q (q (q (q (w 0xc3c78b89b906be 0xfe41fe83cb16a2 0x3ec3ff80ff124a 0x5cc07a817481f7) (w 0x5340ab87fe87f3 0x4dc1e5835e96a3 0x249418780fb16ea 0x3ee1f1893d01fe)) (q (w 0x1a1c21c87030c55 0x16ac44c40ff8d16 0x12ac2588ef31e2f 0x1ffa78fc981096a) (w 0x16a47794b419682 0x12c4255877d1e63 0x1bf44c089b9096a 0x1ffa79ac9a50e06))) (q (q (w 0x3cde1fc817302b2 0x12c42558a651992 0x249279cc065096a 0x3ce40818f1d0692) (w 0x19e421c843d1302 0x3ce620f86370e3a 0x154c5a883290de5 0x5cc717812b0252)) (q (w 0x19ac38f817507f2 0x18b43198f39136a 0x97413081f500ca 0x1a1c25582990d1a) (w 0x2d42194c90d0d16 0x12ac0ba8e2f0252 0x5945a0471f80ca 0x260478e8a651992)))) (q (q (q (w 0x1c7c21c848d087a 0xa3c6aa8abb124a 0x107c25a84b10956 0x18b401e8b508e3f) (w 0xdac34586870e3e 0x88c486822d127a 0x5d401c8b508e3f 0x1a1c032871f0c66)) (q (w 0x8b449e836b0d16 0x19e238fc223121a 0x2d424dac6370ef6 0x18b431989b5087a) (w 0xdac38f826303ea 0xca4111822d127a 0x1a2c34382ef1e6a 0xffc48689a501f6))) (q (q (w 0x1c7e38687288653 0x1d32394c5a91301 0x1a3439489b90dfa 0x338c49e49b58d0e) (w 0x1c542e085e1131e 0x1a343b5876f0e26 0x26d44cd8a658d12 0xca44d280fb1302)) (q (w 0x18cc21c8678936b 0x1c0c34586870c5a 0x24f4116825c9683 0x1a24346876b0e2a) (w 0xbbc4da8b4103ea 0x24344d2863701f6 0x1a6451949b58652 0x19ae335872a9683)))))) (q (q (q (q (q (w 0x26d4671c7090ed5 0x3ec344868d0652 0x26d63bd8ce28653 0xd2c1a78c11168d) (w 0x9740fa81fd124a 0x1ffa671c29505de 0x8b46714d558236 0x1b543728715127a)) (q (w 0x1a2407d890d0ed6 0xd22671c3290d1a 0xffc0fe89251822 0x1a444868c8d03ea) (w 0x338c19487771372 0x5d40948f368653 0x338e0a7816e9823 0x35e61b68d7906dd))) (q (q (w 0x5d2717c15b06d5 0x1ddc77d4f1d8252 0x1a2407d86871e6b 0x260409283c89e73) (w 0x1df45328b0f080a 0x144c288899b12e2 0x3ce44dc86910d8a 0x2cc414c828f05de)) (q (w 0x12ac25a84b10612 0x299619580fb0652 0xbbc3be8d431de5 0x12d425883091662) (w 0x3cee19486910956 0x384278fc2671e3d 0x270c4c0812b1bde 0x3c7c2f088bb0286)))) (q (q (q (w 0x17043ab898f127a 0x1b5437287130e2a 0xca479d876b0ede 0x2494346868901f6) (w 0x1ddc3a74def94ca 0x1d3e14a89b9168e 0x299653289251bde 0x19bc01d812b088d)) (q (w 0x84c1a7862d0c66 0x111e34586870956 0x26044b8866f01fd 0x1b1207fc9c313a6) (w 0x3bcc78085130d32 0x22ec20285e1072e 0x3fc0a1813d028a 0x24f42238925061e))) (q (q (w 0x1c4c38a85c1131e 0x1dac3b786d50dca 0x256425a84b10956 0x1a3434489a504a6) (w 0xc547808924888f 0x1d244c08a3304ce 0x4f40a285a90b3a 0x94c4ac867d01fe)) (q (w 0x12ac2588ef3134a 0xe6c58c40ff896a 0x5ac68d8103124a 0x3040088079031e) (w 0xa6414a81cf03a6 0xcd268dc4b50962 0xd9410389250736 0x52c0a887ff003a))))) (q (q (q (q (w 0x1b5437283151a36 0x1dcc45d8a330f8e 0x17042e485c31e16 0x1a6435786ad01fe) (w 0x19f436286c30d2e 0x1a34344825312b2 0x111c3be8ef30a26 0x12ac25a84b11662)) (q (w 0x23c4aa8f3681ff 0x76469d89710cde 0x1dcc2e085ed1176 0xd96344868d0e26) (w 0x27c44c089d51bf9 0x27ec2d48a0906de 0x2fc3b985f102a6 0x263c07f893d0e2a))) (q (q (w 0x1a3434489a506ca 0x2cc4223877d1de6 0x14a425584b50962 0xbbc22383ff0efa) (w 0x12d425883091662 0x299407d83290956 0xca679c89b881ff 0x115424240ff81fe)) (q (w 0x111e388876a86cb 0x3b52294c6690615 0x23bc4a649558f2e 0x1b546dc494d8532) (w 0x1a2c343862f0c56 0x27c6081817493ab 0x23c4ea841f0aa2 0x3fc4d68de71302)))) (q (q (q (w 0x1a3437a874c94cb 0x3ec4da46f58d0e 0x18b268dc68d0d12 0x19544d28db98daa) (w 0x98c11181f503fa 0x1a2c343868904c2 0x18b4728862a9bdf 0x39463458687051e)) (q (w 0x29944c785311301 0x1a2c3448cab1bce 0x36e2532c0ff135a 0x1134296865304ca) (w 0x29944b88511090a 0x1a1c34489d5083e 0x2cc407f89ad0d16 0x12ac25a84b10612))) (q (q (w 0x14b63888d3884cb 0x144436286910651 0xbbc1848b3112e2 0x12ac25a82651976) (w 0xe458743298962 0xcac14782790442 0x4843ff49d5811e 0x72c0b580f7031e)) (q (w 0xd8409b81431176 0x88c121893d061e 0x29c44c780c113aa 0x9941948cab011e) (w 0x3ec14c82950612 0x12d434580ff135a 0x99619586890962 0x4dc0ad8e49131d)))))))) (q (q (q (q (q (q (q (w 0x2604226824d06de 0x1b7438186531e56 0x7d44d2862d0daa 0xa54111825d154a) (w 0x1a24345890d0d0e 0x33d40818a7c8653 0x1c64728893d1976 0x37bc19486550daa)) (q (w 0x1a241778265121a 0x1a2c25a84b10956 0xcac07f89ad01f6 0xca629c86d284cb) (w 0x230618788c104c1 0x19ea4eac44d157d 0x299630a8f1b08f6 0x5ac538c1031631))) (q (q (w 0x2afc36280650e92 0x19844b88d0f129a 0x26e47798a65134a 0x196c69c877d089a) (w 0x346c388876b0ee6 0x1a24346828f05de 0x12c4255829911de 0x3ec345867d096a)) (q (w 0x243413280ff135a 0x15c42e087729957 0x56c226898f1b73 0x1c641b5865d026e) (w 0x1a243468cab127a 0x3fc4d680fb0d16 0x18cc22287fe9957 0x3cc44c0870315ea)))) (q (q (q (w 0x299412e89a503ea 0x1dac69c877d1372 0x12ac344868d136a 0x1a1c33e84b50962) (w 0x5aa532c90d0d16 0x2d445264de78242 0x88c5324a4d8ffe 0x32ac326824b05de)) (q (w 0x3ec13280ff135a 0x1934460893c8c9b 0xbbc4868cab0446 0x230609e856c8c9b) (w 0x1b14348852d1371 0x2cc433489710a22 0x198c65d82ef0612 0x12ac25a82650c9a))) (q (q (w 0x3ec07f89ad0962 0x39d433d42658d12 0x346c38c837316a2 0x249418e8e470486) (w 0x3fc4d680fb04ca 0x193450b85288c9b 0x2d440938295051e 0x3fc4d6871906e6)) (q (w 0x14a6132892501f6 0x14a4329844d1b71 0xdcc09b815b131e 0x1a2c344868d0e32) (w 0x249407f89ad01f6 0x1df42f8452984ca 0x6b4388876b0ee6 0x12d425886890d1a))))) (q (q (q (q (w 0x46409387fe8c9b 0x17c02d81d2942f 0x4640a5816e94cb 0x1062598cd210832) (w 0x23bc0aa8b751aa6 0x2d44598847496a3 0x5ba598c4b111de 0x9944924b518236)) (q (w 0x3ec3264b319662 0x2cc445d80ff135a 0xffc68786028c9b 0x354c20c8d1f16ea) (w 0x26b4326846b11de 0x2cc6132892501fe 0x10640a7811902d5 0x269438286330436))) (q (q (w 0x1214032841f084a 0x2cc44cd894d0912 0x1134345868711de 0x11ac4b88265124a) (w 0x193607f89ad0c9a 0x32d4223c3ff088d 0x249432689811c16 0x3ec344868d04ca)) (q (w 0x22ea326c0ff135a 0x2ab44f685c114ca 0x113407d8529127a 0x26b43268473131e) (w 0x1ed4492494d81fe 0x193402f805504ca 0x932326c94d1302 0x17469847b580ba)))) (q (q (q (w 0x1974329826b049a 0x26b434582950d12 0x4ac294864d01fe 0x26b43888265124a) (w 0x1c043aa494d81fe 0x27b6343868d1372 0x27b2532c4251349 0x22644a689810b6e)) (q (w 0x111c13289250246 0x26b434480fb0d1a 0x174029816b01fe 0x1974329826b049a) (w 0xa5434485290e22 0x193407f89ad0d16 0x53c08d817081f7 0xec07b841881ff))) (q (q (w 0x93618e8d5e81ef 0x5ca132c1291aa9 0x17b43b9426b82a6 0x2f442b48362888f) (w 0xa9415486208a53 0x25360aa816a8c9b 0x1a2434687131c6d 0x2ab62fa86c493db)) (q (w 0xce0d48033034d 0xdb20d4c6f51371 0x109474046f58dba 0x32ae0fd82629663) (w 0x12c40a9815b0be1 0x11546b54cb5896a 0x1d63cd80749977 0x1e6e22e81451709)))))) (q (q (q (q (q (w 0x1ffa0d4c5a90351 0x1f1c3ee4b85822e 0x1b54372834a9a37 0x34c60308de29a3f) (w 0x11da6aac7e31095 0x1abc5194d6b80c2 0x378e0fe8c8c9b73 0x1dc79b4e378d22)) (q (w 0x3b566a98d3d0ffe 0x1c9a78dc3b71131 0x199478a4f1f8ef6 0x6a278ace870cce) (w 0x1be44c08e870e42 0x37644cd41a99e3e 0x3c544dc47218352 0x1e1459689811a82))) (q (q (w 0x1bec49281a91336 0x109430f4dd98e42 0x3c7e3068f158d22 0x25c43388de31219) (w 0x37644d686911e3e 0x260439086fb124a 0x6a44cd8785165a 0x1c246a089b91d0e)) (q (w 0x269437b87268353 0x3a7a0d4c7090352 0x6a2390c9bd0d9a 0x4940b741a98ef6) (w 0x3cae31f8eee9bb3 0x3cc60aa8b7519fd 0x11da79bc41f0aad 0x1c5456f4f3980b6)))) (q (q (q (w 0x18ca56fc6890d1a 0xc4419a4f3b83ea 0x8bc22e8bd09e7b 0x18062918600845f) (w 0x3cfe3ee822b0f19 0xe6c3a54f4186c2 0x3d165198f438e66 0x1af27a3c77d15bd)) (q (w 0x2b7a7a4c6c30546 0x130c35e4adf8eee 0x5f60be83889e97 0x5fa7a6c4230909) (w 0x1f643e7417f8706 0x3d3e25e86bc8707 0xe0c11b4f518d2e 0x3d4e7a88a328707))) (q (q (w 0x1a24346871518e1 0x122422a89ac98e3 0x3d5e2888ec49eab 0x285a7acc0310aad) (w 0x3d6e0b7817300f2 0x56450b8ddd0ffd 0x180a7adcf5b1aa6 0xcfc2a386f30eca)) (q (w 0x1a3408c812b068e 0x270a19fc68b096a 0x27e44c0434797ca 0x5bc5e488ef068e) (w 0x22ec0a1833f1ab2 0x24f452084090816 0x266c07d8f470efa 0x278445d433f8ac2))))) (q (q (q (q (w 0x10241a3c3cb07d2 0x24947a3877d127a 0xcfe4cd80fb067e 0xcfc4c7877d13d9) (w 0x1094496433f9336 0x1d961168cba8a8f 0x266e58c8103161d 0x27b64e181231b91)) (q (w 0x5ac02980311499 0x269408181f50c66 0x1a1c6078337066a 0x379a018c36b0d16) (w 0x24345248a4d0106 0x10041cb83c90062 0x2844492830d0dba 0x17c465a89b917f2))) (q (q (w 0x1c5463883e315be 0x12d42588299051e 0xcfc2b085f301f6 0xd6c739865a8063) (w 0xa64477828f0446 0xb543614adf8d16 0xedc2d8889897cb 0x1d3c07d83e90802)) (q (w 0x26b25fcc33f124a 0xd7c56fc22d15be 0x17240a18e3d13b6 0x2fe445d4cb5867e) (w 0x2fe6018893d196a 0x1ca26a7c1431a9d 0x1d3c5fc890d04ce 0x3cd2394c33f124a)))) (q (q (q (w 0x1e325fcc6870d12 0x144c03a4e73828a 0xcfc4ac8eef0d86 0x16c42d481149e6b) (w 0x5143c387a7067e 0x3d1e4ac8ead1c7a 0x11347aecabf12e1 0x37bc388865d0cc2)) (q (w 0x8b412b8255135a 0x7ec4d28f470446 0x1a2458c8335181e 0xc449e830f0d16) (w 0x3cd26f7c33f0e52 0x514130825d03f6 0x3ab471e82f305aa 0x32d433e8adf18de))) (q (q (w 0x2b7e018893d0e52 0x7ec17d806d04c5 0x1f843de879303ba 0x51409e82250fb2) (w 0xe8456f835f06ba 0x19f46f7839b073e 0x1ca465a830f12b2 0x397a79ac031127a)) (q (w 0x17dc79a4e5f98de 0x18d43f14f35867e 0x128c1cd839f15be 0x3b5c6f7859d0a0a) (w 0xc3c4ac867d0bfa 0xcfc3948031127a 0x2b7e1c98e5e8c6b 0x191432386c705aa))))))) (q (q (q (q (q (q (w 0x1e6c75683610ad2 0x1c444d68ec7045a 0x18d42e085c70ee6 0xd1c5fc89b91e6a) (w 0x256433e86890d1a 0x1ca44868cb5061e 0x18d6018893d067e 0x26e445d87771481)) (q (w 0x3ec71e8f470286 0x196c2898f5497f3 0x23c790887512e2 0x88c13a80650112) (w 0xa64477828f17f2 0x158407d868b0962 0xcd401281f50c6a 0x24f4187833f066e))) (q (q (w 0xd1c56e87290062 0x1ca4018893d01f6 0x23be119879a8533 0x19f45fcc5ad1465) (w 0x390265ac33f12b2 0x5e43a582070f9a 0xb5432147cd92b2 0x1b1c3998cb5059a)) (q (w 0x170c2e382530f9a 0x26b43b787771372 0x1a342e087730e22 0xcdc19a80250d12) (w 0x3ec14c8401072e 0xc3c19f8635068e 0x37be3948031127a 0x2ab6153829f1559)))) (q (q (q (w 0x1ccc1ae82311969 0x9455687cd1bde 0x26e44d68337066a 0x10043bb8711072e) (w 0x170c1a3876f0ee6 0x94c14c85c10b8e 0x24f4394830f0c6a 0x3ec344868d0062)) (q (w 0x4a40b84031867e 0x1a2434684468533 0x2a7c12a8334868f 0x3b3c00387b2888f) (w 0xc3458083368c6b 0x1c6c65f836f124a 0x1ca6018898f02b6 0x3ec0ed8f1b0801))) (q (q (w 0x1f3619f8ab3067e 0x1f363e68ed510e9 0x2262559c031131e 0x3043ff88bb15fe) (w 0x1ec04281d903b6 0xa5453d816d10ea 0xd1a57fc33f0962 0x6c47a043478796)) (q (w 0xd1c45d83cd079e 0xc3c4ac867d0212 0x11340328cd6868f 0x1c0c2c0816d0c66) (w 0x1a1c1a389810a76 0x40c57f89710d16 0xd1e018898f0796 0x1b5438b86791ca1))))) (q (q (q (q (w 0x24940d4890d068e 0x263c1e5810315fe 0x29ec43a41a98062 0x17f4286851312e2) (w 0xf2c559833f0352 0x15e432e41a98206 0x8b43898773135a 0x1a3409b87b506c2)) (q (w 0x243434582950d12 0x6a44d24295927a 0x7d40fd81fd03ee 0xc3c58c8295066a) (w 0x1ca449e8ab3124a 0x2434018898f0796 0x263c1e587cc8353 0x2a1c19b43478062))) (q (q (w 0x9041868a4d0106 0x56c38d836b06de 0x6a4018898f0796 0x21d23dac347124a) (w 0x20c13a47cd9bb6 0x53c1b087ff0446 0x2c0407d813702b2 0xc3c58c833503ea)) (q (w 0xc44c787b5127a 0x6a61a389250352 0x26021a3c3e31565 0x4ac09187b59e2e) (w 0x1972543c33f02de 0x8b44d6871713aa 0xcfc34586890446 0x1f824eac031131e)))) (q (q (q (w 0x1e4c3a589a50d36 0x8ac3a7801d177a 0xc3418a8317044a 0x37d41b18a170ffe) (w 0x4dc0ac814f06be 0x263c4ac867d150e 0xd1c49e81a90062 0x29942454347921a)) (q (w 0x21d43ff850f0cae 0x194041808900f2 0x3d6c1a34657867e 0x3d721a3c031131e) (w 0x1c5c32e844d08d6 0xcd411189ad04ae 0x1a241878a9f1d8e 0xc44c7833f0d16))) (q (q (w 0x24f41f1872894cb 0x249448681a914ca 0xf8c1b74729868e 0x1f32559c30d14cb) (w 0x1ed23e6c8bb1cca 0x90452681210252 0xf8c38d833f06d6 0x2bfe041816a8f6b)) (q (w 0x1c6c1b58241149a 0x29341f087cc949b 0xcfc3da8dcd12e2 0x3b3c73288748f6b) (w 0x9d44b887af0112 0x7d40128dcd0f16 0x40c111804b01d2 0x2c6454f835f066a)))))) (q (q (q (q (q (w 0x25643da893d061e 0xc44c7833f01f6 0x1ca41a389250352 0x4dc0ad8f328e53) (w 0x6a4018898f0e52 0x30fa0d4c347124a 0x88c11689ad0e2e 0x22ea1a3c68b0d12)) (q (w 0x16a43a7472995de 0xd2401e8b9f1302 0x5640a78a170ffe 0xc44c7833f150e) (w 0x31b23a7c1a9072e 0x1ed60d4839701f6 0x16a43e6c7771371 0x2a7c1e584071177))) (q (q (w 0xc44c780fb068e 0x1ed449e81a9072e 0x285e3a78925067e 0x101a526c2a90d89) (w 0xe5c07d83cb0f9a 0x1f3619f85a90352 0x28a4226854f1875 0x26b412b87170cba)) (q (w 0x2a7c763822313aa 0x1a2450b89710f9a 0x263c4ac868b0cfa 0xcfc3da893d0062) (w 0x97a33ec74f124a 0x1f360fe860d1526 0x34b4698826502dd 0x26e24acc53b0e36)))) (q (q (q (w 0x26941d087030eaa 0x40c0928cf51132 0x24941cb86870d1a 0x1a346e749a5921a) (w 0x26940b746878d0e 0x1d3c0d48959127a 0x263c486867d1302 0xf2c14a467d8062)) (q (w 0x56c49e813706be 0x19f40ad893d061e 0x1d3c4928031131e 0x1ffc08b8f16852b) (w 0x28a40fa827500f2 0xcfc07d81031cc2 0x39943948f168cfb 0x22403c88750ffe))) (q (q (w 0x25c433e816b0106 0xf2c54f82231ba6 0x24f419f80fb0802 0x24940d483970f6a) (w 0x11da14ac2950e9e 0x26e233ec2651b9a 0x376444c83a10d0e 0x6a41cb82951302)) (q (w 0xd7a14ac74f124a 0x6a41cb80fb1852 0x56c49e830f026e 0x2494018898f052a) (w 0x19144d641a98e9e 0xd74226846b0d9e 0xc44c783470afa 0x1bca14ac1a90b82))))) (q (q (q (q (w 0x1a342a183210e26 0xd1e018898f0d16 0x2e12343c6f10b09 0x1542c2468b8242) (w 0xd1c37286f10ffe 0x2e2c10f8705069a 0xedc091816b0692 0x1704018898f051e)) (q (w 0x1a3463a428f8352 0x1704018898f0d12 0x16ac19f43478352 0xa3e14786899132) (w 0x2752346c5c118e1 0xa5454f89711e46 0x249448683470796 0x6a4346893d051e))) (q (q (w 0x260429d89e4851f 0x1704018898f051e 0x11b424a428f8352 0x48c32b816a852b) (w 0xd1e1478dd312e2 0x9d41e58223153d 0x28a41cb81f50802 0x1a3449e830f066e)) (q (w 0x3ec081868b00f2 0xd1c492816f0352 0x19f207dc689051e 0x15fc38b8de50962) (w 0x3ec4c0853b0afa 0x1704018898f051e 0x22ec78740fb8352 0x5640a787ff0b82)))) (q (q (q (w 0x6a425a84ab0962 0xc44c780fb067e 0x9947ac8c108353 0x53c3ff81a91302) (w 0xc44c780fb02b2 0x3ee088878c8063 0x9820d4c4df0d85 0x9962308047009e)) (q (w 0xa3e27184d90d85 0x270c2b5804d1e11 0x1dd219fc8870a62 0x39c40d443478bc2) (w 0x1343cb881104ca 0x6a629889c30ad6 0x1e5a255c4dd0add 0x1f6c36944b1828a))) (q (q (w 0x1b4a25ac685050a 0x20942de46578b1a 0x12842de467d8fda 0x12d634184b48943) (w 0x2212344c5a10945 0xe0418d468b971a 0x1c641f083728703 0x148c72b89d686e7)) (q (w 0x73c302876f030e 0xc42f0877d1496 0x25041b988be8a47 0xb1411c43739362) (w 0x1f7a346c25f04c6 0x148c345472989ba 0x229c49789350b6e 0xf5c09b8b8d06e6)))))))))) (q (q (q (q (q (w 0x14c426e85cf0ade 0x1d3e027825e86e7 0x30823bac7f707a9 0x3a223dac3b90f06) (w 0xa0418d47db87d2 0x1ccc3a547ff8412 0x98413f823890eb 0x22663468eb30412)) (q (w 0x24d245dc7d70d19 0xdec369490d8efa 0x20ce41986d2924b 0x1e4c3e787cb1131) (w 0xa84362493d8f16 0x25c64ff894092b3 0x26541db83e31cfd 0x9824c0c893126e))) (q (q (w 0xf524c7c25f1d66 0x11fc6ad49a585aa 0x6140e549ad8046 0x24a41a3891c9373) (w 0x1fca4eac911114a 0xa84143c3a7050e 0x285e00c88588fe7 0x1a3218dc7930635)) (q (w 0x1f6427187cf0c82 0x97c13182c51466 0x285e0078a16950f 0x213a549c3c11829) (w 0x5bc0b9811900f6 0x2c063da87711a42 0x2c045c2c9ff133d 0x304630a89c3026e)))) (q (q (q (w 0x3a0c4b185d7142d 0x24a43c18e0116c2 0x1854608891d156e 0xfa42914a178062) (w 0x48c1db8c148a47 0x180c2f0887a9823 0x3044345877d1aa2 0x30a660888909843)) (q (w 0x2e844294c219842 0x12dc00780190286 0x17844b185d7114a 0x3b244e586030a3a) (w 0x247455b88830efa 0x4dc50b85b71842 0x14c42a886151386 0x18e43694a178062))) (q (q (w 0x1f143e88898956f 0x297261dc7df102e 0xd644c74a5d8246 0x1f5c44c4c3f8da6) (w 0x31c630788190f8a 0x31c4369858d1875 0x30fa49ec93d01e2 0x30ee40c87cb0b1a)) (q (w 0x97c31e88bb1031 0x356c014825e9177 0x30fe4d68455045a 0x31c6213844f1de9) (w 0x30ea28ac2fb0a29 0x109c63887970f26 0x4f461f89ad0a62 0x25c261dc4bf009a))))) (q (q (q (w 0x34b44884cb5971a 0x275265accb519af 0x4ec698cea513fe 0x3acc3e287871bdf) (w 0x221c130825f0052 0x37bc4d64df5809a 0x221c65a82231bea 0x37be02684bf026e)) (q (w 0x37d61dc87830815 0x22fc728c77d1481 0x3802744cb851bea 0x247449488a50bc2) (w 0xa413182ef1d12 0x4f461d89ad1ab6 0x12fc4438def1aa2 0x270c298856b009a))) (w 0x1bdf 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,792726454290980997),(22,959381083329708165),(24,235),(25,103364630364293),(58,21763099804354644795244548),(64,923348437818286213),(67,8523301078498788278405),(84,17614177654079703732322623648511959044),(86,144295343545054937972663737337776898752529),(95,927845989125062799),(119,10404368998033204142103),(123,7342691439533838475398),(125,119989023840511190087385094),(127,118211795378312),(143,959366236768223379),(150,1031423832416821381),(153,73752334255333115228864646),(188,68727664844860),(189,824251100920053800),(190,46857761528237877659098425386554589202),(191,10404369016175280226331),(212,16949563708187679802494780343217963012),(221,824257697989820468),(223,59378527240209),(241,1182075622925584638699248678375628351238979588),(242,127008023060627),(243,140750240579633),(244,7859258841285797322900),(245,140754200223925),(259,10773348923201055662084),(260,10773348927599370608644),(270,810742502202318980),(271,1026915284316102788),(272,1026919682631049348),(279,463926292795170823),(282,10846928735012546469897),(283,10847144907794660253702),(284,10847144912193109417990),(294,8412674664949647474820),(295,1035923583082487942),(296,1035927981531652230),(306,98531217785703672605704233),(307,14295670953),(309,12282224776),(311,463901001410486280),(313,711654512695975969),(323,37480611392548597035008028),(327,6375989296),(330,7933036810931673301127),(332,117108055801989),(345,9445872510598185975981),(348,70126147096801536703266948),(351,130303739011220),(361,30239925592079),(397,163425616602537183589726994436),(404,549493036447842323),(415,28412966877247168575610884),(419,139103321907359),(420,103366241058964),(425,1153060604975792276),(434,463918595744276548),(436,105014636109975),(437,104465886920854),(441,41874353235931896687978217937870323766),(448,14905252968024146075666),(449,262474118076930293647676858374),(454,1491011),(456,9076897086833086128283),(457,68727664451629),(471,8633927506343123763357),(472,9335106447525834768546),(473,9335106447525364908189),(483,454917442998018089),(489,174826577117214),(491,12818235422),(498,1053947327709200543),(501,4990076947966394960892562672631956),(502,9445786911418470383761),(504,999899734335545494),(508,1204360),(518,80273342496835),(523,887298196832829572),(524,896305396087570564),(525,950348591616016516),(526,15436906723),(534,11953868503918762827780),(535,11953940561512800755716),(536,11953940565911115702276),(547,18740564061042717273497641),(548,1026932878649892996),(549,1026937276964839556),(559,12027664488512367419398),(560,12027736546106405347334),(561,12027736550504854511622),(570,963883583378350214),(571,1035941177416278150),(572,1035945575865442438),(588,616564870247980526487073112232),(592,12839492374437502222364),(593,15053020595190753755202),(595,923326993851793540),(597,427889798859579414),(598,932334193106534532),(600,123615875086332472095555588),(601,986377388634980484),(602,14757877189211370979346),(603,119860593524899),(621,463924644199129120),(638,71939277553794800009076881),(650,831924723608170158330560782377),(657,1013420427748548758),(660,31133566525269388095316006),(661,123159329702032),(662,139104194715838),(674,1126021967331434643),(675,3726625148993857298473),(683,14295793812),(687,138005085593748),(702,122060220711062),(705,135802303979668),(712,1837536825943253050),(715,9445786911418336108692),(733,262472305868963647901279993884),(735,2515281261345065992355733280669724),(745,262472003637517751443241058334),(748,123709488226505),(768,123709957939345),(775,213861857525859),(777,130307430383788),(791,1062977070777794724),(794,1744450652739608897727085804568580),(804,1076488417469587590),(806,55531914371117),(811,53882177339442),(813,69823804902881143901438114),(821,140754200338633),(830,307041169819174324852864073756),(835,9076798001593164652694),(836,123315045764138898188501058),(837,815237304527798300),(838,88859811120683203371794438),(846,13429788191944442740780),(851,138554371571884),(852,1121531005711491109),(856,1648378493358686254),(860,131407076245678),(890,1108020211259728038),(911,136904567349449),(912,495452590168531017),(913,16712106216),(914,1153058410180968631),(916,117571947095157761389420610),(917,17181909224),(918,936835043887792261),(922,1751968433023172666),(935,319778115947659271),(937,140754468831420),(939,134152566751389),(940,9482725463602595774642),(942,1134992877668802576),(946,3800452665382795665449),(951,140753462083774),(952,9298185943824139460677),(954,1765445692438200350),(959,139104933036257),(960,16980582615),(963,1751936540138848260),(964,8191210140077953040531),(965,1769950938648330244),(966,1787965337157812228),(967,8191210155471250104470),(968,1751958533056086060),(969,1823994134176776196),(970,3318039),(971,1842008532686258180),(972,7748447747163028619411),(973,463918594066268167),(978,3350799),(980,3252501),(982,3350805),(984,3252503),(986,1139536065151279272),(988,3350811),(993,3350817),(995,3252517),(996,3285285),(998,32040334703960659788636198),(1000,3252519),(1001,3285287),(1003,3350823),(1004,1769972931565568044),(1005,139103724880031),(1006,1783483730447679532),(1007,14352044320389790793794),(1008,1819512527466643500),(1009,1842030525603495980),(1012,3350833),(1013,14499618272979467206722),(1014,14794766178158820032578),(1017,37480611392548597236351004),(1018,3350845),(1022,3350847),(1023,8194816467083355486296141260275716),(1025,3219781),(1026,3252549),(1027,3285317),(1028,3318085),(1031,3252551),(1033,14942340130748496445506),(1034,218259904036963),(1035,14610298737421724516418),(1036,224307217989731),(1037,216060880781411),(1038,222108194734179),(1045,73753035317191154398240964),(1047,1801508028924248122),(1048,1837536825943212090),(1049,122106083015010073623085106),(1050,3187055),(1051,756685010740740136),(1053,3285357),(1054,307042378892567893171361120322),(1056,1026900988382969956),(1059,900800198816596040),(1062,954843394345042004),(1063,1134987379439861884),(1064,963850593599782998),(1065,819735405523927094),(1066,1035908187637710950),(1067,1008886589873487968),(1068,810728206269186100),(1071,657604719426961424),(1075,1153060604975915181),(1082,68726724984891),(1086,959377233696587923),(1091,67),(1092,8634116662475879710870),(1100,48855051561269917769169213553247305732),(1103,125906632220841),(1108,90719708946482),(1109,711649014467035166),(1117,247617931390792392440937512966),(1120,423386199232012307),(1122,675621313335337028),(1124,12282380438),(1126,139103925887138),(1128,8486470663287281696936),(1129,2040037),(1131,100616656552071),(1133,122602056654880),(1135,75566940595959759276490774),(1137,140750239948895),(1139,1107989974488637606),(1141,1067469673342738564),(1143,56630687752199),(1145,563003834994499634),(1150,486444288650321940),(1158,141299458768950),(1162,486444289657053225),(1170,549493036112388155),(1173,1108007568822427798),(1174,454900949786730537),(1182,79327935049309633187249742082003469496049277624958980),(1186,2150098844208105591415719610859524),(1188,2150098844208105591415721020260358),(1190,118208171507848),(1192,1117012568181407864),(1193,125908511531209),(1194,252563344724350999821138575364),(1195,887309742778802308),(1196,59378997108781),(1197,8560329705973257527462),(1199,1116972980930379896),(1201,1053966022829768839),(1208,100067705847862),(1216,8412530504126133878812),(1223,88255274414892394825711620),(1229,905316437860999221),(1234,1432205708627492894),(1238,247610980067397176060280905734),(1242,137455665529022),(1244,7010605008561659625614),(1246,463922444504809545),(1247,463924093772251215),(1248,846776247090651269),(1249,51682885672982),(1250,779213455781740692),(1251,4612140928723895885865),(1252,128655679652002),(1253,1843408),(1254,108313439240333),(1255,118211594543302),(1256,463909248217432086),(1257,463922444504735766),(1258,6641386365669414961182),(1259,131401304367238),(1260,8043492071200085131404),(1261,51682885394454),(1262,1153060608130326676),(1263,34088551882774),(1264,391847256133115935),(1265,140754468831445),(1266,122060220809366),(1267,14430126239),(1268,954846142989500446),(1269,123709488029846),(1270,815237850525786197),(1271,127005875388591),(1272,1114133),(1273,141303955292256),(1274,60480052568134),(1275,16980541628),(1276,959366237304963204),(1277,87421510402190),(1278,140754468896956),(1279,2072757),(1280,1843422),(1281,1843359),(1282,6641503453764181721118),(1283,17247993976),(1284,100616455315606),(1285,140754200109225),(1286,9445552686847001804840),(1287,454910296507842580),(1288,100617260621974),(1289,73753182891143743537709225),(1290,1040449725517078678),(1291,415978382119031290104434294804),(1292,1098995421161300169),(1293,1031424932129833108),(1294,139104597319868),(1295,19949268407121976427069444),(1296,81919253839900),(1297,1053944579265732770),(1298,116561051746388),(1299,117111747322004),(1300,30240126828564),(1301,756686656652083240),(1302,900801844728102964),(1303,136905640345652),(1304,139104663568468),(1305,262470492037476332793191841836),(1306,140754200461527),(1307,140754200461495),(1308,7933005284632488460420),(1309,846776247359185044),(1310,139104999973045),(1311,140754468946101),(1312,17181311135),(1313,136903627808916),(1314,104465887019158),(1315,855784545856962695),(1316,100616656642183),(1317,123705729663118),(1318,43984559145005),(1319,17181409463),(1320,55529901023268),(1321,633901773675270379692690358434),(1322,1098981675453816980),(1323,1044947826982305928),(1324,1053947328648847525),(1325,83016819294246),(1326,139100503318685),(1327,1108003719122149526),(1328,127554691555464),(1329,140754468438125),(1330,135252212596886),(1331,118210789040294),(1332,100617260679318),(1333,382843355748802580),(1334,2040052),(1335,140752589553823),(1336,81917643251765),(1337,12147990664),(1338,83021986971678),(1339,968374537145335958),(1340,9445872513900345139373),(1341,110510986133649),(1342,1212425),(1343,13490110609),(1344,136905708339413),(1345,1026937271662518356),(1346,12617900199),(1347,79327569618159326168506409935144944102727448260575238),(1348,9126993941),(1349,10537205893),(1350,8560320698775009566884),(1351,1153060609338491102),(1352,262468981064678267941168398340),(1353,8412530544263140974740),(1354,623995532908949338447685451972),(1355,623992510520599813130888511621),(1356,32989040255012),(1357,11990861078954968186946),(1358,68726255222820),(1359,34088551882790),(1360,59380406575172),(1361,75566866777478066511241399),(1362,454892702644117542),(1363,70729171034457117501440150),(1364,90713266470932),(1365,1026920778988101686),(1366,53332689657893),(1367,138000387637410),(1368,9445786930108758745245),(1369,135252212367411),(1370,1026930674592751688),(1371,4501505510174121058354),(1372,9445872513900345065676),(1373,1098981675453816996),(1374,8634116660276118233255),(1375,53331213467656),(1376,936841640957542536),(1377,1026930671908069381),(1378,9003042535651304448173),(1379,53331213467716),(1380,463901001477644326),(1381,563009333827764284),(1382,1053946228801650850),(1383,454910296977907782),(1384,120410617405597),(1385,382843355278901268),(1386,1098977826827509908),(1387,109960827248721),(1388,846763051541733509),(1389,8560320698775009263749),(1390,12752126013),(1391,11419342031400299155597152031425361172691536723974),(1392,9224480053219691053215),(1393,1153060609338491070),(1394,819740900598652982),(1395,30240126844950),(1396,391851654179504150),(1397,136905574113481),(1398,1126030763625996447),(1399,846764151657365651),(1400,125908376780933),(1401,1098995421161226261),(1402,75566940623001156706558099),(1403,67623992074260),(1404,554659404659050865896937603208),(1405,936828446616682629),(1406,9933226007),(1407,92918800089221),(1408,564568666669964770137028075589),(1409,1114135),(1410,562996686222671901),(1411,1108007568553975958),(1412,10067542025),(1413,9932300297),(1414,113260906021007),(1415,13490266260),(1416,9003056068993060806820),(1417,123709488226503),(1418,1098996520874180756),(1419,59380406312996),(1420,32989040254996),(1421,113260906135695),(1422,60480052420678),(1423,495452589698629654),(1424,9445786912517847793809),(1425,135806062338244),(1426,1153050160085090449),(1427,8633900483095957880982),(1428,999912928475078810),(1429,936844941103194257),(1430,140754200477909),(1431,846771848238760081),(1432,3800484189480675614761),(1433,1153056756819361936),(1434,1153052908998426768),(1435,136905574064343),(1436,136904298913973),(1437,9076811512392852299974),(1438,8634089637028415381654),(1439,1108009218089869510),(1440,2535571103424878000936832075251758),(1441,8634089641427737002132),(1442,125908377215123),(1443,103915996954748),(1444,1053946228331790493),(1445,1153058960070942879),(1446,9003074083391569952837),(1447,77380587561805233492656290),(1448,14295416979),(1449,56630419439654),(1450,117112082825397),(1451,140752589643991),(1452,1368199),(1453,134152566751365),(1454,16712007905),(1455,9445786908669221552285),(1456,140752589529289),(1457,495436095950290953),(1458,17181712465),(1459,74357424264358147099336872),(1460,13490167941),(1461,9445859000898815402159),(1462,9076870067985173766183),(1463,9076838540034976899143),(1464,9445858993754741334194),(1465,68726255288356),(1466,1228933),(1467,16711999717),(1468,40136737955848),(1469,40136738152465),(1470,140750240473255),(1471,9445786907568770375825),(1472,9445786897123208568977),(1473,71938096822548198350643345),(1474,123157450031200),(1475,75564874335441879278280861),(1476,12282380454),(1477,103366240837765),(1478,12282405014),(1479,9445872506202756776100),(1480,1053947328850206882),(1481,5030646720144626139966433471561894),(1482,9445773406117616279718),(1483,124807187701924),(1484,1044962122311188646),(1485,124806717800596),(1486,8781690634858913120422),(1487,118211795779765),(1488,1053966020145070237),(1489,140753394999501),(1490,1071984270167023782),(1491,73752924623199418436657316),(1492,360328106927792145),(1493,17180385341),(1494,1153056756819443887),(1495,140753931976887),(1496,1040432131183132807),(1497,17181368496),(1498,954842291477291049),(1499,463918595878494230),(1500,495452589698654246),(1501,1053947328447479970),(1502,1031423832416747653),(1503,1153058960070656111),(1504,1108016912255041711),(1505,1098994319703179412),(1506,60480052568102),(1507,13490380935),(1508,963870386419851397),(1509,1126035161672564847),(1510,454910296508121096),(1511,8633900484745225322646),(1512,56631627399206),(1513,463926292795432998),(1514,77380329325381708877758626),(1515,140754467790909),(1516,1134986279256465449),(1517,792725353370058887),(1518,900799095143538729),(1519,1026899886588960809),(1520,16712106209),(1521,1130534910794539170),(1522,43984693362735),(1523,1139539361270186146),(1524,14026637360),(1525,1135011022027219100),(1526,8486403092793753395252),(1527,140752992002223),(1528,9002970490149545255045),(1529,77380476935386738898747591),(1530,2150183033198643116711202311913476),(1531,12282380447),(1532,2535563673064559194516768942309420),(1533,119989355976491107170304004),(1534,633899657686097121724998107295),(1535,7896021713497137275014),(1536,125355601207437),(1537,122407650373614628820762655),(1538,633901773896676371514936434898),(1539,77380513720764852942020770),(1540,140751918088351),(1541,454896551270432809),(1542,1098995421160833093),(1543,563005482785480745),(1544,125356473647261),(1545,14315051745353585434628),(1546,8412562073858579079316),(1547,53331213451272),(1548,90716488089668),(1549,140754200223957),(1550,2150190453584585897409895756611588),(1551,1153060609338359998),(1552,4624837574707221043753272092565532),(1553,91812442480676),(1554,91820294275113),(1555,1053944579265675409),(1556,8412724203445163917340),(1557,15053020599039849799746),(1558,60479918178381),(1559,1130538760830238870),(1560,495452590638030889),(1561,9224218816401206665373),(1562,1153058960070008927),(1563,876592),(1564,1067478468630126740),(1565,1182075622925970041624755643019902954517110807),(1566,1116994974048518160),(1567,140212952286131782259967586644992033177606),(1568,34088551628819),(1569,9003042549397011464325),(1570,9445872502903752286414),(1571,9150589481488167305336),(1572,45633893752854),(1573,4501496501875354673202),(1574,16980304031),(1575,887303695062114436),(1576,463924642386993193),(1577,118211594543305),(1578,9150589481488032718968),(1579,1108007568553951255),(1580,247725470047715335),(1581,139104731513022),(1582,15905701968),(1583,140750106263711),(1584,876624),(1585,65893393982525407459688588),(1586,68726255534148),(1587,51682885672981),(1588,16912310332),(1589,14314948152665208881180),(1590,12617965744),(1591,3910993503941141299230),(1592,144294679154210597108698960016868626284550),(1593,16913375373),(1594,1126030763626258622),(1595,139104597409980),(1596,486444287844851717),(1597,1040453574143418569),(1598,25390246441303524251942918),(1599,124808865546388),(1600,7181475876),(1601,30239858483222),(1602,247725470584791078),(1603,14462706763836066160646),(1604,56631425687559),(1605,56631627227183),(1606,59380540940324),(1607,436893149621911583),(1608,103915996545052),(1609,139100503318676),(1610,1135029716073283614),(1611,11953868506667541897220),(1612,105007051849766),(1613,59380540940356),(1614,79327204186965461012833467434564999974414723166814212),(1615,9261373532570748764310),(1616,139100503318692),(1617,6778626084),(1618,12147720299),(1619,2804229396311583113222),(1620,134702322122836),(1621,238717171281231877),(1622,1004420926617862174),(1623,563005483322286116),(1624,68726255132717),(1625,436892599463755784),(1626,747680009837527092),(1627,549495786166698034),(1628,184668476852469765),(1629,463922444504735782),(1630,1040449725718405270),(1631,968378385771700374),(1632,14430150837),(1633,579421832775745762476176982148),(1634,12064648055249806393410),(1635,2150187984959095415146879673450502),(1636,981902380337037398),(1637,1108016365452378302),(1638,56631627382820),(1639,117110270763165),(1640,463901000940683272),(1641,34088820334614),(1642,70126110207819738898407560),(1643,810739202458566708),(1644,1004420928631373854),(1645,118209782366367),(1646,13503503106795475697710),(1647,68726255386672),(1648,9224480044422792798398),(1649,14429618323),(1650,134153036538019),(1651,1130537659036631188),(1652,1135007168165748790),(1653,959366236432547868),(1654,134152566628380),(1655,999919528229519510),(1656,968391031363379333),(1657,1040453574143320214),(1658,454893802491289620),(1659,609136625549358428175966994566),(1660,70126110207823587592184006),(1661,16980418733),(1662,9445859000901500125390),(1663,8523395679379461947524),(1664,923341288241266833),(1665,7674638264415529607308),(1666,110620808023233943598080039),(1667,64987548235618360952504452),(1668,463901001544548359),(1669,14698602694),(1670,1076486768202145926),(1671,122608969900183),(1672,981886983952621719),(1673,1098995419684708530),(1674,7859218307238809895077),(1675,62871669684270893469147278),(1676,515044718975902386180072808580),(1677,1319612968828518444),(1678,1035950524204638342),(1679,135802303979684),(1680,13490364549),(1681,1139534412930891924),(1682,756692158707171368),(1683,15905456176),(1684,14429905044),(1685,1035941177416278153),(1686,12282282134),(1687,2040021),(1688,558499133976379422),(1689,16980582646),(1690,1108007568553951415),(1691,436896998113927190),(1692,139104731644094),(1693,53332622778400),(1694,12147892357),(1695,136901949841576),(1696,2072825),(1697,59380137852945),(1698,7785431311700773118084),(1699,9187514494832574906515),(1700,13490184327),(1701,10671497351),(1702,14429520007),(1703,436896998315450399),(1704,423386199433338911),(1705,14429888659),(1706,1652879341253935148),(1707,118207433212039),(1708,1212551),(1709,247610980104290664207699984388),(1710,74357129116450766441275526),(1711,8412674663849934520452),(1712,73752887527039391577047172),(1713,1139514620848177180),(1714,436900845800628241),(1715,959370086871089300),(1716,104465417216157),(1717,1035941177416278183),(1718,17181409439),(1719,9003074085041173471396),(1720,82473305383045),(1721,86321730297989),(1722,1108003720128938134),(1723,131407076384942),(1724,74357424264358147099312296),(1725,59380138057776),(1726,8633932013791847137425),(1727,16980541597),(1728,11879170156),(1729,1153058410180960485),(1730,68726389776452),(1731,134154848739524),(1732,99517077618728),(1733,137455665397950),(1734,1099004217455689929),(1735,1153043563149664431),(1736,1031424932129906845),(1737,74357719556396108056346774),(1738,1031441426750709908),(1739,16711950558),(1740,134154714497157),(1741,136903493566597),(1742,11342684293),(1743,9002898420463094104198),(1744,1153052361591603359),(1745,140752589668433),(1746,1153043562142883990),(1747,1843415),(1748,139102651064468),(1749,53332622434321),(1750,1044962122311262409),(1751,1031427680908943508),(1752,14430150815),(1753,65894021045722573658275973),(1754,75321446023236),(1755,91816133935174),(1756,2251609940426824538008949281472556),(1757,1153052361591742654),(1758,140752589611216),(1759,125908377215124),(1760,127005875314838),(1761,1040449725517054102),(1762,55529833930793),(1763,16980476061),(1764,1212439),(1765,139105000005789),(1766,110512261218452),(1767,1139548160517644476),(1768,139102516822164),(1769,13490266262),(1770,103364630331525),(1771,1108003719927685270),(1772,14295474326),(1773,92918800089233),(1774,11342610565),(1775,1108007568553951367),(1776,130307430326444),(1777,486445391383273513),(1778,11342626951),(1779,86321730224261),(1780,14295793685),(1781,959374476796403762),(1782,81917643235378),(1783,20605184117701208652200499681851506729),(1784,139102516822212),(1785,1139528917520589001),(1786,139103321890992),(1787,139102516822173),(1788,13490110599),(1789,562979093835128852),(1790,117108525678728),(1791,87046238103985947683291152),(1792,16980386014),(1793,1153060607928934588),(1794,549493036112338997),(1795,125908377215157),(1796,562980193548083220),(1797,99515802632276),(1798,139104060448981),(1799,1228809),(1800,117110136520868),(1801,16980287645),(1802,140751515803838),(1803,15101313232),(1804,1153060607123661005),(1805,936859236700815493),(1806,140754200477877),(1807,1108007568822427783),(1808,118209782136967),(1809,125908377288905),(1810,12147990678),(1811,122602056712224),(1812,8228180212511533465736),(1813,136904701649097),(1814,13221560453),(1815,118210252169382),(1816,12147990682),(1817,122060220833975),(1818,15053020599039514230850),(1819,563006585048571945),(1820,14647174191377277050886),(1821,810740302977540228),(1822,423386197419933718),(1823,981901280825409620),(1824,1837528577726857282),(1825,954849442665644116),(1826,1031427681311695017),(1827,1040435979809603750),(1828,47834460635158),(1829,1071984270166999238),(1830,589329584920792348176835461254),(1831,140754468643004),(1832,15100936351),(1833,15089819494550180372486),(1834,549711270947250233615007760526),(1835,8634089656273023344775),(1836,423386197889835030),(1837,579423039746007819116631736468),(1838,633901773896676369863185645730),(1839,93547249921231250682651869441436558726696766229594118),(1840,792726454291046533),(1841,87421107634311),(1842,436900845800644625),(1843,73752924623204367514050724),(1844,73752924623204365970473093),(1845,17614238560735380151456110419145769004),(1846,16040902799),(1847,391858251249369095),(1848,12027736547755672788998),(1849,119989097627488584571437060),(1850,125906229543045),(1851,1130537661184376980),(1852,17181425725),(1853,1108003719927611575),(1854,454917444139032612),(1855,15101051068),(1856,463926291520200745),(1857,17181712591),(1858,1031442526463664276),(1859,2040040),(1860,815248297899589662),(1861,16980492471),(1862,9445872431974916202537),(1863,9445872501801958482068),(1864,3800484172986658922532),(1865,14610321265866765189166),(1866,454892702778163205),(1867,463901001544704022),(1868,1153060606586691772),(1869,2150175604047397712868856155250694),(1870,33539064520742),(1871,495452590436966473),(1872,495452590638293065),(1873,604179119931819685171450945606),(1874,1134975279442591774),(1875,954862087519248519),(1876,262472306053458110236139733022),(1877,55530907869257),(1878,47832447107091),(1879,1648378493358686247),(1880,19949194611137382822494212),(1881,10773348927599706152964),(1882,215421516141055859897210675204),(1883,5111771404078734273024585582575749),(1884,1044962120431952038),(1885,436900845800644637),(1886,436896997509955615),(1887,9224480049371601682607),(1888,8264965586775809491040),(1889,1008893737839919200),(1890,5369094183),(1891,463904850171043881),(1892,140752589545673),(1893,9335016384873431220296),(1894,563005484463202345),(1895,84023517582450822507380754),(1896,122060220211335),(1897,1040455223679312073),(1899,53332622811168),(1900,147019596829555599771721415410340885545004),(1901,1116979029250982008),(1902,252559716987521837668862312452),(1903,262463237744553761983627837444),(1904,463924642588180487),(1905,44863351597381040143491275976083636230),(1906,8412679160296561352741),(1907,792726454291169425),(1908,792726454156722215),(1909,9298059812248247607377),(1910,247607956756593339174915981316),(1911,60479649685552),(1912,120897157195395444448378930),(1913,1008926177124515936),(1914,262470492037476332790507159556),(1915,9445786904820796637341),(1916,454892702778335252),(1917,1153060608801603774),(1918,122060220301447),(1919,118211661512887),(1920,2028404386586195586886435954900998),(1921,70729023415463032382406789),(1922,2028486098790218399601680219283477),(1923,8560329705974398263431),(1924,19949194611138482535448580),(1925,119687567288493311217205314),(1926,619044377362300580600430821538),(1928,17614096571487847391846150224063021060),(1929,14295834757),(1930,563005485335879753),(1932,140752589496465),(1934,14295302277),(1935,563006585048834121),(1938,454892702644117512),(1939,117111143178419),(1940,9076870068535266394247),(1941,3800466168484962107431),(1942,13355778183),(1943,2150187984958800258232302042628102),(1944,1040453574143000735),(1947,14295400517),(1948,1035941177416278159),(1949,9003074083391570214949),(1950,32989308690468),(1951,17613609726801645310645872814238875652),(1953,68726724976693),(1954,20771378196846996932004104412875571244),(1956,7382630445),(1957,7382630477),(1958,454907547997511750),(1959,7382859853),(1960,8389509197),(1961,2535573579304956571691883778392108),(1963,40135328849937),(1964,117107921592453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c142cb8a551219 0x26040918e31076e 0x2cf2486c0310d16 0x220c1f18a4503e2) (w 0xc4486891d1222 0x102c5c88408921b 0x2e624c0c0310efa 0x25a44cb86610c22)) (q (w 0x30843828ced1302 0x2606298856b089a 0x220c4528523122d 0xbbc1118981123a) (w 0x356c014826304be 0x354409e8c3b187e 0x12fc09b8887121a 0x270c298856b009a))) (q (q (w 0x26b409e890c8a47 0x221c6f785b70a46 0x1342a884bf026e 0x285c4e185310ad6) (w 0x101439d8a588a47 0x28f43c18df50696 0x225c2db89b70772 0x1b4c382830d0eae)) (q (w 0x1a0c4cc89231346 0x14c450b85230d0a 0x8a451945238062 0x38e43ee498188b6) (w 0x2cf61bf86d2942f 0x113c23f8c3b1279 0x12fc29889bd084e 0x304444e493d809a)))) (q (q (q (w 0x30444ff889c9723 0x135c26f86bc9733 0x4f43cb8e351843 0x1b5436e8a651222) (w 0x371c1df87510d1e 0x24a444187370eee 0x221c30a842b1732 0x14c42b5804d026e)) (q (w 0x30ee2d585a91386 0x1a2c4b8831d0ead 0x1a7441d87c08d17 0xbe43e0c6bd03ba) (w 0x137c13185fd05f6 0x356c797802909ae 0x354409e8c3f135a 0x221c5cc87050d16))) (q (q (w 0x15ac02684bf026e 0x16a42cd89c30a62 0x1cdc6e5468b8b56 0x24a448f88831077) (w 0x221c61d893d0d16 0x16a4298856b1386 0x26b412f468b8b56 0xd441ac81f51902)) (q (w 0xf1418680f11276 0x1b4c3808a5d0246 0x1a0c49189b7112e 0x16a42d5868b0d0a) (w 0x15ac25f804d0a46 0x221c29889c30aa2 0x148e6088892878b 0xa6a345c1570035))))) (q (q (q (q (w 0xdc41ec83df03de 0x3bd249ec03106de 0x30ee08685a30b6a 0x98a65cc01f1971) (w 0x1b4a6a8c01f004a 0x196a6e5c6850d06 0x1c1452a4def8c22 0x324444e89411822)) (q (w 0x319e63383c49c73 0x24d43c18ce506a5 0xd4e64983b90e02 0x98a649c2f10fb9) (w 0xa8419d4ed59612 0xaa41d34f0f83ee 0x1a3278bc625125a 0x1d278dc47f08aa))) (q (q (w 0x10947464f2181aa 0x88c70782609d1b 0xf84200836b05de 0x1a32707c941117e) (w 0x97c3ee89810fa2 0x26fc4de8bf49e47 0x38d43fa83a69e67 0x38e671c89289e6b)) (q (w 0xbcc13082d10d81 0x26541a388b48d83 0x1c545594347926e 0x1f72559c93b1b96) (w 0x1b4c34e83110d82 0x11f440e858d0b42 0x356c41f845518e2 0x1e5c3c68793135a)))) (q (q (q (w 0x14c40fd81fd03ee 0x6a27a0c4bf110e 0xbcc2d1825d1302 0x19343a487dd074e) (w 0x1f3c78d8d5b11fa 0x12fc3c6878b0fe2 0x14c42b5804d0aa2 0xc44367833b1386)) (q (w 0x16841d341a98672 0x1e4479187ef0b46 0x97c1318f0f058a 0xcec18881a90046) (w 0x12fc4438f410672 0x14c42b5804d0aa2 0x113c21741a99386 0x208c41287df100e))) (q (q (w 0x20723f7c4bf0b7a 0x113c22a88259026 0x200422d860e9e37 0x1b4c78d842f17ea) (w 0x3d0625f87ef0e8e 0xd1c7a3c6fd13ed 0x14c47a085a11c1e 0x20ca1a3c397110e)) (q (w 0x20ce2278f1b1026 0x116c39a881d0da5 0x10bc5fa88011012 0x16dc2d183991066) (w 0xce419b81fd068e 0x6a400183130276 0x154425f8137110e 0x2acc4e185310ad6)))))) (q (q (q (q (q (w 0x14c41e289c3026e 0xd1e1df88848353 0x1cd638a83e315c5 0x2ace17c82f30fb9) (w 0x205a707c4c30d39 0x324a7aac5b30b42 0x2e8444b42f785ee 0xc447689991276)) (q (w 0x23945d088929927 0x3d6e0188937132a 0x97a7aec1e11dc5 0x1f7417b82c500ea) (w 0x3cf27afc8870f1a 0x32dc11c4f3d8736 0x1a3265bc28306fe 0x13840de4f6180ea))) (q (q (w 0x3d8e0cc81951876 0x3d72250c49d0941 0xe1425e848b00e2 0x20c41c385bd0506) (w 0x6f27b2c8270b1a 0x6f2167c2cd059e 0xb3c12e82c9058e 0x3d9c1e88ee29ecf)) (q (w 0x3b8c2c781809dc7 0xcc4346807103c2 0x3d547b286d30622 0x15ac22784551e0a) (w 0x1e8c3fc8e530a62 0x1f3c3c687bf0f6e 0x324c44381110f16 0x6f27b2c54f021e)))) (q (q (q (w 0xbdc16482c703c2 0x3da628a86bc8593 0x163436986390d7e 0x12844aa85bd0d3a) (w 0x3527b5c887009a 0x1d405582d70362 0xb24055c88704c2 0x1f740c086d30c72)) (q (w 0x1efc3db8831183a 0x356443804d0f1a 0x34a164cf2104c1 0x3d72790c1e1035e) (w 0x1b4c1c3838505f6 0x18e435e4f6d8506 0x12f406a86c51eda 0x3dac24f84c50986))) (q (q (w 0x20fc41081f70662 0x25543c687bf0f46 0x221c02688270942 0x3d7c12e40d581d2) (w 0x1b0a7b5c887183a 0x32436140cf819e 0x1d431f80cf037a 0x326443826304ba)) (q (w 0x33e17b81e11dc5 0x3dac13f83d10192 0x1efc3d187f90622 0x221c4aa8c930f1a) (w 0xbdc1bc81bc8193 0x1d412e80cd018e 0xcd436988bb0c7a 0x16f42c6858f0192))))) (q (q (q (q (w 0x12844aa8c930f1a 0x33c15540c9910e 0xc4419781811ed6 0x1efc3db87a30ff2) (w 0x33e64988870f1a 0xa84369863d04b9 0x6f213fc3a71062 0x974063c0cd018e)) (q (w 0x1b4c45d863d00ea 0x9fc1bf837906fa 0x131426180cf066a 0x255406a80c9093e) (w 0x1fc44138a1f0942 0x221c02680e90f1a 0x3c8416740c99926 0x1e343df80ab04ae))) (q (q (w 0x78464e40ab910e 0x1f7405582f7058e 0x24c36987330302 0x1edc3d081f70662) (w 0x221c074878d0f7e 0x1f3c585868c8157 0x14c42b5804d0f16 0x207405588871386)) (q (w 0x3d5426b84df08b6 0x3d9406485b30b42 0x1e3450f8e530206 0x221c07481110f26) (w 0x14c42b58c93009a 0x3d72055c10f1386 0x1c42c7828306f2 0x1a3465185bd1e2e)))) (q (q (q (w 0x115421285471eaa 0x1efc3d18887089e 0x1282064c1fd0fe2 0x3a0449689550e92) (w 0x444087854f122a 0x1a32067ce53104e 0x40c09b81fd1612 0x2ac088878b0f9e)) (q (w 0x270c074856b009a 0x35629888870352 0x32347b582a31da9 0x324081813703fa) (w 0x209c3c587cf1926 0x44450f878d1ca6 0x15ac02680ab021e 0x221c0d489c301d2))) (q (q (w 0x1d206ac0d50a62 0xdf4552825f018e 0xc4419a8cb706f2 0x2ac0fe80c901aa) (w 0x1e2c41387cf1926 0x4447298a1f0f1a 0x6a40748887021e 0x270c298856b009a)) (q (w 0x31e2278c3a8157 0x1af2064c8870591 0xbec03a40d58c32 0x1b4c40e80d50d1a) (w 0x32416383d1070a 0x116c1c08cb50446 0x3d8c26b84df09c2 0x16dc0ce81991876))))))) (q (q (q (q (q (q (w 0x1fe43c98a1f026e 0x31c3c587cf0f1a 0x13419f8007096a 0x270c07485310ad6) (w 0x1f5c11c40c7910e 0x67622784550946 0x32d4486869118f1 0x7c012825f0446)) (q (w 0x4dc0d480c7021a 0x195a055c0ab1386 0x7f425f8c71103a 0xc3c6e58a290aa2) (w 0x122a063c4550a62 0x9fe54f81a984ae 0x356a151c2250fb9 0x20c2155c551097e))) (q (q (w 0x28a2164c58d06fe 0xaaa167c11103f6 0x1e4c2988cf5018e 0xe1413f432f859e) (w 0x16342de8831097a 0x9fe08788270a9e 0xc3c13f82c90669 0x372c78286d31eaa)) (q (w 0x9fe2278531061e 0x122a1becb6304c5 0x1ac41be82590d76 0x3d5478b82831d3a) (w 0x7f42128547122a 0x372c227845504fe 0x1e5c4258531061e 0x43c167878d0fe2)))) (q (q (q (w 0xdf609e8145065e 0xe063cb88270941 0x1afa1e8c2d50d7d 0x78c1c286d30c72) (w 0x221c4aa8dcb07a2 0x18e47a78f6887a3 0x2b240f183850da6 0x20846e58e0f07a2)) (q (w 0x25541168797107e 0x3b1c18781f7110e 0x14c4087838112aa 0x3a747af43d1910e) (w 0xf4412e83350542 0x221c1c08955045a 0x43c298830f1b96 0x3221e8c887019e))) (q (q (w 0x1b4c04987330546 0x39c440e849d09c2 0x20443c98dcb12aa 0x221c3c687a10f2e) (w 0x127e3c68f548547 0x1ccc54f82c70fb9 0x207415186d304aa 0x372c0fb849f08b6)) (q (w 0x1e4c3c68531061e 0xa8a25ac10f110e 0xe6c1cf8f5f1ed6 0x372c0ef84b5066a) (w 0x1e343df8531061e 0xf44067810f110e 0x221c167832f06fa 0x33e0a28143027a))))) (q (q (q (q (w 0x229449087111695 0xb5c3ee42a3923a 0xcbe18a835706b2 0x1b4a1becb851239) (w 0x319a1e8c35d070a 0x270c298856b019e 0x329449140ab8156 0x12d672888a4819f)) (q (w 0x225c4d1883b136d 0x20cc59e8336898b 0x14c478d8c710626 0x1c44532893a8a8f) (w 0x372c4d5830d061e 0x394c2a385508b1f 0x14c42cd85a71c6a 0x221c2c78619889e))) (q (q (w 0x270c2b5804d026e 0x163e2d48531137a 0x18e66ad89ad1955 0x372c3698f331039) (w 0x7dc3fa83a706fe 0xcdc19c880b1012 0xdfe0018313085e 0xb147918a691275)) (q (w 0x97c18683110446 0x7ec1678f0f0672 0xdfc6ad89ad0c72 0x16ac09b88870a9e) (w 0x270c298856b009a 0xdfe2d3859b0b1e 0x60412e8f670471 0x6f231cc3110662)))) (q (q (q (w 0x1b4c4188387070a 0xa0c77841bd8c72 0x98413182390662 0x287c0de81d900ea) (w 0x1f3c3c687b7000e 0x6f644380e90f16 0x24c12b80d31bfd 0xe141408335153e)) (q (w 0x50c36988310592 0x138440e81bd061e 0x1e843c989bf09ae 0x134074878d0f7e) (w 0x3d82069c8870ad6 0x1e34188833105ee 0x6f6443878b0f9e 0x20c41408e0f0d79))) (q (q (w 0x207441f81bd0da6 0x6f644380e90f26 0x20c41648385088d 0x20740de830f0da6) (w 0x26fc26b84df01a6 0x394c3c984c51c6a 0xdfc2a880e90222 0x16ac443859b0b4e)) (q (w 0x270c298856b009a 0x2ac2d480ab0b1e 0x38e44ff8cd681a7 0x137c3e085fc837b) (w 0xbec60b8f2f09ae 0x6f40a1822d05f2 0x98c12f856b0446 0x4dc000801f004a)))))) (q (q (q (q (q (w 0x221c29889c3067e 0x153c2d3859b0206 0x16a426280d3078a 0xe9a069c0ab0b56) (w 0xc4c188878d0fe2 0xcec2d4842b0552 0x221c2a888fd0672 0x1a320dec1fd0b56)) (q (w 0xbec03a81dd0286 0x137c22785fd0d86 0x153c71a8e8109ae 0x1e343df8e530b56) (w 0x424443878b0f9e 0x270c02681bd0222 0x7f464085310ad6 0xd22055c0ab01a6))) (q (q (w 0x2ac63340d3968e 0x6f622b85468157 0xa06210845718e1 0xaa60e984fb0ee5) (w 0x15bc17bc0470e9d 0x17342518e530282 0x6aa19fc5310b9e 0x10c12f437f8146)) (q (w 0xbde17b856f0096 0x38ea1c3c715068d 0xf8c62d43a7806a 0x111e49b83c58e2a) (w 0x1e5c0de81410add 0xcdc0fd831317ea 0x131625185310676 0x1cdc22386fd0ea1)))) (q (q (q (w 0x1384527894089c3 0x221c2e784c5072e 0x190a262c4bf0b82 0x1b3c1898311183a) (w 0xcdc49c81fb03ee 0x1c5438886ab0676 0x138462d876f072e 0x151e2e0888707ae)) (q (w 0x2d2c2c7c6eb14c9 0x22fc31cc71502a6 0x13142a38941133e 0x26dc466893a898b) (w 0x1b4a2a3c03111da 0x1df44cf4657865a 0x15442c484c50eee 0x307a262c5470a62))) (q (q (w 0x1d3e38a854787c6 0x17043a7834709c1 0x7bc1b647a3821e 0x1c545d087c183e2) (w 0x25044cf889d07c6 0x1ddc3d148118062 0x1316262810f1022 0x17042708387151d)) (q (w 0x221c41e86ab0eee 0x13862c78772870f 0x22fc1f1871502a6 0x20f435583871282) (w 0x170444385a70bea 0x101c3478d80870f 0x1c54355834718ee 0x1ddc1eb8c5b0ede))))) (q (q (q (q (w 0x1e8e03282608b1f 0x16ac1c348218446 0x13142e485c70b86 0x1ac24443878156) (w 0x26646d186bc898b 0xcea418c67f0d02 0x20c2419c1f7073a 0xc4c3cb48318f06)) (q (w 0x23f419c842b1c82 0x15ba41fc1fd0aa2 0x137445dc5cf143e 0xce441f842b0626) (w 0x7f444385310aa2 0x162478585bc907f 0x394c3c688271946 0x20fc08781110212))) (q (q (w 0xe1c0fe8c8105ee 0xe1e05588870a62 0x208c2b7813d0f0d 0x1fbe25f85bd0fde) (w 0x2072411c13d01e5 0x89436984e30c8e 0x78c41780c70946 0x1c3c982ab0f2e)) (q (w 0xb3c1cc81971046 0xcdc2c48e6f1b96 0x14c42a884bf061e 0x15ba063ca2903ee) (w 0x1e340de8197827a 0x1fbc2e38f0b17ea 0x15442c484bf018e 0xc3c7378dcb059e)))) (q (q (q (w 0x8b44aa40c78a62 0x20b41c085d0837b 0xd8413f81bc8703 0x14c41c081430ade) (w 0x1e34729810f061e 0x43c2c484a10212 0x2ac0638e53104e 0x14c41878e6f059e)) (q (w 0x38d20dec887070e 0x394c0de827f8b8e 0x372c0558887018e 0xe1c298830f1cde) (w 0x328c2c485bc818f 0x394c413810f03fa 0x28a4729827f110e 0x372c73780c703fa))) (q (q (w 0x221c2988387061e 0x22ec25140c78156 0x356c3cb8c9318e2 0x6f644385310626) (w 0x1e5c414813b0ba1 0x122213fc4a30fd6 0x2064217864704ae 0x95c16b43819016)) (q (w 0x8a4323438784b6 0x122421788010c1e 0x1ff43f183d3070e 0x139427185cf0702) (w 0x1b4c2b7827f09b2 0x7dc1cd87471e82 0x6f46e58339066e 0x16242d985a90b6e)))))))) (q (q (q (q (q (q (q (w 0x6f629888870aa2 0x1ac11382f304c1 0x31a2113cbf51466 0x201455943878e82) (w 0x12c2448261085e 0x137426c856f0086 0xc441968387044e 0xcb617b81f7110e)) (q (w 0x191c21788091039 0x138c021804b0912 0x89c369856f09b2 0xcdc1cd87471e82) (w 0xbdc0fb832d1b96 0x16cc2d485b7037a 0x14c444385510b12 0x324c7918a86837b))) (q (q (w 0x1b3c188839f058a 0xce419d825f04c6 0x6f400081fb0046 0x15442c485a90b66) (w 0x6f629885b7110e 0xcfc7aa8a1f0955 0x44429882f70f1a 0x89e2d988870212)) (q (w 0x16dc19885a91926 0xf8c3b642c5837a 0x51c2b7432d8e2a 0x1ecc26e85cf0663) (w 0x14c472980070946 0xcfe0848111110e 0xe1e22b806b090d 0xbc416381e10371)))) (q (q (q (w 0x1b4c3998a330302 0x11740248261102a 0x5042b78047009e 0x221c25187c30f72) (w 0x1fac41485d11b96 0x14c46e588871eaa 0x1262d985890b52 0x1edc3ee83d302f9)) (q (w 0x1d0c36988150ff2 0x98432386bd05e6 0x173c2b780430096 0x12426e84d909c6) (w 0x89c0fb8333067e 0xb146e585890b66 0x16dc05581bd0212 0x20fa024c531018e))) (q (q (w 0x7f464082f7044e 0x31c05585310092 0x138c3cb83808093 0x15bc13f813d09b2) (w 0x16cc3a38f410da6 0x28a42c483370b52 0x372c16785b70aa2 0x5f6298830f1cde)) (q (w 0x3220c0c22d0c8d 0x78c1128a9f058e 0x1e7c18781f70126 0xcd20dec8870f0e) (w 0x1b4c39981bd0e8e 0x12140ef81811032 0x136427284e30b9e 0x153c2d98f5509ba))))) (q (q (q (q (w 0x394c6e585b70b52 0x4243c387bb0f1a 0x14c41878e6f02fa 0x31c05582cf110e) (w 0xb1c54f417d8092 0x1e4c3f08225154a 0xcd4084839b073e 0x39bc0be81fd1452)) (q (w 0x12418782cf1b96 0x1264438531018e 0x15bc5db847f1131 0x31e217879701e2) (w 0x5f65c489711221 0xa4011825f0446 0x1f2c3ea8801018e 0x221c40987df0946))) (q (q (w 0x154425f8589061a 0x1f4c34640c78a62 0x287c3d980290046 0x15bc32080f1028e) (w 0x31c26e84e30b9e 0x14c42a886cf110e 0x6f63e587fe818f 0x10bc26e84d90989)) (q (w 0xbdc0de88091026 0x12fc06380050002 0x221c29885510b12 0x24d4650891c818f) (w 0x55c42b41bd933e 0x12406380aa844f 0x16ac4188998818f 0x24ec52e88970b82)))) (q (q (q (w 0x1240558923136e 0x4ec07940c7818e 0x20243e5417782ee 0x12c244898f085e) (w 0x137426c856f0086 0x12c2b7427f8002 0x1f2c22b806b131e 0x413f881317ea)) (q (w 0x28fc2a3891084ff 0xb1637586e50eee 0xb14494831d1281 0x8c12f822302fa) (w 0x17440bb87970052 0x1fac41485c1110e 0x12fc13f84a30cfa 0x15442c488871b96))) (q (q (w 0x2ac02480c70a62 0x31c2e78d30818f 0x2f2a063c0490156 0x1cdc38a883d07ea) (w 0x163a0bec911114a 0x17d42d3817d0e02 0x171c2e088870b56 0x31c2e48ea50b86)) (q (w 0x992063c0490156 0x504759856f08ba 0x43461d82f7070e 0x19f43e5880d020e) (w 0x153c29888130fd6 0xb160ab884e82fb 0x2b540f68bcf029a 0x1c1418e8a1b177a)))))) (q (q (q (q (q (w 0xc449489a91282 0x173c13f8ef485e3 0x1d3c488433f8b9a 0xbc43bb83530703) (w 0xbda178c1030b82 0x3b418d8a1b03ea 0x221c1428dcb1346 0xbc405542858206)) (q (w 0x316a063c0c70092 0x2444452871507ea 0x1012178c5c90b82 0xbc41eb83b90eee) (w 0x1ddc1c042f18b92 0x17241788ea48637 0x31e02480ab018e 0x5de19f831702ed))) (q (q (w 0xbc62e08e011239 0xc2138c3f08c1 0x19f43f58177101a 0x173c2b780cf04fe) (w 0x154425f85890286 0x4f462041778a62 0xa4011825e867f 0xbc21e9cead0f2e)) (q (w 0xb745a342f193fe 0x3a241f48a4b080a 0x13742b781370efa 0x267c45f89b71d52) (w 0x5dc178842f9252 0x14c42a88589097e 0xefc4414177910e 0x5f43a885b505e3)))) (q (q (q (w 0x248c48f86fd0e6e 0x101223fc777110e 0x3394250c0311686 0x131638087770772) (w 0x27241a686e518b5 0x26544708cfb0772 0x11fc26280310e02 0x5dc08185cf0b9a)) (q (w 0x33b4250447f8b82 0x1df40be85b51922 0x24a44d4899f0e0a 0x173c2e6847f136e) (w 0x5f60bb8103110e 0x1dba23fc68f1e75 0x191435586cf1932 0x2722262c22d0302))) (q (q (w 0xc414d45478062 0xf9601883e48537 0x22222c7c031152d 0xc41f545bd8062) (w 0xece01883b287d7 0x2a521d7c031075d 0xc4566460f8062 0x1e7e0188b488e9f)) (q (w 0x29623dbc03116bd 0xc45dd47ef8062 0x1ffe0188be68ff3 0x2ff21d8c0310761) (w 0xc45e7480d8062 0x20a60188b20904f 0x3a417c031164d 0xc45a7400f8062))))) (q (q (q (q (w 0xfb601883ec9063 0x294a41fc0311649 0xc461348898062 0x5601880149177) (w 0x258a00cc0310031 0xc45a149558062 0x27260188b7e92c7 0x330a466c0311199)) (q (w 0xc46be4a1b8062 0x165e0188596949f 0x2ac2529c0311701 0xc45d04a598062) (w 0x29960188e5c94bb 0x288a24cc0310931 0xc472b4a238062 0x2a560188e5a950f))) (q (q (w 0x3c3254bc0311ded 0xc47814ab18062 0x2af60188abc9567 0xa8a018c031154d) (w 0x5f439b877713fe 0x1d0406380ab0092 0x1b041ea42a384a6 0x20b418a801f0ffa)) (q (w 0xd8475884c3097a 0x30ec75485d106c6 0x3ab43cd84dd0ad2 0x33c151822d098a) (w 0x170444387770b12 0x1d04063817702fa 0xa8e12980ab0092 0xf42261c3150da5)))) (q (q (q (w 0xb2c35843d1862a 0x22943ed89208ba3 0x1f6e3a0883c8d83 0x20b67568cb90225) (w 0x1f6e1168eaf0fb5 0x1f7c42487a7105a 0x17d42d380cf1026 0x31c44380490b56)) (q (w 0xa8c2e185c70e82 0xf4a553c2530156 0x9fc71a88490fb6 0x17d42d380cf1026) (w 0x1242988aa70aa2 0x171c3a080c7110e 0x94c05582a30b86 0x1f6e18a8b3c8547))) (q (q (w 0x20f2104c2a70411 0x21244168aa79d5e 0x169c71a88130f5a 0x31c4db85ab0bea) (w 0x1242e385c30b52 0xa8c12980ab110e 0x89e0a682268f5b 0x2b3644380e9143d)) (q (w 0xa1649182851275 0x15bc0258043131d 0x1eac3ef87c909ba 0x408982850f4e) (w 0x3aa2142c887000a 0x221c566856f09ba 0x1e5426e833095ab 0x1a343e787d50fd6))))))) (q (q (q (q (q (q (w 0x2b54001801f004a 0xfaa001c285110e 0x26ac38281530e32 0x248c4d1893b1172) (w 0xe081800311da 0x1af435882f30d89 0x3cbc3a184810663 0x2264076856f0da6)) (q (w 0x204c4248eb11e12 0x1a321f5c8871926 0x20541f5801f004a 0x324c7aa87c70fa2) (w 0x16cc14280030b9e 0x14c406385b70b12 0x94c05588870092 0x1ad45a340038f5a))) (q (q (w 0x1df41f4876f080a 0x24a44d888bf133e 0xfae0a5884e850b 0x128420482df0e9d) (w 0xa123cac76f0efa 0x17044438ea90b66 0x94c02480ab0b12 0xe22142c7ad0546)) (q (w 0x20643dc87e301de 0x1af43a187490da6 0x8941ac835b05f2 0x16dc75a8d511972) (w 0x138c2c488870092 0xa1426e856f09b2 0x14c400182530156 0x124142849d085e)))) (q (q (q (w 0x16243d682a3110e 0x3be12980ab0a62 0x1d0c3f082f90d7d 0x3b419f86d3079a) (w 0x10be39984c2850b 0x44a261c2f91aa1 0x10bc3f084c3050a 0x21244168eaf044a)) (q (w 0x3d5460187a9102a 0x173c0be85b70b66 0x1eb4443804901de 0x94c05585310006) (w 0x16dc3ab88968007 0x268c4db830d0e0a 0x14c400189231b96 0xe15182530092))) (q (q (w 0x1e6c65c8c3b1d61 0x31c4db822d1d5a 0x12405585c70b52 0xc1518253110e) (w 0x5f673681d281df 0x2eb46bc42858ede 0x130e18e871507c6 0x24d444883b714a9)) (q (w 0x1df44b187948f5b 0x1c1467687ad0f2b 0x1bac5b347ad9eb6 0x1c541f1832d0812) (w 0x1eb448e89110efa 0x2ac2e080490b6e 0xc31b810304a6 0x16dc75840ef81de))))) (q (q (q (q (w 0x8b4756879b1972 0x94c443804901de 0x29f44c740ef8006 0x32e43cd87870f8a) (w 0x3bc063822d1d5a 0x221c02481030006 0x1d5c448400384a6 0x24d4382831d0b6e)) (q (w 0x94c0248995123a 0x1a2c44240ef8b52 0x243409181270232 0x340dd468b8f5a) (w 0x2444441890d14ba 0x12407785b70d16 0x16a412980ab0b82 0x2e41da830a81df))) (q (q (w 0x292c52089c9080a 0x21ec00d877d07d2 0x48c09381191122 0x13742b7813702de) (w 0x2ac2c488871d52 0x1c1467685a90b66 0x16dc12985310a46 0x22e43be8a588d17)) (q (w 0x17043458999112e 0x1c1467685a90156 0x1a2e2db82530a46 0xc5c41181b5067d) (w 0xa0461f8f2e836b 0x124055853104fe 0x1e52140c253110e 0xa044cc88970246)))) (q (q (q (w 0x50c2e7856f036a 0x148c3828ced0d16 0x16242a885a90b82 0x16cc2db82530156) (w 0x3be001853101de 0x24720dac00f10b1 0x16a407782819402 0x94c05585c10092)) (q (w 0x21241168aa681df 0x9fc40983d30a47 0x15442fa85a71c6a 0x26dc0bb85c70b86) (w 0x2ac29880ef018e 0xa8c12988870092 0x1c143ab40038006 0x26dc4098522818f))) (q (q (w 0x5de5c4885281df 0x97213fc64d0749 0x2472151c9811916 0x1a4456543d39852) (w 0x1a2e2a780030a47 0x2be0f080af0371 0x98406580d10371 0x32dc0578ba900e2)) (q (w 0x1f0c1d2828306f2 0x3aa43d287d70fea 0x15bc26e86891e5e 0x14c400280e901d6) (w 0x16cc0558589110e 0x7e430f860d0d9e 0x16dc2a787490c4a 0xc12980490b52)))))) (q (q (q (q (q (w 0x136427180d4815f 0x2bc08987a70fbe 0x1d2463c861f0c4a 0x2ac2c488870d16) (w 0x12400185b70b66 0x1f82057c54f04a6 0x1a6c36983190546 0x32e30686210e86)) (q (w 0x34611486af1789 0x28cc399892510e9 0x32c0fc861d01a2 0x4ec2b78f2f0c1a) (w 0x16244438ea91026 0x1d0c62540cb800a 0x3563c88c6a81a3 0x15bc07880d10d79))) (q (q (w 0x32c26e84d909c6 0x154421285b30156 0x94c2d48531015e 0x145419840cb8006) (w 0x50430e856f04ca 0x212440f822f05ee 0x204c3ef880f0f1a 0x221c2988ea9102e)) (q (w 0x109421582530156 0xbbc25a40eb8006 0x10c117826106e6 0x173c2b78a1f0096) (w 0x221c06580eb09ba 0x16cc05585890e82 0x2bc2a884250856 0x16a42db83d30a62)))) (q (q (q (w 0xc12980490c2a 0xd240fa8c80815f 0x225a065c123076e 0x32e49180cb0b6e) (w 0xc1298049015e 0x3ae5e08ab0815f 0xd2436b83c1075e 0x1c5418e8123069e)) (q (w 0x238448e89351122 0x28cc1e68ea88373 0x7840fc8cae83c3 0x8b426e8f2f084a) (w 0x3ab419f856f044a 0x221c2988005027a 0x16a400180af0b66 0x99612980ab0b12))) (q (q (w 0x3442178f5f065d 0x221c3c686170d36 0x1394271856f0d7a 0x1e347aa84dd09b2) (w 0x2ac443853105ee 0x10ac1328253015e 0x1d2a068c003084a 0x324163835d0d96)) (q (w 0x13942e7822503be 0x1f74049827f09b2 0x1e843df87f11eaa 0x16cc05588870f1a) (w 0x99412980490b52 0x18740fc84250856 0xc068861b085e 0x3aa2049c531015e))))) (q (q (q (q (w 0xd8c26e81e1079e 0x24c0a2822b0ade 0x221c29880d103f2 0x16a400180af0b66) (w 0x24e12980ab0b12 0x1e9a064c00316e6 0x3ad4089856f0e52 0x24c2a880c9004a)) (q (w 0x2ac298858904ca 0x16cc12988870092 0x12406585b7015e 0xd22049c00304a6) (w 0xc6c17b81f50772 0x17247858ea50f1a 0x2752057c5c1110e 0x26c2064cea506a6))) (q (q (w 0xd4c069894117de 0x32c1c089288197 0x8bc0fa81bd0efa 0x173440b878d05ee) (w 0x170444380c90b9e 0x1b0449440af815e 0xf444d285288193 0x32e3068c31045a)) (q (w 0x16ac7528b990635 0x24a2068c5c10b92 0x348442740d38636 0x1ed40ab814d0ee2) (w 0x2ba089c9711602 0x15440818107021a 0x34c5cc81130b6a 0x3442e0853106fa)))) (q (q (q (w 0x12400186150126 0x322057c2530156 0x38d43fe80cb1732 0x14c42e485c70b56) (w 0x18542e088870092 0x2bc12980ab0126 0x170450040af8006 0x2bc1be80ab0193)) (q (w 0x2ae12980490126 0x1d5426882bf0c25 0x6442940af8356 0x6442740cb801e) (w 0x23b43bb883081a3 0x12449180030c2a 0x24c05589b704a6 0x1263a784048007))) (q (q (w 0x24e46187951209 0x1212055c30f1cdd 0x394a069c4dd09b2 0xed42a341078156) (w 0x44e204840b021b 0xc143a785470809 0x151a089c11305fe 0x6f6204840b0776)) (q (w 0x77e00c80150369 0x101420583050a8d 0x1a6034848883f3 0x54437289d711bd) (w 0x73c0e88395026e 0xc145118aaf030a 0xfa420082ff0612 0x9fe17a81dc84cb))))))))) (q (q (q (q (q (q (q (q (w 0x1df445982651121 0x7bc0bb428383f2 0x5c0f8800d0026 0x1efc13f87dc82ef) (w 0x376c6ae81d284ff 0x235c0a983f51422 0x288c20042a38e2a 0xeb451142bf87ca)) (q (w 0x229417bca4103f2 0x20da18cc777118e 0x102218dc00f0032 0xeb4197c5471446) (w 0xd4e3bb81f9077a 0x5dc1a94373918e 0x22ac1df8d6c8703 0x5c00680130036))) (q (q (w 0x288a1d2c77706a6 0xf06205840507b2 0x54405d8e5503a5 0x41e298810687a3) (w 0xcd21e9c095007d 0x5406843d98d96 0x115c2b740d1801e 0x1c441f782848857)) (q (w 0x3aa142c80d0536 0x3afa075c7370e2a 0x1dba25ac71107ee 0x145635e84e58d56) (w 0x10aa142cda50509 0xedc4e0442b828a 0x5bc0a58151109e 0x40c45f890f113a)))) (q (q (q (w 0x16a42e4800313fe 0x2c3401545298b56 0xfdc59481d105ba 0xfc1d781a1012a) (w 0x3404182111382 0x5bc0a58151109e 0x22fc487889d0246 0x14a42a8841f13fe)) (q (w 0x17242e080030a62 0xec2015c5ab0b52 0x1df4089403f81d6 0x22cc1db826481d7) (w 0x165a0d0c90511c2 0x48c71883b70efa 0xc29881a104cb 0x1df443f81128343))) (q (q (w 0x68444088910763 0x68601585c10006 0x27fc42780170f29 0x4dc0b5808300f2) (w 0xc6c485310ade 0x1df400981128a53 0x46409389ff109e 0xdf40018d890a52)) (q (w 0x16dc2da8ea909ba 0xac2c485c10342 0x356442b41a1871a 0x22440918e3101fa) (w 0x2244091816f1792 0xdf2294c1ad0ac2 0x68401585290b6e 0x220409180928343))))) (q (q (q (q (w 0x24e2db85c10006 0x24c1d882650341 0x24e0d0802b0b6e 0x3aa294c0031b11) (w 0x14a42cbc9ff11ea 0x209a049c1a10126 0x23841058211044e 0x2aec1e1803e8343)) (q (w 0x6e42db899f0e02 0xc48288e10342 0xc741aa802b0b82 0x5ec0b7402b8126) (w 0x2a4a0d0cd21007f 0x91c48441b99b22 0x241c60a83af1e3e 0x1fe40bd836d025a))) (q (q (w 0x68447f81b9104e 0xc46188810246 0xec2096c715063a 0x24c2db812d04ca) (w 0x380448740938056 0xac04985970006 0xeec197402b8b82 0x1df4049c1f90756)) (q (w 0x231c00188f7025b 0x16a448e85b71106 0xdcc494417b8056 0xac00188f702f6) (w 0xf3c1cf81e08057 0x128c08389e11632 0x6860ab8a4682f7 0x24146ce8ec102dd)))) (q (q (q (w 0x48442b41b99122 0x6840dc8227822e 0x3aa40bd893507c6 0x162401585b3129e) (w 0x16dc4488003120a 0x2bfc42b417b8b52 0x1e7c0c1819f0172 0x4dc1f481cf03a6)) (q (w 0x173c2b788b30506 0x1704298817b09ba 0x22444708003120a 0x208a0bdc5a90b6e) (w 0xa43c6833f02fe 0xc3c08383390aa2 0x41e3dc85310156 0xc4a083a511f1))) (q (q (w 0x243c15188be82ff 0xa0e0bb88cc8373 0x61414d41b98372 0xecc0d581a70136) (w 0x41c0bd817e8547 0x171c71a85a7102e 0x16242e485ab110e 0x2924427417f8056)) (q (w 0x484141890f117e 0x22720dcc1b9022e 0x6e4440832f874a 0x205c083800302fe) (w 0x221c2e38e350b4e 0x5ec2e485ab0b12 0xd4a015c02b0b82 0x24144cf810791c2)))))) (q (q (q (q (q (w 0xae001817b0056 0xf8c38a87c10259 0x23e4096888482f7 0x2974440417f9196) (w 0xd4c4a041b99186 0xf1447c43b19196 0x32401543c3921e 0xc2400989d68057)) (q (w 0xfa4520812d0ede 0x14a6456877d1496 0x186230bc3051ad1 0x4dc5c64619884a) (w 0x23dc47c861d9386 0x13cc3b446898006 0xc63fc80308d17 0x230c47c88cd121d))) (q (q (w 0xf8c30b80308d83 0xd4c0bb8941113a 0x1b040bb89c3026e 0x185e2d485ab0006) (w 0x1b5469c86ab0d7d 0x101c4fb868f05de 0x22043bb83bf1b8e 0xfa42d485ab121e)) (q (w 0xc4e181431146 0x1b4a394c02b0c2e 0xb263cb861b0592 0x2c642a880290556) (w 0x23c0b581031452 0xaae187888708f6 0x25d422786191d35 0x227471289290556)))) (q (q (q (w 0x4f40a283a50ad6 0x14c44e181370286 0x1ca42d585a9110e 0xb22155c02b0c2e) (w 0x154419c83371d2a 0x6400a801a8593 0x3ac4884617801e 0x270a30cc9351196)) (q (w 0xc140188729826e 0x24743be83e30812 0x18743448619118e 0x12230cc6890c32) (w 0x228c2f083e91b4a 0x270c3be81370286 0xc461890511ee 0x165c2db887e8093))) (q (q (w 0x2242132c26501d6 0x9944cf85b713da 0x60c54a426593fe 0x186413280488b2f) (w 0x220a132c02b0556 0xdcc09689290b6e 0x12413288c7123a 0x126155802b0c32)) (q (w 0x7c40f78a691195 0x1e40c1885884cb 0x231c0b58a950106 0xb16162894086e7) (w 0x224430cc22702dd 0x1ddc1de84028c3b 0xc1430e85b7133e 0x23841f180310342))))) (q (q (q (q (w 0x18763948003120a 0x1684369861b1e81 0x15442b580290e8e 0x186e51483370b6e) (w 0xd4c0b7899f0206 0x1ca430e8935061e 0xc482894f0a62 0x124155802b11c2)) (q (w 0x1a2637e8a1c8c3b 0x127a0bdc17b1115 0x15ac443844f08ae 0x5fc0dc8b0f02f6) (w 0x40c01580030a62 0x12408781110212 0xac40d5417b8c3a 0x1e7c0c284070536))) (q (q (w 0x17841f48da5039e 0x230c45188810efa 0x22b42f08528893f 0x113c7aa45299116) (w 0x15ac24f8dcd0a52 0x270c3c681370286 0xc298817b0156 0x42408188870056)) (q (w 0x1874024810f0222 0x5fc141881082f7 0xe9447a812c8a53 0x4dc0a1849f065e) (w 0x43c0bd85291386 0xaac01580030206 0x10220bdc61d0092 0xc43be83e3060a)))) (q (q (q (w 0x6e4132c72904ca 0xac2db800302fe 0xc3c30d417f8c3a 0xaac015853102fe) (w 0x5fe0bd88870092 0xc36082650761 0xa941648eec8373 0x28a419b85510052)) (q (w 0xc3c05589c3027a 0x14c40bd817f0372 0x1874024802b0006 0x1b9c32d402b910e) (w 0x12614d8abd096a 0x32a0bdc0150635 0x45c63140cb802a 0x6e635786c282ff))) (q (q (w 0xcfc132c2cd046d 0x90c72342ab9d5a 0xafe0c282be8593 0x1004182831b834e) (w 0x19bc511827c865f 0x398a1d8c213113e 0x52c2cb449f80f2 0x8f403c82748a53)) (q (w 0x165e2138f10847b 0xcd2294c0170a51 0x44476f461b854e 0x1f4440b461d8212) (w 0x12f625e84848d83 0x88c12186431355 0x2662394c6830d02 0x33c47685a901d6))))))) (q (q (q (q (q (q (w 0xac49180031216 0x242c3948b88819f 0xc34187893b0006 0x33c34186850da6) (w 0x1e7a001c02b0a62 0xae1e087b705fe 0x305a067c30f1b95 0x22f21e0c01f004e)) (q (w 0x182c32c472983ae 0x1e562988bb68e87 0x1e6e0a5815112bd 0xc6e1db8a3b0635) (w 0x1e8614d8aaf1865 0xa6a3d2c5e712a1 0x11bc66a46a18d42 0x52c42947ad8cd2))) (q (q (w 0x20c03c884e8f6b 0x48c1d783488f73 0x1f0e3c68f0a8f83 0x1d323e2cf2d08f1) (w 0x8da3eacab91746 0xa7c35f47f19d8a 0x18b401d88ea8feb 0x8c4321403b8c62)) (q (w 0x1a5c5a047fd8d5e 0x204615a840a901b 0x1c8e37b866d0e45 0x3b7240fc6ab18b9) (w 0x1adc3b948239d8a 0x175c2ef8950904f 0x1e962f787a4905b 0x20c66d78b970075)))) (q (q (q (w 0x11e21f5c15107d5 0x226624b849b09d2 0x22e60e98e6d0ee5 0x29aa46bc4571de9) (w 0x5443da48eb8052 0x199c338896c8f6b 0x24961118360921b 0x25c62d985a11465)) (q (w 0xd844c0c2cd18dd 0xfbe1f7878e934b 0x1c9633686f70e49 0x211a3c7c6670e55) (w 0x15424e0c14d02ae 0x36d40b949c9884a 0x27b63e88f0a93ab 0xcb45d7823b1aed))) (q (q (w 0x287636e86d71712 0x151c4da8d771b15 0x3bd251dc30505fe 0x3b7a22ec45d08b6) (w 0x346c1034a478466 0x29a623a865c94ab 0xa1a535c3970355 0x142433e4a93854a)) (q (w 0x2a56505896c8cfb 0x2222553c1f50c61 0xbbc131488985b6 0x13c4274860495ab) (w 0x2bfe2878ba88c0b 0x151a580c1fd0c41 0x2c863b68b0b99f6 0x1ffc2a386b50ed5))))) (q (q (q (q (w 0xef41df889510fe 0x1c455f4b258e6e 0x1dac27b8c1e964f 0x50c2b64b3d8e6e) (w 0x2d0e45d84069683 0xdaa2cbc40f0b2d 0x2f5c47e4b4985ca 0xb9435c4b4f8676)) (q (w 0x2d8e15a821c96bf 0x24fa5b3c5c11385 0x92c4af4b7f8506 0x2e1609b856c9703) (w 0x19625ccc0851bcd 0x288c13d4ba180ba 0x1ad42964a6194c2 0x2eb635a86549747))) (q (q (w 0x29860478abd14c1 0x2c625ddc2df0d71 0x1c41304bcb821e 0x151c5d14bcf845a) (w 0x211a5d1c7ff077a 0x2f5e00c800f002a 0x2eb2418c2131061 0x2eb6388829b157a)) (q (w 0x18b203ec07d0f59 0x1ce43aa47ad856a 0x2fd635c8ae297cf 0x1a825feca7b10e1) (w 0x1a7c3a646a18e76 0x30a62648ab8984f 0xecc3a886a10ea5 0x1a8659e8bf48767)))) (q (q (q (w 0xa6a5facc290e99 0x1ab46dc4c2987de 0x54c0be8aec9863 0x7dc19a417d87ea) (w 0x2b660908ad89867 0x30ee0d381511db5 0x9820c8c5950321 0xbac5344c3f80d6)) (q (w 0x313a05ec0bd0172 0x4947214037806e 0x31062f18cee94d3 0x39d23bfc70d0efd) (w 0x54c3da4c4b863a 0x313e37b8d828f6b 0x2ca2633c4bf194d 0x1df45a54b298bde))) (q (q (w 0x309e37e8c269697 0x2ac2548c4131521 0x221c03a4ab18e2a 0x287e4438a1e80eb) (w 0x1e824d6c4111359 0xd5414143af875e 0x1e863bb8b248507 0xeca530c66914c1)) (q (w 0x1c1c09943b38dfa 0x2ace0068ab28267 0x3cba592c5dd1e61 0x1df42504c6b8822) (w 0x105620a8f1a8943 0x20321e8c01107a1 0x104422e480d8cfe 0x20c6382883088bb)))))) (q (q (q (q (q (w 0x2f2618c6811861 0x8c456440bd85c6 0x1600282aa9593 0x672155c1fd1d21) (w 0x754056419d88ae 0x3be4b080ee815b 0x10520eac0471359 0x12bc1e844158d06)) (q (w 0x14a608b852887a3 0x3bd20cec4110339 0x1f524d6c50900de 0x1bac1ba4c718e72) (w 0x26b42434c818dbe 0x1acc27e49ad890a 0x1f6464344fd8bde 0x324e6aa86b0990f))) (q (q (w 0x209a0c3c187039d 0x2212413c5ef07ee 0x245a64ec911021e 0x6d2650c88b021e) (w 0x6d62eb89550032 0x329637086ef06dd 0x391c37783231759 0x2d3a5d6c2430ff2)) (q (w 0x11411c4b4f83fa 0x329e1f18b3c8473 0x155a655cba313ed 0x32be2228adb0072) (w 0x1bfc39b8a7913c5 0x32d637f89f694f3 0x32de0f881ef06e1 0x1a32661c2470535)))) (q (q (q (w 0x4bc0d5468d83f6 0x2dc0e94cd5812a 0x18443308a8c816f 0x1a7c21f863299af) (w 0xa7c3624ced8dfe 0x22242054cef854e 0xb6c14d4889880a 0x355628486bc9a63)) (q (w 0x356e1cc839d0fc1 0x81474a842914a1 0x14dc755881694a3 0xcda6aec56d17f6) (w 0x4745774d698622 0x2bbe28d8e3e823b 0x5141b0804f0ae1 0x35de7a5883c9adb))) (q (q (w 0x105a6bcc4ed0cb9 0x10fc25b80150032 0x107c4964d7d888a 0x122421188d6925b) (w 0x104c2b548d78916 0x200421844118822 0x7f40fb81e28827 0x360e35a88de83c7)) (q (w 0xd541c6830f03c5 0x36261e589e083c7 0x17c26c8c5450031 0x1a22f8c4a50952) (w 0x14dc2b640698a22 0x1e1c3d381149b3b 0x5045fd4da3910e 0x9419a41418f1a))))) (q (q (q (q (w 0x14e44604daf9b46 0x2b3429c856c9183 0x16bc5194acd9b46 0x46c09488569b6b) (w 0x2ce05980da9b73 0x302a62cc14518b1 0x37fe0fe8b17962e 0x1e4a707c7f90b79)) (q (w 0x37c2712c1050216 0x38946ad44498892 0x2d363478b4c9ab7 0x329a712c30f1815) (w 0x42c74a4ca78e2a 0x155271cc45d1c63 0x390637f8e3b8a7a 0x1a82721c69f13c5))) (q (q (w 0x390c3d24e5185ca 0x39561ce8c6e9c87 0x38f2272c4e5163d 0xf3c1c14e57845a) (w 0x1b8c378836c9cb7 0x395e0a18e569cbb 0x23fa5a7c103169d 0x50c2b88e5708aa)) (q (w 0x39be0a185709cc7 0xd2a738c5071e99 0x14f43794e758416 0x3a260f881f3096e) (w 0x2452492c9250cb1 0x10a43114e91883e 0x3664224462383fe 0x30344d644498dfe)))) (q (q (q (w 0x60475681030d5a 0xc3c1168c591632 0x1aac3904c0d88aa 0x24d41e287350b82) (w 0x265c4cc894f181a 0x27dc1cb88e11956 0x10e47204c0d8dfe 0x14f42c38c0d12d2)) (q (w 0xdf44f1869f1de6 0xa121bec9050e82 0x4dc0a188b30bde 0x8b4470830f06c2) (w 0x24741dc8d12981b 0x265c37286ff181a 0x24d44828b3d0e22 0x2384585837d194e))) (q (q (w 0x41e083837d99f6 0x37c2471c8e3163d 0x12dc00780190836 0x38042eb89551afa) (w 0x15524aace0d0d3e 0x386425b8015082e 0x31c437481290236 0x1bfc3ea89dd0c12)) (q (w 0x12cc03b80b28fab 0x272c4aa8bf48167 0x34e24eec7370dfe 0x31f43718ea10d56) (w 0x23bc08181050aba 0x187c37f80031632 0x1b8c2ae4c0d8c1a 0x1f5674187d498e3)))))))) (q (q (q (q (q (q (w 0x1e8a6f8c07110dd 0xe5c6f647a385de 0x386437484489d37 0x106a224c6ff17ea) (w 0x40c7474ea5896e 0x1f3611687cc9d57 0x3a845e982d11d25 0xc440138c7d0f1a)) (q (w 0xe5c605833b01da 0x1884260868f18ee 0x18340fe822f1d02 0x3542076c0031b8a) (w 0x3512117cda30fe6 0x1fce2ac816d0a7e 0x278c1cb868f162d 0x1cdc0fe86ff0ea2))) (q (q (w 0x1fce78987f2962f 0x155c0a8814b082d 0x93263bcf130fe6 0x3b44cb424d9e26) (w 0x323412a8bc481db 0x38415d8d169b8b 0x325c2cf8a9a81c3 0xf0c2e08d3b0bfa)) (q (w 0x303426d861f040a 0x2204484860d191a 0x23dc1df85471956 0x23ec48388c31216) (w 0xe5c37f80030e82 0x184c26684b90d1e 0x40c6384205857a 0x24dc2a38b191a72)))) (q (q (q (w 0x136e37f8b170e6a 0x2f7c4b5808b01bd 0xb7c35e86bf0a1a 0x1ffc65586ab1cda) (w 0x1bfc6ff88e509b6 0x1344264868f072e 0x37e15e8613099a 0x231c2a38b231a71)) (q (w 0x371435f44db8dfe 0x32ac49084db0d56 0x81406f891f118e 0x184c266868f0dfe) (w 0x22ec6814205857a 0x75c43088a309b7 0xeb43ff888103b6 0x229258bc8c3077e))) (q (q (w 0x76c0eb886309b6 0xefc1d687ff1106 0x81458b80df118e 0xaf430984d10992) (w 0x81611c825c81bf 0x32d41dc80df13c5 0x8e622a8ea281bf 0x23e43718af31631)) (q (w 0x134637f873515c6 0xa7c2ae81030675 0x1afc0bd82fd0a7a 0x1fa426886ab0d6e) (w 0x144c47f8c2b0872 0x1bfc2fe8d3b0b3e 0x230c585890b11f6 0x278c34f868f0586))))) (q (q (q (q (w 0x4143fa8f00853f 0x2c6447786ab066a 0x17041e1876f061e 0x24244f1868f053e) (w 0x2c2c5d1888111ee 0x230c3ff83bf0772 0xe5c30a874111f6 0x31640858796853f)) (q (w 0xf0e460830f1632 0x10e4268cb2315c5 0xf0c465892f0a8e 0x1aac39a838d1856) (w 0xe5c37f86bf186e 0x1a3c53c8d3b0bfa 0x365226dc59f13c6 0x30ac067896f0a5e))) (q (q (w 0x221c58c83c30206 0x24bc7898d18819f 0xddc51943c390ca 0x29e414183c28d6f) (w 0x64c17789e30d3e 0x34ec1cb84db019e 0x167c2fe851309fe 0xf0e37f84d0819f)) (q (w 0x22ec1e18e6d01c1 0xeb421c8b0b1746 0x33c48b88c710c6 0x144c27f8d3b0326) (w 0x33e4f1869f0bfa 0xcd462c81fb1b45 0x386460830f1632 0x185a1e1c3bf112d)))) (q (q (q (w 0xc07044d19c26 0x329c1a382f1072e 0xf0c2df858709a2 0x3b5c0018741019e) (w 0x1a7c20885fd0a0a 0x2c2a067c3b913c6 0x1aac3b783e91142 0x17042e485f50d7a)) (q (w 0x368a070c9e30d1e 0xc3c62c822d1d5a 0x1e8438888948787 0x32e41e144d1877e) (w 0xbc21e1c22d1632 0x38406742f18772 0x1342067c0df053e 0x66458c40e18786))) (q (q (w 0x23dc14188f9053f 0xe5c1df83b91102 0x23046d143c3819e 0xc14f80e089a3) (w 0x1342b540e1872e 0xb2c36889db1292 0x1b1419b88330d02 0x10442fd81990d7a)) (q (w 0xd1a26dc9e30d1e 0x136e1cb84db0506 0x17242fc83d70a29 0x278c34784db0b82) (w 0x10e471d40e181c2 0x345c70a852503be 0x2c2c3ff88bb016a 0xee44638863114a)))))) (q (q (q (q (q (w 0x1a7c53c86ff075a 0x64c0ed81d713c6 0x33c06f80e105e2 0x360420340cf8786) (w 0x1252070c6ab01bf 0x33c65a43c38116 0x136e0a98a08819f 0x344a28ac52f1709)) (q (w 0x339446345f99e4e 0x2e8c076891c8e6b 0x265448288e10772 0x33c1be80cf0dfe) (w 0x17cc067c7771c9e 0x373c3748df681db 0xdf61df81251872 0x4ee5fd813b0281))) (q (q (w 0x5062ac85150fe5 0x3ae228acd4b10b1 0x230425847a1848e 0x116c4fa44b18822) (w 0x14e42b747e98d5a 0x15b40268c6a8fe7 0x4942ab47f58ad6 0x2bce18f8a4e9197)) (q (w 0x18cc31786110cf1 0x98c20f868f03ea 0xbec0388ba90d8a 0x19141984b1788f6) (w 0x1e2c362884304b2 0x1214037806b0982 0x1b3429c8563157e 0x1e1c4004b238b8e)))) (q (q (q (w 0x5060928140970b 0x2902606c52f1885 0x76c450885f0612 0x34009887f03ae) (w 0x9d2615c353002e 0x144c047885f0612 0x4c0f681ef11aa 0xd4c61bc017001a)) (q (w 0x30ac2fe8d3b1887 0xa7a635c0ed06fa 0x31c669d829f8336 0x21ea635c77718d5) (w 0x294264bc87f05ee 0x54400d4ce58216 0x102417387fe9a07 0xc2404480e30816))) (q (q (w 0x15ac02681469a27 0x1b4418989db0f66 0x6642cf83370fda 0x221c2d781d70336) (w 0x5cc09487b4828f 0x75c0478b0f114e 0x2c623dac885125e 0x2cac15147ed9b5e)) (q (w 0x50443d42a3824a 0x222a0a0c8ad1142 0xa8e46a88690546 0x3572595cddb10d1) (w 0xf046d14d17889e 0x99c63883188783 0x346669d81d701da 0x212c358850d1aed))))) (q (q (q (w 0x115422782370fae 0xd7c02782cd0a6e 0x38f42b689db0ae2 0x221c12987410286) (w 0x31ac68c83a50c2a 0x1a040a347d781da 0x1b442b5844f107a 0x6642d78887066e)) (q (w 0x51e286859f0336 0x3b418cc2670631 0x1d0469d81d7028e 0x51e3eb8c6b0c2a) (w 0x51c70982831109 0x344c43441478fae 0x363446a85130eee 0x1bfc0a1856d0a5e))) (w 0x19bc24d47d789fe 0x1a27 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,10847144930335655264275),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,1153022121263513757),(22,959381083329708165),(24,824253301151514774),(25,103364630364293),(27,108313439338637),(29,604184865318429938479321612437),(31,824251100718727208),(36,571995400838582716211607650463),(52,40136872173575),(58,2656412220204165152772),(62,69823878752916079658573959),(64,923348437818286213),(67,8523301078498788278405),(73,140748831080605),(84,17614177654079703732322623648511959044),(85,391858251249393671),(86,17614177678839714107991178324350255121),(87,76473782561665816097693844),(89,542270936400149693301561327748),(91,8191286718314182787217),(94,609136323133382041685091147919),(95,927845989125062799),(99,125906229543069),(100,1843295),(101,981897982156128310),(103,1139533865322610775),(104,1135026966690889852),(105,52232104517700),(106,32038784983802034472189980),(111,1153025970828853356),(112,1153052908998590572),(117,123707206213794),(118,1139527814988177495),(119,41873197133630914443450250343842390055),(123,7342691439533838475398),(125,119989023840511190087385094),(127,118211795378312),(131,77380587539285038479442007),(134,105016045510818),(137,140749636444322),(142,959370085394522259),(143,959366236768223379),(150,123706400850077),(153,7859258840735571787910),(157,119989355976491107170377732),(160,604179120300754566645104754716),(163,9335011821350285926473),(187,1335350),(188,68727664844860),(189,981897982156013608),(190,1126026365579485343),(191,65893393982525407459713164),(192,495452588557656105),(195,8191340761509711290518),(200,1004404982089474194),(203,391858252256043027),(206,2150158273491089243907087965470759),(208,104465886945415),(212,2951807851952473432101),(218,8302039249149591191604),(220,56630217932847),(221,824257697989820468),(222,140749300842653),(223,59378527240209),(234,3689691127350883926025),(239,981897982156111924),(240,144295676237479092629783422816950273032236),(241,17614035657403322253988199937570127876),(242,127008023060627),(243,140750240579633),(244,7859258841285797322900),(245,140754200223925),(252,140750106206370),(258,727939572700668332718904606729),(259,10773348923201055662084),(260,10773389486384832880644),(270,810742502202318980),(271,1026915284316102788),(272,1026919682631049348),(275,1008892638194090080),(279,168797667967603080935804582264696155029510),(282,10846928735012546469897),(283,10847144907794660253702),(284,604179119931860221416857796681),(286,792729753027379335),(294,8412674674845386449064),(295,1035923583082487942),(296,1035927981531652230),(306,10847144917140509089798),(307,14295670953),(309,12282224776),(311,463901001410486280),(313,711654512695975969),(319,980480549788283978516755890204),(320,122057871065140),(321,2072759),(322,9445732859425439604886),(323,37480611392548597035008028),(327,6375989296),(330,7933036810931673301127),(332,117108055801989),(333,102266259734690),(335,30240126803997),(337,5131977055052130268041715539738640),(340,75566940523911518000242838),(341,463926290647785513),(345,9445872510598185975981),(348,70126147096801536703266948),(351,56825859963046335436005531),(354,9297839136966555172918),(356,1040435979809603753),(359,382836208453361669),(361,30239925592079),(376,139100904914972),(379,1153060604170485919),(396,1139527815054917662),(397,6678482552090996744340),(404,549493036447842323),(406,140754267390135),(407,57430913168664008729010324),(408,13503503106795610161193),(415,47832917008403),(419,1139514621787815964),(420,103366241058964),(425,16979927202),(434,463918595744276548),(436,105014636109975),(437,104465886920854),(441,549699785340307155944383610932),(446,139103523479709),(447,923341289315082388),(448,16979927094),(449,262474118076930293647676858374),(451,391853304319385607),(454,1491011),(456,9076897086833086128283),(457,68727664451629),(466,139099562557468),(467,98967322140813),(471,6678505075586893078685),(472,8449514108801221148808),(473,9445872502350774812829),(480,29319550507437308061564934),(481,936859236700815505),(482,16980361399),(483,454917442998018089),(488,999912927401312391),(489,59243416400319521383055493),(491,12818235422),(492,67623992074276),(498,105014904504479),(501,1134994527406293116),(502,1153024870982107281),(503,999901932285042838),(504,999899734335545494),(508,1204360),(518,80273342496835),(520,6308945987),(521,14315123807345938309124),(522,30226798351064124178899015),(523,887298196832829572),(524,896305396087570564),(525,950348591616016516),(526,15436906723),(533,391858252457369607),(534,11953868503918762827780),(535,563003834994483255),(536,11953940565911115702276),(547,1139536064949289014),(548,9445872501803636629704),(549,1026937276964839556),(558,262474421489161483201370275844),(559,12027664488512367419398),(560,12027736546106405347334),(561,12027736550504854511622),(570,963883583378350214),(571,1035941177416278150),(572,1035945575865442438),(575,9003042556542897201189),(588,75264155684704446714396840),(591,92919404068999),(592,1013413282399404180),(593,15053020595190753755202),(595,923326993851793540),(597,427889798859579414),(598,932334193106534532),(600,15089860038491833032708),(601,986377388634980484),(602,1126026915335233695),(603,119860593524899),(606,42336097189956),(609,1153047960726446248),(610,9445732821486113579049),(616,232759024621528827622867386372),(621,12282282143),(624,9076870063034956439702),(626,77379443665445554110382102),(638,8523328117690885988497),(650,6641544019150271184948),(657,68726255288380),(660,122056462278803),(661,123159329702032),(662,139104194715838),(674,1126021967331434643),(675,12819202210),(683,14295793812),(687,138005085593748),(702,122060220711062),(705,135802303979668),(711,76170886956420413016080517),(712,1837536825943253050),(715,262470492295739760873408970758),(733,262472305868963647901279993884),(734,1040435979809554582),(735,2515281261345065992355733280669724),(744,1648378493358686257),(745,262472003637517751443241058334),(748,123709488226505),(760,1008928926440464542),(764,1098995420221636789),(768,123709957939345),(770,140752589545671),(775,76171329691790631067287748),(777,130307430383788),(779,981897982155915292),(780,1008892638261198944),(781,490925348289396781),(782,2150145887743171664255145149112326),(785,454917443333464069),(791,1062977070777794724),(794,1744450652739608897727085804568580),(796,140752589349023),(804,1076488417469587590),(806,55531914371117),(811,4501446951832683716645),(813,69823804902881143901438114),(821,140754200338633),(830,2515281263158676082706561356021788),(835,9076798001593164652694),(836,139103590686908),(837,9445859000900963131591),(838,727939572700690847966047551493),(846,13429788191944442740780),(848,9445872511700381974702),(851,138554371571884),(852,1121531005711491109),(856,1648378493358686254),(859,463021614547717266309927780396),(860,131407076245678),(864,10884056434532395089986),(890,1108020211259728038),(911,136904567349449),(912,495452590168531017),(913,16711983273),(914,1153058409173934249),(916,9150296695278269636637),(917,17181909224),(918,936835043887792261),(922,134153036390452),(929,9076843046385531273315),(935,103915996954786),(937,140754468831420),(939,134152566751389),(940,9482725463602595774642),(942,1134992877668802576),(946,3800452665382795665449),(951,140753462083774),(952,9298185943824139460677),(954,1765445692438200350),(959,139104932864215),(960,16980582615),(963,1751936540138848260),(964,8191210140077953040531),(965,1769950938648330244),(966,1787965337157812228),(967,140754200354985),(968,1751958533056086060),(969,1823994134176776196),(970,463918596079820822),(971,1842008532686258180),(972,7748447747163028619411),(973,1116980128896811128),(975,103915527094429),(976,1044962120432017583),(977,97315973308454),(978,1117015316825890936),(980,3252501),(982,73753182904656193364926637),(984,3252503),(986,527417469096066574521320521761),(987,1153022121733275805),(988,1135000024628928636),(992,815247201072857245),(993,2150175607069896720337864199553028),(994,1035945575865442440),(995,3252517),(996,3285285),(998,3911173669917072728105),(1000,3252519),(1001,3285287),(1002,1153060608130425045),(1003,344403808795940766872800738430047899541535),(1004,1769972931565568044),(1005,441397847553171511),(1006,1783483730447679532),(1007,14352044320389790793794),(1008,1819512527466643500),(1009,1842030525603495980),(1012,56631627538511),(1013,14499618272979467206722),(1014,207992062516618671998644666374),(1015,105015844151461),(1016,10847144926486357925894),(1017,47833453608979),(1018,2150187986168168849249794175631432),(1020,105015642783906),(1022,56631425949743),(1023,139100905914530),(1025,3219781),(1026,3252549),(1027,3285317),(1028,3318085),(1030,37782953658532082238308398),(1031,3252551),(1032,140749300932773),(1033,14942340130748496445506),(1034,218259904036963),(1035,14610298737421724516418),(1036,224307217989731),(1037,216060880781411),(1038,222108194734179),(1039,16040960080),(1040,91818415226921),(1041,252563948965760251819355848708),(1042,262474119626695511910847709250),(1043,1126035160665809055),(1044,1153025970359517329),(1045,73753035317191154398240964),(1046,1117016417612955768),(1047,824256599887724694),(1048,70126147101307335890870441),(1049,238715522013962260),(1050,3187055),(1051,756685010740740136),(1053,16980418717),(1054,307042378892567893171361120322),(1055,140750106149009),(1056,1026900988382969956),(1059,900800198816596040),(1062,954843394345042004),(1063,1134987379439861884),(1064,963850593599782998),(1065,819735405523927094),(1066,1035908187637710950),(1067,1008886589873487968),(1068,810728206269186100),(1071,657604719426961424),(1075,1153060604975915181),(1082,68726724984891),(1086,959377233696587923),(1091,67),(1092,1153060609203863714),(1100,70126184003803232857030790),(1103,125906632220841),(1108,90719708946482),(1109,711649014467035166),(1116,75566940559948561356415126),(1117,102266460979345),(1120,51682885427219),(1122,675621313335337028),(1124,12282380438),(1125,14295793821),(1126,16980041890),(1128,8486470663287281696936),(1129,2040037),(1131,144296506903556983148246651605430898327556),(1133,122602056654880),(1135,75566940595959759276490774),(1137,77378262682007271071334422),(1139,1107989974488637606),(1141,3136216737647807332357),(1143,56630687752199),(1145,563003834994499634),(1150,486444288650321940),(1158,1121524411662123080),(1162,486444289657053225),(1170,609136625549358428167443202070),(1173,1108007568822427798),(1174,887264655956156457),(1182,1107986125593870486),(1186,2150098844208105591415719610859524),(1188,2150098844208105591415721020260358),(1190,118208171507848),(1192,1117012568181407864),(1193,125908511531209),(1194,1139536614907355342),(1195,887309742778802308),(1196,59378997108781),(1197,8560329705973257527462),(1199,1116972980930379896),(1201,1013414931666845844),(1208,309517049491862665987245850668),(1216,3910993503941007040542),(1223,88255274414892394825711620),(1229,905316437860999221),(1234,262462331160910051150930362390),(1238,17614096554155175573891340048665821190),(1242,137455665529022),(1244,7010605008561659625614),(1246,463922444504809545),(1247,463924093772251215),(1248,900820540922560584),(1249,51682885672982),(1250,779213455781740692),(1251,4612140928723895885865),(1252,454910297112125460),(1253,1843408),(1254,108313439240333),(1255,118211594543302),(1256,463909248217432086),(1257,463922444504735766),(1258,82468271603780),(1259,131401304367238),(1260,8043492071200085131404),(1261,51682885394454),(1262,1153060607929000142),(1263,34088551882774),(1264,391847256133115935),(1265,140754468831445),(1266,122060220809366),(1267,14430126239),(1268,954846142989500446),(1269,123709488029846),(1270,89162190343223924555874370),(1271,127005875388591),(1272,1114133),(1273,141303955292256),(1274,60480052568134),(1275,16980541628),(1276,959366237304963204),(1277,87421510402190),(1278,140754468896956),(1279,2072757),(1280,1843422),(1281,1843359),(1282,6641503453764181721118),(1283,17247993976),(1284,100616455315606),(1285,140754200109225),(1286,9445552686847001804840),(1287,454910296507842580),(1288,100617260621974),(1289,73753182891143743537709225),(1290,1040449725517078678),(1291,262474118076966323544475885574),(1292,1098995421161300169),(1293,65894390187793823386845316),(1294,1153056210217787561),(1295,1992383480595044417540),(1296,81919253839900),(1297,102266461036706),(1298,116561051746388),(1299,117111747322004),(1300,30240126828564),(1301,756686656652083240),(1302,900801844728102964),(1303,136905640345652),(1304,139104663568468),(1305,262470492037476332793191841836),(1306,140754200461527),(1307,140754200461495),(1308,7933005284632488460420),(1309,9224493559617707909282),(1310,139104999973045),(1311,140754468946101),(1312,17181311135),(1313,136903627808916),(1314,104465887019158),(1315,17614360195764928077432756408097587204),(1316,100616656642183),(1317,123705729663118),(1318,43984559145005),(1319,855787295776981137),(1320,454903698095767557),(1321,1153010575720292497),(1322,262473513614020486333089488900),(1323,1044947826982305928),(1324,1153043561270468765),(1325,83016819294246),(1326,123707340374173),(1327,1108003719122149526),(1328,1040442027324833961),(1329,140754468438125),(1330,77380587633871624294744226),(1331,118210789040294),(1332,86321663098964),(1333,86321596039229),(1334,2040052),(1335,140752589553823),(1336,81917643251765),(1337,12147990664),(1338,83021986971678),(1339,968374537145335958),(1340,140754468642989),(1341,110510986133649),(1342,1212425),(1343,13490110609),(1344,136905708339413),(1345,1026937271662518356),(1346,12617900199),(1347,1013429776953188487),(1348,9126993941),(1349,10537205893),(1350,8560320698775009566884),(1351,1153060609338491102),(1352,32039670540121858879045636),(1353,37480611392548597034950684),(1354,9445854488501685108808),(1355,1153018273308360861),(1356,32989040255012),(1357,11990861078954968186946),(1358,68726255222820),(1359,34088551882790),(1360,59380406575172),(1361,75566866777478066511241399),(1362,454892702644117542),(1363,9003056068993060732965),(1364,90713266470932),(1365,1026920778988101686),(1366,53332689657893),(1367,138000387637410),(1368,9224444015624163000482),(1369,837764648178663557),(1370,1026930674592751688),(1371,4501505510174121058354),(1372,9445872513900345065676),(1373,1098981675453816996),(1374,1040433780048076967),(1375,53331213467656),(1376,936841640957542536),(1377,1026930671908069381),(1378,9003042535651304448173),(1379,53331213467716),(1380,56628540219439),(1381,563009333827764284),(1382,1906761929699527271409430762143748),(1383,454910296977907782),(1384,120410617405597),(1385,382843355278901268),(1386,97309530816520),(1387,109960827248721),(1388,103364630290565),(1389,8560320698775009263749),(1390,12752126013),(1391,11419342031400299155597152031425361172691536723974),(1392,9224480053219691053215),(1393,1153060609338491070),(1394,819740900598652982),(1395,30240126844950),(1396,391851654179504150),(1397,136905574113481),(1398,1126030763625996447),(1399,68010121088617062100770900),(1400,125908376780933),(1401,7010609524257391394961),(1402,75566940623001156706558099),(1403,67623992074260),(1404,554659404659050865896937603208),(1405,936828446616682629),(1406,9933226007),(1407,436889300593090577),(1408,486444291670319145),(1409,1114135),(1410,562996686222671901),(1411,1108007568553975958),(1412,10067542025),(1413,139103590408354),(1414,113260906021007),(1415,13490266260),(1416,9003056068993060806820),(1417,123709488226503),(1418,1098996520874180756),(1419,614092012409910543211359969297),(1420,32989040254996),(1421,113260906135695),(1422,60480052420678),(1423,495452589698629654),(1424,77380587633872726356902050),(1425,1967628966458875349839840830570537),(1426,1040455223410442399),(1427,436889300727308305),(1428,113811198828698),(1429,7379458820294151045136),(1430,140754200477909),(1431,846771848238760081),(1432,3800484189480675614761),(1433,1153056756819361936),(1434,1153052908998426768),(1435,136905574064343),(1436,136904298913973),(1437,9076811512392852299974),(1438,1153060609338237118),(1439,1108009218089869510),(1440,423386199232012319),(1441,9445588753035067408529),(1442,125908377215123),(1443,103915996954748),(1444,1076464776828543126),(1445,137455464095903),(1446,9003042556540749717573),(1447,9445872458365409861673),(1448,14295416979),(1449,56630419439654),(1450,117112082825397),(1451,140752589643991),(1452,1368199),(1453,134152566751365),(1454,16712007905),(1455,131407076245671),(1456,140752589529289),(1457,851279296895164548),(1458,17181712465),(1459,122601385664534),(1460,13490167941),(1461,9445859000898815402159),(1462,9076870067985173766183),(1463,9076838540034976899143),(1464,9445858993754741334194),(1465,68726255288356),(1466,1228933),(1467,16711999717),(1468,40136737955848),(1469,40136738152465),(1470,140750240473255),(1471,139104864895030),(1472,74961924036119613473325176),(1473,71938096822548198350643345),(1474,1463706163987136516),(1475,75564874335441879278280861),(1476,12282380454),(1477,103366240837765),(1478,12282405014),(1479,9445872506202756776100),(1480,9298185933381732106268),(1481,5030646720144626139966433471561894),(1482,9445773406117616279718),(1483,124807187701924),(1484,110511455912069),(1485,124806717800596),(1486,8781690634858913120422),(1487,118211795779765),(1488,74357498236005667501695111),(1489,139103724609698),(1490,1071984270167023782),(1491,73752924623199418436657316),(1492,360328106927792145),(1493,17180385341),(1494,8560329682332012585122),(1495,140753931976887),(1496,1040432131183132807),(1497,17181368496),(1498,954842291477291049),(1499,463918595878494230),(1500,495452589698654246),(1501,131407076245681),(1502,1031423832416747653),(1503,1153058960070656111),(1504,1108016912255041711),(1505,1098994319703179412),(1506,60480052568102),(1507,13490380935),(1508,963870386419851397),(1509,382838957366747165),(1510,454910296508121096),(1511,3800358072196757004305),(1512,56631627399206),(1513,463926292795432998),(1514,77380329325381708877758626),(1515,981897982156275784),(1516,1134986279256465449),(1517,792725353370058887),(1518,900799095143538729),(1519,1026899886588960809),(1520,16712106209),(1521,1130534910794539170),(1522,43984693362735),(1523,1139544861982810300),(1524,14026637360),(1525,1135011022027219100),(1526,8486403092793753395252),(1527,140752992002223),(1528,9002970490149545255045),(1529,77380476935386738898747591),(1530,9445872513900345065681),(1531,12282380447),(1532,2535563673064559194516768942309420),(1533,119989355976491107170304004),(1534,8412620603609962020880),(1535,7896021713497137275014),(1536,125355601207437),(1537,122407650373614628820762655),(1538,633901773896676371514936434898),(1539,77380513720764852942020770),(1540,140751918088351),(1541,454896551270432809),(1542,9003042549392850591827),(1543,563005482785480745),(1544,125356473647261),(1545,14315051745353585434628),(1546,8412562073858579079316),(1547,53331213451272),(1548,90716488089668),(1549,140754200223957),(1550,2150190453584585897409895756611588),(1551,1153060609338359998),(1552,7248404551),(1553,91812442480676),(1554,91820294275113),(1555,1153060609606852813),(1556,67101803230257777141325974),(1557,9445872469364217487393),(1558,60479918178381),(1559,1130538760830238870),(1560,33551491928950896100589612),(1561,270245118056177705),(1562,1153058960070008927),(1563,761197953733501000),(1564,1067478468630126740),(1565,74960337508037386373881976),(1566,1116994974048518160),(1567,328789163828887559),(1568,120410953269398),(1569,1139503620967505992),(1570,9445872502903752286414),(1571,9150589481488167305336),(1572,45633893752854),(1573,125906363785349),(1574,16980304031),(1575,140754200355045),(1576,463924642386993193),(1577,118211594543305),(1578,9150589481488032718968),(1579,1108007568553951255),(1580,391843407506776071),(1581,139104731513022),(1582,15905701968),(1583,140750106263711),(1584,876624),(1585,65893393982525407459688588),(1586,68726255534148),(1587,324297107731267590),(1588,16912310332),(1589,9335079439116572278871),(1590,12617965744),(1591,3910993503941141299230),(1592,3579091728800491675677),(1593,16913375373),(1594,1126030763626258622),(1595,9002970485202682634388),(1596,486444287844851717),(1597,1040453574143418569),(1598,25390246441303524251942918),(1599,124808865546388),(1600,1130507972356915350),(1601,30239858483222),(1602,247725470584791078),(1603,2150187981331801415933833607741446),(1604,56631425687559),(1605,56631627227183),(1606,59380540940324),(1607,436893149621911583),(1608,103915996545052),(1609,33551602663459632861003820),(1610,1135029716073283614),(1611,9445872469364216938524),(1612,105007051849766),(1613,59380540940356),(1614,6715425576530815139861),(1615,9261373532570748764310),(1616,7379508363184359145493),(1617,6778626084),(1618,124807321936022),(1619,140754468593847),(1620,134702322122836),(1621,139104597368994),(1622,1004420926617862174),(1623,1044961022799683717),(1624,68726255132717),(1625,436892599463755784),(1626,16980287676),(1627,135252212474006),(1628,22542538678277),(1629,463922444504735782),(1630,1040449725718405270),(1631,968378385771700374),(1632,14430150837),(1633,8523233532201361793186),(1634,12064648055249806393410),(1635,2150187984959095415146879673450502),(1636,981902380337037398),(1637,1108016365452378302),(1638,56631627382820),(1639,117110270763165),(1640,463901000940683272),(1641,34088820334614),(1642,959370085260206213),(1643,1040457422299799716),(1644,1004420928631373854),(1645,118209782366367),(1646,13503503106795475697710),(1647,68726255386672),(1648,9224480044422792798398),(1649,14429618323),(1650,454903698095841285),(1651,1130537659036631188),(1652,1135007168165748790),(1653,959366236432547868),(1654,9335083949870810767524),(1655,5369077797),(1656,968391031363379333),(1657,1040453574143320214),(1658,454893802491289620),(1659,609136625549358428175966994566),(1660,70126110207823587592184006),(1661,16980418733),(1662,9445859000901500125390),(1663,8523395679379461947524),(1664,923341288241266833),(1665,5866767260004434083868),(1666,110620808023233943598080039),(1667,64987548235618360952504452),(1668,463901001544548359),(1669,14698602694),(1670,1076486768202145926),(1671,122608969900183),(1672,981886983952621719),(1673,8449545644995541016712),(1674,7859218307238809895077),(1675,2150185510287979534968359217184772),(1677,1319612968828518444),(1678,1035950524204638342),(1679,135802303979684),(1680,13490364549),(1681,1139534412930891924),(1682,756692158707171368),(1683,15905456176),(1684,14429905044),(1685,1035941177416278153),(1686,12282282134),(1687,2040021),(1688,860289795288826018),(1689,16980582646),(1690,1108007568553951415),(1691,436896998113927190),(1692,139104731644094),(1693,53332622778400),(1694,12147892357),(1695,136901949841576),(1696,2072825),(1697,59380137852945),(1698,7785431311700773118084),(1699,9187514494832574906515),(1700,13490184327),(1701,10671497351),(1702,14429520007),(1703,436896998315450399),(1704,26391030702085),(1705,14429888659),(1706,60480387915849),(1707,118207433212039),(1708,1212551),(1709,262463237855265752723526688774),(1711,8412674663849934520452),(1712,73752887527039391577047172),(1713,1139514620848177180),(1714,436900845800628241),(1715,959370086871089300),(1716,32989308690452),(1717,1035941177416278183),(1718,423386197420032007),(1719,9003074085041173471396),(1720,82473305383045),(1721,86321730297989),(1722,1108003720128938134),(1724,74357461319990176701268134),(1725,59380138057776),(1726,1031444175731146949),(1727,16980541597),(1729,619044377103847979339926355990),(1730,68726389776452),(1731,134154848739524),(1732,860235361274994719),(1733,137455665397950),(1734,1099004217455689929),(1735,1153043563149664431),(1736,9224371949235441213587),(1737,74357719556396108056346774),(1738,1031441426750709908),(1739,16711950558),(1740,134154714497157),(1741,136903493566597),(1742,51683154124822),(1743,9002898420463094104198),(1744,1153052361591603359),(1745,3099179116718851145732),(1746,1153043562142883990),(1747,1843415),(1748,139102651064468),(1749,53332622434321),(1750,1044962122311262409),(1752,14430150815),(1753,65894021045722573658275973),(1754,2150175605558407359385858518384669),(1755,91816133935174),(1756,1008923424519667808),(1757,1153052361591742654),(1758,140752589611216),(1759,125908377215124),(1760,127005875314838),(1761,1040449725517054102),(1763,16980476061),(1764,1212439),(1765,7181320242),(1766,110512261218452),(1767,1139548160517644476),(1768,139102516822164),(1769,13490266262),(1770,103364630331525),(1771,1108003719927685270),(1772,14295474326),(1774,11342610565),(1775,1108007568553951367),(1776,130307430326444),(1777,486445391383273513),(1778,11342626951),(1779,86321730224261),(1780,14295793685),(1781,959374476796403762),(1782,81917643235378),(1783,69823915583345586158747810),(1784,8264789916149677891593),(1785,1139528917520589001),(1786,139103321890992),(1788,13490110599),(1789,562979093835128852),(1790,117108525678728),(1792,16980386014),(1793,1153060607928934588),(1794,549493036112338997),(1795,125908377215157),(1796,562980193548083220),(1797,99515802632276),(1798,139104060448981),(1799,1040432130780577942),(1800,117110136520868),(1801,16980287645),(1802,140751515803838),(1803,15101313232),(1804,1153060607123661005),(1805,936859236700815493),(1806,140754200477877),(1807,1108007568822427783),(1808,118209782136967),(1809,125908377288905),(1810,454896551404675113),(1811,122602056712224),(1812,8228180212511533465736),(1813,136904701649097),(1814,13221560453),(1815,118210252169382),(1816,454892702778236933),(1817,122060220833975),(1818,15053020599039514230850),(1819,563006585048571945),(1820,144296839433669864773165352837227412168722),(1822,423386197419933718),(1823,981901280825409620),(1824,139102919499972),(1825,633901773822821833528099201144),(1826,1031427681311695017),(1827,1040435979809603750),(1828,47834460635158),(1829,1071984270166999238),(1830,589329584920792348176835461254),(1831,140754468643004),(1832,77380587615854479623569575),(1833,15089819494550180372486),(1834,32038858784289677948207133),(1835,3800452665381587591199),(1836,423386197889835030),(1837,17614339905927684190041041413173665798),(1838,116011228913830),(1839,93547249921231250682651869441436558726696766229594118),(1840,792726454291046533),(1841,60452489550662669649240095),(1842,436900845800644625),(1843,73752924623204367514050724),(1844,73752924623204365970473093),(1845,17614238560735380151456110419145769004),(1847,423386198426705951),(1848,454916893846347846),(1849,119989097627488584571437060),(1850,9002857884217955950761),(1851,1130537661184376980),(1852,17181425725),(1853,1108003719927611575),(1854,454917444139032612),(1855,15101051068),(1857,17181712591),(1858,1031442526463664276),(1859,2040040),(1860,75566940622994009411387555),(1861,16980492471),(1862,77380586962747860722294825),(1863,9445872501801958482068),(1864,887268506998317097),(1866,454892702778163205),(1867,463901001544704022),(1868,1153060606586691772),(1869,103913848479794),(1870,33539064520742),(1871,495452590436966473),(1872,495452590638293065),(1873,604179119931819685171450945606),(1874,65894242622850078675615876),(1875,954862087519248519),(1876,262472306053458110236139733022),(1877,9445872501801958481941),(1878,47832447107091),(1879,1648378493358686247),(1883,5111771404078734273024585582575749),(1884,1044962120431952038),(1885,436900845800644637),(1886,436896997509955615),(1888,8264965586775809491040),(1889,1008893737839919200),(1890,5369094183),(1891,463904850171043881),(1892,140752589545673),(1893,9335016384873431220296),(1894,563005484463202345),(1895,84023517582450822507380754),(1896,122060220211335),(1897,1040455223679312073),(1899,53332622811168),(1900,147019596829555599771721415410340885545004),(1901,1116979029250982008),(1902,252559716987521837668862312452),(1903,262463237744553761983627837444),(1904,463924642588180487),(1906,8412679160296561352741),(1907,792726454291169425),(1908,792726454156722215),(1909,9298059812248247607377),(1911,60479649685552),(1913,1008926177124515936),(1916,454892702778335252),(1917,1153060608801603774),(1918,122060220301447),(1919,118211661512887),(1920,2028404386586195586886435954900998),(1923,8560329705974398263431),(1925,119687567288493311217205314),(1929,14295834757),(1930,563005485335879753),(1932,140752589496465),(1934,14295302277),(1935,563006585048834121),(1938,454892702644117512),(1940,9076870068535266394247),(1941,3800466168484962107431),(1946,20605184110270243280093878656468090908),(1947,14295400517),(1948,1035941177416278159),(1949,9003074083391570214949),(1950,68723436593188),(1951,17613609726801645310645872814238875652),(1953,68726724976693),(1954,20771378196846996932004104412875571244),(1955,16980418748),(1956,7382630445),(1960,8389509197),(1961,2535573579304956571691883778392108),(1962,14610384314611207356482),(1963,40135328849937),(1964,117107921592453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5c456877705ed 0x51c63585fd186e 0x23c68942f781da 0x13fc17b87d78872) (w 0xbde0768c6b0bfa 0x218c5a28f130a29 0x99c14f8917114a 0x3b417b81d703b6)) (q (w 0x22b217bc14718d6 0x16fc15185371682 0x1f5c4b785130a0a 0x1d042fe8ed709fe) (w 0xa8e44380ed0006 0x14563bb8e131855 0x23c7898d0302e5 0x211a2dfc88b168a))) (q (q (w 0x47446a82bf013e 0x36fc24f81ab034e 0x5042df8125077e 0x146430b409f8dfe) (w 0x10e43eb851f1c82 0xa8a0a0c88b10b6 0x31ac07682f70a2a 0x30342b642a3828e)) (q (w 0xafe0b581371382 0x68413a820f0ff1 0x4a408d88470482 0x21a40448309057e) (w 0x1f5c46a86ff0a26 0x13fc3eb892f09fe 0x51c63580ed0bfa 0xa0c3da41a18546)))) (q (q (q (w 0x2544e042bf8326 0x2cac0d5892f10d2 0x50409283bf1b7e 0x68415f809f03b2) (w 0x3b463581470546 0x7bc773885e813f 0x5c006801303da 0x51e2578af88283)) (q (w 0x39ca0d0c38101d9 0x1143c642a3827a 0x395458c810511ae 0xa8c1b0835f059a) (w 0x170c2e385af1e16 0x2394672830f0b92 0x325a15fc35311da 0xdf428682bf0eee))) (q (q (w 0x3b404f85c9110e 0x27c2e480ed0632 0x12140118430857f 0x3abc1b042f78912) (w 0x20f417b856908aa 0x3c2c3f588051086 0xdf628685c30b8e 0xe062e485af0749)) (q (w 0xe0441e868106f9 0x221c00187410a1a 0xc3c30a85c30b8e 0xc6415f809f01da) (w 0x68404f85c901da 0x3b445083528343 0x1fca04fc09f0b92 0x108c785878d0546))))) (q (q (q (q (w 0x115447784850852 0x1e2c29c8196857f 0x2492039c0730f3a 0x1ca0cbc44d0ad2) (w 0x23bc24284890046 0x2c62039c88708aa 0x1b9c32e4319820a 0x278c1778d2686fb)) (q (w 0x310c04f87771482 0x36fa04fc0ed0342 0xc3c3f640ed824a 0xe06007841a8343) (w 0x25521d2c7d5019d 0x1e0c06783a51d06 0x4a415c40cf819e 0xe9629e8ad08573))) (q (q (w 0x33a28ac7830fa9 0x145404f88e106a6 0x14566248bb6819f 0x27e04f8777020d) (w 0x18fc3b785c11cdd 0x3a0c4ee41078d56 0x27e0678777013e 0x33e58f835b0c8d)) (q (w 0x368a2dfcd170ae1 0x356c605479d81d2 0x13cc35c47b59df2 0x1f5e0ad8b8c8fab) (w 0x31823f6cb011345 0x1b7453647f38a1a 0x7f473e483d9192 0x25566b5836a924b)))) (q (q (q (w 0x15ea4d1c0850531 0x1b7446449c18a76 0x27ae0ad89ea93bb 0x190a568c4f503a5) (w 0x15ea580c6830d02 0x14bc2c24b2b8db6 0x1a0c34086409683 0x30ae406874a981b)) (q (w 0x368a621c2251e7d 0x1e3440b8f550b4a 0xae42aa4c49910e 0x17ac23b42b98aae) (w 0x1afa635c57f0b02 0x1b945c34c978d22 0x178452c4ce58dbe 0x2df61708b7c94b3))) (q (q (w 0x340e25484af0a4d 0x235e244844f11ad 0x1bca689cddf08ed 0x246a68bc1f103e6) (w 0x1bd268cc9190006 0x175c19646f58daa 0x27c001884c865b 0x35ae00188d89abb)) (q (w 0x2e4a6bbc4251935 0x330a5c9c44d0d56 0x330e308865d03de 0x38fa6c0c71b1cf5) (w 0x19726d7ccc90006 0x371638b857b0dda 0x1e0c6edc5db0c05 0x2cae36a8b2a9bef)))))) (q (q (q (q (q (w 0x30ba6ffc2ff04e9 0x19bc31746df8dbe 0x11c47254c2f8872 0x1a447804e3b8d66) (w 0xc5104e3f8d32 0x22c48b4e419236 0x35f42aa4e6d90c6 0x30ce1cf8c329ce7)) (q (w 0x24c2566c4d11599 0x2c5a73dc9330006 0x142c6164e818a22 0x3a4e1d08c0e985b) (w 0x1c9c36b86dd16e1 0x2dc6743870f0ef6 0x3ac639987311019 0x1dec3928b7d049d))) (q (q (w 0x2dc44be8bd312f6 0x56c4bb822302ae 0x2f041274725907a 0x1dec5368a0b175e) (w 0xd9c0ab8b710e1e 0x1c963928965107a 0x1c9451b86dd1711 0x30c435e47258ef6)) (q (w 0x2c7c61a8570907b 0x2ebe3cf8404946f 0x2f06361851110dd 0x30d6001809f12f1) (w 0x40c3768f3b0675 0x1d2c3478dbf1b1a 0x19ca6c6c4390e06 0x9d413c8a23113e)))) (q (q (q (w 0x7bc0f986589d67 0x3ad646e871708d6 0x3afe2f485e303bd 0x3b5648d809f1a31) (w 0x2e760f981ef1739 0x3b8e29d86ff1a2d 0xbda25ec4bf0979 0x3b8a773c6910d76)) (q (w 0x1cf47444eed8e6e 0x18cc6be843f1d13 0x11ac5ce4ef18d1e 0x7b40f88e10973b) (w 0x3bde3898eec9deb 0x3c0e2f185e9096d 0xc3c08481110c69 0x13d427d8d928c6b))) (q (q (w 0x24ac25b4d938e26 0x74a781cf030e26 0x42407d4d939b26 0x231628788c481f7) (w 0xf2c6c9c5eb1b25 0x16a479a4f039e06 0xce41bc82a50b56 0xc3c47688cf1632)) (q (w 0xefc680885e9e0b 0x16a42a788f5118a 0x40c009800d002e 0x3c14087887f108e) (w 0x344288a751e06 0x23164508013002e 0x20dc03282fb04dd 0x29ec6e6816d10be))))) (q (q (q (q (w 0x5c7828103118a 0x23160068a750026 0x13d4060860108ed 0x4c2ee81d30afa) (w 0x17ac06046018522 0xa4400981cb039e 0x180446288e08183 0x214445086370796)) (q (w 0x3453a8013002e 0x143c7958488918b 0x180420088e105de 0x346e988470c6e) (w 0x5cc03280170026 0x238428784888c03 0x15f422684771626 0x18dc0cf8601038a))) (q (q (w 0x4d40098dd3108e 0x19400680170a92 0xfa4060413582e6 0x29d44508851026a) (w 0x3400b801310be 0x29d4461816f0656 0xc240a040c1801a 0x2a7c46180c1018a)) (q (w 0x732060c8c51d8e 0x11dc25784f5031e 0xa5c00980170aee 0x17942f584b6826b) (w 0x4d42488a8c838b 0x33b40e2857d0afe 0x40c19b83a111ea 0x37640b781730036)))) (q (q (q (w 0x7b4009800d002e 0x18dc187853b03e6 0x17746b288e0838b 0x2242be885f0b82) (w 0x211c635801b026a 0x230c6e98dd902e6 0x14ec0e288410556 0x4c00b800d0c6e)) (q (w 0x214453a80c1109a 0x2284009800d002e 0x4d66fd801a8183 0x5c0b78dd90206) (w 0x23d41878013001a 0x29a409a41c5813e 0x4c00680170206 0x1b2429c8ade826b))) (q (q (w 0x211c22a8bb70ae2 0x8b411888c3161e 0xd7c1b0813511de 0x3400b809f11ea) (w 0xc3c47688cf0026 0x3040e281370a92 0x15de1168ae6839b 0x30606081cd1ad5)) (q (w 0x1940448b7910bd 0x736009800d002e 0x23522eecd2f1099 0x230c58f84551b9a) (w 0x23d41168107026a 0x278404f83610796 0xd5446e81670286 0x3442681ad061e))))))) (q (q (q (q (q (q (w 0x230a083c013002e 0x3a1442082ab161e 0x4c006801711aa 0x176c73288e08bcb) (w 0x156c2268b2b0b82 0x734288841f0912 0x22442f80650a76 0x5d4009800d002e)) (q (w 0x239438185588bd7 0x5c2f588370556 0x179429d8013001a 0x1c4c77688f5026a) (w 0x344268107061e 0x374a083c013002e 0x3b1c1af88c3026e 0x1792462c30f0c03))) (q (q (w 0x3bb447a85e5826a 0x34426830f0e26 0x34ea546c013002e 0xd8476381b70362) (w 0x4d42f58837045a 0x3bb43be88f511c2 0x41c546830f0e26 0x4c00b800d109a)) (q (w 0x30dc40686bc826b 0x15b44e9863f0a6e 0x238446185c91cde 0xf3c47a877d045a) (w 0x278404f8361079a 0x41c09a88dd0286 0x30418788cf109a 0x4d60098017001a)))) (q (q (q (w 0x1df447a85a911c1 0x23822f5c1350eee 0x1a8447a85a91bb6 0x18dc14883cb0e26) (w 0x3409a800310a2 0x18042f58013002e 0x163470245eb861e 0x10842cb863d1522)) (q (w 0x1940e68489084e 0x7b40a082750a22 0x2a7c09a88ed03de 0xc3c1af813f0272) (w 0x211c76388c30182 0x4c00b800d0bd6 0x109e3bb8a8e839b 0x3bbc2e086ab0e26))) (q (q (w 0x16366fb88e11cca 0x23d40df87491c7d 0xbbc184885f0b1a 0x230c09c813f039a) (w 0xc3c4678ec706be 0x4d400188510182 0x5c00685eb108e 0x369c47040c18026)) (q (w 0xc42885a9039b 0x340098017026a 0x23d43bb86a08b1b 0x3041e587130b1a) (w 0x5c09a800310a2 0x18dc1488013001a 0x5c2f2884c8183 0x4d61878013001a))))) (q (q (q (q (w 0x12da2c6c3cb1189 0x180c2ef85d716c2 0x3040bb45e58efa 0x23642d488f48183) (w 0x30446385eb9c22 0x21440e681f103da 0x231c70888d90006 0x340f881ed0182)) (q (w 0x1cd20e6c013002e 0x180646383b90e02 0x230a060c0c1039a 0x16a446c41cd9ba6) (w 0x231c30085ea8c7b 0x4d22f5c1ed03e2 0x4dc0e241358b52 0xc22d884d0ae2))) (q (q (w 0x3400b813511ba 0x73209ac0c10026 0x172c26e818114ea 0x30409a84e30b8e) (w 0x340bb85eb11aa 0x1c4c2c686a0826b 0x23d46ae877710a2 0x18dc14885eb026a)) (q (w 0x4c00b817711aa 0x1ab40c04135801a 0xbbc35686c2839b 0x16360f781ed04ea) (w 0x1942c681cd106d 0x4c00680170912 0x30409a84510a02 0x179446a413582ee)))) (q (q (q (w 0x13920e6c13511c2 0x228409b83e90bc2 0x384442c8107038a 0x376c46e8003109a) (w 0x7b40f881770efa 0x34228813511c2 0x4c06081cd002e 0x41e3be8dbc8183)) (q (w 0x1a9c0f981ed1621 0x317431941358c5a 0x23b446785be838b 0x139604f8d6a839b) (w 0x23d22c6c0c110a9 0x2134214809f18ca 0x15b44e181cd0d9a 0x736009800d002e))) (q (q (w 0x7cc0f6828b0269 0x122c5a68330826b 0x4d4331883700de 0x205c4098bfb1092) (w 0x14dc2b8844f0b5a 0x1d044e9856d11d2 0x23b446781f303da 0xc42687030a1a)) (q (w 0x23940098017001a 0x357447a41cd839a 0x4c0068017039a 0x304467a8858839b) (w 0x3400b8841106e 0x294446b44298026 0x99c0a08859019a 0x1a4436282ef0852)))))) (q (q (q (q (q (w 0x213447688cf1082 0x4c00b800d0006 0x2c6418788f28283 0x3a8c42c8567082a) (w 0x50430a8703018e 0x167443f83c114d2 0x213469d85b10b5a 0x4f427288f50006)) (q (w 0x7c400b81cd028a 0x5dc2868013001a 0x29a414f801a8283 0x34ec660855910b2) (w 0x2144426853b02ee 0x4c00b800d0282 0x344268703039b 0x21fa14fc013002e))) (q (q (w 0x16a42d588f51076 0x2a7a14fc29f0783 0x2154729863f1e0a 0x1aac26f865d0946) (w 0x7bc009800d002e 0x113447688cf03e6 0x1af43478dc68853 0x1b5438088590852)) (q (w 0x21fc02383bf13ee 0x16ac2cd8c1711ea 0x10942d48acf0b4e 0x3400b829f1082) (w 0x10a628681770026 0x19ec066825305f9 0x137c3f28e4d0912 0x28cc3ec88e909aa)))) (q (q (q (w 0xb2c3558f431862 0x1a4436286bd1962 0x23d442c85ad0b3a 0x7cc0f786ff0e0e) (w 0x143423d88ed119e 0x4c00680171082 0x34ec214884d039a 0x5c006871d053e)) (q (w 0x16a42ee40cd8026 0x23c43868d3311ea 0x5c0a08851019a 0x1faa066c013001a) (w 0x1ac442181418b5a 0x5dc47688cf057e 0xb2c06684e30b12 0x1a4428686c50d7a))) (q (q (w 0x3d0c5cf88c682ef 0x121420f84231466 0x14ec389857b089a 0x138c165817710a2) (w 0x162436286bd1962 0x3400b88410d22 0x143447688cf0026 0x5de47a80cd0b82)) (q (w 0x3d0c4638ceb06a1 0xe5c2d885ad1466 0x7b400981f10e96 0x15ea0e6c8ed119e) (w 0x18cc20f8485089a 0x17040f981ed0d1e 0x34428853b0e06 0x73214fc013002e))))) (q (q (q (q (w 0x143414f874b12b2 0x14ec68b872f019a 0x4c00b800d10a2 0x73647a81770e06) (w 0x13542718d7d0389 0x71638181f303da 0x7342e28db11141 0x14ec68b873d038a)) (q (w 0x5c00688510e26 0x3340bb87030026 0xb2c35e41c58a1a 0x14340e2829f0d8a) (w 0x344288713019a 0x7160bb8013002e 0x11ec0098ad108e9 0x172445085610b82))) (q (q (w 0x1a3c6be8632839b 0x1af214fc6bd0d66 0x197427d86ab1de2 0x7bc0f681cd03a6) (w 0x1c0c2e0850d03e6 0x3a220e6c5c91142 0xa7a15fc4af0952 0x1c0c0f981ed0d56)) (q (w 0x14e459187c2853f 0x12242b7806f00d6 0xafc14f865d089a 0x198c41b81cd026e) (w 0x3400b80c111d2 0x233c0f981ef0026 0x1c0c09a850d11da 0x172445083e902ee)))) (q (q (q (w 0x163209ac1c5019a 0x3400b81350e22 0x5c2c641358026 0x23720bbc013001a) (w 0x4d609a8ef709ca 0x205c40780c108c5 0x34c24580470b4e 0x1094001859b159e)) (q (w 0x4c00680171082 0x33428688ed119e 0x2362066c13511b2 0x33606681350782) (w 0x34e3b986490b09 0x31ea09ac6651d0d 0x23542c68b9d09ee 0x346ae8851019a))) (q (q (w 0x21620e2c013002e 0x214c1cb8b471632 0x40c309871b0eaa 0x1ce46d489531dc6) (w 0x37cc37f81c5096e 0x33446a82910516 0x346ae88510e82 0x117a0e2c013002e)) (q (w 0x1ddc74741cd998a 0x43c1cb887f0523 0x7f467a8a990206 0x210453388530c02) (w 0x11ac3348661106e 0x236406088e91d6a 0x7bc6ae8851038a 0x5c00680cd11aa)))))))) (q (q (q (q (q (q (q (w 0x107c46541c58026 0x20dc7668915109a 0xa2c06088e914c2 0x5c009800d052e) (w 0x35ac75a43518d22 0xf060f6866119ae 0x21641d0835110fd 0x23d40f683970692)) (q (w 0xf044208103038a 0x33446a80c111d2 0xd46009800d002e 0x108e4638e110c79) (w 0xf044208351181e 0x3044748a61106e 0xa5c0f681f10516 0x5c00680cd11aa))) (q (q (w 0xd460e288f50026 0x239406083c111d1 0x108a1e0c0cd11aa 0x23a4530883711fa) (w 0x7c400b828b0182 0xa5c0f68013001a 0x23d41a883c10d22 0x33606688d5038a)) (q (w 0x11d20e2c6911229 0xafc14f41f18c0a 0x1af434888e50e06 0x7bc2748d788517) (w 0x1aac145429783e6 0x13fc14b84750cba 0x30447487111396 0x23840f981ef0bca)))) (q (q (q (w 0x357447a8561019a 0x35ac0098017001a 0x7bc6d3885083df 0x23840098017001a) (w 0x298c30f40cd819a 0x29ac3a541ef8d9a 0x15ea0f9c68f18e6 0x17b42c2428b8e1a)) (q (w 0x10143f7840a852f 0xafe3bd8c1a853f 0x217a145c5db0515 0x14342898bd70786) (w 0x106420b84b309fe 0xd4606684a7095a 0x3a3c1e0c10311f9 0x1a3c41b86fd1082))) (q (q (w 0x371c049885913ee 0x1cdc3bb8a3f077e 0x16a42d5884f0c2e 0x129c25685db1de6) (w 0x185a1e1c0cd0966 0x17f40eb855714d2 0x17b445585c1082e 0x12b42ed8ef306a2)) (q (w 0x213406684b3094e 0x106c20c857b0786 0x10121a8c713019a 0xf0e3b7840917c6) (w 0x6c1d08af71b19 0x21346ca810314d2 0x1a446f488fc8847 0xc42684231082))))) (q (q (q (q (w 0xd44664841b082e 0x33425984a7095a 0x12b41a88dae8847 0x10a606684b3094e) (w 0x33246ae8423109d 0x12cc25384ad06a2 0x12b42598bd7019a 0x1552211c0cd094e)) (q (w 0x80c1ec445f8e06 0x30c21ecc393073e 0x1af410187310b72 0x1a446468f4302f2) (w 0x1df450e44b78742 0x19a425b885489cb 0x125424b801b09fe 0x1bfc427808f1196))) (q (q (w 0x103422f88410aaa 0x2f5c20d8419082e 0x33425384ad0966 0x10362148423106e) (w 0x1c1c2d88ceb0ab9 0x106c20b8b548847 0xc426840d10b2 0x129c25683511992)) (q (w 0x2b2a206c0cd0966 0x10944e486250666 0x10a61568ba68667 0x8de22786c1046d) (w 0x210400d83a102f1 0x15542ab8703024a 0x2d5442c8d5d109e 0x3324001884d0836)))) (q (q (q (w 0x12cc25384ad06a2 0x213222fc0cd082e 0xd4466480030aae 0x105c25984a7095a) (w 0x2d5442c8ded019a 0x213422f86cb0e8e 0x33246ae884f0006 0x12b4253841b06a2)) (q (w 0xd4606684b3082e 0x183a22fc6c90add 0x1d2a259c4931056 0x4a42ad43a38746) (w 0x2e3402e8b88896f 0x11c663458d863a 0x14345678c171842 0x16fe21285a70b36))) (q (q (w 0x17760a6815710a1 0x21422f2c12b1acd 0x21422f5c07f00ee 0x2302302c0790106) (w 0x1562309c00513da 0x113c40946258df2 0x39427780da8c7b 0x1b06181879e8d43)) (q (w 0x10b239ac2ad1021 0xc8c14d47c3900a 0x38a42be47e5927a 0x20ae5d08cf69023) (w 0x210638b84711675 0x310a423c61112b5 0xadc01b48558736 0x217e4d2835e806f)))))) (q (q (q (q (q (w 0x19412b8a5b02d9 0x12ee25d843090ff 0x12da33ec5030cf9 0x3e420c443b8876) (w 0x2f844cf40398072 0x160207cc5f31a82 0x119400744b7829e 0x10fc2ab48a19436)) (q (w 0x148428d81de9157 0x233e2548db2918b 0x246246ac2eb0185 0x1c243bc8b2d0006) (w 0x2cd43b548d79236 0x365c2ed88d691cb 0x5640a7885891af 0x23b634886bc91d3))) (q (q (w 0x24a2478cb0f122d 0x2c2c59e48f39a82 0x235e46b891c92b3 0x256e0b2815f10b1) (w 0x2462476c6ab11d9 0x103408d89a58b52 0x5cc5ba816f00f6 0x2eec201440d922e)) (q (w 0x34bc4d249ed8ed6 0x249c46b892711e6 0xc5618a8c4291af 0x1b12303ce150c0d) (w 0x1b041f649f785f2 0x41c48e43ed8f6e 0x1ede2268c40820f 0x23a250dc7031ce5)))) (q (q (q (w 0x387c23b4a1d9e26 0x2d4442c4a3f9a16 0x58c38d858494a3 0x13ee27d88d494b7) (w 0x34d246acdf71da9 0x3c744744a618e36 0x299e389858094c7 0x2562535cc891a11)) (q (w 0x1c4c59049598e26 0x1bbc0804a8d8eee 0x2bde2d5888295bf 0x2562588cdf71239) (w 0x309c75f49598eee 0x231c3bb8737151a 0xd9c2c24b139daa 0x1ec24a43678de2))) (q (q (w 0x2c8e0428d449643 0x1b6c3748b13015d 0x112c4748810815f 0x77c45080af0242) (w 0x2c8c29d85411626 0xefc4638ed50a86 0x4846838494815f 0x1d5461c84cd0992)) (q (w 0x1ba458983bf015e 0x3b542a18b230db6 0x14ec48c8af7118e 0x2be76a8b111daa) (w 0x3b540578c5303bd 0x112e6858ed4815f 0x11ac3898ebf19f9 0x1ce42578ed50896))))) (q (q (q (q (w 0x1a943a940af815e 0x2b8c2a3844b877a 0x24844fa86ab0e26 0x247c463844d08d6) (w 0x19d22a0ced51626 0x13242498495011e 0x16ac1788e990ea6 0x37cc48c8b130a82)) (q (w 0x235448e8ed5015e 0x34e2178c74111e6 0x1a942a380e181c2 0x1c5c5d187530d1e) (w 0x2bc76a88c705e2 0x11c23140af8eee 0x29a178c4850916 0x288458740a78576))) (q (q (w 0x5d44748e4088c7 0x150603c800902e6 0x150476a85b11251 0x5e450d891e8a83) (w 0x177c2b686c90a5e 0xe5c30185c10bae 0x5cc09b877d03f2 0xc494891d1232)) (q (w 0x353448d8ed50a82 0x370a2a0c079118e 0x57c1b846a588e6 0x22821b8c71b064a) (w 0x12dc58381010b2a 0x155c21988c7143a 0x14ec2ac86dd0daa 0x11b40ac8a66896f)))) (q (q (q (w 0x2fc2408c9170a76 0x5a47ac48f38252 0x46c25b416991d2 0x245c408808510b2) (w 0x218c2e08e64896f 0x204625b80771da2 0x143c0ec8e270afd 0x1fc47988630daa)) (q (w 0x14ec25b881114a2 0x12dc6d3891c896f 0x5a42a48561140a 0x5ca25bca6302d3) (w 0x16620b4c4b702d2 0x11da07bc55501ee 0xf84524824315a2 0x1e7c20044b79412))) (q (q (w 0x166639e8cfc8a1f 0x204638184451629 0x1db453282e9151d 0x140464748e98e6e) (w 0x281617380c28a03 0x233e0058121119d 0x10943488aa11391 0x1dcc375836c943b)) (q (w 0x534426436d8e2a 0xabc698484d82ae 0x1244695438b8716 0x26b2248cdd70b02) (w 0x26e2524c5370a72 0x19ea1edc8bb07b6 0x13c467049b98c22 0x2b6c20b4a5188ea))))))) (q (q (q (q (q (q (w 0x86c1a84a638c62 0x632531c70514c6 0x85c733418d8bda 0x1d3c5624a658e0a) (w 0x2ec2533c7050ff2 0xc4814aa182ae 0x35f43154ac59202 0x264c582888e95a3)) (q (w 0x222a56dc9771236 0x2bde4b28975160a 0x2c46125805f1a59 0x249c4dd8b051135) (w 0x1c0c56849279306 0x2c16001899095a3 0x92c6964b139306 0x46c09484ac966b))) (q (q (w 0x11c0228ae8895b 0x247c6328928808b 0xd34190835095d3 0x2cee1a487050436) (w 0x39aa5a3c0cd0a8d 0x2d3676b85fd0b3a 0x9961af826506c1 0x329a0e8c18503a1)) (q (w 0x56c2ee4b9d8eee 0x2e862eb8e008bbb 0x2aca01cc1ed0071 0xed473a428d851a) (w 0xcb639e832c9567 0x299a07cc6f901f1 0x381c12643df87be 0x17e638385f8849b)))) (q (q (q (w 0x3882533c7191985 0x3341424ba782ae 0x18960958624850b 0x4ea5d8c41117f5) (w 0x1c0c15c413b8822 0x104644386348573 0x30a31ac2531d01 0x37607280dd05ba)) (q (w 0xd42473c7f911cd 0x20943694bbb801e 0x360442948259b96 0x25ea20cc4190836) (w 0x321412e48538006 0x2fee0938ddc97c7 0x18c6330843d0c61 0x306e0a7815910ad))) (q (q (w 0x30de1bd837906bd 0x2f5a62ec1270691 0x25f228dc51b0a42 0x17f25ebc003013e) (w 0x144c0ec8c6b8b92 0xc0e181840098e7 0x15745a3829b139a 0x1bc418f81ab042e)) (q (w 0x1d5c1338c110692 0x1d5e3838131076e 0x3046487809f1201 0x191e16682d50c8d) (w 0x321624484bb090d 0xcda644c5e7030d 0x2eae187835f1756 0x365a517ca2f0e4d))))) (q (q (q (q (w 0x11544ea4c8d8bb6 0x19c43b889751326 0x26c437c89850dee 0x12440b949d58cce) (w 0x199c36d86d513aa 0x32343ca899293ab 0x25d44d889d5026e 0x1be44c286710cce)) (q (w 0x2caa333c90f16ba 0x14c44e447959a26 0x65e0cb856e93ab 0x2612333c66717c1) (w 0x270c4c940f981f2 0x26142e08137191a 0x3e607c85490c06 0x28bc4648a291281))) (q (q (w 0x2f8435486dd0e12 0x3e40b781030cce 0x274207cc5f313e6 0xe142c84667845a) (w 0x1aa6528865a8b23 0x27ce0938119109d 0x534517c3251191 0x2e462d58b90991b)) (q (w 0xb12653c1fb0f2d 0x1ee40ba42c596d2 0x2ffc5ad89f89987 0x32a42b088f5035a) (w 0xc4c28d5902de 0x23cc3788b5a97ff 0x2ffc45f83eb11e7 0xc654898502ea)))) (q (q (q (w 0x10c02243eb82de 0x2a646ad8a288087 0x1fc03b884e808b 0x5640a7884e97ff) (w 0x18943788d5e9953 0xfac4c9462596ee 0x5bc0ba88f31952 0x23ca1f5c7070256)) (q (w 0x1b5c6734cc58e0e 0x2f0e36d8bc2998f 0xc4c98d531985 0x5ca661c3eb130a) (w 0x49c08c8ca90f72 0x261400189931986 0x5646fc411987d6 0x29de18e8a769987))) (q (q (w 0xc4c987d71281 0x6323ebc3eb130a 0x2cec06385850752 0x27cc19085430f32) (w 0x2c5c43c807717fe 0x11343b88c410e0a 0x243c0328abf182e 0xc4c987130232)) (q (w 0x143423d83eb130a 0x2e420c6c71d02e6 0x5644f98ca9177a 0xd7c18680031326) (w 0x4643eb818d026e 0x9720c6c3eb130a 0x27dc153869501de 0x169c519850d05f2)))))) (q (q (q (q (q (w 0xf3c1e685c50b96 0x1f5c4878961136e 0x6341f589850232 0x3443db848481df) (w 0x264c25c85070842 0x27cc0b542a78006 0x19403888790162 0x243c26e84d90912)) (q (w 0x22fc0aa81d30232 0x2614001899301de 0x267c0c683cb07d6 0x55458444218b82) (w 0x26140018993117e 0x166c2e944d987d6 0x5546c982a70842 0x25844db80ef117e))) (q (q (w 0xfac4c280031326 0x3be4cf818d0796 0x1dcc53282eb075d 0x11342c286e90dda) (w 0x122c244841f0ee2 0x48c0c384d901a2 0x74c28685ab113a 0x22fc64a81551b26)) (q (w 0xc4c9871311ea 0xf2c1f5898508f6 0x2bcc06340d1831a 0x75c5c8889d1922) (w 0x34473288791a76 0x23d40c683cb01de 0xfac4c2899f0232 0x330c6a9884e81a3)))) (q (q (q (w 0x261400189931a42 0x369c068897507d6 0xfac4c280031326 0x26ec50381ea81a3) (w 0x2614001899301a2 0xef415940d187d6 0x466092817481df 0x23a444185c11d75)) (q (w 0x245c3bb88c71afe 0x1c4c62688a5015e 0x1b3420f8ae8830f 0x28843fa88cb1b7e) (w 0x248c2d8859d1106 0x245c282850b1252 0x63600186c50a1a 0x147c0ef853d1c45))) (q (q (w 0x10e404584950a32 0x3a8c2d88a20854f 0x115448c850d0567 0xebe141892885d7) (w 0x24a21dec1691da9 0x371c44143eb91aa 0xfac48e868f0b56 0x35dc2df44219252)) (q (w 0x248c1f5891d0842 0x245c76a85611226 0x24621f5c929015e 0x24a476a83eb02d2) (w 0x10863ef8c1287d7 0xa0226ccc210ad5 0x2dca283c5c10bea 0x272c48e450b883e))))) (q (q (q (q (w 0x1b1427f8507031a 0x1a443a085611a32 0x16a4083450787d6 0x141c48d81691232) (w 0x1a4436284ff07d6 0x369c68c410787d6 0x16a448e45078a92 0x187a283c3eb0a0e)) (q (w 0x1a4448c86c71e6e 0x141c1f585b11442 0x88c5c188a48b7f 0x151c1ae81430d6a) (w 0x231c636891106be 0xde41bd809b0536 0xe5c06a81ab06ee 0x220c51085bf02f2))) (q (q (w 0x248449188c70b62 0x218c17c82f305de 0x5a448d810705f6 0x3561f585071232) (w 0x272c50085d71189 0x218c06a891d06f3 0x220a06ac10705f6 0x16a42d889191196)) (q (w 0x326c20f8379123a 0x41e1f580d50d22 0x126c6d380551a39 0x144448b82810926) (w 0x350c362891d09fe 0x107c083886305f6 0x235c38e86751936 0xfac34882530c2a)))) (q (q (q (w 0x190a02ac0d50c6e 0x32ca06ac6af0452 0x11042ab4107889e 0xdee36d879486f3) (w 0xfae35c8aaf0ee5 0x2162043c20d010d 0xc1413a44938496 0x20c0dd45078486)) (q (w 0x6ea283cdc10a0e 0x141e6e08507041a 0x196c35a8d0f0ee5 0x1bac37783230536) (w 0x231c28387f90592 0xb266e082430e32 0x19a45d680870375 0x90c4638dc10592))) (q (q (w 0xb2635a82ec810f 0x141e043805511ed 0x77a2dfc77d0659 0x17163818d7d1cce) (w 0x172e14d8aaf1545 0x346415cc4390571 0x247c04385d38cc2 0x173450f46438a0e)) (q (w 0x26b42b7856b00de 0x39c1c38a49090e 0x163c3078859083e 0x92c23a84a509aa) (w 0x248c7258655089a 0x184447b87191226 0x21c1aa8d190e06 0x163e48d89171daa))))))))) (q (q (q (q (q (q (q (q (w 0x163c32784f106d9 0x13c63218507123e 0x190c2788b1108e9 0x6ec517885888eb) (w 0x11d432e824b09e3 0x141c48f86110e32 0x171610c85c48b1f 0x183e463873d155e)) (q (w 0x14bc46f81371191 0x171453385cb0646 0x183c46387031236 0x11d432e82470b1e) (w 0x247c3088d190e32 0x14f42ae42478a0e 0x163c0948445048e 0x141c48f8d190e06))) (q (q (w 0x75c3968882848f 0x24747328d3b10c6 0x13ac27c85df114a 0x1dca2c7c5c10bde) (w 0x1c0c222858f1cee 0x92c12384ad09e2 0x1c6446384750cba 0x190c68c89170c22)) (q (w 0x2b42123c507123e 0x2bd439e81df0d46 0x1c64125864b10b2 0x34b435987030c22) (w 0x1c0c30888c70b96 0x1ad4283891f1a32 0xdd20efc1bb048e 0x77c378853f0926)))) (q (q (q (w 0x77e68c87190376 0x1bc4657864b1711 0x141c48f8d190c22 0x11142ad824703be) (w 0x346438181df0252 0x1dca0efc507123e 0x3afa123c5850ca2 0x1b7410c82471cd2)) (q (w 0x3bfc6968e0f0dd6 0x184438c88c71192 0x21c47b8055123e 0x124a043c1df02b6) (w 0x256c4648d2d064a 0x6aa043c1df010e 0xf8c04341df9442 0x3c4c0dd8dd8810f))) (q (q (w 0xbac09b89dc8377 0x220c0dd891713a6 0x24842d485b11232 0x158476a8929010e) (w 0x2982175c5c90377 0x11d61f183759dfe 0xbac48d81691349 0xb4411a42eb875e)) (q (w 0xbdc02a8ea117a6 0x3c2c24487d1100a 0xd5448989230bea 0x11ec5f684bd0006) (w 0x6ee0dd80871242 0x161402c84b7049d 0x1c6c77f836b07e2 0x21c0b183e103a6))))) (q (q (q (q (w 0x22940dd891b0bda 0x24a20ddc47b05d6 0x6ec48b80af081a 0x2be17588a502a6) (w 0x2fac15786b917a9 0xa0420284090bbe 0x1c541f1877d14ba 0x24741418087118e)) (q (w 0xfb45994087815e 0x1b4429a8ece815f 0x8ac035898e8377 0x244448987c70f1a) (w 0xa4131406b810e 0x16a449442358046 0xebe34c89f685d7 0x247c17586fd030d))) (q (q (w 0x247448c80551a32 0x1154358418791ee 0x204c402884905ee 0xfb62e385c31e16) (w 0x21d44248d051d39 0xaca206ca331026 0xfb42ce840d089e 0x248c36286bd0596)) (q (w 0x247c38185491226 0x21c488850d075e 0x1bc4608b848567 0x41c2e382f70086) (w 0x2d8c0ef43ed889e 0x184420f8633074e 0x740378bed182e 0x220c402806b05ee)))) (q (q (q (w 0x23042ce85b1102e 0xfb423d891f1246 0x21c48888f70a1a 0xb541b1406b9226) (w 0x203417982251dde 0x158c20a8569085e 0x170c785880505ee 0xacc34783ed00d6)) (q (w 0x24442a489131246 0x247c381808711ee 0x5a448d85ad0a1a 0x77e3768e2280d7) (w 0xbec362847f04b9 0x2c0c33342b38a26 0x218c73682a7089a 0x248411681df0566))) (q (q (w 0x1ac48b84390ba6 0x23dc488891f0e06 0x61c02a8169010e 0xef449488f7123a) (w 0x1940834055830e 0x113c2b8813702d6 0x2884587891700d7 0x24a402a85a90b62)) (q (w 0x24742e385611daa 0x14e45db8612820f 0x12220c3c2a30f2e 0x61c021c4570086) (w 0x117c0bc82f683bf 0x11340248bec854f 0xeec1d58137054e 0xfa41978373072e)))))) (q (q (q (q (q (w 0x34ec2e085c9114a 0x231c23189170a1a 0x16c4510888300aa 0x16b43ef88010b52) (w 0x24742ce89231226 0x41c2b08ed51252 0x83c1938abc8093 0x194c32c875910b2)) (q (w 0x18442a080930c5a 0x5e448f86630e06 0x15b4364852f03e6 0x220c48c8055118e) (w 0x1c442d485b11442 0x24444608797003a 0x128c02485f7010e 0x24a448e859d0b5a))) (q (q (w 0x41c49185611daa 0x2b7c35441f39226 0x1d6c29f8183047e 0x21641dd879f0756) (w 0x24c1f4832f06e6 0x246402a88c70a82 0x16a42d88a211106 0x158476a8929123a)) (q (w 0x50c45281370e22 0x1af2153c0871222 0x7cc3a4818d0ba2 0x11543cb801d054e) (w 0x24642268bed08ae 0x204c42484a30b52 0x41c489859d0b5a 0x230423d85fb1246)))) (q (q (q (w 0x24442b08ed51252 0x247402485f7010e 0x122401184b0831b 0x24440c68571090a) (w 0x16742d684a3010e 0x248c2b08ed51252 0x17ec2fb81071226 0x152024c91d0092)) (q (w 0x16a42d88a2111e2 0x158476a8929123a 0xd4c17540498092 0x247448c8055118e) (w 0x126024891b02d2 0x2b3c4e4844d1681 0x280474181b480ab 0x131c083c0490efa))) (q (q (w 0x246c00189190aae 0x8d41e68c4282d3 0xbec13083af1cb2 0x23040a180711752) (w 0x15042e088a511ee 0x245c43182811406 0x2164083851d0a42 0x248c0b4811b0252)) (q (w 0x17cc04389111226 0x12448d80031232 0x272c27f8ed51252 0x1260248da70092) (w 0x3ce2043c4af0b31 0x16ac447410789ea 0x293a0c6c98702d3 0xf420dac1a3030a))))) (q (q (q (q (w 0x36c265852509d6 0x36e058807701c6 0x2f8a071c8f313f1 0x3b246d741f3844a) (w 0xa065b082359742 0x3a0c2648ba11991 0x8d4153ce0d0c12 0x8d42528eca846b)) (q (w 0x280211ac98708f6 0x1d3c02442b38bae 0xcbe44f804885d7 0x33221b9c3b90091) (w 0x1db21d3c5d70bbe 0x26121dcc7110e7a 0x1f8c2c843bd8b56 0x27c4294385870a))) (q (q (w 0xc9e1938b8687a3 0x22ec18383e503a1 0xfb62f48c4687cb 0x10362428b6f0d85) (w 0x1a92231c11b06a1 0xc5c18a447f82b2 0xc5e18e8e10862b 0xd42249c3e31a7d)) (q (w 0x12de6a484b18296 0x13c64c980031309 0x94227ac5e3010d 0x1b6424c425185c2) (w 0x178c2a28a3885c3 0xb3454944998e7a 0x141e1b0835f186e 0x15063a48e910aad)))) (q (q (q (w 0xd421bec37d0ee5 0x15160f2846b1642 0x277c1b082cd148d 0x1ec1a8455b861e) (w 0x24aa2c7cb9902da 0xd422c8c7130bc6 0x127c25845999ab2 0x8461a4821102de)) (q (w 0xa6c5a38aaf0729 0xec604783b0872b 0x23422e2c32506a1 0xd4419281e50a86) (w 0x56c6618dd316ea 0xdbe2e2836e8a87 0x13e60e784f90395 0xd42194c3130651))) (q (q (w 0xd420afc16502be 0xc44645c5829a 0x1441b545d1911e 0xc4be45d380a6) (w 0xaf43d645fb9316 0x183e29c845c857b 0x2c52309cccf0091 0x16c444646438e06)) (q (w 0x25e2328c5a90c9f 0x2f5c4c546a38006 0x1c6661a89868d53 0x97a1e8c3d11311) (w 0x10f4259472d83ee 0x267a259c61108d6 0x175c1dc474f81f2 0xd441928a448773))))))) (q (q (q (q (q (q (w 0xd423acc0cd12ae 0x1e3a3adccd5023a 0x2104065478f8ef6 0x23f408185408197) (w 0x1e5629086088a83 0x23f2170c2e115d5 0x2ce402447998d22 0x1dfc4a088f90f32)) (q (w 0x233c065477f926e 0x2cdc20c8b570db6 0x5bc6ac814f0f0a 0x1dfc0818b39193a) (w 0xc49980cd164a 0x2502065cb770f1e 0x32c49a85a90f02 0x24c2065c0031266))) (q (q (w 0x32e5b880cb1a5e 0x16ea20cc0711e49 0x1fc1a845bb9946 0x3be1f180ee8eff) (w 0x1dfa057c77b015d 0x5bc0ba8d59029a 0x15423d6c1250f33 0xd423dbc9250d9a)) (q (w 0xac418547c78496 0x1e7c2008cd50356 0xd42158c12f019a 0x12fc21647d796ea) (w 0x2e9c30c442d96e6 0x21aa30cc89102b6 0x10943db47f59cca 0x21062e18d9c8f6f)))) (q (q (q (w 0x3a37cc6f91b0d 0x12c40b7484986f2 0x51422b8570909f 0x218e002811490b3) (w 0x1042441c3931e89 0xc3c1af835d0096 0x28742a68332913f 0x245402443338d22)) (q (w 0x1094348877b03d6 0xb844ca890512d2 0x22965bb80cb06aa 0xa2a462c15906a1) (w 0xa2e38585db17e6 0x1e1459b86d70db6 0x22963c78e87114a 0x199402489c712d1))) (q (q (w 0x1dec393872b0df6 0x1c2c4828b77132a 0x36430446658f1e 0x29640de8bc90122) (w 0x32840b78d5902ea 0x271c06683550206 0x1c2c39386fb0092 0x23f471580cb0f0a)) (q (w 0x1c9c37d80490d22 0x218206cc7850e16 0x3343c28a5316f2 0x231e71588ff084a) (w 0x2440de86c1107d 0x5d403288c71792 0x2754081816f1ab2 0x23fc48185b71102))))) (q (q (q (q (w 0x38ac066835501b2 0x199445280cb0f0a 0x387402440d98f1e 0x1ad42a389b48d83) (w 0x224c06683bb0f3e 0x278445a48c78b6e 0x231c20283cb14b2 0x1bec02485b71126)) (q (w 0x313c4c487270dae 0x2294065870b019a 0x36606c86650f0a 0x19965ae8a8112f1) (w 0x1e7c20287671401 0x302a3b3c785019a 0x1ad43b3888d0742 0x1c9c37d8049061e))) (q (q (w 0x1e143858b2d1202 0x362445747678196 0x32c3858b4b136a 0x1bec02486d70ece) (w 0x1e143858b2d0e4e 0x1bec14589768df7 0x1c9c4bd86d70db6 0x1e1432f870b165a)) (q (w 0x1504607428b8f1e 0x1bee34889050a83 0x18940958cc502e9 0x25e44ca86fb0092) (w 0x364332865f0516 0x1d3a06cc78f0e16 0x36638580d91a66 0xe341af831506c5)))) (q (q (q (w 0x1acc6dd428b86aa 0x18963268ed8862b 0x33fa224c4490c11 0x11fc20b465f918a) (w 0x290c37c8d9b0236 0x31643da44178a76 0xc3c1aa838d03e6 0xe7c42a466583fa)) (q (w 0xcd437cc355071a 0x197c0a78cfe8df7 0x2dd4231816e8cbf 0x354c5c585988e9f) (w 0x1d9e5398123076e 0x14343dac2ef0d89 0x25ec4b281bd0d22 0x1dec15f85a90ca2))) (q (q (w 0x32c1aa82e101b2 0x21560668b770f1e 0x98c0ba8bff17b1 0x40c0b78a7d029e) (w 0x33420b89850f6e 0x2ddc4d481fd12ea 0x105e3c080d10092 0x243a15fc2bf1309)) (q (w 0x1e041708855082e 0x32e3c780cb06aa 0x34cc2788a071659 0x32e065870b0e3a) (w 0x43641f810d1051 0x1b12170c77b107d 0x303c1cb82e1176a 0x36428680cd1202)))))) (q (q (q (q (q (w 0xb8606586910f1e 0x259206cc5a901b1 0x4d609a80d91a5e 0x2cb402482e112f5) (w 0x2ddc385877b1c3a 0x32e06580d9026a 0x36608481110df1 0x13f209ac53d0ab1)) (q (w 0x3cdc56542e188ce 0x34f442744178d22 0x2a1c1c044fd9a96 0x3a921c0c51d0a2e) (w 0x545dd400f801e 0x182c60c40198032 0x1c2e1228f0704f2 0xd7c14586cf0c45))) (q (q (w 0x1e3e3488d428c47 0x3a414c89310b6 0x334655400f802a 0x213e2d8888e802b) (w 0xd8242ac51d0031 0x7e237dc30f0df6 0x1f7c20948a58ef6 0x23162eb80188827)) (q (w 0x1e54463c6031d06 0x180c29088c48f2b 0x186c3a548c58c12 0x1a2c1bd461b873e) (w 0xdee2ed86d71656 0x33f43b484ed0bfd 0x2a60a180a88bff 0x21a4044851b1581)))) (q (q (q (w 0x151c14e82bb0152 0x175c45284090796 0xdec4b385ff0b82 0x2d2c4978ac3115a) (w 0x1b5c2728c651476 0x32c6998be101f2 0x2434306896f1286 0x2594066812d1116)) (q (w 0x25ac3848779165a 0x2a65ae86710cda 0x1cac39386f70ced 0x3b448040f98196) (w 0x54c6b940ed8b52 0x139638980868577 0x1ce437f80f70ab1 0x146e1db804881ef))) (q (q (w 0x32c38485d7010d 0x1c243c280f8810f 0x314c2ed8cfc8cdb 0x1d4a338c6db0dae) (w 0xbda33bc5ab1ac6 0x3bba345c6910d2e 0x13cc547472785de 0x13ce38985e9139e)) (q (w 0x15542f18d7d1bc1 0x13cc4f188e914f2 0x1bfc48187130a76 0x13ce4618777013e) (w 0x1da627985b1121d 0x24023bccc5713bd 0x1de23b4c7690b56 0x1de63898c5b0796))))) (q (q (q (q (w 0x5ec2258b4701c1 0x1c4c3bc85e90bc6 0x384c4ff8049158a 0x1ddc3a9868f0db6) (w 0x139a070cd7f077e 0x494513445188a2 0x17b40ae878889cf 0x23b43b9415d87d2)) (q (w 0x2c5440886d7120e 0x16a4480812f0882 0x108c02444418e26 0x1de62d489008847) (w 0x22962868f370909 0x53c41b8f1311fe 0x270477e89e5089a 0x1de4389853b024a))) (q (q (w 0x241a3bcc0e1121e 0x7a43818397082e 0x14ec0928a270ab2 0x178c0bd85a91202) (w 0x38448787790bd2 0x8da3bcc7691102 0x242c47d88ff1cc6 0x19346108a32846f)) (q (w 0x36544838691082e 0x8dc48588fb024a 0x1b341e683cf0b5a 0x15c471e835f0a5e) (w 0x276c6b6856d1082 0x353c2e481431202 0x365211bc0e1121e 0x5e402489070262)))) (q (q (q (w 0x23ec61b88751c7e 0x1f4c22d82648c9b 0xf543fb87fb0fd6 0x1b2429785ad0c9a) (w 0x15b4480804f059a 0x21042b88e3d13b6 0x8dc48588fb1386 0x243c3bc89031182)) (q (w 0x9963b4888101c2 0x5ec41b818309f1 0x5b45138b9900f6 0xc48044f9824a) (w 0x13e609b8c8909f2 0x13e44ed826506bd 0x240c11b88a307d2 0x9963b488810ef2))) (q (q (w 0xd7c18685e51201 0x22044ef8049076e 0x5043fb43b78006 0x1ccc1b082cd07aa) (w 0x171c2e183b70d96 0x242c070890f04ca 0x1de4481823711f6 0x2f920a0c7691102)) (q (w 0x3b4483464d9906 0x19341ea8c3702f2 0x16b42fa87eb0fee 0x171c2e183b7046e) (w 0x243c3bc890304ca 0x242c3b4888101c2 0xfa427c814111f6 0x1de448182371146)))))))) (q (q (q (q (q (q (w 0x2a7a076c7691102 0x30c4165838318de 0xe6c1cf86bd0d8a 0x1d5c02481a10e92) (w 0x23ec46088590a1a 0x240c11b88c31216 0x167407688ff0ef2 0x243c2d489010b5a)) (q (w 0x5063b4888101c2 0x5ea0efc00103bd 0x2ec3cf829b06fe 0x34940e983ef0172) (w 0x77c0c3801d106e 0x3c2c25181250a52 0x5042e085c70bea 0x16a42d68901074a))) (q (q (w 0xfa407688ff0b3a 0x1de448182371146 0x1da444080e1121e 0x2e6461890b11f6) (w 0xac40298a4f0121 0xfc40b583ef0f3e 0x228c09281531412 0x22041f188c30b92)) (q (w 0x243c2d489010b62 0x2ee47c85c1078a 0x5ec02d8441106d 0xe9452d8d9303a6) (w 0x22041f1816302ba 0x16a4480853b0b62 0x240a02dc3c5121e 0x23e42e080bb08ea)))) (q (q (q (w 0x16a43d689008177 0x75c4408283121e 0x39944308d3b11f2 0x2b12070c8ff0176) (w 0x3134076c903013e 0x2c41ed8c6c8283 0x586461875b02c2 0x67c36e82391211)) (q (w 0xeec0e5893d0b7a 0x1c54461879f016a 0x14340b088f907c6 0x16a448085b11102) (w 0x228c0a0890f02a6 0x23e447f80bb01c2 0x1bc45f880908177 0x23240b580530dba))) (q (q (w 0x54c05d81251a5a 0x22042d4890111f2 0x228c0a0890f0b62 0x143402d40bb81c2) (w 0x228c05d89030bda 0x16e47f88f901c2 0x220434783bf01bd 0x37cc48085ab0cee)) (q (w 0x3b43bb85e302f6 0x2e741e28d390d56 0xfa05dc3e30e2a 0x240447c8f13024a) (w 0x243c2d888810b52 0xfe47c805b0176 0x2da02dc5ef0551 0x2e401f40b78bde))))) (q (q (q (q (w 0xfc4e58904807f 0xc46589008173 0x176c0bd8903098e 0xfc48285d70bbe) (w 0xfc50089048177 0x12205dc0b90176 0x376c48140df821a 0xfc482877d0006)) (q (w 0x145c159817a81c3 0x3b601f89050a3a 0x382447c87151665 0x131c2ab81031456) (w 0x2ec44088c50a4e 0x2414279890f0efa 0x38448080ed007e 0x24143be8e830172))) (q (q (w 0x4dc50a403f807e 0x2ee0818e088173 0x122070c0031821 0x48c02440ed8262) (w 0x12bc2f18a3e821b 0x4c619080488247 0x25fa0a0c12906f1 0x3bba0b0c9b7013e)) (q (w 0x2b8c0b1c6ab03ce 0x1c4446c8ba30eee 0x25ec0a1862282f7 0xfa4585829d115e) (w 0x61e46c83cb0a8e 0x25ec366847d078d 0x1242b685710d7a 0x28f40a1868f0d3e)))) (q (q (q (w 0xee445780190ea6 0x1aac2e087191696 0x2b8c59e8c1f02f6 0x2e8c39b8711030e) (w 0x1d040b085610eee 0x5ee001809f11b2 0x27c0c3c8d906a5 0xc3a0817b01c2)) (q (w 0x5ee2f08da481c3 0x2bba0e5c1431d2d 0x198c41841df8a42 0x12fc284848a83cf) (w 0x8e616982d6846f 0x122105c20b0091 0xd3c02442658696 0xac61a680488553))) (q (q (w 0x122190c3a90091 0x4ac024434b876a 0xd261a480488257 0x122093c1270091) (w 0x1c1c024434d8e02 0xde63828048869f 0xf2218ec31d0091 0xcf4024437f8656)) (q (w 0xd061a08048867b 0x12218fc31f0091 0x85c02442138426 0x86e10d8048842f) (w 0x88210ec32b0439 0xd0c02442218656 0xd161a280488687 0x1221d4cabb0091)))))) (q (q (q (q (q (w 0x2e2c02443b5971a 0xf1e5aa8048876f 0x1221e4cb9f0091 0x2d6c02443d590ce) (w 0xfc65cb804887b7 0x2faa220cb9b0091 0x32fc024447d8656 0x13ce43e8048897f)) (q (w 0x12227cc9ff0091 0x3054024452992c6 0x175e69080488b7b 0x1222face070091) (w 0x7ac02446239b3e 0x19de705804883d7 0x122380ce110091 0x33c4024411f823e))) (q (q (w 0x1c1e66080488e0b 0x1223abce450091 0x99c02441338266 0x1da66a9804884cf) (w 0x1223bcc32b1d4d 0x312c02447ad9a3e 0x1fde6fa80488fa7 0x122250c4a10091)) (q (w 0x31c02444c38986 0x3ae0758048818f 0x122089c1130091 0x160c02447fb9a46) (w 0xc6e18d80488b07 0x1223e0c7c10091 0x2acc02445e58bca 0x93612680489063)))) (q (q (q (w 0x1222fcc5f90091 0x3bd402448379d66 0x219e1958b6290c3 0x12243acd610091) (w 0xcac493458d8b1a 0xf7e1ef804890fb 0x2b6a451ca630091 0x2cec02448c38656)) (q (w 0x23465fd8048919f 0x12246aca770091 0x331c02440d181a2 0x237e5e1804891af) (w 0x122474cc5d0091 0xc5c02448ed998a 0x8461088048862f 0x122071c0e30091))) (q (q (w 0x1d9c02443b18762 0x13f627e80488ecf 0x12215cc32b0571 0x32c4be404983ce) (w 0x71c50241e79306 0x4e40fd86f8838f 0x277c54f8b191452 0x23c617d82628657)) (q (w 0x18c23bcc7791ab1 0x17cc11a46318c22 0xdcc44442358f06 0x1742479c783069a) (w 0x2724081810f1d1e 0xf44212861f0d9a 0x8d4479896712ee 0x1e0c3a9868f11ba))))) (q (q (q (q (w 0x8d437e8888846b 0x174211ac78311ba 0x8d41cb83bf1796 0x39ec4bb88dd11e6) (w 0x237407542358506 0xc3c09688c28c3f 0x237411a861f1266 0x187e5a38404825b)) (q (w 0x1b4a3a9c10d0941 0xcac40c87af0376 0x36447e87e30fb2 0xd643a9861b0736) (w 0x1d1c1cb88dd131a 0x13c42db85d10e92 0x8941168977046a 0x366499812d1206))) (q (q (w 0x237406c89df0ea5 0x16dc2e883971266 0x3664bb823509e2 0x174406c8a9f0ea5) (w 0x13c446e83970b6e 0x3664bb8933046a 0x1d4c0ddc5b70ba1 0x8d4278897711ba)) (q (w 0x6ee28d81ba86b3 0x25dc11a84f106b2 0x20642a6842e86b3 0x389411587971886) (w 0x2c6408881091866 0xd641878a9f1d8e 0x13c44a5898d01b2 0x240c4bb8933046a)))) (q (q (q (w 0x153436940d9825a 0x8b43998e531032 0x38941b08c430456 0x2c6408881091866) (w 0x252c4c68359061e 0x25dc499823509e2 0x1df473c812d1206 0x39fa1acc0d90796)) (q (w 0x13c40dd80d90796 0x5aa0ddc977046a 0x1f823a9c4090f46 0x1ecc0a483cd079e) (w 0x2d0a003c0070f26 0x36941f789d70f3e 0x22c42f08a4b0ede 0x1df446e8041027e))) (w 0x7a3826e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,10847144930335655264275),(3,17614015394803177156301048845757890564),(7,981900731069595794),(10,16980541671),(12,14631420108),(13,702641815212294172),(21,1153022121263513757),(22,959381083329708165),(24,824253301151514774),(25,103364630364293),(27,108312969576589),(28,896314743211597958),(29,604184865318429938479321612437),(31,1376296),(33,391857152945741831),(34,262463237633904823839481896966),(36,69823915646403678597095476),(42,4990022472861050915551807011364884),(45,9224480036175314411670),(52,40136872173575),(53,5460673146664767840329),(57,31133049948873632766033936),(58,2656412220204165152772),(62,69823878752916079658573959),(64,923348437818286213),(67,140754200305883),(73,140748831080605),(79,16980287575),(83,918838238302544004),(84,136904298537032),(85,391858251249393671),(86,17614177678839714107991178324350255121),(87,9187586534832279404701),(89,542270936400149693301561327748),(91,932349587141869713),(92,1040449725517078551),(93,671105067646361629),(94,609136323133382041685091147919),(95,927845989125062799),(96,1335399),(99,125906028044340),(100,1843295),(101,2040039),(102,163),(103,4058747614811174461495),(104,16912449588),(105,41543364917988280962189899260534898822),(106,56631425884201),(108,8301998720050002575422),(109,67707225388769673665978503),(110,62871743390167550533894278),(111,140748361179188),(112,1139537705156812855),(113,9002970463760527966260),(117,123706400849972),(118,117108525670452),(119,1153060609203822765),(123,626464763342024317485643481222),(124,1153058410314924200),(125,14647097636781151133702),(127,118211795378312),(131,126457260597391),(134,10537312308),(137,140748831080500),(140,14295474312),(142,959370085394522259),(143,959351393092788276),(145,1108011966868938952),(147,10000310324),(149,14295408692),(150,8301998720050003255382),(152,12013690932),(153,7859258840734296490036),(154,134155117174932),(157,14647138180724011819012),(160,14295867525),(163,554663333667964613441755398280),(174,118208171581587),(175,118209782145156),(176,68176902283348),(177,9445809430516453875785),(180,963856088674517077),(187,1884323),(188,68727664844860),(189,1153045211410325654),(190,1126026365579485343),(191,65893393982525407459713164),(192,495452588557656105),(195,139102449377364),(198,1008923974744850517),(200,1004404982089474194),(203,40878466961410816243257568673749418006),(206,2150158273491089243907087965470759),(208,25389656068923176257732614),(212,2951807851952473432101),(218,470474040419427630577121108108),(220,56630217932847),(221,8301998720050002575412),(222,140749300842653),(223,59378527240209),(226,563005483322351657),(227,927846536733384838),(229,3800421122591674408991),(230,2150158273188931589491075288940550),(232,8191210155471250104462),(234,3689691127350883926025),(239,8302016734450324480084),(240,144295676237479092629783422816950273032236),(241,17614035657403322253988199937570127876),(242,127008023060627),(243,116556286443604),(244,7859258841285797322900),(245,140754200223796),(247,9445872479805886849092),(248,9445746393316616364166),(249,247725470450524196),(252,140750106206370),(258,727939572700668332718904606729),(259,10773348923201055662084),(260,10773389486384832880644),(261,95119098552372),(264,846769649349722164),(265,125905424130100),(267,125905692565556),(269,125905155432500),(270,774711505958502453),(271,1026915284316102788),(272,1026915284114505781),(275,1008892638194090080),(279,168797667967603080935804582264696155029510),(282,1139534415145893974),(283,5167980552),(284,33247747683392912806502438),(286,792729753027379335),(291,5071211537235903418585006428446870),(294,959377233830805556),(295,1035923583082487942),(296,1035932929870848134),(306,1098981675118133300),(307,14295572532),(309,12282224776),(311,463901001410486280),(313,711654512695975969),(319,980480549788283978516755890204),(320,9445872500154436321481),(321,2072759),(322,1153043561941557398),(323,37480611392548597035008028),(325,32038821863774984626946052),(326,95117487751301),(327,6375989296),(328,1139536062668054676),(330,7933036810931673301127),(331,9076766473646993825942),(332,117108055801989),(333,102266259734690),(335,140750106345637),(337,14647106643980540108804),(339,9445872500154436329558),(340,1098976176620339252),(341,463926290647785513),(344,1098981675118002228),(345,1843419),(348,8560320691627378409525),(349,824246153520488581),(350,9003056068993060675757),(351,1135044009724444756),(354,76169742933987433670213686),(356,8523251542751781896334),(359,382836208453361669),(361,30239925592079),(368,1040445326866243729),(373,103915527094324),(376,98531217821736868141146180),(379,97926681115946059326627910),(385,104466222538897),(394,1153048513301045438),(395,117110270623796),(396,270246217769000979),(397,6235729167475174178868),(398,12282388532),(399,12550823988),(400,12685107252),(403,75564874335441878003196051),(404,549493036447866899),(405,309517048643208848657210400788),(406,140752589643959),(407,125906632122420),(408,13503503106795610161193),(409,563005484463366197),(414,103915862663220),(415,47832917008403),(416,98417364869172),(417,103914923008052),(418,134702859329588),(419,1139514621787815964),(420,103365100077108),(421,12684992564),(422,16980549684),(423,16443416628),(424,9798992004),(425,16979927202),(428,8301998720050002575382),(434,463918595744276548),(435,74357129229051205103542439),(436,105014636109975),(437,104465886920854),(438,1071978769857044646),(439,9076653868809681158276),(440,118209782268051),(441,16980090932),(442,122060220645559),(444,16443547700),(445,77380329356928899924811976),(446,74357719596932352993378470),(447,9298010295745312423989),(448,68010121084113462272213138),(449,262474118076930293647676858374),(450,37481238784529428497416236),(451,391853304319385607),(453,105016045478050),(454,1491011),(456,9076897086833086128283),(457,68727664451629),(458,6936777508117519024282),(465,563017030878732317),(466,120410818732189),(467,1013432526067826774),(468,1098981675453677620),(471,68724845813801),(472,1031434826929160244),(473,9445872502350774812829),(474,12282150964),(475,103363288014900),(476,1153048513301143742),(478,1135023662652203037),(480,671095724884533289),(481,1153059508215857314),(482,16980361399),(483,117112082825268),(484,118211795779636),(488,139103523487844),(489,59243416400319521383055493),(490,1153060604707446836),(491,12818235422),(492,68726255165485),(493,134152365056052),(495,1031429330310545460),(498,67101913865684573723173006),(501,609136020754317151143476953250),(502,1117015317564457080),(503,999901932285042838),(504,124807187562548),(508,1204360),(518,609136323133165802925433847856),(520,212951378718396210411173224454),(521,2150183033198864486649485104529412),(522,30226798351064124178899015),(523,959348092879806524),(524,3726571094802407170065),(525,950348591616016516),(526,15436906723),(528,2150158272584468679683760567369732),(529,64383048409769164197863476),(531,139104731644126),(532,9003042556542897758381),(533,391858252457369607),(534,97927603529713137224024068),(535,563003834994483255),(536,11953940565911115702276),(541,1098995421161267333),(544,124805576818740),(547,1139536064949289014),(548,9445872501804441968840),(549,140754468577453),(552,33249260492063837212188686),(558,262474421489161483201370275844),(559,67625804152854),(560,12027736546106405347334),(561,117107988676740),(570,14899929271),(571,1035941177416278150),(572,1035945575865442438),(574,1135011021691519029),(575,127008023134343),(584,74357535124984168784773257),(585,16711606440),(588,66196621629185579803713668),(591,92919404068999),(592,1013413281124220980),(593,15053020595190753755202),(595,923326993851793540),(597,427889798859579414),(598,959380530956247174),(600,87421308944516),(601,623995532835157858552481652869),(602,1126026915335233695),(603,110511590137988),(605,11953940565911451246596),(606,5167980614),(607,968378385771446324),(609,1153047960726339636),(610,9445732821486113579049),(616,232759024621528827622867386372),(620,486440442641662031),(621,12282282143),(624,9076870063034956439702),(626,1153047963344003287),(627,117111747322013),(632,138552828133500),(633,959377232824000564),(634,1153056759973896407),(636,2072628),(637,131402243891334),(638,87421107707956),(640,436892599463444511),(643,307041168527744598310457147414),(645,108310284771364),(647,855780697901908125),(650,3800421132488084480022),(653,12684861492),(657,68726255288380),(660,1013414930391662644),(661,123159329702032),(662,139104194715838),(672,7858875984734096629801),(673,14430052535),(674,8523364150336397279364),(675,12819202210),(683,14295793812),(685,17614360195764928077464281604348329988),(687,138005085593748),(699,463901001746030614),(702,122060220711062),(705,135802303709236),(710,12282028084),(711,905309846831792274),(712,14698602646),(715,262470492295739760873408970758),(716,9933308036),(733,2150185510892553174783560253734940),(734,8412562066711015227444),(735,15101288631),(738,100615448477828),(741,604184562976222496841069330594),(744,117661972529180),(745,104465886683271),(747,13489971252),(748,123709488226505),(750,100615448461398),(754,117110606282804),(757,963850594338021462),(760,1008928926440464542),(762,125908377215028),(764,117111143235636),(765,126458200227942),(767,9445859000901500149982),(768,16979877940),(770,963863238788849750),(771,1153045214564835518),(775,262474421489161487049996951556),(777,117110270566452),(779,981897982155915292),(780,1008924526312685596),(781,563017027187785773),(782,2150145887743171664255145149112326),(783,17181409452),(785,9002898420460879396916),(786,147019596829555599771721415410341086969902),(791,1062977070777794724),(792,9003051565391755378821),(794,9150684064767996665873),(796,140752589349023),(798,1002763471676183598563062243394),(801,1031442526463623316),(803,56629546967087),(804,1076488417469587590),(806,360322608497287190),(807,954848891298914388),(808,116558702551137),(811,4501446951832683716645),(813,69823804902881143901438114),(815,1040453574143000708),(818,32040260853933970167242781),(819,463909248217456662),(821,140754200338633),(822,136904298791080),(824,77380329356928899924811977),(827,81922609545268),(830,307041169819174326501930188828),(835,9076798001593164652694),(836,139103590686908),(837,97927603565741934780162118),(838,727939572700690847966047551493),(846,13429788191944442740780),(848,932341889620869256),(849,123159530176599),(850,1040449725516660871),(851,138554371571884),(852,139103657705574),(856,1648378493358686254),(859,463021614547717266309927780396),(860,131407076245678),(864,140754200477748),(879,138003139313814),(890,134702926586022),(892,2535563662182935433296210846433284),(893,2535563660369472862852026797801476),(896,117109935079476),(898,968391031362986036),(899,14430150708),(901,574474001627360327196016943172),(908,139103255052384),(911,136904567349449),(912,495452590168531017),(913,16711983273),(914,136903426236500),(915,97314161827913),(916,9150296695278269636637),(917,17181909224),(918,238715522014035976),(922,17181286565),(929,9076843046385531273315),(935,14295416966),(937,9445588732141795352614),(939,1031427681311596596),(940,887313592478646404),(941,7859159739551926329478),(942,1134992877668802576),(946,3800452665382795665449),(947,14429691956),(948,14429610036),(951,140753462083774),(952,9298185943824139460677),(954,1765445692438200350),(956,116558702633013),(959,80274080735366),(960,16980582615),(963,1751936540138848260),(964,8191210140077953040531),(965,1769950938648330244),(966,1787965337157812228),(967,563005485268467729),(968,1751958533056086060),(969,1823994134176776196),(970,17181712529),(971,1842008532686258180),(972,12282134673),(973,1116980128896811128),(974,3099179117818564100100),(975,103915527094429),(976,1044962120432017583),(977,557137702220240366799270633479),(978,1117015316825890936),(980,3252501),(982,135802303840308),(984,3252503),(986,11879153744),(987,3726625148993387438100),(988,1135000024628928636),(992,783716505988866100),(993,14647093138680357363716),(994,1035945575865442440),(995,1040432130444902532),(996,3285285),(998,3911173669917072728105),(1000,3252519),(1001,125906363392052),(1002,131407076188334),(1003,10067525766),(1004,1769972931565568044),(1005,441397847553171511),(1006,1783483730447679532),(1007,14352044320389790793794),(1008,1819512527466643500),(1009,1842030525603495980),(1010,9076622338665963864214),(1012,56631627538511),(1013,14499618272979467206722),(1014,8412201745201760739369),(1015,105015844151461),(1016,10847144926486357925894),(1017,7181443145),(1018,64078381538769421149478943),(1019,139103321849908),(1020,105015642783906),(1021,1139534411655708724),(1022,56631425949743),(1023,139100905914530),(1025,3219781),(1026,3252549),(1027,3285317),(1028,3318085),(1030,37782953658532082238308398),(1031,3252551),(1032,1031442526463230085),(1033,14942340130748496445506),(1034,218259904036963),(1035,14610298737421724516418),(1036,224307217989731),(1037,216060880781411),(1038,222108194734179),(1039,16040960080),(1040,91818415226921),(1041,252563948965760251819355848708),(1042,2474706541639984282934696663859250),(1043,1126035160665809055),(1044,68914527750771932666396700),(1045,609136625549358428175966994583),(1046,1117016417612955768),(1047,824256599887724694),(1048,1098976177224491060),(1049,238715522013962260),(1050,3187055),(1051,5030607094576212267981453449560116),(1053,16980418717),(1054,267426181646271479103239962668),(1055,140750106149009),(1056,53332421566486),(1059,8560329707622524969126),(1060,981901830580764805),(1062,954863736451006548),(1063,963856090553655382),(1064,963850593599782998),(1065,125358553464919),(1066,1013429776953229513),(1067,1008886589873487968),(1068,423386198628032519),(1071,32038784970290135944118294),(1072,14295523380),(1073,48854727042712331440346837525450629124),(1075,851272699623800885),(1082,73752887513523093794488372),(1086,76171477175631088907100210),(1087,5460483971288075116553),(1089,20771662155538044358540889757403488302),(1091,67),(1100,70126184003803232857030790),(1103,25995041347460474903707669),(1104,8043748802220925706402),(1105,574473397570477062181033656372),(1106,959348091000528966),(1108,90719708946482),(1109,125908377247892),(1116,75566940559948561356415126),(1117,102266460979345),(1120,51682885427219),(1121,76170222797034074375888946),(1122,140752589537425),(1123,17181712588),(1124,12282380438),(1125,14295793821),(1126,16980041890),(1127,1031427678694064180),(1128,11342487604),(1129,2040037),(1130,968374536339898420),(1131,137999716352052),(1133,122602056654880),(1135,116009483796532),(1137,77378262682007271071334422),(1138,9445859000898815328400),(1139,9076640358012275703970),(1140,103365099954228),(1141,3136216737647807332357),(1142,117107183362100),(1143,56630687752199),(1144,22542404427784),(1150,486444288650321940),(1174,887264655956156457),(1186,2150098844208105591415719610859524),(1188,2150098844208105591415721020260358),(1190,118208171507848),(1192,1117012568181407864),(1193,125908511531209),(1194,69520835587228885514117270),(1195,887309742778802308),(1196,1139536614236217506),(1199,1116972980930379896),(1208,309517049491862665987245850668),(1216,3910993503941007040542),(1229,905316437860999221),(1233,117111478468741),(1238,17614096554155175573891340048665821190),(1244,9150634526281943285928),(1246,463922444504809545),(1247,463924093772251215),(1248,1108007568553976006),(1249,51682885672982),(1250,779213455781740692),(1251,4612140928723895885865),(1252,454910297112125460),(1253,1843408),(1254,108313439240333),(1255,118211594543302),(1256,463909248217432086),(1257,463922444504735766),(1259,131401304367238),(1260,8043492071200085131404),(1261,51682885394454),(1263,34088551882774),(1264,391847256133115935),(1265,140754468831445),(1267,14430126239),(1268,954846142989500446),(1269,15101255863),(1270,77380476935385087953322172),(1271,127005875388591),(1272,1114133),(1274,60480052568134),(1277,87421510402190),(1278,140754468896956),(1280,1843422),(1281,1843359),(1283,17247993976),(1284,100616455315606),(1285,140754200109225),(1286,9445552686847001804840),(1287,454910296507842580),(1288,100617260621974),(1289,73753182891143743537709225),(1290,1040449725517078678),(1291,262474118076966323544475885574),(1292,1098995421161300169),(1293,1031444175731179726),(1296,81919253839900),(1297,102266461036706),(1298,116561051746388),(1299,117111747322004),(1300,30240126828564),(1302,900801844728102964),(1303,12282151059),(1304,139104663568468),(1305,262470492037476332793191841836),(1306,140754200461527),(1307,77380476935315260978020374),(1308,7933005284632488460420),(1309,9224493559617707909282),(1312,17181311135),(1314,104465887019158),(1318,43984559145005),(1319,855787295776981137),(1320,75566940487878873294815366),(1321,1153010575720292497),(1322,262473513614020486333089488900),(1323,1044947826982305928),(1324,1153045210537910429),(1326,123707340374173),(1327,1108003719122149526),(1328,122060220809399),(1332,86321663098964),(1333,463924641380319239),(1334,2040052),(1335,140752589553823),(1336,81917643251765),(1338,83021986971678),(1341,110510986133649),(1342,1212425),(1343,13490110609),(1345,1026937271662518356),(1346,12617900199),(1348,9126993941),(1349,10537205893),(1350,9335178527112857051298),(1351,1153060609338491102),(1352,32039670540121858879045636),(1354,9445854488501685108808),(1355,1153018273308360861),(1356,32989040255012),(1357,11990861078954968186946),(1358,68726255222820),(1359,34088551882790),(1360,127005875388551),(1362,454892702644117542),(1363,9003056068993060732965),(1364,90713266470932),(1365,1026920778988101686),(1366,53332689657893),(1367,138000387637410),(1368,9224444015624163000482),(1370,1026930674592751688),(1371,4501505510174121058354),(1372,9445872513900345065676),(1375,53331213467656),(1379,53331213467716),(1380,56628540219439),(1382,232759024621416237632183123972),(1383,454910296977907782),(1384,71335183677961896652873934),(1385,382843355278901268),(1386,97309530816520),(1387,109960827248721),(1388,103364630290565),(1390,12752126013),(1392,9224480053219691053215),(1393,1153060609338491070),(1394,819740900598652982),(1395,30240126844950),(1398,1126030763625996447),(1400,125908376780933),(1403,76170148956014583069712434),(1404,554659404659050865896937603208),(1405,936828446616682629),(1406,9933226007),(1407,436889300593090577),(1408,7181492262),(1409,1114135),(1410,136353804124245),(1411,1108007568553975958),(1413,139103590408354),(1414,113260906021007),(1415,13490266260),(1417,136353804877944),(1419,614092012409910543211359969297),(1420,32989040254996),(1421,113260906135695),(1422,60480052420678),(1423,495452589698629654),(1425,950370033166598281),(1427,436889300727308305),(1428,113811198828698),(1429,134705074331846),(1430,140754200477909),(1431,846771848238760081),(1432,3800484189480675614761),(1433,1153056756819361936),(1434,127005875159175),(1439,1108009218089869510),(1442,125908377215123),(1443,1564844),(1444,1076464776828543126),(1445,137455464095903),(1446,20771337609746077662833545067477958688),(1447,9445872458365409861673),(1448,14295416979),(1449,56630419439654),(1452,1368199),(1455,131407076245671),(1456,140752589529289),(1458,17181712465),(1459,122601385664534),(1460,13490167941),(1461,9445859000898815402159),(1462,9076870067985173766183),(1463,9076838540034976899143),(1465,68726255288356),(1466,1228933),(1468,40136737955848),(1469,40136738152465),(1470,17181302951),(1471,139104864895030),(1472,74961924036119613473325176),(1476,12282380454),(1479,9445872506202756776100),(1481,5030646718633210493919930423828551),(1482,9445773406117616279718),(1484,110511455912069),(1486,16980238519),(1489,139103724609698),(1490,1071984270167023782),(1491,14429905031),(1492,360328106927792145),(1493,1152951744733560852),(1495,1153025969889755293),(1496,14647138180724011745284),(1497,17181368496),(1498,954842291477291049),(1499,463918595878494230),(1500,495452589698654246),(1503,1153058960070656111),(1504,8264789923847803052080),(1506,60480052568102),(1507,13490380935),(1508,963870386419851397),(1509,382838957366747165),(1510,454910296508121096),(1511,3800358072196757004305),(1512,56631627399206),(1516,1134986279256465449),(1517,792725353370058887),(1518,900799095143538729),(1519,1026899886588960809),(1520,16712106209),(1523,1139544861982810300),(1524,14026637360),(1527,140752992002223),(1530,9445872513900345065681),(1531,12282380447),(1532,2535563673064559194516768942309420),(1534,8412620603609962020880),(1535,1134987380178100348),(1536,125355601207437),(1537,122407650373614628820762655),(1538,633901773896676371514936434898),(1539,77380513720764852942020770),(1540,140751918088351),(1541,454896551270432809),(1542,7181492294),(1543,563005482785480745),(1547,53331213451272),(1549,1008924524165496928),(1550,2150190453584585897409895756611588),(1552,7248404551),(1553,91812442480676),(1554,91820294275113),(1555,1153060609606852813),(1556,67101803230257777141325974),(1557,309521885379608565241174507566),(1558,60479918317645),(1559,8707894644217054830756),(1560,33551491928950896100589612),(1561,562979093835259945),(1563,33539064520726),(1564,1067478468630126740),(1565,74960337508037386373881976),(1566,1116994974048518160),(1567,328789163828887559),(1568,120410953269398),(1569,2150098843603716459575852614696964),(1570,9445872502903752286414),(1572,309517049233599217014361079812),(1574,16980304031),(1576,463924642386993193),(1577,118211594543305),(1578,9150589481488032718968),(1580,391843407506776071),(1581,139104731513022),(1583,140750106263711),(1584,876624),(1585,65893393982525407459688588),(1586,68726255534148),(1587,324297107731267590),(1588,16912310332),(1589,436896997979717663),(1590,12617965744),(1591,3910993503941141299230),(1592,3579091728800491675677),(1593,53332152672273),(1594,1126030763626258622),(1595,9002970485202682634388),(1596,486444287844851717),(1597,1040453574143418569),(1598,25390246441303524251942918),(1599,124808865546388),(1600,1130507972356915350),(1602,97926681115942210632744964),(1603,2150187981331801415933833607741446),(1604,986392782670373014),(1605,56631627227183),(1606,1499283),(1607,436893149621911583),(1609,33551602663459632861003820),(1610,1135029716073283614),(1611,68726859538480),(1612,105007051849766),(1615,9261373532570748764310),(1617,6778626084),(1618,124807321936022),(1619,123615100264526885496700934),(1620,1135025313731870844),(1621,139104597368994),(1622,1004420926617862174),(1624,68726255132717),(1626,16980287676),(1627,135252212474006),(1628,22542538678277),(1629,463922444504735782),(1630,1040449725718405270),(1633,14430052487),(1637,1108016365452378302),(1638,56631627382820),(1640,463901000940683272),(1641,34088820334614),(1644,1004420928631373854),(1645,118209782366367),(1646,13503503106795475697710),(1647,68726255386672),(1649,14429618323),(1650,9113547359708362563741),(1652,1135007168165748790),(1655,5369077797),(1657,1040453574143320214),(1658,454893802491289620),(1659,609136625549358428175966994566),(1660,70126110207823587592184006),(1661,16980418733),(1662,9445859000901500125390),(1664,923341288241266833),(1665,120410550632592),(1669,14698602694),(1670,1076486768202145926),(1672,981886983952621719),(1674,7859218307238809895077),(1677,1319612968828518444),(1683,15905456176),(1684,14429905044),(1686,12282282134),(1687,2040021),(1689,16980582646),(1691,436896998113927190),(1692,139104731644094),(1693,53332622778400),(1696,2072825),(1697,59380137852945),(1699,9187514494832574906515),(1700,13490184327),(1702,14429520007),(1704,26391030702085),(1706,60480387915849),(1707,118207433212039),(1708,1212551),(1709,262463237855265752723526688774),(1714,436900845800628241),(1716,32989308690452),(1718,423386197420032007),(1719,9003074085041173471396),(1720,82473305383045),(1721,86321730297989),(1722,1108003720128938134),(1725,59380138057776),(1726,1031444175731146949),(1729,619044377103847979339926355990),(1730,68726389776452),(1732,860235361274994719),(1733,137455665397950),(1735,1153043563149664431),(1736,9224371949235441213587),(1737,968387732090118294),(1739,16711950558),(1740,134154714497157),(1744,1153052361591603359),(1745,3099179116718851145732),(1747,1843415),(1749,53332622434321),(1750,1044962122311262409),(1753,65894021045722573658275973),(1754,2150175605558407359385858518384669),(1755,91816133935174),(1756,1008923424519667808),(1759,125908377215124),(1762,8781690632659889864870),(1763,16980476061),(1764,1212439),(1767,1139548160517644476),(1768,139102516822164),(1770,103364630331525),(1771,1108003719927685270),(1772,14295474326),(1775,1108007568553951367),(1777,486445391383273513),(1778,11342626951),(1779,86321730224261),(1781,959374476796403762),(1782,81917643235378),(1783,69823915583345586158747810),(1784,8264789916149677891593),(1785,1139528917520589001),(1787,16980386007),(1790,117108525678728),(1791,788222854663798920),(1793,1153060607928934588),(1794,549493036112338997),(1796,562980193548083220),(1799,1040432130780577942),(1801,16980287645),(1803,15101313232),(1804,1153060607123661005),(1805,936859236700815493),(1809,125908377288905),(1810,454896551404675113),(1811,122602056712224),(1814,13221560453),(1815,118210252169382),(1816,454892702778236933),(1817,122060220833975),(1818,15053020599039514230850),(1819,563006585048571945),(1820,144296839433669864773165352837227412168722),(1821,1044962122311327951),(1822,423386197419933718),(1823,2535571091334512887541831674511366),(1825,633901773822821833528099201144),(1827,1040435979809603750),(1828,47834460635158),(1830,589329584920792348176835461254),(1831,140754468643004),(1832,77380587615854479623569575),(1833,15089819494550180372486),(1834,32038858784289677948207133),(1835,3800452665381587591199),(1836,423386197889835030),(1837,17614339905927684190041041413173665798),(1838,116011228913830),(1839,93547249921231250682651869441436558726696766229594118),(1840,792726454291046533),(1842,436900845800644625),(1847,423386198426705951),(1848,454916893846347846),(1853,117661972742198),(1854,454917444139032612),(1857,17181712591),(1861,16980492471),(1862,77380586962747860722294825),(1863,9445872501801958482068),(1865,563005482315620381),(1866,454892702778163205),(1867,463901001544704022),(1868,1153060606586691772),(1869,103913848479794),(1870,33539064520742),(1871,495452590436966473),(1873,604179119931819685171450945606),(1876,262472306053458110236139733022),(1877,9445872501801958481941),(1878,47832447107091),(1879,1648378493358686247),(1880,4612240021110173220910),(1883,5111771404078734273024585582575749),(1884,1044962120431952038),(1886,436896997509955615),(1888,8264965586775809491040),(1889,1008893737839919200),(1890,5369094183),(1891,463904850171043881),(1896,122060220211335),(1897,1040455223679312073),(1899,53332622811168),(1901,1116979029250982008),(1902,252559716987521837668862312452),(1903,262463237744553761983627837444),(1904,463924642588180487),(1906,8412679160296561352741),(1907,802222928410557927520064815153),(1908,792726454156722215),(1909,9298059812248247607377),(1911,60479649685552),(1913,1008926177124515936),(1916,454892702778335252),(1917,1153060608801603774),(1919,118211661512887),(1920,2028404386586195586886435954900998),(1925,119687567288493311217205314),(1929,14295834757),(1930,563005485335879753),(1932,140752589496465),(1934,14295302277),(1935,563006585048834121),(1938,454892702644117512),(1940,9076870068535266394247),(1950,68723436593188),(1953,68726724976693),(1955,16980418748),(1956,7382630445),(1960,8389509197),(1961,2535573579304956571691883778392108),(1963,40135328849937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6409c8a031161 0xb3c00347af9266 0x230c61987a30f5e 0xf2c1ac83570376) (w 0x24cc096890301b2 0x13c44bb894b131a 0x23ac19d40d9846a 0x29742e8412d8222)) (q (w 0x13c44bb88dd0b6e 0x18ba06cc0d9046a 0x122436c82231726 0x107c0fa868f0d86) (w 0x6fc288863504c2 0xbec0388b7911e2 0x6ee129847b0e3a 0x8d61308b6d0911))) (q (q (w 0x181a1abc12107a5 0xd662ef83e30efa 0x23142ee80311665 0xcb415780190282) (w 0x1df41ac84050812 0x237406c871507c6 0x2142196c9870063 0x1564222853f1ab2)) (q (w 0x3642efc7030aae 0xcb44998b190206 0x1e0c22446078be6 0x3644c484171326) (w 0xcb44998b190206 0x181e23d86070be6 0x4ac0ba8d5901c5 0x36446e8607069e)))) (q (q (q (w 0x380c741801881c7 0x145c42a46078f06 0x16f41cb8a9c8a2f 0x10fc378855c8b7b) (w 0x11ac70d85448c5f 0x37141b487728a8b 0x15f46d686b30cd2 0x1c5c2bd86ed0dd2)) (q (w 0x346c104436988d6 0x20aa104c6910d32 0x314a3d1c6110e22 0x219c31947af8a76) (w 0x15542ab86ed0252 0x20ae0948af08f67 0xb60168b3f0a2d 0x3b4c2ea877d09c9))) (q (q (w 0x1b543be867089cb 0x622eac53b1432 0x1754272c5d909ca 0x125402883508bab) (w 0x32f4235802d01ea 0x289c50c86d50baa 0x14ec272851d0866 0xd743678c50805b)) (q (w 0x384140896480a3 0x3d63c1897d12ee 0x19dc0b744e59bee 0x12de2eb8d49096e) (w 0xaa636a86e50551 0x257a028c22d00a1 0x14765d3815b145e 0x2dd22eac3bb0355))))) (q (q (q (q (w 0x3ba28ec51d02b6 0x14744c840ef8eee 0xd8228ec003127e 0x3442115c22b027e) (w 0xe461c8858502aa 0x129a2ecc07b1aad 0x1772253c121022e 0x1c7431a467196d2)) (q (w 0x29601a80a490a3 0x15242d480d9130d 0x219e2d8898690ab 0x1562444c07111e1) (w 0x3c5405448c58a7e 0x264c065898b0c1a 0xf3c30e48eb9a82 0x8ac67a869b079a))) (q (q (w 0x23ac4818de31d8e 0xc3c4bb8b4b1162 0x1b0459686d71326 0x24cc3848a6d1a82) (w 0x26344c4832d0f0a 0x17cc065898b1296 0x18764c888d31322 0x12bc254852501b9)) (q (w 0x48415d809513b2 0x25da005c00b0012 0x1dec4c840958b52 0xaec59680948577) (w 0x2564c8861d130e 0x264a15dc1f51cf9 0x2564c880951a66 0x252257cbc916e9)))) (q (q (q (w 0x2ba04ac9910e12 0x16f442740af8e1e 0x26243bb89930c3b 0x82c3f782170816) (w 0x14a41a4898703ea 0x1b061ee8b4711ba 0xf2c387cdc913bd 0x33ec77246c18d82)) (q (w 0x230c51483530f0b 0xc3c46e8977021e 0x38244c9484f911e 0xce2461c8dd06a6) (w 0x2c641d089930f0a 0x494187888f1186 0x1b040818b470256 0xcac58589928f0b))) (q (q (w 0x23744c689031dca 0x28a41f488b10796 0xc1430282748657 0x7d454f82230656) (w 0xf2c4278a29022e 0x1e143608103168e 0xcac08681688657 0x1e144bb80d9130e)) (q (w 0x29c4387432b8d82 0xf9c195839705d6 0x219a195c8dd0796 0x40c587896701c6) (w 0xbac3cf8b19111e 0x2a7a071c8dd072e 0x2ada360c2d105aa 0x204c6498eb10b16)))))) (q (q (q (q (q (w 0x1a643f0869709be 0x162c42a868a8b17 0xc3c36087e11012 0x1a644c486c3065e) (w 0x252c4c681bf0d22 0x264a2c5c51306ee 0x22a4617470f90aa 0x1c3c4bb4785961e)) (q (w 0x1a3c34889890f0a 0x259c4c9830f1a86 0x1d5c66f89888e1f 0x21b4289858b0e1e) (w 0xbbc1848a23130e 0x38c20284010efa 0x23741a989930656 0x146c133865081c7))) (q (q (w 0xe5c4cd89870b17 0x1d5e42a89768e1f 0x3a43028ee915cd 0x5e4103460581ce) (w 0xbda3c2c7910e66 0x201c22987850406 0x1e9c3d587df0f92 0x16b430281a1022a)) (q (w 0x943ab85490b3a 0x2c6419a819303ea 0x252c4c6830f06fe 0x261c286839704a6) (w 0x162c4c9870f12ce 0x1024200877d130e 0xa2414982c305fe 0x23741a9899301c6)))) (q (q (q (w 0x1b0436140e38656 0x10c460b435385e6 0x494704888e88a7 0x25dc2ef858b8206) (w 0x261a2efc98910aa 0x1df4177842d1af6 0x101420088551012 0x3cf41cb8c790fc2)) (q (w 0x303c77c869103e6 0x263461985df03fa 0xc3c07189030656 0x2b9c09b8752885b) (w 0x2c644c58103045a 0x1ddc20283971746 0xcac46e842d1326 0x2392216c0e31206))) (q (q (w 0x2e922efc8d70552 0x8b44b3898b0cc2 0x98c12e898900e2 0x21b42ef81f5153a) (w 0x37c5be82ef05be 0xe5c481832b0812 0xdcc4c988dd05d6 0x18143be88668c0b)) (q (w 0x146c1b9888f1326 0xac418f865a8c0b 0x233c1bc861100be 0x1c3c30e89888e1f) (w 0x88c116816b1316 0x264c131825d00ca 0xbbc0fa82ad130e 0x10041a484a10eee))))) (q (q (q (q (w 0x240c46e832b080a 0x3640c6432b8c0a 0xcac086812b12ee 0xbda071c0e3085a) (w 0x38c499418d9842 0x11a425681748657 0x10e45a28b23092a 0xe844a0442d819a)) (q (w 0x10b43e24469910a 0x10e424d84950cc2 0x2d140668b230a76 0x181626486a6885b) (w 0xcdc4a486cf01a9 0x22444cc83a11066 0x251230ec905132e 0x7dc0fd86cf01aa))) (q (q (w 0x6e206ac33b066e 0x146400741b985e6 0xbec519885b0972 0x6e43a486c50b3a) (w 0xe6c1cf888f137e 0x13fc29780d50742 0x31842d888951102 0x36d228cc4ff0c3a)) (q (w 0x3540dc83990b3e 0x22744cf8833137e 0x26dc4c9890f1362 0x40c33080410a32) (w 0x36fc15c88cb0836 0x14bc44384391e26 0x10b41c084ff0a76 0xae65a2853d019a)))) (q (q (q (w 0x125c26484e9001d 0x10e4381866f1426 0x334591853d0dda 0x373a1c0c42d168a) (w 0x1c0c00784c90f66 0x109a274c53d0dd2 0x13a427684eb0dc6 0x2d1421684390572)) (q (w 0xae671185f50702 0x3e29f853d001d 0x332a1c0c1310de5 0x1fe43b544278dc2) (w 0x10e62d68f0a885b 0x19843d144e98bfa 0x116c58e856a89d7 0x1e5a28cc5c70d5a))) (q (q (w 0x1c0c6b74047808e 0x17d629785508a7b 0x1af20a4c0e90291 0x1dc6ab461d8a06) (w 0x1b8610d88e88d4f 0x12e54f804b13bd 0x333233ec50d0cf9 0x135c5e646e383ea)) (q (w 0xc06c44d78916 0xa02387c5490de7 0x27c15342818f06 0xa066fb87830502) (w 0x61a153c7831d05 0x181a0c3cdf70e1e 0x1e0c37f87510e72 0x1f3434483d08c0f))))))) (q (q (q (q (q (q (w 0x25fc07a8187007e 0x181e6fb870f0c0e 0x4dc0a1817b115d 0x1e0c0c3803f1d2e) (w 0x3d406687ff061e 0x37dc38789770c0e 0x374408d80b281eb 0x29c00c800f1176)) (q (w 0x18244158e190a4e 0xefc3ff80f50892 0xa9c0668607075a 0x2892053c2810f06) (w 0x1fec20283d50256 0x37dc38786010fee 0x29e05383730f06 0x5ba059c69f0031))) (q (q (w 0x2eda07ac3db13d2 0xf344f0417b8a72 0x2c5c36a81ba830f 0xbda140c2530e3a) (w 0x307477042a7900a 0xc4418981fb01aa 0x35619b833b0d9e 0x122c242801f008d)) (q (w 0xcee6748930808f 0x32c4dd85a903cd 0xef444e43d58c6e 0x3d0c3f043bd8ca2) (w 0x1126572893087b7 0x180605382831265 0x223a303c2830655 0x21542d889770c26)))) (q (q (q (w 0x24cc19682831326 0x1a26383861381c6 0xfa0f5c77b03d5 0x49c0ba427d84fa) (w 0x3442db88908e1f 0xedc39cc3730a36 0x1c3e34489790e1e 0x176c3be85290ed9)) (q (w 0x5d401788d70552 0x184c00681270e1e 0x14a63b48350801b 0x1c3e1a683730561) (w 0x36309800d0a51 0x133626684c90929 0xbac75c89b90cb5 0x2b52294c34b0642))) (q (q (w 0x14a41a4840103ea 0x19403c8053007e 0x9923a8c01302d6 0x98c36d86f103ea) (w 0x19403c803f0d4a 0x1a1c13246a582b2 0x197433d83790ebe 0xfc423987170cb2)) (q (w 0xd342db80d087e3 0x98445d8df0869b 0xfc41328223063e 0xfc17789690026) (w 0x31040c5839487e3 0x18c43782dd0162 0x974131822300e2 0xfc40fa8341055a))))) (q (q (q (q (w 0x25a40098011007e 0x1c2a0c5c2ef08e6 0xc7c212826504e2 0x62c0248a23132a) (w 0x100417786a5069a 0x22444b48013080a 0x330c2398751021a 0x62e0ac897903d6)) (q (w 0x92429480791bfd 0x1d440c582eb0686 0x330c0f5801308e6 0x2f3c01f418b82b2) (w 0xbbc18182ff10de 0xc7c1a682648493 0x21bc3e088bb1122 0x9bc12e807103ea))) (q (q (w 0x30c21a0c2ef045a 0x1b0c34a86930b46 0x265428881bf1122 0xddc197886f021a) (w 0x1e4511830902d6 0xbbc1248341007e 0x62c4cb87390802 0x4c44384bf126a)) (q (w 0x25e4661896902b2 0x7e61fe81f88317 0x265413284250dc5 0x1612124c32f063e) (w 0x20dc37880610ec6 0xa6c10588310f5a 0x7e4205834d0492 0x1e40b5810d1122)))) (q (q (q (w 0x330c4b481590026 0x752030c63703d6 0x27242a8825f0b6a 0xac4132810303ea) (w 0xaec4ca41d5869a 0x75444880c70f82 0x3c418686cf0da2 0x8b4028836306ba)) (q (w 0x25a40098061007e 0x23c2030c3cb1986 0x7d4063c86f00ca 0x4343e086a702d6) (w 0x5aa078c1590026 0x31e0ac86a7018e 0x283c4ca82170a8d 0x25a40fa80c70206))) (q (q (w 0x992063c0131986 0x1c5c0ac837914be 0x95c26b41d588e6 0x7fc2da835d1522) (w 0x10944e48a0f0da2 0xd2408181d5132a 0x1040788891018e 0x1844cb83cb1332)) (q (w 0x25e40c58cc312d2 0x4c0fc8274818f 0x7d450740f1848a 0x265408180f103ab) (w 0xfc03c804902d6 0x5640308997018e 0x25e466189690316 0x197437685808093)))))) (q (q (q (q (q (w 0x1860ac871708e6 0x19403c8cd1007d 0x2654109803e818f 0x40c2268a0f00a2) (w 0x7d4063816b00c6 0xd74186826480a3 0xfc448822d069a 0x1441a4823d021a)) (q (w 0xb9c16d8061132e 0x5640248a8505d2 0x330c4b4818b0796 0xd341d4404992f2) (w 0x40c086889103aa 0xf7c029899502d6 0x4c024893511aa 0x25e4661896902b2))) (q (q (w 0x184c344800d0316 0x1241a585468093 0x4c34486130316 0x176c7684013801a) (w 0x340ac801302e6 0x1c1c1de400d8c26 0x3430987670e82 0x4e28d8650801b)) (q (w 0x25ea024c5b11109 0x1464358bb50f1e 0x342030c88910b5 0x36006806389f2) (w 0x222a063c1591bc9 0x1dca078c9650b56 0xc006418b9a1a 0x7ae001898283ab)))) (q (q (q (w 0x7e636b86eb0561 0xc0ffc3bd12f1 0x4dc3668d368417 0xc6c0b78621115e) (w 0x7b434885a90b7a 0x34351800d03ea 0xd240f684a110a6 0xde438780d10bca)) (q (w 0x34105800d0562 0x17941a481ed0942 0x2dac20142138e1e 0x224a11ec5470536) (w 0x97e4ca82498b62 0x82c132c50b0ab9 0x1d040fa821704be 0x25a468a85f8842f))) (q (q (w 0xc478897900e2 0xac600681f504a6 0x12843a082670415 0x82e1a481ed001a) (w 0x22b215dc74103fd 0x34ec15c88691b56 0xaec132827304be 0xac443742658006)) (q (w 0xa6c18181f504ca 0x1b743788217168e 0x84c18f800d0942 0x82c01f834903da) (w 0x85c5a387730b82 0x12840fc8583001a 0x1bc436e834903da 0x22ec052420b8426))))) (q (q (q (q (w 0x64420081a3138a 0xa7c0f687630be2 0x2d1c15b85d4814b 0x342b080a50ee6) (w 0x7b425081f90b06 0x84c098831f0692 0x2d1c1f48217014b 0x34437884a1001a)) (q (w 0x7b410986dd09f2 0x29410542658692 0x7fa052c4f901a2 0x54431180030bf2) (w 0x4c4006818f13f6 0x160c57086dd09f2 0xab418582dd03f2 0x7b452784a10422))) (q (q (w 0x1004109831f0692 0x5aa0c7c265014a 0x30041db81a30386 0x1b842cc41c3843e) (w 0x1004156818f0386 0x9943b980a50422 0x4c41a481f90b06 0x172445740a58426)) (q (w 0xb7c200413192f2 0xc7c1a481ed0536 0x10020c7c0a50426 0x63e1a4818f055a) (w 0x2a5c27c821701a1 0x2d1c1f387ef0ec2 0x1bc418f80a5031e 0x3425082130dba)))) (q (q (q (w 0xd42052c34903da 0xbe6ac8175005e 0x7d4512877d0bbd 0xfc0018bb504c6) (w 0x1941a5800d031f 0xd4427981750116 0x2c3c6ac85d7014a 0x59c00b80de8387)) (q (w 0x5bc6ac800d0ac2 0x1c40c7401789fa 0x2941a5886b12ca 0x59e006803f0386) (w 0x5d44768d590121 0x3400181668123 0x1df40e180170122 0x5c06680ea802f))) (q (q (w 0x59e43088d8802f 0x16c43ae8c7310f5 0x88c2268b94831f 0x395c71e8571132e) (w 0x63c45989350286 0x171c2e788b2831f 0xd2c2a384088387 0x7b605281d502ce)) (q (w 0x34428d818f0019 0x22ec01f801706e6 0x1dbc2e083211446 0x151c17581ed05be) (w 0x2941a581d502ce 0x21bc53e88f0831f 0x222c15c882883f3 0x146c0fc85b100c2)))))))) (q (q (q (q (q (q (q (w 0x29400b837301a2 0x177c0fa803f05de 0x7b41908a231176 0xd2c0ea81670a8e) (w 0x63c0d680f5014a 0x22ec2ef833d068a 0x59c2a381ed1446 0x294190834b03aa)) (q (w 0x63e15c896881eb 0x7b615c841704bd 0x70c0f08cd31019 0x1a6445981431332) (w 0x11341118dee83f3 0x274c2b88e3d132e 0x2384348825f03f2 0x7e649a88b30286))) (q (q (w 0x3a5c4cb87111b05 0x1d2c365872f0d92 0x25a42d285b903f2 0x221c133803f03da) (w 0xfec190834b072e 0x22cc0a1851b1122 0xbac161800d126a 0x34400b80f511c2)) (q (w 0x3435180a506e6 0x1b2461541f9802e 0x1ac2b68841079a 0x17240a1888b1cb2) (w 0x2234442887b03da 0xe5c44380030b62 0x5c1b980d10a36 0xbac161800d03f2)))) (q (q (q (w 0x242035c0a5019a 0x1ac2a484b709fa 0x5bc46884b08123 0x3420f6c06b093e) (w 0x4e05283730026 0x2941b985b101a1 0x225406d8cf683f3 0x12141b2885b089a)) (q (w 0x237c1e3841f1752 0x82e445803f0552 0x74c1e385951af9 0x52c29f811f016e) (w 0x224c05a80db1146 0x82c0fa8a9d00c2 0xd3c63b888b007e 0x108c29f801a80c3))) (q (q (w 0x185a00dc6290436 0x1c044138ae10c5e 0x216c06d801b11ae 0x19e414087110d6a) (w 0x222c28680610cf6 0xd3c1cb803f18ee 0xf431388748037 0x6c3778c7f0882)) (q (w 0xdcc068851b03f2 0x3d41fd83ff002e 0xd3c00681ed00d6 0x294009886105d6) (w 0x6e2d8889a8027 0x4c28d837301a2 0x4e07a877b014a 0x3aa201ec2670121))))) (q (q (q (q (w 0x1b342b585a50b72 0x11540c086450d5a 0x1a444ca4061845a 0x1ae17d81bb037e) (w 0x5c009803d0d45 0x1a8c0064013801a 0xdcc32780d0802f 0x5c00180a50a36)) (q (w 0xa9c40b4017801a 0x2a7428c850d08aa 0x167412688951116 0x221c63485b10b5a) (w 0x7d42a4851b072e 0xdcc068800d062e 0x218417589ef04ce 0x4c18e80a5002e))) (q (q (w 0x163476083b4807b 0xe5c54e89950fa6 0x4c00b831703ea 0x2941b980d1007a) (w 0x1df408984c2802f 0x59c17589ef007b 0x4c18e80170006 0xf2009c00d014a)) (q (w 0x1f7200bc0c10c6e 0xf3c36582090746 0x27a41b18361079a 0x1b43c68173026e) (w 0x3ab4137825d00ca 0xfc4358bb5045a 0x3443be811301be 0x10400b8931014e)))) (q (q (q (w 0xc2e8867712fe 0x4340938561110e 0x3406080130256 0x28842d88978802f) (w 0x5c01ec12b03aa 0xfa00bc0630026 0xec403e404180f2 0x1f618e8aa080f3)) (q (w 0x25f40b380790ced 0x1e600b80130256 0x18245da869117d1 0x1df427580df12f6) (w 0x3440b98079007e 0x1f4498816709ca 0x25f433b846f00f6 0x1e600b80130256))) (q (q (w 0x1e4031803d0025 0x1df406f403d83aa 0x24c407081ff02ce 0xf4516897d00fa) (w 0x4ac0ea8677002e 0x18e0068013021a 0x2ed40dd8a83037d 0x21ac38880eb007e)) (q (w 0x38406881ff00c6 0x59c086803d145a 0x1f4498800d03ce 0x75433b801712fa) (w 0x265a006c0130256 0x24c33680138b52 0x1dec2db889508f6 0x22da00bc0cb02ee)))))) (q (q (q (q (q (w 0x3c645a588e51b12 0x1b5c49c85a9132e 0x25b454a8a6d0926 0x1dec065800d002e) (w 0x38dc00640178e12 0x362445a403d802e 0x265478c8b4b11ca 0x3e4249803d126e)) (q (w 0x1b5c384800d007e 0xf63bd8a6d0dee 0xf40548a0b12d1 0x362a01ec5a90ef6) (w 0xfa031c77b0786 0x24c03cc30f1d2e 0x3445988910286 0x5dc03183e91b2e))) (q (q (w 0x28ea03ec77b0196 0x5dc5f0866d0dae 0x17044de40918196 0xf400b853100fa) (w 0x2ba00bc5a90b6e 0x5dc49a88910056 0x2212015c77b0196 0x2440de840907c6)) (q (w 0x16a42db80170056 0x5dc3bd803d08f6 0x1dec50540178196 0x1dec0498af68057) (w 0x1d042a480cb02ee 0xd4201ec00d061e 0x1f65b48cc307f2 0x338a015c02b0079)))) (q (q (q (w 0x2da46618351094e 0x224a01ec0cb02ee 0x2682052ce370b6e 0xf405288951d26) (w 0x13d436d8c530032 0x3438f877b14da 0x5c04a870d0196 0x1dec07c403d8e3a)) (q (w 0x5c04a870d007a 0xae015803f0e3a 0xf60a7849107f1 0x28343358e37126d) (w 0x2dd40ad8939125e 0x1524006877906a2 0x29b436d803d0056 0x254386877b0e56))) (q (q (w 0xae065871d002e 0x3e46618b6906a1 0x1b6c01e802b0126 0x5dc3bd8a6d0e56) (w 0x5c04a870d0196 0x351c3eb402b8e3a 0x296065815b174e 0xa3407284ef0185)) (q (w 0x2a603f8289060e 0xdec4cb8f1f1329 0xac23d870d0196 0x16a43bd8a350dee) (w 0x5e38e8017012a 0xfc2498cf51281 0x29b437b89a9001a 0x1c7400180950f02))))) (q (q (q (q (w 0x944730402b802e 0x1ee41a8840902ea 0x29407c80c71476 0x1cac01e86d702ee) (w 0x1e0453686db0ef6 0x5c00180950e1a 0x2272052c0cb0e3a 0xd440158b69021e)) (q (w 0xf40528cc31416 0x1dec536872b0db6 0x1e0438680cb001a 0x1c7400b8003012a) (w 0x5c3c082be802f 0xac69784f08057 0xf6602874c8057 0x1d92015cd410055))) (q (q (w 0xfa403180a58b82 0x5dc03c8143115e 0x1c8c01f800d0196 0x2594392893103ce) (w 0x28d404a80170cd6 0x18e38e86f70ef6 0xfe404480ad10d5 0x50c1a8829d0972)) (q (w 0xf2c51280190b82 0x3a0c2ff88af095e 0x2904204888d0ef2 0x24404980870dae) (w 0x221c4bc870914da 0x15844bf80cb02ee 0x1a446f1803f1416 0x3439289310056)))) (q (q (q (w 0x1c740f3806312f6 0x24c1de4079802e 0x32c0bb8079010f 0x1a446f1803f0e82) (w 0x18c4bd800d0056 0x1e600b871d03ce 0x1d040658177010d 0xac3488de3007e)) (q (w 0x79c031897b001a 0x25e2043c0170e3a 0x1c3451a808706f6 0x32c5058079012a) (w 0xac3488de3007e 0x79c031897b001a 0x5e3bd871d002e 0xae49b82b9125d))) (q (q (w 0x37645b48bc70b89 0x1e60ab835080c7 0xfa00bcd2f002d 0x38244cf408784f2) (w 0x3fc6a683508123 0x10bc03088188127 0x159c4d64061830e 0x200457385030976)) (q (w 0x78c3c386f906a6 0xc3c62c81fb03fa 0x2561cd85370a72 0x9c11b863d090d) (w 0x7cc6d187e100de 0x6841cd80951452 0x316444385390a6e 0x204a04ac30f1866))))))) (q (q (q (q (q (q (w 0x113c28486d30e62 0x121c2458b731032 0x1bc65c8027045a 0x204c2848330815b) (w 0x16ea057c7310e8a 0x2bc36988190b12 0x23042b78bb709ba 0x212c056878d0546)) (q (w 0x3cf43ee87e10fc6 0x316451481f31532 0x3372056c30f1866 0x212c12a86d31d62) (w 0x1f743f18ead102a 0x7f40fd830f03c6 0x1a5c2c48414815f 0x3d0c2178b19159a))) (q (q (w 0xc3c62c839b030e 0xbcc24082608183 0x3040578353044a 0xc3c619888708aa) (w 0x3060fe81fb012a 0x2282061c1431c79 0x11b429d8df301ee 0x5c6618eda818f)) (q (w 0x34610282628197 0x39ea06dc0250f39 0x6206fc933013e 0xa5a075c5e30bd2) (w 0x71a07ac71302aa 0xc0b040f780ae 0x4362ed83a681f3 0x13d2089c6e506cd)))) (q (q (q (w 0x1a141c2411f8e26 0x4ae0978848824f 0xda2091c7130245 0x1fc1ab412f8bd2) (w 0x59e3be8a5882c3 0x1f920bbc7371519 0x33432f41c7996e 0x79e3408c9283ab)) (q (w 0x2a20f6c7150859 0x103c21040098012 0x7e638882468153 0x520ffc6610965) (w 0x1bfc01e40158dfe 0x78e0fd81e2807b 0x1a102c6971dcd 0xc1401f4007910e))) (q (q (w 0x82e106803e8413 0xfa106c2ff007d 0x198c01f42118612 0x85e337803e8427) (w 0xfa10dc669007d 0x9a401f421f8602 0x91e138803e846f 0xfa044c089007d)) (q (w 0x23c01f408d811a 0x20e041803e811f 0xfa126c26d007d 0x8fc01f423b8476) (w 0x916122803e847f 0xfa121c243007d 0x85401f420f841e 0x906120803e842b))))) (q (q (q (q (w 0xfa128c277007d 0x9ec01f425f84ea 0x93e129824e807f 0xc2a10ec2530439) (w 0x94c33d426584a6 0x9a6129867884cf 0x2d32129c2530ce9 0x6c41e681b7079e)) (q (w 0xc3c7638ae71866 0x23c24b41b7845a 0x9c63fc850e84db 0x3ab436085c71cbd) (w 0x3b1c0db8c330d8e 0x314411681810eca 0x9d618788ef08aa 0x18ca13bc24306d5))) (q (q (w 0x38435442798e06 0xbe434e427b8ac2 0xa5e26f86c31842 0x1fe214fc2230185) (w 0xa9e0438e470416 0x34b446486eb03f1 0xbec79241f99dfe 0x41c1c842a980e2)) (q (w 0x73c36b86e70dd2 0x17b464488b903a6 0x2e22156c1550e26 0x1ab430e42b18486) (w 0xafe28182f68577 0x134c15b80350439 0x174c1a840358c66 0xade0418f1c843b)))) (q (q (q (w 0x55c16dc04102e5 0x5ca174c35105bb 0x2d4203cc3f900f2 0x87403c42eb829a) (w 0x11545a98bb6843b 0xc0663f827885ff 0xba615b82eb05d1 0x4ec000806f0d19)) (q (w 0x45c1a8406f8fa2 0x56c6948b75174e 0xc16105825e8277 0x3532184c6910a81) (w 0x5941b5430b8082 0x375c4aa41658482 0x90638d853b1aea 0x3b451381351de5))) (q (q (w 0x126468540ed869e 0x1ebc77943179e26 0x5b218bc8e1062e 0x1ad43cf431b80be) (w 0x2b9c1118655034e 0x4dc0a6893511c2 0xd4423c81890202 0xc5c246848f0636)) (q (w 0x232c00780ed1e26 0x4d436e86d90daa 0x3e0928a271de6 0x265218dc397034d) (w 0x6260c4831b0a46 0xc6e4ca8d85132d 0xc2410d82450cb1 0x62442b89950636)))))) (q (q (q (q (q (w 0x1b64465841f001e 0x3b477981350daa 0x289c18b8719133e 0x3e78982b9024a) (w 0x5d2076c1510961 0xc240928135811e 0x1c644cf82b9132a 0x6260928a27062e)) (q (w 0xdc452283f3049d 0x1ec1a881e5064a 0x56c0b88085011e 0xb7c1d98e8e82e3) (w 0xb7e1df8ae3080e 0x199c49a43178796 0x375c530844d026e 0x48c77985e9139e))) (q (q (w 0x1c4c4bc853b132e 0xc244ca4123930e 0xc7637488b88637 0x228477985e90af9) (w 0x267a18fc59111c2 0xc861cb83a1196a 0x88c3758bbf1789 0xf8c38a8d2d1192)) (q (w 0x9060ad8240865f 0x1aac3678c9918e9 0xcf6116818118a2 0x265214cc0830531) (w 0x40c20b43418e06 0x36e40ba43439632 0x23c1a1893505ba 0x224438c899f0742)))) (q (q (q (w 0xd1615c8995001a 0x295c18f8e2d1835 0x15d40b9426d84da 0x16dc4cf426d84da) (w 0x33f43bb8090863f 0x340ad8573126a 0x43c0b986e90e26 0x246006889112f2)) (q (w 0x129418f87771571 0x1b6c13682170122 0x2464bc88910dd2 0x9f410b8bd11329) (w 0x113401c81c70412 0x160446482230476 0x56c0b882dd1a5a 0x267c1d08b19126a))) (q (q (w 0x22444bc810f0e26 0x10cc1e34039801a 0x1ebc29d8d0b1de6 0x5c4236813282e3) (w 0x2652099c53b11c2 0xc8c153417192a6 0x82410682210536 0x86c121803f010e)) (q (w 0x1e678e807884db 0xc8c1b5823b0535 0x205a11dc82f0ff2 0xbac1a842a78576) (w 0xd2610a8086863f 0x1d621a5c44504f1 0xd364ab836b0496 0x4dc05b85871af9))))) (q (q (q (q (w 0x3ab457388b3135a 0x11141a68935079e 0x120443781f50c66 0x1c4281825d0906) (w 0x18444b48261187e 0x265415c87030426 0x1afc361868f0d22 0x267c4cc88e1129e)) (q (w 0xf2c00685610e32 0x25e416a82cd058e 0x63c4ca434d8006 0x25e45e28bb9031f) (w 0xd8e4cb83578006 0xd3616a82cd069a 0xd8e16a82cd06c5 0x62600681890689))) (q (q (w 0x18ac200879f006d 0x84404480e50c5a 0x265443786110e06 0x1a3c34884ff0a22) (w 0x6244b486bf0d86 0xde38c899f11c2 0x26540fa868f0a79 0xdc552825d0d7e)) (q (w 0xd341b1800312f2 0xf2c16382cd05aa 0xb1e00682c30ac2 0xbcc64b82d11549) (w 0x24d44f088b285ab 0xd421a2c3e307d2 0x55c0a685cb0432 0x89449a8d2d1cba)))) (q (q (q (w 0x23840fa825d0446 0xd3630882f30586 0x534347834b06a1 0xb4469686bf02ae) (w 0x25c004434b8446 0x54c2e583510013 0x34b472e8157029a 0x53475b8350812f)) (q (w 0x25c1258db902d6 0x23841a5826100ca 0x21bc30882f30586 0x1c4415c896900d6) (w 0xb544ca8703069a 0x2a7a04bc00d133e 0xd1404b8935044a 0x158438c800312f2))) (q (q (w 0x3400b899d058e 0x8a43578356812f 0x25a204bc097132e 0x2c7c1a884550876) (w 0x397437a8137029a 0x1abc1ab82231a5a 0x25c16e800312f2 0x8c454f4229932e)) (q (w 0x8a21a5c997001a 0xb1c1a5893507c6 0x82404183048453 0x1bc419285cb06a2) (w 0xb7412186dd0dde 0x3d5c43743058562 0x5cc047808912d2 0x24d454f89df026e))))))))) (q (q (q (q (q (q (q (q (w 0xb1c04b8229060a 0x25e47082c3001a 0xa601480271451 0x3d2435e8c6f1c7d) (w 0x2a7c57386b10286 0xa43c58edd1086 0x39c244844f08ae 0x215c437851116f2)) (q (w 0x23c041808912d2 0x26644a780650082 0x267c1878637012e 0x8a600685610e32) (w 0x1f643ba42c79606 0x1a441ec8f43069b 0x2654109834886c7 0x22cc0b98ec306c6))) (q (q (w 0x3438c899f1332 0xdc72489788693 0xbbc10686ab089a 0x184401f86550cb2) (w 0xde2b087110426 0x25a40bc81c30c49 0x1b2436685370ae2 0x25e4055804f0312)) (q (w 0x1a441ec80030706 0x6b40c38037132a 0x2b9c1af83cb0692 0x25c4cc894f058e) (w 0x1c644cf830f0c6e 0xde114800d0ac2 0x40c1138e091121 0x914573813702d6)))) (q (q (q (w 0x267c11480370446 0xde00685610e32 0x1a5c6248567057d 0x1e5c7a180611002) (w 0x78c06d89690f0e 0x2a6458c82b903f6 0x253c1b18c6f132a 0x30cc62c80971332)) (q (w 0xc3c2b08719133e 0xdc0018979001a 0xe22055c13d0286 0x1140f18733032a) (w 0x2b20bcc30f0742 0xe6c0f14195812a 0x1d6a114ca291632 0x2a64437839700ee))) (q (q (w 0x224406d806511e2 0x2ac11481791512 0x253c0a1813d1166 0x267c62c80971332) (w 0x3418785610e32 0x2ae01b800312f2 0x265415c819512d1 0x11437d802716e6)) (q (w 0x1c644cf8999129e 0xc3c62c80970ac2 0x3212013c00312f2 0x1a5c6248969089e) (w 0x1e1c7a182b91002 0x7ec0f18257132a 0x26644a7802703fa 0x25c2b08719133e))))) (q (q (q (q (w 0xc4bc830f18b2 0x3040c7402795ce 0x1c644cf899903fa 0x5e600189790ac2) (w 0x5e479e80ad190d 0x230429c856f09ba 0x26644a78027020a 0x30cc62c8003012e)) (q (w 0xc3c2b08719133e 0x14e414780ae804f 0x8a412a839b1182 0x2b9c0138a291632) (w 0xc3c01b8c330156 0x3404b8999129e 0x158438c899f0c6e 0x128c6aa8968804f))) (q (q (w 0xae43f181e7101a 0x26541cd84dd0b26 0x3be419b856f0ada 0xc4c29c80f31866) (w 0x25e404b8999129e 0x158438c899f0006 0x20647588656806f 0xbbc64b86bf01a2)) (q (w 0x2ae006839718da 0xcdc2c486cb1855 0x79c3e880aa815b 0x2b41cf87e30fba) (w 0x3449a8999129e 0x2b61cd8d688157 0x18dc04b80ab0ad9 0x267c00680ad004e)))) (q (q (q (w 0x3d42055c5610e32 0x30cc51980af83ce 0x253c05586d10a6e 0x2b431b80971332) (w 0x158438c899f001a 0x10c41c389688157 0x7ec40582b90f26 0xce43f187e1132a)) (q (w 0x26644a78c331df2 0x267c0568979012e 0x276a068c5610e32 0x127406886d10956) (w 0xc31b80370156 0x13742b64037801a 0x14c3bf40ab8ade 0x34b40b5832510de))) (q (q (w 0xa3c0a98a1105f6 0x14e01389350386 0x30842278691031d 0xc4bc80530ae2) (w 0x40c2b08719133e 0xae418d4037806e 0x3464bc896900a7 0x1a5c79e8ca70945)) (q (w 0x2bc44140f3901a 0x30cc22b80f31e86 0x15c436485390a6e 0x1af2057c56d13b6) (w 0x1cb20bcc3af03ce 0x14242408a33033a 0x63e7a1858902f2 0x6564a785891019)))))) (q (q (q (q (q (w 0x65418885891049 0x63c75886910d2e 0x25c4cc894f0ac6 0xc06880270c6e) (w 0x158438c899f001a 0xe1c4028430831f 0x1a5c07988170002 0x12f444140018d22)) (q (w 0x117c29c85370002 0x344057818f0ade 0x26644a78003006e 0x267c31b800d012e) (w 0x2942000c5610e32 0x1bbc32d86550436 0xa2414986b50dd6 0xc1415882dd0486))) (q (q (w 0x35c201bc3e30e22 0xc9412588571b72 0x1ac4648d2d10de 0x44bc80d1026e) (w 0x9c49a80370006 0x1c644cf88e10e22 0x342b08017133a 0x170465d80d08003)) (q (w 0x88c1ab86ab0ee6 0xf8c4648d2d0dd6 0x265c00680030e2a 0x158438c899f0002) (w 0x31443668060804f 0x78c06d84550f2e 0x2a6458c896903f6 0x30cc4ca8c6f0572)))) (q (q (q (w 0x31641558143027a 0x9c49a830f1d8e 0x25c4cc894f026e 0x265c006800312f2) (w 0x158438c899f0002 0xc17f80d080c3 0x267c0008997001a 0x2be03085610e32)) (q (w 0x2c7c2e086ab06d9 0x3464b484550ae2 0x88c72e86f50876 0x55c0a68857015e) (w 0x15dc49a83e3004e 0x34001897900c2 0x342013c001132e 0xf8c6968189026e))) (q (q (w 0x9c00089970ac2 0x782030c00312f2 0x14dc271861b097a 0x2edc067857108be) (w 0x267c4cc894f06be 0xc3c04b85610e32 0x44cb8455001a 0x1cc425e8ea8815f)) (q (w 0x26644a785650da6 0x11542b08719133e 0x38fa067c001132e 0x12f44418c310736) (w 0x26f436485370c36 0x26644a786ad019e 0x25c2b08719133e 0x265c22a8027001a))))) (q (q (q (q (w 0x8cc187863b0002 0x50c09e800d132e 0x25e40c48969015e 0x24d42b080010006) (w 0x33e013822300c2 0x2244104820d1851 0x3c041cb83a10802 0x1c8436385c10c36)) (q (w 0x22cc06789f50c82 0xd6c0a1813d068a 0x25a422a80af026e 0x24d418782330312) (w 0x253c001897900c2 0x158438c899f11c2 0x9c0008997001a 0x6244bc40618446))) (q (q (w 0x9c2b089690006 0x10ac6378f00815f 0x253c54f81431d5a 0x2f4401380971332) (w 0x3436383930d9e 0x115432286cd176e 0x1c644cf80af00c2 0x9e00089970ac2)) (q (w 0x24d438a83e309c1 0x2edc2e08137004e 0x191435586cd137a 0x2bc22a806106ae) (w 0x239a000c001132e 0x80c31040278e2a 0x44c340618d36 0x2e8c37e89fc812f)))) (q (q (q (w 0xb7c44840af91c2 0x7f477c80450206 0x88c32c821b0456 0xd7c57383cb079e) (w 0x1c4c4708999129e 0x2bc4ca8c4d1166 0x2e4187871908d6 0x27f436d86d909f2)) (q (w 0x2e64708ba30e32 0x40c0878e8f1121 0x33c0f789c8819f 0x25e2067c995084a) (w 0x23845d180cf002a 0x394471740af815e 0x32e451440d19d16 0x30cc003c00703f6))) (q (q (w 0x4fc187822d1d8e 0x3b1c22340f38272 0xf8c0b2414d9342 0x29605284c48313) (w 0x345d387cd1281 0x1154052418f936e 0x65615c89a8814b 0x4dc57341c392ea)) (q (w 0x97c1a882230532 0x2cc4f141e181fe 0x2ce4ac81770bc6 0x7be05382831261) (w 0x1cfc35a82090535 0xa3e3b6876f080e 0xd6410e81410031 0x5062df83e3191a))))))) (q (q (q (q (q (q (w 0xa4e18a83b90031 0x15da14cc137146d 0x88c57342bf81e6 0xbfe5b088c6858f) (w 0x106020808306a1 0x2bb40b286490225 0x17b41fa8a0919b6 0x5963f9896e8107)) (q (w 0x25944bb8ebd115d 0x153c02343118b52 0x8460b40478212 0x4e4189c7970b2e) (w 0x2c645148507027e 0x14042d58e35008e 0xc3c1aa838d0b36 0x1ab425143158a1a))) (q (q (w 0x166c2d380471e92 0xe340d883cd0ab6 0x424096850d06aa 0x1ab4228412d9632) (w 0x6cc7298e350637 0x4b44ef804b035e 0x14341aa838d1632 0xa861508a4c825b)) (q (w 0xc961e683cf050d 0xc4e2cd83131c69 0x165c189804715a5 0x4e42cd831b1c6a) (w 0x277c02581af0366 0x75c09682a1064a 0x14341aa838d062a 0x14cc33e848a808f)))) (q (q (q (w 0xa451485510042 0x4461aa838d0222 0x4b66c98c890031 0x275a0d7c7490575) (w 0x82430f41b382a2 0x1ddc0de83bf0627 0xd1622489348637 0xf8c35c82e51c5d)) (q (w 0xd265ce82e59d16 0xd5e066831b068a 0x21e473285c101a5 0x9f404188bf0012) (w 0x291410582090dd6 0x3bfc1a880410476 0xf8c0c48c8d02b6 0x1c4c1ab899f1282))) (q (q (w 0xd244974083819a 0xd2449c40d392ea 0x20e04180d28417 0xd264488897008d) (w 0x824128c22304a1 0xf2c5a38673153e 0x1c4c38e8c5b02ee 0x33a1acc00d019a)) (q (w 0x17a42d589ed1616 0x28a41cb81f506b2 0x1c4c1a4810f1796 0xc6c39b8777001a) (w 0x16ac43d40cf819a 0xc6c62680cf1166 0x3c44b440cf819a 0x33418d8083019e))))) (q (q (q (q (w 0x22540eb8314819f 0x265c4d5896d116e 0x334626831b019e 0x3d2067c083001a) (w 0x74c45c81070dd2 0x22fc1f4815501eb 0x26c44ba8047192a 0x20c067899f136e)) (q (w 0x379a041c00d0e26 0x32340ad83510082 0x16a449a40cf8312 0x33c2d48890821f) (w 0x2742087c5b7021e 0x4fe22c813f0466 0x42407d8e3f054d 0x62618785a11632))) (q (q (w 0x8444378749037d 0x16cc4cc818905de 0xd2c0d78970854f 0xe6c15384010796) (w 0x26640c48397073e 0x4fc44385b30b52 0xfa41564189801a 0xa9e2d488b2835f)) (q (w 0xfa40aa85ed01e9 0x43c3898189054e 0x43e2d4896881eb 0x20c08780f50025) (w 0x20e1048b468027 0xef2009cda70025 0x25e44988357019e 0xd6439a8b46819f)))) (q (q (q (w 0x75c69d85c10eda 0x313418d88af111a 0x236438987770e6e 0x3d6009896512f2) (w 0x3bbc55786ab18e9 0x10041778209041a 0x8400f8a28821f 0x97a010c029182e)) (q (w 0x2b9c07382230082 0x2c640fa80db1b46 0x6261cb83ff1532 0x1e346d180ad0fb9) (w 0x2a7c14e81390462 0xa761e58b4713be 0x43c10885c10fe9 0x4fc0c4829d0802))) (q (q (w 0x23640c981af115e 0x3d44c2894712fe 0x25f44bc80cf0042 0x2eba0c4c01312ca) (w 0x6f409f820d053a 0x64c0d78189115e 0x3d44c28021077a 0x251c4bf88d9019e)) (q (w 0x4c4be896512f2 0x16b43a4883c8027 0x4c00640cf8b3a 0x2a2c0b440139b4e) (w 0x323416e804106a2 0x39ea07ac0130006 0x261c07a813f81c6 0x223207ac0130006)))))) (q (q (q (q (q (w 0x4c45458d3b03ae 0xb741358351115e 0x39520b4c979191a 0x145458c888d0c9a) (w 0x4dc0a8810314d2 0x31cc457817302ea 0x25fc0b4893100e6 0x25e4286848900ca)) (q (w 0x25944be897708aa 0xa62039c01301ea 0x82410681c7155e 0x3d638a83e30812) (w 0x8241068b47175d 0xaea0a8c77d037a 0x4142dc8c491c7e 0x174470483a10216))) (q (q (w 0x24c4477830f02a2 0x25fc3be80cd01ea 0x7bc4c28455128e 0xc4b280d90006) (w 0x4c03985fb01b2 0x14146474013801a 0x3d629a8e0480e7 0x5a664480b70031)) (q (w 0x1f20c4c14f06a1 0x40c5d5407d811e 0x1ddc0b98175026e 0x64e009808f077a) (w 0x47c5a3844b0031 0xe5c3bb873713da 0x2445e5803918a6 0x1c4c1a281931122)))) (q (q (q (w 0xe6009807d011e 0xe44cb85ab1129 0xc09f801300fa 0xc6d380d88073) (w 0x2b7201cc0390123 0x7d41078a99168e 0x309c00c40d984fa 0x1ddc39b8959023e)) (q (w 0xc4c3413f819a 0x6be10884008327 0x9ae01c85430025 0x215214cc5a909e1) (w 0x2334278429d8006 0x9ac01c80cd053a 0x9ae21e88988073 0xa76108808d04f9))) (q (q (w 0x36201cc0390019 0x23610b8211011a 0x30c2153c0cd0635 0x1a6434b83770b3a) (w 0x144c6a1829b0d86 0x21ac1778209041a 0x334047808d01b2 0xa9c4c28217128e)) (q (w 0xa9e01c801312fa 0x2a6410681f504f9 0x23c20283970ffe 0xa9c1de8b0b0eee) (w 0x4c10b80cd1262 0xd4213ec03912f2 0x323416e854304d6 0x9f410bc217011e))))) (q (q (q (q (w 0x2ec446426b8026 0x334047815102ea 0x4c01c81ef130a 0x10241068bae84fb) (w 0x2b41cf8a54854f 0x9aa156cb191452 0x85c498426b84fa 0x85e009803904d6)) (q (w 0xa42ce85ad0151 0x25dc4c287e918ca 0x25fc066807d0636 0x85c4bd860d12f2) (w 0xe44be801308f6 0xe6418c878c8053 0x167c054ca33102e 0x9ae0eb80730b5e))) (q (q (w 0x2904202820d0ffd 0x80c13588af07d2 0xef471880450eee 0x1ff45358029111a) (w 0x251c4bf80cd061e 0x25f410b897b0c1a 0x2a2a014c03912f2 0xb741a88013011e)) (q (w 0xe40148931191a 0x33646d5886a8577 0xdd453f85c10633 0x2104307434982b6) (w 0x4dc2d785710ada 0x1ddc1e2832f0b82 0xcbc2d88984865f 0xf8c4bf834912ee)))) (q (q (q (w 0xd4400e82bb111a 0xa44988c8d05ba 0x85c4bd897d0026 0x9f4014c03912f2) (w 0x16fc28b89ca842f 0xe401482171262 0xa7a009c00d0026 0x290401f88af0262)) (q (w 0x13242924029811e 0x26c07286a10582 0x196423984fa8073 0x2be2072cb1b0caa) (w 0x295c00c41318112 0x86c0478d0b025e 0xc6c224421788d6 0x38ba13ec0cd1282))) (q (q (w 0x9f414fc3e30486 0xa0c4cf427d8026 0x5ca13ec27d126a 0x8dc55787730af2) (w 0x8fc3cf84010412 0x8de38886550ca6 0x24d213ec5a904f9 0x9f6009827d053e)) (q (w 0x2e8c0b1c1630a59 0x2b7454c429f8eee 0x1ada15dc25f03ea 0x1b0426f86930d2a) (w 0x83477786c50536 0x19415d82ef0412 0x1dc4242859b182e 0x334286829f1352)))))))) (q (q (q (q (q (w 0xaee1aa838d0026 0x14d409c89c91169 0x143441141098212 0xb061aa838d0042) (w 0xd8454f81b10629 0x40c02a432f861e 0xcbc45f8c95129a 0x26a402ac361026e)) (q (w 0xaec14f8223049a 0x84c1878711019a 0xb02126c50d0026 0x2a7c02589df0212) (w 0x9341e583e90213 0x59400982130c6e 0x25d418d80f0849b 0x9f4066824d01e3))) (q (q (w 0xf2c5858108849b 0x42631b8c4d053e 0xef443c82110261 0x22fc072831503b2) (w 0x57402040e582ca 0xffc5e580d9113a 0xfa408740d9872e 0x3942f68c0901b2)) (q (w 0x93438886111c76 0x334009827d0212 0x1434187805481b3 0xaec041803e80ab) (w 0x305c03280550446 0x42406c89a90ee2 0x4c38880cd02ca 0x32aa02ac24d04fa)))) (q (q (q (w 0x58a041c0cd0dfa 0x15407840d98eee 0x83c1284055819a 0xf2c5a38a9f0412) (w 0x1562d4805481cb 0x2f02057c777015d 0x1e7c20081af05de 0x184411b86ab0d6a)) (q (w 0x265410980e50426 0x267c2db88910666 0x9f402a8969015e 0x4c10b8013019a) (w 0x1bbc07785ca80ab 0xac45f786f51cba 0x3963bb83e30486 0xa6c3cf832706a1))) (q (q (w 0x83410a846f155e 0xfc04386590412 0x39ea043c6110e22 0x15400980cd006e) (w 0x5d40a5804081e3 0x3c400180e28213 0x156006809100aa 0x2a7c02587d10fe1)) (q (w 0xf2c2d7859f102e 0x143406c81d700e6 0x85c6268965115e 0x25e44a3897f0c6e) (w 0x24c418d888d1746 0x154066801301ca 0x76c7138c5a8123 0x8244358b470a26))))) (q (q (q (q (w 0x259410d80290422 0x2234048897701c2 0x1ddc072831b1262 0x25e40098711019a) (w 0x38bc01b402980aa 0x28ca048c3e30486 0x337c1ec8f4305ea 0x203c17884310d22)) (q (w 0x16b42ce8817100a 0x8428681d900e6 0x1040cf816a81b3 0x5540ae810f039e) (w 0x3344578cd907d2 0x1af416582fc81c3 0x10c43488cdf07b2 0x201440787e705e2))) (q (q (w 0x39628688171026 0xe5c0b580f7035d 0x7d45148a990206 0x135457c8b1b04be) (w 0x21ac108808901ca 0x6b406c859d0b5a 0x251c4bf863701c2 0x842b08029130a)) (q (w 0x24c410b896512f2 0x15406680130122 0x1540148979077a 0x21644608edc81c3) (w 0x27842e480c3079e 0x3c622b806881cb 0x3de3e880050f19 0x43e2d68f0b1a75)))) (q (q (q (w 0xa94103827f19bd 0x28a458c80ad0f96 0x16c44608acd0f26 0x43c0b1c5f70263) (w 0x84072850d01ee 0x25fc31b850d0086 0x4c0488931128e 0xab2021c055019a)) (q (w 0x277c08a864d06c6 0x1ea43e882a3000a 0x17dc6b68130822b 0x16c4187811509d2) (w 0x25ea098cc730a26 0x29a474a8245010e 0x744f4816b0206 0x31cc45783e90262))) (w 0xc3c4a3897f0c6e 0x24449885b1111a 0x23c009821b019a 0x21e02a804312ca))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033172055),(1,712789),(2,10847144930335655264275),(3,144294014053360590808371786056683462213638),(4,95118360191109),(5,67707225420293770807672965),(6,52),(7,8265100725005696868448),(9,126458065264680),(10,16980435157),(11,249),(12,14631420108),(13,1116978477884440673),(16,436889299720773637),(19,842273747176308898),(20,9335061424169917259816),(21,959366782899519542),(22,123709488275657),(23,11074175122),(24,123709420920918),(25,103364630364293),(26,4949492320208892321053154258362409),(27,1040449173949005864),(28,4543754984059695882088566936969352),(29,604184865318429938479321612437),(30,9445872513899271200978),(31,1044931881714384936),(32,9799016488),(33,524924360053413156554159857704),(34,262463237633904823839481896966),(35,2515281265274554539460842867826719),(36,819740902477799478),(37,34088551882759),(40,68916593786108188136472617),(41,67707705116686885073625129),(42,116556353413160),(45,9224480036175314411670),(48,563005485335617581),(49,117111478739101),(52,40136872173575),(53,609134203786536521247909814289),(55,8052369180830694199088212418568223),(57,53331615809567),(58,2656412220204165152772),(60,14295687304),(62,118210990153768),(64,923348437818286213),(65,16980435173),(67,524924360053413156552817573905),(68,9731907624),(70,8449514089002360545320),(71,13490004008),(72,127005875257384),(73,118211795288196),(74,20771337584984254931543308019343630364),(75,15034138720),(79,16980287575),(82,9445196884334564794409),(83,16980385847),(84,1182062010135729149805757042325336450314321924),(85,47834259382294),(86,68723436593172),(87,9335092955962701062197),(89,9445872502353526694050),(91,932349587141869713),(92,77380587548292236928876599),(93,671105067646361629),(94,609136323133382041685091147919),(95,927845989125062799),(96,1393940869088796793962869365431262466275581980),(97,423386197419933727),(99,76472749413385053704609954),(100,1843295),(101,968384431340560504),(102,163),(103,309516143240228819983850225708),(104,77380587615849530814611639),(105,8486470657785763266614),(106,2150190455700501301704867608600596),(108,1393940871581362977194799347247953638240542737),(109,3099219652964123844614),(110,62871743390167550533894278),(111,139102583701558),(112,8265109735498116931624),(113,14362001463),(114,16949624555412863758636742565744074756),(117,14967038156),(118,10671546500),(119,139104596975789),(120,47833654894599),(121,2535563674877800246396183631880215),(122,4501446953481548505107),(123,982955222011022847953982242820),(124,8322375767),(125,14647097636781151133702),(127,118211795378312),(131,126457260597391),(132,87421309059112),(134,123710025072726),(135,980486293957030775505751130144),(136,307041169413269381391661105157),(137,8191322751510859112615),(138,297082087974048643629687404177506722168189451082366980),(140,14295474312),(142,959370085394522259),(143,140752925188311),(145,569520125444345700468682031145),(147,4575346525265165926444),(149,981901830580838533),(150,7933018790483367010454),(151,127008023109833),(153,8265109736053241806900),(154,13490094120),(157,14429905053),(159,139103657828567),(160,15101239479),(163,554663333667964613441755398280),(164,10256777031044682653702),(166,626467181525745411985076822057),(168,123705931046952),(174,118208171581587),(175,118209782145156),(176,882795697455374469),(177,2427566482519887181317969500355679991971651407523652616196),(178,13422649441),(179,123705931063453),(180,7527127353424409182353),(184,8265109736053241839712),(187,1139536614706045090),(188,309517654581970785604282466345),(189,463918595274096659),(190,1126026365579485343),(191,65893393982525407459713164),(192,495452588557656105),(195,391845606865674271),(196,118207634522244),(197,619044377067098620131995533446),(198,802217790143783174218726342729),(199,76170259343727459442663465),(200,1004404982089474194),(201,123159664394325),(202,1135024217575620708),(203,40878466961410816243257568673749418006),(206,2150158273491089243907087965470759),(208,25389656068923176257732614),(212,2951807851952473432101),(215,104466222293032),(217,1076447732250574991),(218,470474040419427630577121108108),(219,20771337624602264828622817689350774815),(220,56630217924649),(221,9076829475105120002065),(222,140749300842653),(223,59378527240209),(225,1135024212408041544),(226,563005483322351657),(227,1107986125325435030),(229,3800421122591674408991),(230,2150158273188931589491075288940550),(232,8191210155471250104462),(234,127008492937348),(239,8302016734450324480084),(240,4361245480440631920808846766284840),(241,2150150837085366486082543937691666),(242,127008023060627),(243,4095636594410358423596),(244,7859258841285797322900),(245,136353669906519),(246,9445858996500299088034),(247,139103322144852),(248,9445746393316616364166),(249,247725470450524196),(252,8523395679381341266070),(255,76171329687287030701695109),(258,97927603565741934310375473),(260,11879686184),(261,1139537163991171126),(262,11879702568),(264,11879456808),(265,128108608659496),(269,128108608430120),(270,104465886756996),(271,97318524297256),(272,1026915284114505781),(275,1008892638194090080),(276,2535563670040953260794049395326994),(277,247725470047789063),(279,168797667967603080935804582264696155029510),(282,4990062091780815136696132941717512),(284,33247747683392912806502438),(285,824253300681654312),(286,77380476935361996866814114),(287,127005338427432),(288,8486470664937690087607),(290,127004801294376),(291,128104984256552),(292,1026906485336866913),(295,1035923583015108649),(297,1117020816129425449),(303,792724804889280552),(306,797232803100098601),(307,1117020815994978345),(308,1117020816129196073),(309,144295841802702023878725840546478933721092),(310,571997214337979086298971283496),(311,463901001410486280),(312,6752301060181168767133),(313,711654512695975969),(314,20771337624602265345163182998058082345),(315,1040435979809374248),(316,8707894651364685938852),(317,1139466786656821303),(320,8449153765299250864145),(321,2072759),(322,1153043561941557398),(323,37480611392548597035008028),(325,32038821863774984626946052),(326,95117487751301),(327,633899657575416666079907561512),(328,1139536062668054676),(329,1153048513301020862),(330,7933036810931673301127),(331,901257828989874039778888441897),(332,1135024768069410901),(333,102266259734690),(334,1044945625475588136),(336,5369208877),(337,14647106643980540108804),(339,1153025969084407848),(340,454903698095939601),(341,463926290647785513),(345,1843419),(347,14295277608),(348,15369674953),(350,9003056068993060675757),(351,309517050155981475390159134751),(352,2069045962005017335543813650923526),(354,76169742933987433670213686),(355,91812912341014),(356,8523251542751781896334),(359,382836208453361669),(361,30239925592079),(362,563005482315669545),(365,10067435560),(366,12282028072),(367,77380587615827537025015956),(368,1040445326866243729),(370,1139537163992023223),(372,14295687208),(373,14295687315),(379,97926681115946059326627910),(383,17181712585),(384,8707894644216719245460),(385,104466222538897),(386,1040432130914795560),(388,959335446885081129),(389,14429511720),(392,64685353669676708978761760),(393,140750106271784),(394,2515281263460723034128038809042975),(395,77380587615812143526608959),(396,67405547498309563947139156),(398,74357424408488729143140502),(399,117110270378116),(400,8265100664523161247773),(402,307041168601558598952308432924),(404,549493036447866899),(405,14362787926),(406,117660025880662),(407,2515281263460723034128038809092127),(408,13503503106795610161193),(409,563005484463366197),(413,1135023666544517174),(414,75566055048613599891611689),(415,47832917008403),(416,1103505068303089760),(417,7858875980883054485557),(418,1008922876978626614),(419,1139514621787815964),(422,3910993502291873857566),(423,16443416628),(424,9798992004),(425,360318210316558377),(433,37782843027598988672352286),(434,463918595744276548),(437,104465886920854),(438,1071978769857044646),(439,9076653868809681158276),(442,122060220645559),(446,74357719596932352993378470),(447,9298010295745312423989),(448,75566940623001156504936500),(449,262474118076930293647676858374),(453,105016045478050),(454,1491011),(457,68727664451629),(466,120410818732189),(471,68724845813801),(480,671095724884533289),(482,16980361399),(484,118211795779636),(488,139103523487844),(489,59243416400319521383055493),(490,1135034113918435425),(491,12818235422),(493,122106119953543011462660140),(498,67101913865684573723173006),(501,609136020754317151143476953250),(502,1117015317564457080),(503,999901932285042838),(508,1204360),(518,609136323133165802925433847856),(520,212951378718396210411173224454),(521,2150183033198864486649485104529412),(523,959348092879806524),(524,3726571094802407170065),(525,950348591616016516),(526,15436906723),(531,130857119236286),(532,9003042556542897758381),(535,563003834994483255),(536,11953940565911115702276),(540,119688268305301608875089986),(553,802215372181463478318693154820),(558,262474421489161483201370275844),(559,67625804152854),(560,12027736546106405347334),(561,117107988676740),(564,9297978754047796494389),(570,14899929271),(571,1035941177416278150),(574,1135011021691519029),(575,127008023134343),(598,959380530956247174),(599,117659959279749),(602,1126026915335233695),(606,5167980614),(610,9445732821486113579049),(614,1067465825119158408),(616,232759024621528827622867386372),(620,486440442641662031),(621,12282282143),(627,117111747322013),(637,131402243891334),(652,56631359103055),(654,136347495604278),(661,123159329702032),(674,1040449725382860996),(683,14295793812),(685,17614360195764928077464281604348329988),(687,138005085593748),(699,463901001746030614),(702,122060220711062),(709,64685390333463130842521653),(711,905309846831792274),(735,15101288631),(741,604184562976222496841069330594),(744,117661972529180),(748,118210990080135),(750,100615448461398),(757,963850594338021462),(762,116004181540884),(765,126458200227942),(768,139103322161238),(770,138554371612844),(771,16980295766),(780,1008924526312685596),(781,563017027187785773),(792,9003051565391755378821),(794,9150684064767996665873),(796,140752589349023),(801,1031442526463623316),(803,56629546967087),(806,360322608497287190),(808,116558702551137),(813,69823804902881143901438114),(818,32040260853933970167242781),(824,905324140952739926),(837,97927603565741934780162118),(852,139103657705574),(856,1648378493358686254),(864,61026586763311),(879,138003139313814),(889,123709421158485),(892,2535563662182935433296210846433284),(898,968391031362986036),(899,14430150708),(908,139103255052384),(915,97314161827913),(916,9150296695278269636637),(929,9076843046385531273315),(935,14295416966),(963,1751936540138848260),(964,8191210140077953040531),(966,1787965337157812228),(969,1823994134176776196),(970,17181712529),(971,1842008532686258180),(972,12282134673),(973,1116980128896811128),(975,103915527094429),(976,1044962120432017583),(978,1117015316825890936),(980,3252501),(983,118211795869897),(984,3252503),(986,11879153744),(987,3726625148993387438100),(993,14647093138680357363716),(995,1040432130444902532),(998,3911173669917072728105),(1000,3252519),(1002,131407076188334),(1005,441397847553171511),(1006,1783483730447679532),(1008,1819512527466643500),(1013,14499618272979467206722),(1014,8412201745201760739369),(1017,7181443145),(1023,139100905914530),(1025,3219781),(1026,3252549),(1030,37782953658532082238308398),(1031,3252551),(1032,1031442526463230085),(1033,14942340130748496445506),(1034,218259904036963),(1035,14610298737421724516418),(1036,224307217989731),(1037,216060880781411),(1038,222108194734179),(1039,16040960080),(1040,91818415226921),(1042,2474706541639984282934696663859250),(1045,15369674885),(1046,1117016417612955768),(1050,3187055),(1053,16980418717),(1055,140750106149009),(1056,53332421566486),(1059,8560329707622524969126),(1062,954863736451006548),(1064,9003042498810281795601),(1071,32038784970290135944118294),(1073,48854727042712331440346837525450629124),(1086,76171477175631088907100210),(1087,5460483971288075116553),(1089,20771662155538044358540889757403488302),(1091,67),(1103,25995041347460474903707669),(1106,959348091000528966),(1109,125908377247892),(1117,102266460979345),(1120,51682885427219),(1122,134154713989267),(1124,12282380438),(1125,14295793821),(1133,122602056654880),(1137,77378262682007271071334422),(1143,56630687752199),(1144,22542404427784),(1150,486444288650321940),(1174,887264655956156457),(1186,2150098844208105591415719610859524),(1192,1117012568181407864),(1199,1116972980930379896),(1216,3910993503941007040542),(1233,117111478468741),(1246,463922444504809545),(1248,1108007568553976006),(1249,51682885672982),(1251,4612140928723895885865),(1253,1843408),(1254,108313439240333),(1257,463922444504735766),(1259,131401304367238),(1263,34088551882774),(1264,391847256133115935),(1267,14430126239),(1268,954846142989500446),(1269,15101255863),(1272,1114133),(1277,87421510402190),(1278,140754468896956),(1280,1843422),(1281,1843359),(1283,17247993976),(1288,100617260621974),(1290,1040449725517078678),(1291,262474118076966323544475885574),(1293,1031444175731179726),(1300,30240126828564),(1304,139104663568468),(1305,262470492037476332793191841836),(1308,7933005284632488460420),(1312,17181311135),(1314,104465887019158),(1319,855787295776981137),(1321,1153010575720292497),(1326,123707340374173),(1335,140752589553823),(1338,83021986971678),(1341,110510986133649),(1343,13490110609),(1349,10537205893),(1351,1153060609338491102),(1356,32989040255012),(1357,11990861078954968186946),(1359,34088551882790),(1363,9003056068993060732965),(1364,90713266470932),(1365,1026920778988101686),(1366,53332689657893),(1367,138000387637410),(1368,9224444015624163000482),(1370,1026930674592751688),(1375,53331213467656),(1379,53331213467716),(1380,56628540219439),(1382,232759024621416237632183123972),(1383,454910296977907782),(1384,71335183677961896652873934),(1387,109960827248721),(1388,103364630290565),(1395,30240126844950),(1405,936828446616682629),(1406,9933226007),(1407,436889300593090577),(1408,7181492262),(1409,1114135),(1410,136353804124245),(1411,1108007568553975958),(1414,113260906021007),(1417,136353804877944),(1420,32989040254996),(1423,495452589698629654),(1425,950370033166598281),(1427,436889300727308305),(1428,113811198828698),(1429,134705074331846),(1431,846771848238760081),(1432,3800484189480675614761),(1434,127005875159175),(1443,1564844),(1444,1076464776828543126),(1445,137455464095903),(1447,9445872458365409861673),(1448,14295416979),(1452,1368199),(1455,131407076245671),(1458,17181712465),(1459,122601385664534),(1460,13490167941),(1463,9076838540034976899143),(1465,68726255288356),(1466,1228933),(1468,40136737955848),(1469,40136738152465),(1471,139104864895030),(1472,74961924036119613473325176),(1479,9445872506202756776100),(1484,110511455912069),(1486,16980238519),(1489,139103724609698),(1491,14429905031),(1493,1152951744733560852),(1495,1153025969889755293),(1496,14647138180724011745284),(1497,17181368496),(1498,954842291477291049),(1499,463918595878494230),(1508,963870386419851397),(1509,382838957366747165),(1516,1134986279256465449),(1517,792725353370058887),(1518,900799095143538729),(1519,1026899886588960809),(1523,1139544861982810300),(1530,9445872513900345065681),(1531,12282380447),(1532,2535563673064559194516768942309420),(1534,8412620603609962020880),(1535,1134987380178100348),(1537,122407650373614628820762655),(1539,77380513720764852942020770),(1541,454896551270432809),(1542,7181492294),(1543,563005482785480745),(1547,53331213451272),(1552,7248404551),(1553,91812442480676),(1554,91820294275113),(1555,1153060609606852813),(1558,60479918317645),(1561,562979093835259945),(1563,33539064520726),(1564,1067478468630126740),(1565,74960337508037386373881976),(1566,1116994974048518160),(1568,120410953269398),(1569,2150098843603716459575852614696964),(1570,9445872502903752286414),(1572,309517049233599217014361079812),(1574,16980304031),(1576,463924642386993193),(1578,9150589481488032718968),(1580,391843407506776071),(1581,139104731513022),(1583,140750106263711),(1584,876624),(1585,65893393982525407459688588),(1587,324297107731267590),(1588,16912310332),(1589,436896997979717663),(1590,12617965744),(1591,3910993503941141299230),(1592,3579091728800491675677),(1593,53332152672273),(1594,1126030763626258622),(1596,486444287844851717),(1597,1040453574143418569),(1598,25390246441303524251942918),(1600,1130507972356915350),(1605,56631627227183),(1606,1499283),(1610,1135029716073283614),(1615,9261373532570748764310),(1617,6778626084),(1618,124807321936022),(1620,1135025313731870844),(1621,139104597368994),(1622,1004420926617862174),(1624,68726255132717),(1638,56631627382820),(1644,1004420928631373854),(1647,68726255386672),(1650,9113547359708362563741),(1655,5369077797),(1657,1040453574143320214),(1658,454893802491289620),(1660,70126110207823587592184006),(1661,16980418733),(1664,923341288241266833),(1665,120410550632592),(1669,14698602694),(1672,981886983952621719),(1683,15905456176),(1686,12282282134),(1692,139104731644094),(1693,53332622778400),(1697,59380137852945),(1700,13490184327),(1704,26391030702085),(1709,262463237855265752723526688774),(1714,436900845800628241),(1718,423386197420032007),(1721,86321730297989),(1726,1031444175731146949),(1735,1153043563149664431),(1736,9224371949235441213587),(1740,134154714497157),(1744,1153052361591603359),(1745,3099179116718851145732),(1747,1843415),(1749,53332622434321),(1750,1044962122311262409),(1753,65894021045722573658275973),(1755,91816133935174),(1756,1008923424519667808),(1763,16980476061),(1770,103364630331525),(1772,14295474326),(1775,1108007568553951367),(1781,959374476796403762),(1782,81917643235378),(1785,1139528917520589001),(1790,117108525678728),(1796,562980193548083220),(1799,1040432130780577942),(1801,16980287645),(1803,15101313232),(1810,454896551404675113),(1815,118210252169382),(1817,122060220833975),(1818,15053020599039514230850),(1819,563006585048571945),(1820,144296839433669864773165352837227412168722),(1825,633901773822821833528099201144),(1830,589329584920792348176835461254),(1831,140754468643004),(1833,15089819494550180372486),(1834,32038858784289677948207133),(1837,17614339905927684190041041413173665798),(1842,436900845800644625),(1847,423386198426705951),(1848,454916893846347846),(1854,454917444139032612),(1857,17181712591),(1861,16980492471),(1862,77380586962747860722294825),(1863,9445872501801958482068),(1867,463901001544704022),(1868,1153060606586691772),(1869,103913848479794),(1870,33539064520742),(1871,495452590436966473),(1873,604179119931819685171450945606),(1877,9445872501801958481941),(1878,47832447107091),(1879,1648378493358686247),(1890,5369094183),(1891,463904850171043881),(1899,53332622811168),(1901,1116979029250982008),(1902,252559716987521837668862312452),(1903,262463237744553761983627837444),(1909,9298059812248247607377),(1911,60479649685552),(1916,454892702778335252),(1917,1153060608801603774),(1920,2028404386586195586886435954900998),(1925,119687567288493311217205314),(1929,14295834757),(1934,14295302277),(1938,454892702644117512),(1940,9076870068535266394247),(1950,68723436593188),(1953,68726724976693),(1955,16980418748),(1961,2535573579304956571691883778392108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ab4573814518f9 0x88c5148ca316e6 0xa7401f897b03ea 0x21c4358211011a) (w 0x86c06680911262 0x10c4b2808f0026 0x2614070897700aa 0xa602a89790052)) (q (w 0x4c021c0cd0121 0x1540f78028810f 0x2466d38028811b 0x13c034821110d5) (w 0xf2c1e78edd0812 0x251c0a189e115ce 0x2904603828e80d3 0x1c442f083e91696))) (q (q (w 0x4d44b240e18efa 0x42c07088af00d2 0x174470481050206 0x2444bb877d02a2) (w 0xa40098637019a 0x2344c280871262 0xbb2014c00d00aa 0x8fc1fb80b5043e)) (q (w 0x2d2455840558d6a 0x44a034c28907e6 0xdac5228c750faa 0x327c3b6406980d2) (w 0x13141e58137089a 0x21e3898ec70aee 0x24da046c3cb18b5 0xd1c4978f471662)))) (q (q (q (w 0x3a2c5af8d2c8123 0x16ac17280908217 0x1c4c04680918bd2 0x5dc746814c8227) (w 0x1d04066877701a6 0x24401481130052 0x13b467c40918052 0x2a3c12984a508ca)) (q (w 0x1c74069c177188a 0x1ddc3898029019a 0x147c129849a8227 0x3d1c098ce990116) (w 0xb943bb834710ca 0x36ac3bb811f0032 0x44c2e085e90b56 0x246014871d0122))) (q (q (w 0x229c3bb83d701a1 0x82c62687130122 0x313409f88b48123 0x1cc2cd81cc81a3) (w 0x13406880470362 0x6435584b90302 0x2c041e585e91a72 0x3b1c2bb82ab010e)) (q (w 0x221c3898741045a 0xc3038777023e 0x3a3409f89a0808f 0xc30380470eee) (w 0x1c4c06680d2809b 0xefc09840d18eee 0x6444a8873027e 0x17042f485ab1b56))))) (q (q (q (q (w 0x22dc026896d01a2 0x1ddc626811f008e 0xc303871d0122 0x2aa401d40478052) (w 0xc3436e816b0206 0x232443c8ca517fe 0x6ec1f1815b191a 0x2cc42d489a91282)) (q (w 0x25d201dc7130052 0x1c74134803b0b52 0xcea01dc029008e 0xa52026c475008e) (w 0x147c49b80dd086a 0x219471b808b013a 0x2460148941068a 0x56c09d8a7f10b5))) (q (q (w 0x36ac00c85ab0122 0x1342e085e90bc6 0xee01d81ad008e 0x554026c31d13cd) (w 0x1c4c1ba88a70123 0x4ec43d40d187ae 0x17b464a8cad0b6e 0xee023803b01a2)) (q (w 0x37b445d839718d9 0x23240b7830d0646 0x11c01d829881a3 0x34e2d489b08077) (w 0x28a201dc0470076 0x38d45198e5303ee 0x6c403985a70b36 0x15dc58083cd079e)))) (q (q (q (w 0x8ac443822d1d8e 0xa402380d3061e 0x325402640738076 0xcf2026c713117e) (w 0x15fc2be86e9089a 0x16a402640d38e26 0x15dc09b8ec70796 0x1cc01d8029008e)) (q (w 0xfa438980908077 0xec45b804d8bda 0xee023829900e6 0x42c4cf85b70c31) (w 0x232437580690bd2 0xf8c0c980cd02b6 0x4fc4cf40478076 0x3cc02688b280e7))) (q (q (w 0x265403989971332 0x11c49a85770556 0xec4cb80030326 0x11e6d3803b8052) (w 0x1362bb813701a5 0x1bca039c2e3049d 0x3a3a01dc03b008e 0x24dc2d58885169e)) (q (w 0x3345d180830eee 0xcec49a80290076 0x1b744fe4047926a 0x3345d187771192) (w 0x246023815b0076 0x34e0ad83e303f1 0x32346968d730f8d 0x36ac2d58879113a)))))) (q (q (q (q (q (w 0x267c06985c1192a 0x11c0ad803b0122 0x3ce07d89448123 0x28c11381910345) (w 0x383c12583230776 0x22446468d2d1192 0x17b42f180190b52 0x2442db80d30bd2)) (q (w 0xec066804702b6 0xcd42a781a8808f 0xd42048c30f1632 0x646c88c4108e6) (w 0x2740bf8d008147 0x207c54740fb8952 0x44e38887771b8e 0x20c3bb8e8d1125))) (q (q (w 0x143408980290076 0x3aac67a41138076 0x2e8c041877712d6 0x47e01480cd1116) (w 0x33cc09b808d13bd 0xec3888113023e 0x1cf4051408d808e 0x205c26a80fb0032)) (q (w 0xddc65481390f1a 0xc941438ad913be 0x169c04883970542 0x7641a988790b36) (w 0x44418a850d065e 0xc3c11581ad110e 0x28e2d5889d136e 0x75400c81211b65)))) (q (q (q (w 0x11ac0f28d0b025e 0x23444e80a312ea 0xec01481ad0b56 0x3a3445a408d808e) (w 0xa401d80830eee 0x2cac65540a3989a 0x334051811f08d6 0x20c45a40a38076)) (q (w 0x11c2d580a28107 0x21e45ff816c8147 0x302c08189a90376 0x55418780291632) (w 0x18445b740fb82ba 0x95c4d48eef157e 0x88c5148cf504aa 0x44654f804b0822))) (q (q (w 0x2272089c2a118dd 0x4440898bcb01f6 0x33cc4ba850d06a6 0x28c45f89b702aa) (w 0x158401d8711011a 0x2362d480470052 0x1ddc05780b912d1 0x1f7440c842e8147)) (q (w 0x2c640798e530a9a 0x205407a878c815f 0x2bc1cd87470fba 0xbcc1e78238815f) (w 0x2e618782250d82 0x33d40fe854f16e5 0x221c11580b9015e 0x2be1878c33059e))))) (q (q (q (q (w 0x110c03f821907a5 0x2c414d822706a2 0x1ac4ca886f016a 0x4b467989690666) (w 0x5541f781d302ba 0x224405788b307d2 0x2664051899f0b6e 0x1c4431b80cd011a)) (q (w 0x1ae02380290076 0xa5c3ed854b0909 0x11343a1408d903a 0x7f456782671cfa) (w 0x20e440b808d0c2a 0x4e43c3878d0f26 0x166c1508287186e 0x143419782230122))) (q (q (w 0x18dc38e847b0fe6 0xc3c11582cf110e 0x216a046c0b90b56 0x151428f84c91b8e) (w 0x2e8c08f87771d32 0x40c2fa4091819a 0x12542ec847f083e 0x147c04e846b01ba)) (q (w 0x227443c89750116 0x16ac6d5808d0122 0x11c014803b0e22 0x6425c85ed0b82) (w 0x23603585e90bc6 0x40c44f831710f5 0x20c3bb8cf50b56 0x1c44066808d192a)))) (q (q (q (w 0x11c01485610076 0x20e2d4806b0bda 0x28c45980af133d 0x1ac2f680831332) (w 0xa401d8637008e 0xc303803b9b4e 0xc01d89870532 0xee006803b0de6)) (q (w 0x1f72023c2ef18d9 0x1ae14583cd079e 0x62041cc230cb9 0x15140ea8d0b086e) (w 0x5a2046c46b025e 0x34c0344091826e 0x56c46486eb07c6 0x22ec5ed835080d3))) (q (q (w 0x194418c809d1ae6 0xc8c03485c101d6 0x3234717815b1192 0xa0c4c283e3019a) (w 0x24c401d89790076 0x27ac49840698076 0x2592034c0690076 0x1146798da30042)) (q (w 0x3be411281370272 0x25f454f89df03fa 0x5dc04383cb12f6 0x251c4bf80cd18b6) (w 0x8ac3bb89790e26 0xc3c0148c4d115e 0x21e034803b001a 0x1a3c61c83c112f5))))))) (q (q (q (q (q (q (w 0x22346e383bf184e 0x1ddc39b8d3b03ae 0x25ea04ec0290076 0x2c6467a83971e8e) (w 0xa401d8a7b0206 0xd42051c00d00d2 0x53c0ac85790102 0x21ac04e89650146)) (q (w 0x313445789791b56 0x3ac2e0803b001a 0x7cc0224081810e 0x95c5734087861e) (w 0x8d458c8a9901b6 0x3bbc36286ab0e92 0x308455f409d8a1a 0x2b43a4825b1466))) (q (q (w 0xc3c6198b191452 0x114a051c5ad0b3a 0x2b9c0358259100a 0x2740518da30272) (w 0x8413586150c22 0x2e41878c330456 0x3ca41a840a38b5a 0x2b64355860b01ce)) (q (w 0xe5c35e86211b46 0x389434881fd1df2 0x1944051897b04ce 0x3644be826b10d6) (w 0x259428681b70042 0x30cc4a3897f0e3a 0x28e05c830f0456 0x7fc00c851f00a1)))) (q (q (q (w 0x4bc0ea8b2b1a16 0x1344be808d08d6 0x7144bd404d930a 0x25f42a2841f086a) (w 0x36ac435851f057e 0x28c02685c101d6 0x25e4389856112fe 0x1a40148081130a)) (q (w 0x1a046c03b001a 0x3b1c2bb822d0272 0xe2003c30f0456 0xa6c1a8821900fe) (w 0xfbc0ae879f1176 0xfa40e980b1016a 0x6ec435865102aa 0x22bc4c28713019a))) (q (q (w 0x23466c804d12ca 0x1a44bc8081001a 0x1be201cc0290076 0x3be454f89df01d2) (w 0xe44bd8e2506c6 0x2594286802106a6 0xc3c0468cd9009a 0x26144bc897f001a)) (q (w 0x1a4014803b0102 0x7bc4c240399b4e 0x2612034c03b009b 0x20601d89310506) (w 0x8740eb81211119 0x6b44bc83110f32 0x14e42d6845c811b 0x21042b68571003a))))) (q (q (q (q (w 0x764bf8137109a 0x10f44238c2502c1 0x308444140a38cc2 0x9c2057c2d50d22) (w 0x198405187a105de 0x16b444680af12f6 0x25f4364844d0b62 0x21042b685710012)) (q (w 0x33409b884d003a 0x17240d6894712fe 0x2340688c7310d6 0x21ac04083e3191a) (w 0xa44bc80cd18e6 0xec498803912ee 0x765ba821c8013 0x17042d88acd066d))) (q (q (w 0x74c3a4806700da 0x2ed405f8d4304c2 0x25dc014897910d6 0x34b4111830d0072) (w 0x54c46486eb00b6 0xec45783f50e2a 0x5bc74d8a4e80cf 0x2324186832300ce)) (q (w 0x22bc1fa81530102 0xec49880cd0012 0x3b142ce819c8013 0xfa477d40678a1a) (w 0x1b0c457868f0d56 0x2ed42898c731a86 0x25dc014897910d6 0x2063bb80390076)))) (q (q (q (w 0x11408182df1119 0x25f40f187111452 0x61c2bb83cb1182 0x50c4f085c90172) (w 0x25e44a3897f019a 0xa4004830f18b2 0x1ddc01c803b12ee 0x28e052827a811b)) (q (w 0x2e3a052c77714a5 0x2be3bb869f086a 0x2dc14285e70031 0x15dc318897c8163) (w 0x2bc058813713d2 0x7d44bd86fd19f6 0x29444680870cca 0x22bc1f480a312ca))) (q (q (w 0x26143bb8081011a 0x31644a3897f019a 0x25dc0148009061e 0x2c62040c0390076) (w 0x44c09e806d1b46 0x3164763857704de 0x36c114406d861e 0x88c7568ae704ba)) (q (w 0x1c4430886610caa 0x31644bf806d12fa 0xa044b28353061e 0x25dc01486c30d56) (w 0x31cc2d8803b0072 0x21ac5da80510a26 0x25dc4bc80090102 0x146014803b0072)))))) (q (q (q (q (q (w 0x2a6423087491841 0x1f740f18095101e 0x15dc73788c10ada 0x172405c81870b62) (w 0xc3c6198c590286 0x25ec308809c80db 0x14341878c5919be 0x368c114408d92fa)) (q (w 0x2a6204ec30f18b2 0xcfc756811304aa 0x25f4388808d013a 0x1434010827506a6) (w 0x25e4004808100da 0x25fc4a3803912ee 0x1d2046c0290076 0x4f412e80a383f6))) (q (q (w 0x31642bb822d04de 0x14e40cb40a5861e 0x1844330813d1182 0x7f40fd897b013a) (w 0x310a057c30f12fe 0x9746a88981067e 0x30cc5148a991e7a 0x1d413040b1861e)) (q (w 0x7ec05782251d5a 0x2944be87110162 0xc3c62c894712fe 0x259401c89770052) (w 0x7ec04e40758076 0x15dc1a6813d1e7a 0x2961878c331d8e 0x31bc4ef813714f5)))) (q (q (q (w 0x2bc5148a990206 0xbcc052897d0e22 0x30cc046896500ea 0x1b402880c5061e) (w 0x25dc4bc80090102 0xec014897f0072 0xec4bc80810b62 0x1460348009801a)) (q (w 0x5f4640805900e5 0x2bea02cc15303a6 0x13dc27d80190132 0x1db40ef8157109a) (w 0x2abc13281c703da 0x102431c847d055e 0x16fc52e83e3080a 0x33449887150efa))) (q (q (w 0x1443a080090052 0x354411440698076 0x300c460879300e7 0x15dc4be82930972) (w 0x61c0a183cb0fc2 0x1df462c89e10172 0x25dc028830f1866 0xa44bf89470072)) (q (w 0x29ba03ac0090076 0x368435586c309fe 0x1df403a88af07d2 0x1a601d800900d2) (w 0x101c12a83971531 0x27840a183cb15ce 0x10c4245407585de 0x29ec34b86bb12ca))))) (q (q (q (q (w 0x1e1c09b8f431002 0x2a7c7568ae7069a 0x40c012825504b6 0xe5c6078b191532) (w 0x316403a88af18be 0x25fc5d98931061e 0xe44bb8051128e 0x2ed417c82f305de)) (q (w 0xec01480690efa 0x203435f40098012 0x32014c5cd03ce 0xf8c4a040098012) (w 0xee1878c328073 0x1c4c4e08ddf0315 0x31c2bd40518a76 0x14ec3898df301d6))) (q (q (w 0x10cc1e44069819a 0x3fc51c40818032 0x56c04789a30b02 0xc2c23b408d8a76) (w 0x26638980091382 0x12b40a7804102e9 0x14ec389830b0afe 0x2660048099019a)) (q (w 0x8241068b4707d5 0x7d402240a5819a 0x23c03e81e1113a 0xb341c689b70012) (w 0x4dc4ef8ae70466 0x377c03489b11282 0x2c1c3d780a50a76 0x11600487130132)))) (q (q (q (w 0xba057c07d0091 0xd4404781e10252 0x114057814f0012 0x14ec6ef87af014a) (w 0x2640048713160e 0xe841a18170805f 0xbc49a899f1122 0x24016806900fa)) (q (w 0xb60048e330132 0x28e439e841d0701 0xd3c38280810572 0x2643d7857b005a) (w 0x334004853b0e26 0xbe78e8350805b 0x1bfc29d8d9903a9 0xb415b81d4808b))) (q (q (w 0x88c1be402d8012 0x4dc4ef8ae70796 0x1c4c35984710b0a 0x3932034c0090a76) (w 0x2b9c1e58223084e 0x11fc2bf813706be 0x2463d853b0e26 0x1562034c069061e)) (q (w 0xd4409480510dae 0x14ec6ef857f029e 0x2c9c43240518e26 0x2d1c4ef828d125e) (w 0x4dc22680510796 0x377c2bf814f06a2 0x2704083802d0a76 0x129409187130012)))))))) (q (q (q (q (q (q (q (w 0xb42a4856108ee 0x14ec3898ddf1382 0x53c1a88f130012 0x14ec389857f1bbe) (w 0x22944ba40518012 0x206184893680fb 0x25ac7778259157d 0x2b9c03486ab0612)) (q (w 0x1134022807d0102 0x14ec2bf81371382 0x4a440882670e26 0x31ec016871d03aa) (w 0x267a034c00900a2 0x204403489950612 0x2402281d50252 0x247198051005a))) (q (q (w 0xf2016cda7001a 0x49468040458166 0x1cdc3bb804480a3 0xd42022c0cd0a76) (w 0x3fc01740698252 0x399443c802f8112 0x1144cf8c950616 0xb42ed85c10012)) (q (w 0x56c13b824080fb 0x2966be86428133 0x2be6ec812b0311 0x178c2f485b1110a) (w 0x2401685db126a 0x9ca058c07d0616 0x17040048d3b005e 0xd02017c02d0bda)))) (q (q (q (w 0x36e41d085590686 0xc2c057802f1122 0x178c2ed80090a76 0x2c403e802d0bd2) (w 0x241f18098805f 0xdba017c02f08f6 0x1c1c004407d82be 0x236c016402f805e)) (q (w 0xe5c49689a88133 0x49402880a50aae 0x39940eb8879113a 0x642e08045192a) (w 0x2404c85e90bc6 0x305a028c02f005a 0x107c54c830f10fe 0x2942ab83970102))) (q (q (w 0x14ec09d812503d2 0x11ec01685e30bd2 0x2060048051005e 0x2041848a1b1125) (w 0x178c2f480090a76 0xb401780510b62 0xebc06780d480a3 0x1c1a040c0ad0a1a)) (q (w 0x2652028c00900a2 0x1144cf83091436 0x17a42f187070a76 0x176c028802f0012) (w 0x3c4c049402f805a 0x240228975011e 0x16c44454051805e 0x178c18580af0127))))) (q (q (q (q (w 0xbc004802d0bd2 0x29678983508133 0xc2c04c808f01fe 0x292028c0510012) (w 0x26629d847f03ca 0xe40ad89a300f9 0x26c40c787cd1282 0x26dc02887130132)) (q (w 0xbc4ba82b91352 0x24a022c009008a 0x25ac3818559024a 0xbc004853b0612) (w 0x139c607824880fb 0xb42f485e30032 0x224a049c0090572 0x139c04983a10612))) (q (q (w 0x178c00c807d0572 0x114004802d0bd2 0x116004870700a2 0x265449a83210685) (w 0x3c15c808d1122 0x25a46f9899f0e26 0x178c00c8009005e 0x11401685db0bd2)) (q (w 0x14c4cf400f819a 0x2401789691be6 0x1142f485e30032 0x4cc007802d0bb6) (w 0x176c017804512d2 0x1d52007c009005a 0x2d7c3b5402d8db6 0x116522836b0dd6)))) (q (q (q (w 0x118a028c0a716fd 0x14ec2ac8d990616 0x1012029c9831462 0x1cdc104823d07ba) (w 0xefc5038713037a 0x16ac44d80cd1376 0x14e4dd899d00a6 0x3be44d38a070165)) (q (w 0xd445d3893f061e 0x15646cc81030236 0x26ec4c18a310a76 0x20ec4dd407d819a) (w 0x14c03e85ab1136 0x153c666408d933a 0x226c09d893f19ea 0x3402049c1fd0b56))) (q (q (w 0xaa43db88770206 0x133436f802c8133 0x7942358a151646 0x75462a809912e6) (w 0x226c1df81551baa 0xa42016c0cd0b56 0x226c1df87b70206 0x2664ce89a70b56)) (q (w 0x1d545f3873b1a21 0x32c0d38c390b1e 0xa42052c1e5077e 0x29436d847f1db6) (w 0x26bc016809912e6 0xefc04689a70126 0x14c03e85ab1136 0x102016c9bb133a)))))) (q (q (q (q (q (w 0x14e0ba816f029e 0x7a427383ed18f5 0x303c71b8397135e 0x14ec2ac8703134e) (w 0x16a44c1812500a6 0x267401685b11136 0x302c4d3402d9b4e 0x5c0164053861e)) (q (w 0xe6c1cf87dc805b 0x236066829a80fb 0x1e7a049c0cd155d 0x3343ff4099819a) (w 0x29e066883e814b 0x293a056c0cd0835 0x33432d40af819a 0x2ce0668ba28163))) (q (q (w 0x59a05ac0cd1c1d 0x3340de40b7819a 0x32e066838a818f 0x6d2067c0cd0b95) (w 0x3341f240d1819a 0xde066803681a7 0xc1206ac0cd02a1 0x33415340d9819a)) (q (w 0x3a60668bae81bb 0x8ea075c0cd04d9 0x33401340f3819a 0x33606680e0804f) (w 0x102070c5a91305 0x3d60b9816f022e 0xe0a07dc6ab0469 0x1b5c2af40ff81e2)))) (q (q (q (w 0x6ac2678950820f 0x12d43b980990d66 0xfa43888557020e 0x2642004107874a) (w 0x47e37780bc8223 0xfa410680a50809 0x22f2052c7771482 0x26444dd80a518d6)) (q (w 0x48e4b9850d005a 0x316c74b8711135d 0x22f449f83e9061e 0x26442e085c9078a) (w 0x26ec09185fd005a 0x226a091c9730a1a 0x48c70980a50e52 0x4ae01689bb1626))) (q (q (w 0x281c1f480b30809 0x26ec1878e97135e 0x2ce4dd8b7f0256 0x22f40eb8e131135) (w 0x26ec58981230166 0x4a43cd40b3805a 0x1252091c17302ea 0x17c01e8bf50aa6)) (q (w 0xfe40ba84af12be 0x26440018a3102e6 0x1cdc58981230572 0x23c1aa8a071376) (w 0x24fa01ec02d0166 0x2cc047803d00f2 0x14a01ec02d1626 0xb458980b30572))))) (q (q (q (q (w 0x1ec18f403d807a 0x2c4c029c079010a 0x2cc01e893f005a 0x83411f82c8807b) (w 0x444104808c80f3 0xfa40e0818500f2 0x12d437380bc80f3 0x60c00d40b38e22)) (q (w 0x48c020814b039e 0x172445e83e90b82 0x38401e802d1322 0x1ab454d4111807a) (w 0x4a636286c30d16 0xfec095cb2f168d 0x25cc4e989ae825b 0x2542097c02d1322))) (q (q (w 0x69404c80a11652 0xce03c879b0066 0x2644fd811f0201 0x10429f811d0306) (w 0xb41d2803302d6 0x882019c1250e22 0x8fc12f803f0426 0x8440d780990776)) (q (w 0x1e67328876807f 0x2862d8889b007e 0x2640d5809b00f1 0x2f2405083e7168e) (w 0x16c444d812502d6 0x28645e802d0086 0x22f4050808900f1 0x4bc2d8889b0066)))) (q (q (q (w 0xf408880e112e6 0x5d4092801a8067 0x23c050c0e100f3 0x2732019c03d0066) (w 0x4742ae81a50776 0x260a070c1830a7e 0x15dc49f41118246 0x2fa08ec9af00b2)) (q (w 0x54c00e405b80b6 0x6c01e40bf991a 0x41e09281068037 0x170408e801b07aa) (w 0xf401983e90e82 0xfa4083811c8037 0x1574297856c823f 0x303c4d38703087e))) (q (q (w 0x47c3d2802d1322 0x16c44c1889b024a 0xf4019801b0b52 0x16a408c89828037) (w 0x157420f8c16823f 0x1dc03f83510a7e 0x269c3818dab10ee 0xb44c885c9181e)) (q (w 0x226c09280a100ca 0x22f42d485b11306 0xcc01e89730036 0x2862d481108037) (w 0x21f44e185c10f11 0x303c4d382b91306 0xfa4646893f061e 0xd4401689910e82))))))) (q (q (q (q (q (q (w 0x284042807b0f36 0x260c4e1899080f7 0xb44c885c900f2 0x31cc43b4079917a) (w 0x22f403c808b0143 0xb44c8801b00f6 0x257a00dc033007a 0x3524042879b16a2)) (q (w 0x3bc07940338246 0x29445e8143127e 0xc4dd8a31026e 0x1e6020816a807b) (w 0x6c016803d1321 0x1ee0208dfc807b 0x60c08086dd01c1 0x5ac02080890a7e))) (q (q (w 0x16c44c1889b024a 0x4dc01e80858b52 0x323403d408b8036 0x14744c185b11136) (w 0x22c45e8143127e 0x4dc0168991007a 0x1fc056403d8036 0x390c142407780ee)) (q (w 0x2c9a03dc77719f6 0xaa461e407f8ad2 0x290420289a7075a 0x22f450383e900f6) (w 0x6c09b89910286 0x26ec5898973007a 0x2d4085407b805a 0x1ec49f80ef173a)))) (q (q (q (w 0x26444dd80031462 0x1ee00d8137005a 0xd2045c4550911 0x21dc29582fb1a4e) (w 0x10fc2ae853f00ee 0x26bc30881070f4a 0x4940b580650116 0x16c44c1889b0e06)) (q (w 0x14342f981370b52 0x269c0a188bd12e6 0x6c0168991181e 0x7201ac07b007a) (w 0xd449f8c8d07c6 0x11200ec01b026e 0xf8c0778b9d016a 0x22f40a1893f0e2a))) (q (q (w 0x281c5898a310066 0x4dc4c889bb0006 0x269c15c81ea806b 0xd40168991181e) (w 0x7401e801b005a 0x7615082868037 0x23468882e7028d 0x6bc04d816b071e)) (q (w 0x393a01ac0890422 0x2c4c00d8397140e 0x21201ec9bb005a 0xe8444d83971876) (w 0x6cc0e840458036 0x11203bc3ef0ee6 0x834104808d030a 0x226c1cb83e90802))))) (q (q (q (q (w 0x11600d803d0742 0x69c0d580350141 0x17cc2d48983024a 0xe8444d8397117a) (w 0x2644022801b007a 0x8940f14035805a 0x1c417d826304c2 0x107c2148264808b)) (q (w 0x28cc5bd87030586 0x26cc4ae85ad07aa 0x269c30888770e82 0xe7c1cd88770552) (w 0xe5c20085c70b86 0x6c01e83e9023a 0xb44c885c9117a 0x1ee2e0803512e6))) (q (q (w 0x15c06b8edb01a1 0x100405780d307de 0x1fc03d405787d2 0x15c43b803512e6) (w 0xb44c885c9117a 0xf41d0889b0b82 0x11201ac01b072e 0x1d2436240459182)) (q (w 0x25cc286801b007a 0xe5c1f4840105de 0x1ed4200407b8036 0x1d241ea8125025a) (w 0x21dc1cb80a70e82 0x50c4e989af18e6 0xe8444d807b117a 0xb44c8801b007a)))) (q (q (q (w 0xd601a89730a1a 0x22f203dc3e3017d 0x1ee4c8807b18e6 0x71c02e8edb0f31) (w 0x30f41818307004e 0xf8c636807b10ee 0xb401a893f0e2a 0xf41d0889b072e)) (q (w 0x339403b40278036 0xe84049808d1136 0x26ec108820d0412 0xfa41cb80a50802) (w 0x281c51889fc806b 0x1764c889bb0006 0x26cc76381b918dd 0x172445e8035073e))) (q (q (w 0x6c2e0802d1322 0x337c4d340778a26 0x196423789d680f7 0x18446d68b0d0caa) (w 0x217a03fc7110cc2 0x26bc03f81d3026e 0xbec289807b00ee 0xfa401389b310ee)) (q (w 0x22f401a830f073e 0x170401689910b92 0x2e645c040778036 0x323402c815306d6) (w 0x226c02b8077127e 0xfa401a805d0742 0x26442e085c9117a 0x9c00d8397005a)))))) (q (q (q (q (q (w 0x2c4c0198026806b 0x23c08f4033805a 0xf41d0889b004e 0xc244d340578036) (w 0x15c01e80270572 0x15c4e1898280af 0xd401689910286 0x872019c033117a)) (q (w 0x24fc64683e316d2 0xf41d0889b0066 0x1a200dc0270036 0xce0ba80278236) (w 0x97a01ac2db0e9d 0x46c013804116b2 0x9e41238ad0807b 0x15e38185550dda))) (q (q (w 0x102c01e82b5168d 0x15c03d403d8812 0x13242ab803d05de 0x3a0c27f882d098e) (w 0x26ec30486030566 0x1df400d899d00a2 0xbfa02ec01b133a 0xb458240698efa)) (q (w 0x15a02ec05d1306 0xacc74186051afa 0x20b202bc2091396 0x1de3018609098e) (w 0x272a03dc3550a39 0x1dc465407f8a42 0x2ec44d40779136 0x1446ec816f1376)))) (q (q (q (w 0x21649f801b133a 0x22e38886b30469 0x24e3be8d8f01d1 0x24c1ee80cb18c5) (w 0x385c68185270996 0x14440458b67016e 0x50c17780c500e2 0x30f41d580a68117)) (q (w 0x2140f5409390ee 0x26ea042c02d1322 0x6c4ce80511c12 0x2864168a008137) (w 0xbec79289a71156 0x40c02e887700e2 0x25cc00d899d0136 0x28603f80a08137))) (q (q (w 0x1df4050809b00ed 0x22f203bc01b133a 0x45c3cd80c70116 0x16dc44d877d0242) (w 0xc3c74b89af0c22 0x271c4d3802d1322 0x21409b80771306 0x1444dd893f12e6)) (q (w 0x26e02e801b133a 0x2641dd82d90161 0x3f40f881a70756 0x26c063808b0022) (w 0x26bc308877d10ee 0x22f44e389a71d2e 0x1742db889b016e 0x260c0168991061e))))) (q (q (q (q (w 0x26ec49f813700ee 0x2674042897300a2 0x24c06340118036 0x16dc44d8011018a) (w 0x26ec3be80771306 0x24fc00d899d00a2 0x26740a089828023 0x42016c0110036)) (q (w 0x2672008c02d00f6 0x46008801b00d2 0x6e19a8d5b0671 0x3d2008c0170021) (w 0xc3c0e540178212 0x1463ca885c805b 0xcd200bc125002d 0x176367860b154e))) (q (q (w 0x223a03bc6a91361 0x274a03dc89d013e 0x58a042c45511c6 0x4543df81dd01e2) (w 0x221c01085b101ca 0x30454c408b8a1a 0x4f4055856f10be 0xd4c2d8809d012a)) (q (w 0xebc187806d0042 0x1a5c3f540938a1a 0x1eec41a87bd0662 0x127422782f6812b) (w 0x2563de8803012a 0x322c1028cb107b5 0x204c0948413100a 0x8e2448023102e)))) (q (q (q (w 0x24ca04dc6011325 0x3c4c5409d801e 0x29600789928143 0x29e33f86830fd9) (w 0x2ae637838306b9 0x28a2056c0df1281 0x1212058cb19054a 0x138c4de40b58ac6)) (q (w 0x1b1c3648c491d3e 0x4f430d8201097a 0xc3c47780b11532 0x186a05bc39f08aa) (w 0x115418780b708be 0x26e04d8986816f 0x263205fc00f1311 0x27c02640c181f2))) (q (q (w 0x13638c809b0006 0x223a062c00f12cd 0x1a3c18040c7801e 0x32e79e8f4303ea) (w 0x34661986cb0725 0xd42069c63f1ea5 0x53c0ac80411516 0xba419540d781ea)) (q (w 0x4400780110012 0x44174800881bf 0x8440df886481d3 0x24bc20b803d05de) (w 0x1df4555806908d2 0x3a4056893701aa 0x44004809f0ac2 0x201ec0df0002))))))))) (q (q (q (q (q (q (q (w 0x102a074c0df00d2 0x21c2077c77d0626 0x2b9c1e78edd01e2 0x224c0a189e1020a) (w 0x3ce443896b116a 0x2b9c0c383cf01fd 0x21e445f897513be 0x3cc1018417026e)) (q (w 0x940ba816f0112 0x2c6454c8c690206 0x35406680ef072e 0x2404f803d01d2) (w 0xf600880df0002 0x1c44122805f0cb1 0x2314020405f804e 0x1c0c01a805f02ea))) (q (q (w 0x2401e86110426 0x2de4439403d8022 0x37ac0328089083e 0x25b458c810302ea) (w 0xc3c0778069072e 0xf42fd82e91272 0x606f85610002 0xf619a80db066d)) (q (w 0x314008802f01c5 0x35c071402f8022 0x2941d0834280bf 0xbc15c80bf002a) (w 0x56008805f018e 0x5ac12f8137058d 0x3da017c0890422 0x35942d78f0b01e2)))) (q (q (q (w 0x94081802f10f2 0x221c19a833703ea 0x3e431b8001061e 0x1b04393405f92ea) (w 0x5141f480ab0802 0x84072885f117e 0x3e4000830f110e 0xe741cc8065872e)) (q (w 0x17e4ba863700be 0x49c616881b0651 0x143268eaf0f9e 0x3c2c4228ead067e) (w 0x3dc6d1803d0b8e 0xbc43c80f1159a 0xcd419b81f519de 0x39428680f9061e))) (q (q (w 0x1600088870042 0x4f40a282c11d39 0x14150885f00ca 0x494286802101ca) (w 0x3e44ba805f00f6 0x15841878549110e 0x18dc0008015013e 0x22c08a810e800b)) (q (w 0x221c07285b10a1a 0x1f44431405f8002 0x51401e40658f52 0x35b4268408b861e) (w 0xc3c19b8335004a 0x940328439014b 0x221c19a833718d2 0x19600085b1061e))))) (q (q (q (q (w 0x17e000802100bd 0x50c4f08e5b15cd 0x418785c91ada 0x217c09b80348157) (w 0xe6c1cf830f0156 0x152400a809f00ca 0x40b280050c6e 0x2c0c42f40058c6e)) (q (w 0x2fe18780ab8156 0xe6c05f8119112d 0x42d88065073e 0x196047809f0a92) (w 0xc3c1ce83990155 0x27c419b40ab81f2 0x19408c889d0156 0x5404f8005011e))) (q (q (w 0x69a002c637061e 0x36404688a7030a 0xf5c200820d0412 0x219409581ae802b) (w 0x158401b892f1cca 0x5431b80010b92 0x221200ac005024a 0x38403c40ab806e)) (q (w 0x15405986d90392 0xbb43888125017a 0x1ad4106823f07ce 0xfc5e4816a80ab) (w 0x172473288650112 0xf9c4978055114e 0x18dc0008561006e 0x1400a8099024a)))) (q (q (q (w 0x18dc2d88000802b 0x158400280150156 0x3ac08c8048802b 0x1400a82b9011e) (w 0x250200ac6370002 0x158404f8015006e 0x10c04e4015800a 0x160088005002a)) (q (w 0x4200acd490065 0xb5a002c0050012 0xb4c56486c10c8e 0x25b2019c30f0462) (w 0x144d889ab00be 0x22c0bd81a0806f 0x84151403f91de 0x1f4187888710be))) (q (q (w 0x1562e48e6e8087 0xcc05b803f0086 0x27c01b8455181a 0x22b2021c5b10a92) (w 0x34a00bc88b002e 0x1540618841079e 0x61c2e4814313c2 0x14644b78887002e)) (q (w 0x27c01b80430b62 0x2ab454c40178a92 0x16c400b839f014a 0xddc76f40178a92) (w 0x834104808d0042 0xe5c42f8401027a 0x3592021c30f110e 0x3c0443c8e711e16)))))) (q (q (q (q (q (w 0x94082802f0f1a 0x2a6401f810303ea 0xc3c4438043066e 0x22fc1f4803311de) (w 0xa82019c45500aa 0xe5c20082111dd6 0x202c2d782f68087 0x41401787971dd6)) (q (w 0xfc0fa80250406 0x2c408180431532 0x15445f83e90066 0x3044ba88ef08aa) (w 0x15244438037002e 0x15c4b54017813e 0x942ad80b70406 0x31a454c837701ce))) (q (q (w 0x8241cb837f0082 0x374204840502ea 0x277c5d583cb0206 0xd409b809f110e) (w 0x277c1e58084804b 0x4dc3be802512ea 0x5c0008097006a 0x26c2000c0e3013e)) (q (w 0x5e04f800500ca 0xf3422d806117f1 0x278402a83cf1082 0x21ec44b860d0286) (w 0x9644385b11126 0xbe0008069012d 0x23042cf8ed71c71 0x22742e4805503ae)))) (q (q (q (w 0x940608195117e 0x5408c8017005e 0x23c15c830f013e 0x8a000c0e30002) (w 0x143428c8ac70b5a 0x115449d88870b3a 0x274a00ac0051272 0x25c01a81370192)) (q (w 0x1449c892f002a 0xdb200ac0010a92 0x170436686ab1b6e 0x11544e98bb7163e) (w 0x561748014802f 0x5c013804115f9 0x25d416e8039191a 0x1400a8077015a))) (q (q (w 0x25a00ac09f0002 0x221403480178b62 0x54047811905d2 0xba405640158002) (w 0x24ca00ac001002a 0x4c00a800105d2 0x440078011000a 0x1600780108003)) (q (w 0x44d882ab1351 0x22c404f88be801f 0xaac1e84013800a 0x14000800f00ee) (w 0x28a400d822e801f 0xf3c46081e31532 0x221c4f081870b92 0xc3c00280c10002))))) (q (q (q (q (w 0x6e3038992802b 0x4002822b002a 0x20a00ac30f0a92 0x17bc2338bd9084e) (w 0x6438882e10d66 0x654273800f03fa 0x3e1d280010572 0x95c3ed8567157d)) (q (w 0x1e5c5148cf51032 0x2a7c4ef833f1b46 0x221c089801d1d8e 0xc3c62c80050182) (w 0x428683530042 0x3bbc38880fa8033 0x95412b80770c22 0x2a6401f8ae71352))) (q (q (w 0x143400c808b1c4a 0x403d800f12ea 0xfa400289930a92 0x78a007c0150026) (w 0x472a8399067e 0x1ac412a8eee8033 0x14341a98ec7153e 0x107c02e401d8002)) (q (w 0x11541b2826918a2 0x44000871d0c6e 0x1b4c26080b48047 0x49c011881d0662) (w 0x1e343c98845003a 0x2a400c8b19020a 0x31c41a985c70b86 0x7dc0fd87030a1a)))) (q (q (q (w 0x21c0ca89a90386 0x264c62c800f0cca 0xc3c0608001110e 0x3e00280ad002a) (w 0x14007809f0c0d 0x21e42e08044801f 0x1dc149807f0c06 0x27840c3802d0796)) (q (w 0x1405680c10002 0x5603489750efa 0x13400a8a030025 0x1400780970136) (w 0x28cc402818c801f 0x221c1cd807d0e92 0x2014218840c802b 0x2b9c035822304aa))) (q (q (w 0x167400a8a99007a 0x2e428680210b5a 0x262415c861112ce 0x1c44187822b0a92) (w 0x263401d80070142 0x1e00280110002 0x1a00ac3090001 0x2622003c0150b62)) (q (w 0x400282b90612 0x217c6808090802b 0xf200cc30f072e 0x7618789df0096) (w 0x111421f8a7502d1 0x6400e834d0196 0x1c74381863510da 0x162c4c6803b0a92))))))) (q (q (q (q (q (q (w 0x400a89671162 0x8600880c7000a 0x217c02587b10291 0x389467a836300fa) (w 0xd4c2d880211312 0xfa400a89670a1a 0x144c680071162 0x1e000803b061e)) (q (w 0x22d200ac06d0001 0x2ff2010c8ad0572 0xfa400c40238572 0x23c4011888b17ba) (w 0x8a4081801f1aa2 0xa8c09b813d03f6 0xc3c443807d10be 0x404980210076))) (q (q (w 0x662a48007002a 0x171c39985ad1049 0x15dc420834d0a72 0x22c00e81a1014a) (w 0x316401d88870032 0x1c00a8001061e 0x3ab405140198a92 0x8940f982610a26)) (q (w 0xc3c62c82f306a6 0xcfc633401d8002 0x7f467a8b7306c6 0x24c00e85b10032) (w 0x41878c59002a 0x592003c549000e 0x400380a70572 0x22ac0868602800f)))) (q (q (q (w 0x162c3be83091312 0x1400380970002 0x23040398bb0802b 0xf3c0c387dd0286) (w 0x66000803b13c2 0x222a00ec1251155 0xa4c00e88ab0176 0x1df4034896b12da)) (q (w 0x642e78028803f 0x15dc00f877d00ea 0x50c0c383cb079e 0x5401d888713c2) (w 0x1c04b80010612 0x8200ac00f000a 0x18d402840199406 0x438e88b50e06))) (q (q (w 0x643be8a030022 0x25c0008309002a 0x560078005000e 0x54630877d16c9) (w 0x3c0028007012e 0x113c0378816800f 0x562d68ea308aa 0xac381850d0b3a)) (q (w 0x24ec0008887126e 0x221409280970b92 0x14499800f002e 0x3c0008309000e) (w 0x25428c87ea802f 0x16b42d881dd0f7a 0x143400088871a76 0x20ac07640198b3a))))) (q (q (q (q (w 0x3a00ec01d02d2 0x1400380970092 0x18d443283d7003a 0x1c7449b802b0e06) (w 0x5c45380110002 0x40078309000e 0x21943be8794802f 0x24dc01587030c6a)) (q (w 0x3c00380170612 0x2400880010e3a 0x1400d40078022 0x494338816e801f) (w 0x5ac00585dc802f 0x5c0928c8d0bd6 0x285a005c005000e 0x2624168804f0196))) (q (q (w 0x3bbc130841f0c7e 0x1c457f8b2719be 0x344005886d05f6 0x49400b89670a1a) (w 0x263400383550002 0x1404b888f001e 0x1c01880110012 0x16c4196400b800a)) (q (w 0x3c0058007000a 0x70c31a88788017 0x2c04f80010e3a 0x3e38186150022) (w 0x54c26d882102d5 0x21a45ee8c730042 0x494000800b000e 0x221c2e48014802f)))) (q (q (q (w 0x42ce800706aa 0x16c0e940158016 0x23242e087150dd6 0x21741f081530032) (w 0x3c00b8635002a 0xc003871d15ae 0x5943818615024a 0xae400880010016)) (q (w 0x4943cc8006802f 0x5e0028097002e 0x25d40b782eb0589 0x1f0a00dc12506aa) (w 0x23f463c807d0b5a 0x7f460782d516e6 0x6c031896b156a 0x29c04f8003000e))) (q (q (w 0x26a200dc0010016 0x45ec88790832 0x1a5c0338260803b 0x2f7c6a18b2700e2) (w 0x29c003835510e2 0x11a00fc0010016 0x7c6078cdf072e 0x14340008007003a)) (q (w 0x136200fc005012e 0x18840bc86cd0b8e 0x1a4416a8e371e7a 0x1434005800103fa) (w 0x6c3cc801e8043 0x27c0038125002e 0x5e0058005012e 0x5c00380531115)))))) (q (q (q (q (w 0x4442880008037 0x55c59a8894803f 0x5408180270102 0x14340008007110e) (w 0x1ec44b801b0e06 0x5600b8005012e 0x33c057864b0579 0xc8c02c8773096a)) (q (w 0x170465286eb0de2 0x640a984db1422 0x1c541f1801510f6 0x1854381801f10b6) (w 0x1c44b807b0006 0x25c000800b0036 0x224a001c017000a 0x1ec00d80030042))) (q (q (w 0x5040028097002e 0x14c4ba4003800e 0x16c4005809f000e 0x5600280970006) (w 0x2c04f800f0039 0xc345fb400f802a 0x75c0cd83370026 0x25c0018d3b0332)) (q (w 0x5600a8007000a 0x1640b5824b004d 0x1724009815309b6 0x32345ff80150b82) (w 0xd54000800f0072 0x1404b800b013e 0x1404b85b1000e 0x50400340018006)))) (w 0x3400880090002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h46 h52 h56 h58 h59 h63 h64 h76 h80 h92 h96 h108 h120 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,Z900,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩,⟨⟨Z180,Z3943,Z180,Z180⟩,(R u21 Z1046 21),Z1825,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z455,Z4023,Z455,Z455⟩,Z1214,Z2016,(R u121 Z2979 121)⟩,⟨⟨(R Z643 u5 5),Z4119,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1458 21),(R Z2220 u108 108),(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,Z934,Z1723,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z291,Z3962,Z291,Z291⟩,(R u21 Z1078 21),(R u37 Z1879 37),Z2797⟩,⟨⟨(R u76 Z496 76),Z4043,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u121 Z1271 121),Z2052,Z3089⟩,⟨⟨Z705,Z4141,Z705,Z705⟩,Z1519,(R u46 Z2335 46),Z3375⟩⟩,⟨⟨⟨Z88,Z3818,Z88,Z88⟩,Z970,Z1756,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z349 u69 69),Z3981,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1128,(R u37 Z1911 37),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨⟨Z530,Z4063,Z530,Z530⟩,Z1322,(R u121 Z2102 121),Z3158⟩,⟨Z761,Z1543,Z2382,Z3472⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3900,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1788,Z2676⟩,⟨⟨(R Z403 u80 80),Z4000,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1166 85),(R u37 Z1971 37),(R u121 Z2936 121)⟩,⟨⟨Z555,Z4099,Z555,Z555⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2170,(R u127 Z3246 127)⟩,⟨(R (R Z803 u12 12) u32 32),(R u96 Z1585 96),(R u127 Z2418 127),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,Z908,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R (R (R Z2487 u80 80) u108 108) u110 110)⟩,⟨⟨(R u76 Z184 76),Z3948,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1060 85),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z469,Z4027,Z469,Z469⟩,(R u96 Z1225 96),(R u56 Z2023 56),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z651,Z4125,Z651,Z651⟩,(R Z1470 u157 157),(R u46 (R u37 Z2278 37) 46),Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,Z943,Z1728,Z2583⟩,⟨⟨Z305,Z3967,Z305,Z305⟩,(R u21 Z1085 21),(R u101 Z1891 101),(R Z2803 u120 120)⟩,⟨⟨(R u76 Z500 76),Z4048,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1282,(R Z2061 u120 120),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4146,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,(R u96 Z1527 96),(R u46 Z2341 46),Z3415⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3824,(R u1 Z101 1),(R u1 Z101 1)⟩,Z981,Z1761,Z2626⟩,⟨⟨Z360,Z3985,Z360,Z360⟩,(R u21 Z1132 21),(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨(R Z534 u12 12),Z4082,(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1335 u92 92),Z2117,(R u46 Z3178 46)⟩,⟨Z768,Z1551,Z2389,Z3493⟩⟩,⟨⟨⟨Z148,Z3906,Z148,Z148⟩,Z1021,Z1798,Z2683⟩,⟨⟨(R u1 Z408 1),Z4004,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z593 76),Z4105,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1384,Z2188,(R u127 Z3258 127)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u127 (R u96 Z1589 96) 127),(R u127 Z2425 127),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,Z923,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121)⟩,⟨⟨Z190,Z3952,Z190,Z190⟩,(R u85 Z1065 85),Z1854,(R u56 Z2764 56)⟩,⟨⟨Z479,Z4034,Z479,Z479⟩,(R u57 Z1242 57),(R u56 Z2030 56),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R Z670 u69 69),Z4130,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1490 85),(R u37 Z2290 37),Z3323⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,Z1737,Z2591⟩,⟨⟨Z331,Z3971,Z331,Z331⟩,(R u85 Z1105 85),(R u101 Z1896 101),(R Z2832 u63 63)⟩,⟨⟨Z504,Z4054,Z504,Z504⟩,Z1296,(R u57 Z2067 57),(R u57 Z3111 57)⟩,⟨⟨Z730,Z4152,Z730,Z730⟩,Z1533,(R u46 Z2345 46),Z3425⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,Z988,Z1771,Z2639⟩,⟨⟨Z373,Z3992,Z373,Z373⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z543 76),Z4086,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1339,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3207 u110 110)⟩,⟨(R Z774 u80 80),(R (R Z1575 u32 32) u63 63),(R Z2406 u63 63),Z3501⟩⟩,⟨⟨⟨Z160,Z3910,Z160,Z160⟩,Z1028,Z1808,Z2693⟩,⟨⟨(R u1 Z420 1),Z4012,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1188,(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4109,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R Z1391 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u127 Z3262 127)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1596,Z2430,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,Z928,(R u101 (R u65 Z1698 65) 101),Z2548⟩,⟨⟨Z286,Z3956,Z286,Z286⟩,(R u85 Z1073 85),(R Z1869 u108 108),(R u56 Z2768 56)⟩,⟨⟨(R u76 Z488 76),Z4039,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u57 Z1254 57),Z2044,(R u121 Z3040 121)⟩,⟨⟨(R u46 Z684 46),Z4135,(R u46 Z684 46),(R u46 Z684 46)⟩,Z1506,(R Z2325 u110 110),Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,Z962,Z1752,Z2606⟩,⟨⟨Z343,Z3975,Z343,Z343⟩,(R u85 Z1109 85),Z1905,(R Z2855 u120 120)⟩,⟨⟨Z524,Z4058,Z524,Z524⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨⟨(R Z745 u143 143),Z4159,(R Z745 u143 143),(R Z745 u143 143)⟩,(R u96 Z1539 96),(R u46 Z2349 46),Z3449⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3872,(R u65 Z126 65),(R u65 Z126 65)⟩,Z995,Z1775,Z2644⟩,⟨⟨Z398,Z3996,Z398,Z398⟩,(R u85 Z1156 85),(R u37 Z1960 37),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z547 76),Z4092,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1355,(R (R Z2166 u108 108) u110 110),(R u127 Z3239 127)⟩,⟨Z786,(R u96 Z1580 96),Z2413,Z3517⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3916,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1039 u92 92),Z1817,(R Z2698 u120 120)⟩,⟨⟨(R u65 Z440 65),Z4018,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u56 Z1195 56),(R u101 Z1999 101),(R u121 Z2975 121)⟩,⟨⟨Z621,Z4115,Z621,Z621⟩,(R u21 Z1449 21),Z2214,(R u127 Z3296 127)⟩,⟨Z896,(R u96 Z1634 96),Z2444,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,Z901,(R u96 (R Z1654 u92 92) 96),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,⟨⟨(R u76 Z181 76),Z3944,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1050 21),Z1831,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,(R u96 Z1216 96),(R u56 Z2017 56),(R u121 Z2980 121)⟩,⟨⟨Z645,Z4121,Z645,Z645⟩,(R u21 Z1461 21),(R Z2221 u108 108),(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R u1 Z39 1),(R u1 Z39 1)⟩,Z936,Z1724,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z293,Z3963,Z293,Z293⟩,(R u21 Z1080 21),(R u37 (R Z1888 u5 5) 37),Z2798⟩,⟨⟨(R u76 Z497 76),Z4044,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u121 Z1274 121),Z2055,(R Z3099 u108 108)⟩,⟨⟨(R Z718 u80 80),Z4142,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1520,(R u46 Z2336 46),Z3385⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3820,(R u1 Z90 1),(R u1 Z90 1)⟩,Z971,Z1757,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z352 u69 69),Z3982,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1129,(R u46 (R u37 Z1913 37) 46),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z531,Z4079,Z531,Z531⟩,Z1331,(R u121 Z2106 121),(R u46 Z3166 46)⟩,⟨Z763,Z1544,Z2383,Z3475⟩⟩,⟨⟨⟨Z139,Z3901,Z139,Z139⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1791,Z2677⟩,⟨⟨(R Z404 u80 80),Z4001,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1167 85),(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨⟨Z557,Z4100,Z557,Z557⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2181,(R u127 Z3247 127)⟩,⟨Z830,(R u127 (R u96 Z1586 96) 127),(R u127 Z2420 127),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,Z920,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2488⟩,⟨⟨(R u76 Z185 76),Z3949,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1061 85),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z476,Z4028,Z476,Z476⟩,(R Z1231 u120 120),(R u56 Z2025 56),(R u121 Z3027 121)⟩,⟨⟨(R Z666 u69 69),Z4126,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1475 85),(R u46 (R u37 Z2281 37) 46),Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,Z944,Z1732,Z2588⟩,⟨⟨Z308,Z3968,Z308,Z308⟩,(R Z1102 u150 150),(R u101 Z1892 101),Z2806⟩,⟨⟨(R u76 Z501 76),Z4051,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1288,(R Z2062 u120 120),(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4148,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,(R u96 Z1529 96),(R u46 Z2342 46),Z3417⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,Z982,Z1763,Z2627⟩,⟨⟨Z363,Z3986,Z363,Z363⟩,(R u21 Z1133 21),(R u101 Z1935 101),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z539 76),Z4083,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1336 u92 92),(R u46 Z2122 46),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z771 u80 80),Z1553,Z2391,Z3495⟩⟩,⟨⟨⟨Z151,Z3907,Z151,Z151⟩,Z1022,Z1799,Z2687⟩,⟨⟨(R u1 Z411 1),Z4006,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1171 85),(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4106,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R Z1388 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 Z3259 127)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1591,Z2426,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,(R u37 (R u1 Z1677 1) 37),Z2537⟩,⟨⟨(R Z272 u5 5),Z3953,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1066 85),(R Z1865 u108 108),(R u56 Z2765 56)⟩,⟨⟨(R Z480 u12 12),Z4036,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u57 Z1245 57),(R u56 Z2031 56),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,(R u85 Z1493 85),(R u37 Z2291 37),Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R u65 Z66 65),(R u65 Z66 65)⟩,Z956,Z1749,Z2592⟩,⟨⟨Z332,Z3972,Z332,Z332⟩,(R u85 Z1106 85),(R u101 Z1898 101),(R u127 Z2849 127)⟩,⟨⟨Z505,Z4055,Z505,Z505⟩,Z1305,(R u57 Z2070 57),(R u57 Z3112 57)⟩,⟨⟨Z731,Z4156,Z731,Z731⟩,Z1536,(R u46 Z2346 46),Z3427⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,Z989,Z1772,Z2641⟩,⟨⟨(R Z376 u136 136),Z3993,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1143 21),(R Z1957 u110 110),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u76 Z544 76),Z4087,(R u76 Z544 76),(R u76 Z544 76)⟩,(R Z1340 u92 92),Z2152,(R Z3208 u110 110)⟩,⟨(R Z775 u80 80),(R (R Z1576 u32 32) u63 63),(R Z2408 u63 63),Z3503⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3911,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1031,Z1811,(R Z2694 u120 120)⟩,⟨⟨(R Z429 u137 137),Z4013,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u56 Z1189 56),(R u101 Z1996 101),(R u121 Z2945 121)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4111,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R Z1392 u92 92),Z2209,(R u127 Z3263 127)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u127 Z1597 127),Z2435,Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3668,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z929,(R u101 (R u65 Z1703 65) 101),Z2551⟩,⟨⟨Z287,Z3958,Z287,Z287⟩,(R u85 (R Z1075 u69 69) 85),(R Z1870 u108 108),Z2771⟩,⟨⟨(R u76 Z489 76),Z4040,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1256,Z2046,(R u121 Z3041 121)⟩,⟨⟨(R u46 Z687 46),Z4136,(R u46 Z687 46),(R u46 Z687 46)⟩,Z1507,(R u46 Z2330 46),Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3814,(R u65 Z70 65),(R u65 Z70 65)⟩,Z967,Z1753,Z2607⟩,⟨⟨Z344,Z3976,Z344,Z344⟩,(R u85 Z1110 85),(R u37 Z1906 37),(R u56 Z2875 56)⟩,⟨⟨Z525,Z4059,Z525,Z525⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2093 121),(R u121 Z3138 121)⟩,⟨⟨(R Z747 u143 143),Z4165,(R Z747 u143 143),(R Z747 u143 143)⟩,(R u96 Z1540 96),(R u46 Z2351 46),Z3469⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3896,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1001,Z1782,Z2645⟩,⟨⟨(R Z400 u80 80),Z3997,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1157 85),(R u37 Z1961 37),(R u121 Z2933 121)⟩,⟨⟨(R u76 Z548 76),Z4094,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1358,(R Z2167 u108 108),(R u127 Z3240 127)⟩,⟨Z792,(R u96 Z1582 96),(R u127 Z2414 127),Z3519⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3940,(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z1040 u92 92),Z1818,(R Z2699 u120 120)⟩,⟨⟨(R u65 Z441 65),Z4020,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u56 Z1201 56),(R u101 Z2000 101),(R u121 Z2976 121)⟩,⟨⟨Z622,Z4116,Z622,Z622⟩,(R u21 Z1452 21),(R Z2217 u108 108),(R u127 (R u96 Z3297 96) 127)⟩,⟨Z897,(R u96 Z1636 96),(R u46 Z2450 46),Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,Z903,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R (R Z2485 u80 80) u110 110)⟩,⟨⟨(R u76 Z182 76),Z3945,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1057 21),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z465,Z4025,Z465,Z465⟩,(R u96 Z1219 96),(R u56 Z2019 56),(R u121 Z2981 121)⟩,⟨⟨Z647,Z4122,Z647,Z647⟩,(R u21 Z1462 21),Z2222,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3746,(R u1 Z43 1),(R u1 Z43 1)⟩,Z941,Z1726,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z296 u69 69),Z3964,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1081 21),(R u101 Z1889 101),Z2799⟩,⟨⟨(R u76 Z498 76),Z4045,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u121 Z1277 121),(R Z2058 u120 120),(R Z3100 u92 92)⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4143,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,(R Z1521 u32 32),(R u46 Z2339 46),Z3390⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3821,(R u1 Z91 1),(R u1 Z91 1)⟩,Z972,Z1758,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z353,Z3983,Z353,Z353⟩,(R u21 Z1130 21),(R u46 (R u37 Z1914 37) 46),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z532,Z4080,Z532,Z532⟩,Z1332,(R u121 Z2109 121),Z3167⟩,⟨Z766,Z1545,Z2386,Z3488⟩⟩,⟨⟨⟨Z141,Z3902,Z141,Z141⟩,Z1016,Z1796,Z2681⟩,⟨⟨(R Z405 u80 80),Z4002,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1168 85),(R u37 Z1973 37),(R u121 Z2938 121)⟩,⟨⟨Z558,Z4103,Z558,Z558⟩,(R (R Z1367 u59 59) u155 155),Z2183,(R u127 Z3256 127)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u96 Z1587 96),Z2421,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,Z1659,(R u57 Z2490 57)⟩,⟨⟨Z186,Z3950,Z186,Z186⟩,(R u85 Z1062 85),Z1847,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z477,Z4029,Z477,Z477⟩,Z1235,(R u56 Z2028 56),(R u121 Z3028 121)⟩,⟨⟨(R Z668 u69 69),Z4127,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1481 85),(R u46 (R u37 Z2284 37) 46),Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3757,(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,Z1734,Z2589⟩,⟨⟨Z309,Z3969,Z309,Z309⟩,(R u85 Z1103 85),(R u101 Z1894 101),(R u56 Z2812 56)⟩,⟨⟨Z502,Z4052,Z502,Z502⟩,Z1293,(R Z2063 u120 120),(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z724,Z4149,Z724,Z724⟩,(R u96 Z1530 96),(R u46 Z2343 46),Z3420⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,Z983,Z1765,Z2629⟩,⟨⟨Z370,Z3990,Z370,Z370⟩,(R u21 Z1140 21),(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z541 76),Z4084,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1337 u92 92),(R u46 Z2124 46),(R Z3205 u110 110)⟩,⟨(R Z772 u80 80),Z1565,Z2395,Z3496⟩⟩,⟨⟨⟨Z153,Z3908,Z153,Z153⟩,Z1025,Z1800,Z2688⟩,⟨⟨(R u1 Z414 1),Z4007,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1180,(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4107,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,(R Z1389 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 Z3260 127)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u127 Z1592 127),(R u127 Z2427 127),Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,(R u37 (R u1 Z1678 1) 37),Z2541⟩,⟨⟨Z284,Z3954,Z284,Z284⟩,(R u85 Z1068 85),(R Z1866 u108 108),(R u56 Z2766 56)⟩,⟨⟨(R Z481 u12 12),Z4037,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u57 Z1248 57),Z2033,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨(R u46 Z678 46),Z4133,(R u46 Z678 46),(R u46 Z678 46)⟩,Z1496,(R u101 Z2317 101),Z3326⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R u65 Z67 65),(R u65 Z67 65)⟩,Z957,Z1750,Z2593⟩,⟨⟨Z334,Z3973,Z334,Z334⟩,(R u85 Z1107 85),(R u101 Z1901 101),(R u127 Z2850 127)⟩,⟨⟨Z510,Z4056,Z510,Z510⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2074 57),(R Z3129 u63 63)⟩,⟨⟨Z740,Z4157,Z740,Z740⟩,(R u96 Z1537 96),(R u46 Z2347 46),Z3428⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3870,(R u65 Z118 65),(R u65 Z118 65)⟩,Z990,Z1773,Z2642⟩,⟨⟨(R Z377 u136 136),Z3994,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1144 21),Z1958,(R u121 Z2930 121)⟩,⟨⟨(R u76 Z545 76),Z4088,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1341,(R (R Z2164 u108 108) u110 110),(R Z3209 u110 110)⟩,⟨Z779,(R (R Z1577 u32 32) u63 63),Z2409,Z3505⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3913,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1036 u92 92),Z1813,(R Z2695 u120 120)⟩,⟨⟨(R u65 Z434 65),Z4014,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u56 Z1192 56),(R u101 Z1997 101),(R u121 Z2973 121)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4112,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,Z1393,Z2211,(R u127 Z3293 127)⟩,⟨Z883,(R u127 Z1598 127),(R u46 Z2437 46),Z3604⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,Z930,(R u101 (R u65 Z1704 65) 101),Z2560⟩,⟨⟨Z288,Z3959,Z288,Z288⟩,Z1076,(R u37 Z1873 37),Z2778⟩,⟨⟨Z492,Z4041,Z492,Z492⟩,(R u121 Z1265 121),Z2048,Z3052⟩,⟨⟨(R u46 Z689 46),Z4138,(R u46 Z689 46),(R u46 Z689 46)⟩,Z1517,(R u46 Z2332 46),Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,Z968,Z1754,Z2610⟩,⟨⟨Z346,Z3978,Z346,Z346⟩,(R u85 Z1111 85),(R u46 (R u37 Z1907 37) 46),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z528,Z4060,Z528,Z528⟩,Z1319,(R u121 Z2096 121),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R Z748 u143 143),(R u96 Z1541 96),(R u46 Z2353 46),Z3470⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3897,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1785,Z2646⟩,⟨⟨(R Z401 u80 80),Z3998,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1158 85),(R u37 Z1969 37),(R u121 Z2934 121)⟩,⟨⟨Z551,Z4097,Z551,Z551⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2168 u110 110),(R u127 Z3242 127)⟩,⟨(R (R Z798 u12 12) u32 32),(R u127 (R u96 Z1583 96) 127),Z2415,Z3521⟩⟩,⟨⟨⟨Z177,Z3941,Z177,Z177⟩,(R Z1041 u92 92),Z1819,Z2700⟩,⟨⟨(R u65 Z443 65),Z4021,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1203 u32 32),Z2009,(R u121 Z2977 121)⟩,⟨⟨(R Z640 u5 5),Z4117,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u21 Z1455 21),(R Z2218 u108 108),(R u127 (R u96 Z3300 96) 127)⟩,⟨Z898,(R u96 Z1641 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3637,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,(R u96 (R Z1656 u80 80) 96),(R (R Z2486 u80 80) u108 108)⟩,⟨⟨Z183,Z3947,Z183,Z183⟩,(R u21 (R Z1059 u5 5) 21),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z466,Z4026,Z466,Z466⟩,(R u96 Z1222 96),Z2022,(R u121 Z2982 121)⟩,⟨⟨Z648,Z4124,Z648,Z648⟩,(R u21 Z1467 21),Z2276,Z3317⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3749,(R u1 Z44 1),(R u1 Z44 1)⟩,Z942,Z1727,Z2577⟩,⟨⟨(R Z298 u69 69),Z3965,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1890 101),(R Z2802 u120 120)⟩,⟨⟨(R u76 Z499 76),Z4047,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u121 Z1280 121),(R Z2060 u120 120),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4145,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,(R Z1524 u32 32),(R u46 Z2340 46),Z3412⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,Z980,Z1760,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z359,Z3984,Z359,Z359⟩,(R u21 Z1131 21),(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨⟨(R Z533 u12 12),Z4081,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1333,Z2112,(R u46 Z3168 46)⟩,⟨Z767,Z1546,Z2387,Z3491⟩⟩,⟨⟨⟨Z147,Z3905,Z147,Z147⟩,Z1018,Z1797,Z2682⟩,⟨⟨Z406,Z4003,Z406,Z406⟩,(R u85 Z1169 85),(R Z1983 u167 167),(R u121 Z2939 121)⟩,⟨⟨Z564,Z4104,Z564,Z564⟩,Z1381,Z2185,(R u127 Z3257 127)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u127 (R u96 Z1588 96) 127),(R u127 Z2424 127),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,(R u37 (R u1 Z1666 1) 37),Z2511⟩,⟨⟨(R u76 Z187 76),Z3951,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1064 85),Z1848,Z2753⟩,⟨⟨Z478,Z4032,Z478,Z478⟩,(R u57 Z1239 57),Z2029,(R u121 Z3029 121)⟩,⟨⟨(R Z669 u69 69),Z4128,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1487 85),(R u46 (R u37 Z2285 37) 46),Z3322⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,Z946,Z1735,Z2590⟩,⟨⟨(R Z323 u5 5),Z3970,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1104 85),(R u101 Z1895 101),(R u56 Z2813 56)⟩,⟨⟨Z503,Z4053,Z503,Z503⟩,Z1294,Z2064,Z3105⟩,⟨⟨Z729,Z4151,Z729,Z729⟩,Z1532,(R u46 Z2344 46),Z3424⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3865,(R u1 Z104 1),(R u1 Z104 1)⟩,Z985,Z1770,Z2630⟩,⟨⟨Z371,Z3991,Z371,Z371⟩,(R u21 Z1141 21),(R u101 Z1938 101),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z542 76),Z4085,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1338 u92 92),(R u46 Z2135 46),Z3206⟩,⟨(R Z773 u80 80),Z1570,Z2400,Z3500⟩⟩,⟨⟨⟨Z157,Z3909,Z157,Z157⟩,Z1027,Z1801,Z2689⟩,⟨⟨(R u1 Z417 1),Z4008,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,(R u101 Z1988 101),(R u121 Z2943 121)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4108,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,(R Z1390 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u127 Z3261 127)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u127 Z1595 127),(R u127 Z2428 127),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,Z927,(R u101 (R u65 Z1692 65) 101),Z2547⟩,⟨⟨Z285,Z3955,Z285,Z285⟩,(R u85 Z1069 85),(R Z1868 u108 108),(R u56 Z2767 56)⟩,⟨⟨(R u76 Z486 76),Z4038,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u57 Z1251 57),Z2042,(R u121 Z3039 121)⟩,⟨⟨(R u46 Z681 46),Z4134,(R u46 Z681 46),(R u46 Z681 46)⟩,Z1500,(R u101 Z2320 101),Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R u65 Z68 65),(R u65 Z68 65)⟩,Z959,Z1751,Z2594⟩,⟨⟨Z335,Z3974,Z335,Z335⟩,(R u85 Z1108 85),(R u101 (R Z1904 u69 69) 101),(R u127 Z2852 127)⟩,⟨⟨Z512,Z4057,Z512,Z512⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z743,Z4158,Z743,Z743⟩,(R u96 Z1538 96),(R u46 Z2348 46),Z3445⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3871,(R u65 Z125 65),(R u65 Z125 65)⟩,Z992,Z1774,Z2643⟩,⟨⟨Z382,Z3995,Z382,Z382⟩,(R Z1154 u151 151),(R u37 Z1959 37),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z546 76),Z4090,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1353,(R (R Z2165 u108 108) u110 110),(R Z3210 u110 110)⟩,⟨Z781,(R (R Z1578 u32 32) u63 63),(R u127 Z2411 127),Z3506⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3915,(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z1037 u92 92),Z1814,(R Z2696 u120 120)⟩,⟨⟨(R u65 Z437 65),Z4017,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1194,(R u101 Z1998 101),(R u121 Z2974 121)⟩,⟨⟨Z619,Z4114,Z619,Z619⟩,Z1447,Z2213,(R u127 (R u96 Z3294 96) 127)⟩,⟨Z894,(R u127 Z1599 127),(R u46 Z2439 46),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,Z932,Z1712,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z290,Z3961,Z290,Z290⟩,(R u21 Z1077 21),(R u37 Z1875 37),Z2796⟩,⟨⟨Z495,Z4042,Z495,Z495⟩,(R u121 Z1268 121),Z2050,Z3083⟩,⟨⟨Z703,Z4139,Z703,Z703⟩,Z1518,(R u46 Z2333 46),Z3372⟩⟩,⟨⟨⟨Z87,Z3817,Z87,Z87⟩,Z969,Z1755,Z2613⟩,⟨⟨(R Z348 u69 69),Z3979,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1112 85),(R u46 (R u37 Z1910 37) 46),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z529,Z4062,Z529,Z529⟩,Z1320,(R u121 Z2100 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R Z749 u143 143),(R u96 Z1542 96),(R u46 Z2354 46),Z3471⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3899,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1787,Z2675⟩,⟨⟨Z402,Z3999,Z402,Z402⟩,(R u85 Z1159 85),(R u37 Z1970 37),(R u121 Z2935 121)⟩,⟨⟨Z554,Z4098,Z554,Z554⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2169 u108 108) u110 110),(R u127 Z3245 127)⟩,⟨(R (R Z800 u12 12) u32 32),(R u96 Z1584 96),(R u127 Z2416 127),Z3522⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3942,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1044 21),Z1822,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z446 65),Z4022,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1213 96),Z2011,(R u121 Z2978 121)⟩,⟨⟨(R Z642 u5 5),Z4118,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1456 21),(R Z2219 u108 108),Z3302⟩,⟨Z899,(R u96 Z1647 96),(R (R Z2482 u108 108) u110 110),Z3613⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
