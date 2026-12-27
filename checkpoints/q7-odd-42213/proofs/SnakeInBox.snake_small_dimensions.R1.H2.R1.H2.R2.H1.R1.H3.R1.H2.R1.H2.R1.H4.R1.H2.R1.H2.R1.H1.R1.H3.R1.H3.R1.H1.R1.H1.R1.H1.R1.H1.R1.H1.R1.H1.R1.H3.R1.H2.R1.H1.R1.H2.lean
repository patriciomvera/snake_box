import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 12550856883) (lf 6376087635) (lf 3162407)) (node (lf 1745043) (lf 4228309023) (lf 53332622934096) (lf 116557896908816)) (node (lf 1368227) (lf 127008023109831) (lf 1007723) (lf 16643981347)) (node (lf 1433763) (lf 13893165199) (lf 16712130791) (lf 123158724870216))) (node (node (lf 4765048839) (lf 252231819058266134) (lf 53332555702301) (lf 3277117)) (node (lf 1269787) (lf 140750240579760) (lf 55531981545509) (lf 116558702215196)) (node (lf 125906229469349) (lf 1044949476249747652) (lf 7449927759) (lf 136350717116456)) (node (lf 12685025453) (lf 101553310987325458780586000) (lf 16980599003) (lf 125358687682646))) (node (node (lf 24740957921293) (lf 4228341811) (lf 139103053652125) (lf 3162443)) (node (lf 51131384602653) (lf 55530505183301) (lf 56631493189671) (lf 116558836432926)) (node (lf 100617059377319) (lf 1679437) (lf 1007715) (lf 13087719478)) (node (lf 4058562945784431820814) (lf 5839151123) (lf 7449862207) (lf 16913301604))) (node (node (lf 927837191354310790) (lf 16980091067) (lf 6375989279) (lf 3195245)) (node (lf 104464276209806) (lf 47834058006599) (lf 128108608659657) (lf 1597603)) (node (lf 30789547139108) (lf 8707854109071898083468) (lf 2056419) (lf 14362894422)) (node (lf 11215841098488869093392) (lf 52232641470487) (lf 3260675) (lf 11215841098488869093392)))) (node (node (node (lf 1204359) (lf 32989107363890) (lf 14967087323) (lf 3326247)) (node (lf 1745077) (lf 12819325087) (lf 123710025212113) (lf 126453501706256)) (node (lf 29140078370853) (lf 1646665) (lf 2056427) (lf 98967321215016)) (node (lf 1925307) (lf 53331750412361) (lf 16577781943) (lf 15772221512))) (node (node (lf 11208351879) (lf 1107989974220161190) (lf 123709890978005) (lf 3277119)) (node (lf 10404369013426501148690) (lf 17181409456) (lf 55531914428452) (lf 126454307012636)) (node (lf 1026919682631049378) (lf 876635) (lf 7449927759) (lf 13087703092)) (node (lf 12684992653) (lf 123709085556937) (lf 141304224719037) (lf 136353804124246))) (node (node (lf 95118293082253) (lf 4501284810151336230938) (lf 53332690034775) (lf 3293515)) (node (lf 414364153214640140) (lf 55530236715013) (lf 56631426072614) (lf 126454441230366)) (node (lf 100617059360903) (lf 5436448781) (lf 811059) (lf 123157516910646)) (node (lf 16040468655) (lf 14698602707) (lf 7382745150) (lf 16913317990))) (node (node (lf 14026940559) (lf 12685058205) (lf 123710025162911) (lf 3252619)) (node (lf 18144022470673) (lf 47833655336967) (lf 128108608430249) (lf 14228414548)) (node (lf 11879653541) (lf 7449747535) (lf 1859763) (lf 15302418532)) (node (lf 97318390276241) (lf 47834259308566) (lf 3211543) (lf 97318390276241)))) (node (node (node (lf 1597587) (lf 1098981675319574692) (lf 14698569883) (lf 3260715)) (node (lf 47830836371475) (lf 105015911309471) (lf 1153045214564942032) (lf 86871887822876)) (node (lf 55528088969221) (lf 5369307206) (lf 7315497005) (lf 109962437656616)) (node (lf 4094042157) (lf 53331750395977) (lf 1153058410315284712) (lf 123159530176596))) (node (node (lf 1384583) (lf 1107989974220161190) (lf 139103053766813) (lf 3227973)) (node (lf 120407194820755) (lf 680003) (lf 130307497435301) (lf 16912711708)) (node (lf 30239321546759) (lf 1794253) (lf 7449976881) (lf 123157382692916)) (node (lf 3288719399) (lf 1008921229322191048) (lf 9445872513900345131228) (lf 15033262176))) (node (node (lf 112161730035853) (lf 9224227824150620029082) (lf 53332690001951) (lf 3178845)) (node (lf 1302559) (lf 97926681115943859833552900) (lf 131407143297191) (lf 11274616867)) (node (lf 6715398561535624495238) (lf 3984911095072614285324) (lf 2056437) (lf 15772074038)) (node (lf 12819226767) (lf 50583239802948) (lf 17249050849) (lf 2064619))) (node (node (lf 5570224147) (lf 16980091037) (lf 1008928926708973774) (lf 86871082516496)) (node (lf 1297054836638056464) (lf 98530627489893313900199942) (lf 136904835670185) (lf 15033720928)) (node (lf 483373) (lf 7449862223) (lf 16712114405) (lf 1597547)) (node (lf 1466419) (lf 122060220809414) (lf 3277083) (lf 1466419)))) (node (node (node (lf 37385811361797) (lf 30239992635415) (lf 53332555816989) (lf 3211569)) (node (lf 47832447049751) (lf 17248542909) (lf 6913040483) (lf 98966515908636)) (node (lf 88255274378863047984037892) (lf 14027399367) (lf 139104127393965) (lf 125355600674856)) (node (lf 7315234853) (lf 6510223433) (lf 140754200461544) (lf 15772319828))) (node (node (lf 13490266257) (lf 66524279119913) (lf 123709890863261) (lf 3211591)) (node (lf 33537051025421) (lf 1728707) (lf 9003056068993060733092) (lf 98966650126366)) (node (lf 56628540137479) (lf 1925327) (lf 7382859824) (lf 15772057652)) (node (lf 3154436111) (lf 5839167571) (lf 9335178535360133824700) (lf 126459138850916))) (node (node (lf 96217938927759) (lf 1423171021246464044) (lf 6376087583) (lf 3195235)) (node (lf 3468267126628559306766) (lf 125908377247941) (lf 9076843046387410583718) (lf 12214255651)) (node (lf 31339370061863) (lf 14832738501) (lf 2056439) (lf 13423370312)) (node (lf 3288719401) (lf 6174711876) (lf 3187075) (lf 3288719401))) (node (node (lf 1728659) (lf 1564735) (lf 53332690051153) (lf 98965710602256)) (node (lf 319523) (lf 127007486189767) (lf 1925227) (lf 15436374118)) (node (lf 1433773) (lf 14966989007) (lf 16980549845) (lf 2064451)) (node (lf 3691405331) (lf 1108007568553951430) (lf 3178789) (lf 3691405331))))) (node (node (node (node (lf 155653) (lf 12282388627) (lf 8255168603) (lf 3211559)) (node (lf 12147990675) (lf 4228243487) (lf 53332622934048) (lf 117657408552976)) (node (lf 1466531) (lf 127008023044231) (lf 1941739) (lf 16644333688)) (node (lf 1532079) (lf 16040845519) (lf 16712130775) (lf 125357748158536))) (node (node (lf 1171591) (lf 279253416822489110) (lf 51132995575837) (lf 3326269)) (node (lf 17044376608787) (lf 17181425852) (lf 59930162274341) (lf 117658213859356)) (node (lf 125906229502117) (lf 647245) (lf 7449927727) (lf 16912810024)) (node (lf 15906250925) (lf 123709085573321) (lf 16980598971) (lf 126458199326806))) (node (node (lf 42333143965709) (lf 4228341787) (lf 8265136760400524181660) (lf 3195211)) (node (lf 270233571774644236) (lf 42336097181701) (lf 61029808136231) (lf 117658348077086)) (node (lf 100616656707719) (lf 5436448837) (lf 1007699) (lf 109963377180726)) (node (lf 11879702695) (lf 102157552558725185994768402) (lf 8188182622) (lf 15435915366))) (node (node (lf 1187857) (lf 139100906021045) (lf 123710025195735) (lf 3309933)) (node (lf 122056462254222) (lf 56630151028807) (lf 128108608659625) (lf 13422362659)) (node (lf 97318121824421) (lf 1695823) (lf 2056403) (lf 15033172035)) (node (lf 11879702697) (lf 52232641372183) (lf 3293443) (lf 11879702697)))) (node (node (node (lf 1335431) (lf 30789882757156) (lf 14832853147) (lf 3162411)) (node (lf 14295670941) (lf 12819292335) (lf 1153045214564942032) (lf 15771762704)) (node (lf 55528357437477) (lf 43985364631620) (lf 1941613) (lf 100066832859176)) (node (lf 1053944579064430754) (lf 5436465225) (lf 16577650871) (lf 136352864600136))) (node (node (lf 13355835527) (lf 135252682399922) (lf 139103322218715) (lf 3326271)) (node (lf 102815008792731) (lf 1597507) (lf 130307497681061) (lf 10469859356)) (node (lf 1368103) (lf 12175328519692063703106) (lf 7449927727) (lf 109963242962996)) (node (lf 15906349229) (lf 114912724066449) (lf 141304224653501) (lf 16913186902))) (node (node (lf 112711552868493) (lf 12819341499) (lf 6510338139) (lf 3342667)) (node (lf 12684861595) (lf 55531042086981) (lf 60480052314150) (lf 15771877406)) (node (lf 127005875364007) (lf 6241755205) (lf 679987) (lf 125356540198966)) (node (lf 12819226791) (lf 14430134419) (lf 67077592039486) (lf 16643981419))) (node (node (lf 936845489248256140) (lf 16980091061) (lf 123710025097375) (lf 3187075)) (node (lf 53328528793629) (lf 56629748359175) (lf 136904835899593) (lf 14362001443)) (node (lf 15637815465) (lf 6375989319) (lf 1728691) (lf 15435874371)) (node (lf 11879686289) (lf 51682885550102) (lf 3227927) (lf 11879686289)))) (node (node (node (lf 106663500726406) (lf 1499191) (lf 9224371956933029675162) (lf 3309867)) (node (lf 47832446984211) (lf 105015642808479) (lf 140752589668560) (lf 10469269532)) (node (lf 29140078338053) (lf 5369307204) (lf 13429720636300764741676) (lf 116559507521576)) (node (lf 3288702989) (lf 5436448841) (lf 140754200477940) (lf 125358553464916))) (node (node (lf 1646727) (lf 31339772813353) (lf 123709890928845) (lf 3260741)) (node (lf 120409073901723) (lf 811075) (lf 9003074085041039229124) (lf 10603487262)) (node (lf 56628540153895) (lf 1925325) (lf 7449747505) (lf 125356405981236)) (node (lf 4228259887) (lf 941365585509941392) (lf 9445872513900345131196) (lf 15772418144))) (node (node (lf 17043571204103) (lf 1548349) (lf 6510338127) (lf 3277149)) (node (lf 34636831121431) (lf 117111747322053) (lf 9076870068535266394310) (lf 11275624488)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 2007267) (lf 136351656640566)) (node (lf 16040583343) (lf 6174711890) (lf 17249018081) (lf 16913465464))) (node (node (lf 369322658980085779) (lf 139100905971885) (lf 1008928926708908190) (lf 9663963152)) (node (lf 1297089471455674384) (lf 98531217785703672605851654) (lf 1049465172316979368) (lf 15301640227)) (node (lf 483375) (lf 7449731087) (lf 16712114389) (lf 1925315)) (node (lf 3691421747) (lf 135254830145746) (lf 3178785) (lf 3691421747)))) (node (node (node (lf 1105927) (lf 34638307581975) (lf 51133398294557) (lf 3326257)) (node (lf 47832446984199) (lf 17248542897) (lf 106993846205060452603936802) (lf 100066027552796)) (node (lf 88255274414894044026257412) (lf 15638012103) (lf 1067481769849749676) (lf 126455112319016)) (node (lf 7315365933) (lf 53331750363153) (lf 2056315) (lf 136353669906516))) (node (node (lf 1646761) (lf 1531963) (lf 139103322218653) (lf 3227975)) (node (lf 51129237069837) (lf 1859779) (lf 9003074083391570215076) (lf 100066161770526)) (node (lf 88858040197222780681601030) (lf 1794243) (lf 60480387940400) (lf 136351522422836)) (node (lf 7449468967) (lf 6107603027) (lf 9445872510601273245884) (lf 15301697636))) (node (node (lf 113810124972175) (lf 1423171021246398492) (lf 6376054863) (lf 3228003)) (node (lf 3468267126628559273998) (lf 954875284611965122) (lf 9076870068535266164902) (lf 12215148598)) (node (lf 252227970163589156) (lf 15906480325) (lf 2023651) (lf 14227767363)) (node (lf 26941055115281) (lf 14832804037) (lf 3195139) (lf 26941055115281))) (node (node (lf 14161240211) (lf 4228341815) (lf 53332690051105) (lf 100065222246416)) (node (lf 417827) (lf 127008023060679) (lf 893035) (lf 1925155)) (node (lf 1417379) (lf 14027448463) (lf 16980549813) (lf 2064579)) (node (lf 92484965266054652776169490) (lf 1794139) (lf 3227941) (lf 92484965266054652776169490))))) (node (node (node (node (lf 155655) (lf 1482805) (lf 8255135771) (lf 3227943)) (node (lf 1482909) (lf 11732412989545260630046) (lf 53332622835744) (lf 123154966773776)) (node (lf 1859747) (lf 7896134315035445444742) (lf 1958123) (lf 2064419)) (node (lf 1925295) (lf 14966972559) (lf 16712130743) (lf 126457259802696))) (node (node (lf 1368199) (lf 135802505322663) (lf 12839366271999406604316) (lf 3162431)) (node (lf 32437673631771) (lf 140750240579760) (lf 59380406698052) (lf 123155772080156)) (node (lf 810742502202319010) (lf 745551) (lf 909391) (lf 100067638165556)) (node (lf 12684992677) (lf 114912858284177) (lf 1135045110511911098) (lf 14362173526))) (node (node (lf 24740957888517) (lf 8254906427) (lf 9298154428528259072156) (lf 3244363)) (node (lf 414364153214640154) (lf 55531042054213) (lf 60480052543558) (lf 123155906297886)) (node (lf 127005875314855) (lf 6241787981) (lf 1007667) (lf 116560447045686)) (node (lf 12819243183) (lf 14430150867) (lf 8188182590) (lf 15772467302))) (node (node (lf 360305563516649484) (lf 139100906021021) (lf 123710025195679) (lf 3342701)) (node (lf 122058542669978) (lf 43435608825863) (lf 136904835915977) (lf 13423108168)) (node (lf 11879653543) (lf 5436465223) (lf 2056371) (lf 15033983072)) (node (lf 11879702673) (lf 51682885648454) (lf 3326211) (lf 11879702673)))) (node (node (node (lf 1597575) (lf 32988906012708) (lf 16846151899) (lf 3195179)) (node (lf 116560313417874) (lf 12819292319) (lf 123709958095056) (lf 136349106503696)) (node (lf 29139809902597) (lf 43985364631620) (lf 7315693645) (lf 11274838056)) (node (lf 1417261) (lf 44535523123217) (lf 2039929) (lf 16913072200))) (node (node (lf 13356032135) (lf 135252212596902) (lf 123709890977949) (lf 3350935)) (node (lf 120407194837147) (lf 565315) (lf 130307766132933) (lf 15771861020)) (node (lf 30239724216359) (lf 1695949) (lf 131407344681134) (lf 116560312827956)) (node (lf 8707709976289488437388) (lf 123709085556881) (lf 139104664395965) (lf 125359358771296))) (node (node (lf 112711552966797) (lf 12685107355) (lf 53332690001999) (lf 3178833)) (node (lf 14832345243) (lf 55531042021381) (lf 135805324288167) (lf 136350046027806)) (node (lf 127005338427527) (lf 7315497029) (lf 67076786634802) (lf 126456051843126)) (node (lf 11745419407) (lf 1744981) (lf 141304224751841) (lf 16644923512))) (node (node (lf 1204243) (lf 12684992669) (lf 122610245099679) (lf 3219847)) (node (lf 53328528793617) (lf 56630687948871) (lf 136904835899561) (lf 14362632278)) (node (lf 1044931881915957412) (lf 7449731143) (lf 9224480056518695862450) (lf 15436636262)) (node (lf 11879653521) (lf 135804653068487) (lf 3277079) (lf 11879653521)))) (node (node (node (lf 4630618117) (lf 34638441930775) (lf 1810525) (lf 3326251)) (node (lf 30238650327047) (lf 860289795624386718) (lf 140752589652176) (lf 10940022812)) (node (lf 55528894341157) (lf 128106595147973) (lf 139104127590605) (lf 117659019165736)) (node (lf 7315267629) (lf 6510223437) (lf 136905708437736) (lf 126458065109076))) (node (node (lf 1384593) (lf 66524279136309) (lf 139103322218709) (lf 3293509)) (node (lf 981886983818403986) (lf 1614019) (lf 9003074085041039229092) (lf 10940039198)) (node (lf 56627600613383) (lf 1695939) (lf 7315529777) (lf 126455917625396)) (node (lf 7449485359) (lf 1008921229322190992) (lf 9445872513900345000124) (lf 136354475212896))) (node (node (lf 25840603766799) (lf 33539064504349) (lf 6510338079) (lf 3318163)) (node (lf 34636696870935) (lf 125907840344261) (lf 9076870068535266394278) (lf 12080021539)) (node (lf 1384489) (lf 14832771277) (lf 2007251) (lf 16912924726)) (node (lf 8781505959783715618958) (lf 5704925252) (lf 141304157634784) (lf 8781505959783715618958))) (node (node (lf 1269907) (lf 139100905906333) (lf 1004422578034032798) (lf 10939924496)) (node (lf 1335331) (lf 98531217821735768159698950) (lf 1117020816129196200) (lf 15302156388)) (node (lf 876603) (lf 4058707078566841466894) (lf 16712114357) (lf 16643981379)) (node (lf 3959857203) (lf 135254360342726) (lf 3211553) (lf 3959857203)))) (node (node (node (lf 2617434119) (lf 279253966913945638) (lf 53332555767885) (lf 3277107)) (node (lf 10256632915856606773254) (lf 17248526513) (lf 15504023779) (lf 13087506460)) (node (lf 99517413531813) (lf 15638012101) (lf 1957999) (lf 11275165736)) (node (lf 7315234829) (lf 5436416017) (lf 1007707) (lf 16913170516))) (node (node (lf 109962438246534) (lf 4228358203) (lf 139103053717709) (lf 3293511)) (node (lf 51131384569883) (lf 1613893) (lf 9003074085041038983332) (lf 13087522846)) (node (lf 88859811084653856798556166) (lf 1925339) (lf 7382630448) (lf 16912908340)) (node (lf 4228243471) (lf 5704933395) (lf 8255299679) (lf 15772450916))) (node (node (lf 113811198713999) (lf 12685107381) (lf 52232641437727) (lf 3309923)) (node (lf 105014032031887) (lf 1026932878649893058) (lf 9076870067985174806694) (lf 1597475)) (node (lf 30789077352484) (lf 15906611405) (lf 2023635) (lf 14228676692)) (node (lf 3288703017) (lf 1098999269653364932) (lf 3227907) (lf 3288703017))) (node (node (lf 1286291) (lf 4228341791) (lf 53332689952801) (lf 13087408144)) (node (lf 811043) (lf 118210990497927) (lf 909419) (lf 1335403)) (node (lf 1532077) (lf 14966972615) (lf 16443547861) (lf 116561655005256)) (node (lf 12282405043) (lf 6376104027) (lf 3309861) (lf 12282405043))))) (node (node (node (node (lf 9518817198302440767492) (lf 270246767524986916) (lf 4501428942933745877018) (lf 3309863)) (node (lf 1745053) (lf 12819325111) (lf 53332488618016) (lf 125353990062096)) (node (lf 1351717) (lf 8486430125394151096454) (lf 1925347) (lf 2064547)) (node (lf 1532067) (lf 1712209) (lf 16577781975) (lf 13422649416))) (node (node (lf 1630343) (lf 104465887019174) (lf 12839352759550854397980) (lf 3211583)) (node (lf 50029859676187) (lf 17181425840) (lf 59380406698020) (lf 125354795368476)) (node (lf 1026915284316102818) (lf 876623) (lf 909359) (lf 12080144436)) (node (lf 15906218149) (lf 123709085573265) (lf 139105067180221) (lf 15772336214))) (node (node (lf 42334217805837) (lf 8254873627) (lf 1826911) (lf 3260747)) (node (lf 414364153013288972) (lf 46734143692805) (lf 60480052543526) (lf 125354929586206)) (node (lf 127004935774343) (lf 7315529805) (lf 811091) (lf 117659958689846)) (node (lf 11879702671) (lf 14698586323) (lf 8188051518) (lf 136354877866086))) (node (node (lf 360314360616329228) (lf 12685058221) (lf 123710025162959) (lf 3285391)) (node (lf 122058542669966) (lf 56630687899719) (lf 136904835915945) (lf 14227767331)) (node (lf 128104984289447) (lf 6376005711) (lf 1859795) (lf 15301640259)) (node (lf 11879686313) (lf 51682885648406) (lf 3350935) (lf 11879686313)))) (node (node (node (lf 1335443) (lf 32989107363876) (lf 14967070875) (lf 3244331)) (node (lf 30238650327059) (lf 12819226783) (lf 140752589668572) (lf 16912613392)) (node (lf 55528894308389) (lf 4899520580) (lf 7315693613) (lf 13087604776)) (node (lf 3288703013) (lf 6510223439) (lf 1153058410315284712) (lf 117661971955796))) (node (node (lf 1187975) (lf 135252682399910) (lf 139103053766869) (lf 3178821)) (node (lf 102815008776339) (lf 581699) (lf 130307766132901) (lf 136349911810076)) (node (lf 56628003282983) (lf 1679555) (lf 7449976913) (lf 117659824472116)) (node (lf 1433647) (lf 123709085524113) (lf 139104127525053) (lf 126458870415456))) (node (node (lf 94568470151309) (lf 16845889723) (lf 6510338135) (lf 3277139)) (node (lf 990895282651873420) (lf 97926681079912863791333380) (lf 128108608413863) (lf 16912728094)) (node (lf 127005875298439) (lf 7315628109) (lf 2023669) (lf 12214689846)) (node (lf 16040452263) (lf 51132995625029) (lf 17249050873) (lf 2064491))) (node (node (lf 3422740499) (lf 16980091053) (lf 122609976598687) (lf 85771570872336)) (node (lf 53328528777233) (lf 56630687883271) (lf 128108474212521) (lf 15033172003)) (node (lf 385069) (lf 5302181903) (lf 16980582645) (lf 1925187)) (node (lf 797232803100295312) (lf 1108007568553951430) (lf 3326231) (lf 797232803100295312)))) (node (node (node (lf 4630814725) (lf 31339772698647) (lf 53332555817045) (lf 3178801)) (node (lf 47830836371463) (lf 12819341489) (lf 1859683) (lf 92369446043676)) (node (lf 55528894275589) (lf 128107132035271) (lf 139104127590573) (lf 123156577386536)) (node (lf 4094009381) (lf 5436448785) (lf 140754200477928) (lf 14227955796))) (node (node (lf 1646737) (lf 66524279136297) (lf 139103322218701) (lf 3342661)) (node (lf 1286173) (lf 1630403) (lf 8707908163813707907236) (lf 92369580261406)) (node (lf 56628540203047) (lf 1794255) (lf 7382859856) (lf 12080472116)) (node (lf 4228243495) (lf 1728595) (lf 9445872513899808129212) (lf 16913268832))) (node (node (lf 87420906365063) (lf 33538661785629) (lf 6376087639) (lf 3162467)) (node (lf 3468267126628559306774) (lf 125908377215173) (lf 8781695141208057757862) (lf 12080930868)) (node (lf 26940786663461) (lf 15906513101) (lf 2007219) (lf 13422362691)) (node (lf 1450033) (lf 50583239802948) (lf 3162371) (lf 1450033))) (node (node (lf 1466515) (lf 9298010295745849426076) (lf 1843297) (lf 92368640737296)) (node (lf 303139) (lf 118211393167559) (lf 1117020815994978472) (lf 15435874339)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 16980549861) (lf 16644595832)) (node (lf 3557187603) (lf 135254830145734) (lf 3244321) (lf 3557187603)))) (node (node (node (lf 4764917767) (lf 279253966913945622) (lf 53332555767837) (lf 3178813)) (node (lf 10256777031044682629126) (lf 12752224432) (lf 1876069) (lf 109961632350236)) (node (lf 125905692598437) (lf 15638077641) (lf 909415) (lf 15771959336)) (node (lf 11879686309) (lf 6510223377) (lf 1007675) (lf 123159664394326))) (node (node (lf 15944059559941) (lf 4094124083) (lf 139103053717661) (lf 3342663)) (node (lf 33537319477261) (lf 46734412161093) (lf 1892455) (lf 109961766567966)) (node (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 7248412720) (lf 12214362166)) (node (lf 7449600047) (lf 6107619411) (lf 8255168575) (lf 136354743648356))) (node (node (lf 927837190414786694) (lf 12685107357) (lf 6376054815) (lf 3342691)) (node (lf 122608365592731) (lf 1630279) (lf 136904835916005) (lf 1335363)) (node (lf 30789547139110) (lf 15906480269) (lf 2023603) (lf 14362001475)) (node (lf 3288670225) (lf 1761367) (lf 3252619) (lf 3288670225))) (node (node (lf 1482899) (lf 4228309039) (lf 53332555735073) (lf 109960827043856)) (node (lf 1351843) (lf 127007083520135) (lf 876643) (lf 1925283)) (node (lf 1925293) (lf 16040714439) (lf 16443547829) (lf 117661166649416)) (node (lf 12550840499) (lf 8255152219) (lf 3326245) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf923eac2e707c9 0x4a226c2ed089a 0x157c11747d7805e 0x7f41154227844e) (w 0x1f661dc83e6845f 0x4a3edc5430b8d 0x15442db47dd8066 0x154c25e45b78b76)) (q (w 0x4b410e44b7896e 0x183c08c817704fe 0x17742ec85df0bf2 0x135225ec0070bae) (w 0xcfa2ddc55f0ad2 0xf9a3efc46b08ca 0x7cc10f47e18a96 0xf4a3f2c0990fc7))) (q (q (w 0x1fc00947e78772 0xee404c83e88fd3 0xfc42ae83f68fd7 0x1fb623382f707e3) (w 0x1fbe2ba857b0fa5 0x1fc62e785d30f6d 0x164c3f9c5590b61 0xa3c0c547f58b9e)) (q (w 0x153c2cb47f78512 0x15bc3fa45978b32 0x1fe61dc83e48b33 0x1d0c3fdc4f10b2d) (w 0x1ffe2a384a88ffb 0x1362400c2350415 0x200e17d8587028a 0x91e20282470151)))) (q (q (q (w 0xfd2202c58b0455 0x15bc2c9480585f6 0x202623483f2900f 0xf94405c5430b85) (w 0xb4e16983dc901b 0x272407c2fd07e1 0x22435048118bd2 0x17a404f48138d32)) (q (w 0x205e0f3818a902b 0x6e60de81b90439 0x1c220dec1f31001 0x22439548018112) (w 0x15bc39e48198efa 0x2243a2481b8aea 0x2243cd481d8e4a 0x15e43cd481f8e76))) (q (q (w 0x15e439648218ade 0x195432448238af6 0x20960bb832b0c26 0x1cea413c5830b25) (w 0x8b2414c57b0ade 0x16142c9482b8286 0xdbc1b9880c905b 0x20be17e801286e7)) (q (w 0x16d2418c2790455 0x20d62bd883384d6 0x18560bb85e70c29 0xa3441bc143044d) (w 0x20ee101822a9073 0x62a41ec5490951 0x19a42f5483f8b46 0x214043872c8bd7))))) (q (q (q (q (w 0x179c2f748139026 0x21060cf818a8bdf 0x210e38187770025 0xfd2417c2b7105d) (w 0x142c2db48458ad6 0x212623483f0908f 0x8b2425c59d0b8d 0x104a426c55d0ad6)) (q (w 0x1d4070484f8b42 0x214e2a583d490a3 0x172242ac61302ed 0x155c2d848578a3e) (w 0x216e3ed83e690b3 0x1af635a86bd0025 0x1b6c42ec58b0459 0xaa242fc1010206))) (q (q (w 0x173c3d5486184e2 0x21962b9859490c7 0x219e0e581c3053d 0x12e2434c07d0025) (w 0x152c104486b85ae 0x21be15e830a90db 0x21c613e828302ed 0x183c439c6690bb9)) (q (w 0x16942b64875800e 0x98c139818a8b4b 0x1c439864484c7 0x7cc10348738656) (w 0x21e6334864490ef 0x104a43dc44f07c9 0x12ca43ec0ad0862 0x145425a487f8a2a)))) (q (q (q (w 0x220e0f9821c9103 0x99613282750315 0x179213ac10f0951 0x151c25245e58bce) (w 0x221629785c28bcf 0x221e13c859b0b8d 0x62a444c10f02b5 0x16842b6488b8402)) (q (w 0x223e20f83d2911b 0xa92448c1070415 0xe64243489384a6 0x225e1cf8484912b) (w 0x1a44cc2c507a1 0xa822eec5df0bba 0xf4a2efc1cb0386 0x1cca44dc20b0a96))) (q (q (w 0x1d0a44ec72b058a 0x8aa44fc74b058a 0x222e080814b1116 0xc42450c1fd0421) (w 0x21d40bb48a38732 0x22961cc830a90eb 0x1d0a307c60f02ed 0xcaa453c711028a)) (q (w 0x9740c546458c8a 0x22ae162830a9153 0x19fa456c8530415 0x12d2457c399073e) (w 0x15142e348b18a2e 0x22d620e83d09167 0x175e2ec85d7000d 0x15c440d810f0f81)))))) (q (q (q (q (q (w 0x58e0b1829e8bb3 0x21ea45bc20104a1 0x107c34d48b98772 0x22f622383f29177) (w 0x1aa45fc04900d5 0x7c411548c183d6 0x231622787149187 0x1ac2463c41f0fcd)) (q (w 0xb1443483d9083e 0x15c43ce878d0f82 0xadc08085950ade 0x21a62c084cf005a) (w 0x1eac464c2df1171 0xbec2ca856f0f3a 0x232e2c084cf10ca 0x21a2466c56f0b29))) (q (q (w 0x133c2c088651196 0x232e03a80e290d3 0x2192467c3c507e5 0x73402f48d18b02) (w 0x23562ba859491a7 0x170a454c2671151 0x11a424648d78a4e 0x236e1bb848c91b3)) (q (w 0x82c46ec549094d 0x23860e6806091bf 0x238e093819f0551 0x23961f485470989) (w 0xa9c15181e51151 0x164c2ae83dc91cf 0x12bc10848e9886a 0x15642af88eb8b66)))) (q (q (q (w 0x23b62ba85970b26 0x16cc2b2819f0421 0x147c2e148ef8346 0x294053882491e3) (w 0x23d62b9859291e7 0x160426f849d09b1 0x1cbc2e9882691ef 0xf2423183ee91f3)) (q (w 0x23f61e583f491f7 0x1ffc1ea48ff8b16 0x1f444544901858a 0x9b40c5490384d6) (w 0xaf425d425f84be 0x7fc0938210920b 0x238c108490782fa 0x242e016822c9213))) (q (q (w 0x2092486c37f0a59 0x1322487c5290a56 0x127426a49118a8e 0x245627285949227) (w 0x8ac48581cb02a5 0x54a48bc3f5045a 0x8b411581cb004a 0x246e2e985969233)) (q (w 0xa9c154828b04bd 0x247e2a084c4923b 0x1e343bd80330fd1 0x9ac491c7071243) (w 0x10dc1d48494924b 0x71c3ef80e6924f 0x1f7e0c587f7054e 0x1ccc494c499098d))))) (q (q (q (q (w 0x147c492872b09d6 0x249c0d1851a924b 0x1cac275873d0b66 0x24ae2ac854f0e72) (w 0x3fc47188ed1241 0x2494154892b0422 0x238e2af854f0ba6 0x2422053c0a7080d)) (q (w 0x9ac476821101fe 0x55417388e2924b 0x23b448448e38266 0x1bb439787ab04d6) (w 0x153c2e9815511c6 0x246c11985830abe 0x2426135890891c7 0x43c495c499094d))) (q (q (w 0x1b6c4848725125b 0x172a484c74b02aa 0x21c60bb88710b3e 0xcac053c59d014d) (w 0x21c430986550c92 0x1f7c1dc86bb08be 0x6bc20a84350e8a 0x146c34d818b0fea)) (q (w 0x174c137827104c2 0x1d042c187470a9e 0x1d3c36c87510db6 0x142c2d946138b0a) (w 0x143428786130fbf 0x249c28f85591212 0x1d2c2e9854f0abe 0x1d0c27587550b0a)))) (q (q (q (w 0x238c3a382ed05ce 0x16142c1891b055e 0x21c628f84c48c27 0x1f9c3a248e38932) (w 0x1d1c3aa8415086a 0x14ea484c5850b06 0xe1c3aa87f50a16 0x174c28f8909092a)) (q (w 0x132a29dc5850a9e 0x174c49247f58a3e 0x1fd2484c55f0a9e 0x14ee309853b0266) (w 0x245a309c4690925 0x10b424747f590be 0x206c1198754922f 0x174c2c989258ade))) (q (q (w 0x14c02a8874925f 0x35c06d80a50146 0x1c1c48c405381d2 0x15bc2ab8155125e) (w 0x14ee29d85d30b26 0x1d32498c0890e69 0x161448487350466 0x14ec3e4856f0b26)) (q (w 0x137229dc1550ba6 0xf42484c51d05be 0x160449749338a8e 0x1eac22f86ce925f) (w 0xfd4267822c926b 0x8b4012803c926f 0x24ee1dc83d49273 0x1e343d5893d858a))))))) (q (q (q (q (q (q (w 0x139426f879d0f82 0x24bc49b85730ade 0x165c2c985550aae 0x1652497c5810ba6) (w 0x160426f893f8ae2 0x1f5e03f87d69283 0xa9a29dc92f0a75 0x22a43fb892f8386)) (q (w 0x7ac3fb494384ce 0x7524a2c2a30552 0x250c3fb81e500b2 0x7564a282671152) (w 0x8a24a1c1a30551 0xb9c1f549478296 0x252e143818a9293 0xfdc03c890b0025))) (q (q (w 0x343eb43f787e6 0x8ba4a6c1ef02a6 0x67c4a6894f8b12 0x5424a6c1551142) (w 0xa7c4a68951804a 0x1e9a4a6c15510ce 0x5243f449538fce 0x8dc3bd89030eaa)) (q (w 0x94421414984d6 0x5264a6807f0292 0xae415d833b0b49 0x253601287e88b4b) (w 0x25460aa81cb12a1 0x140c4aac5b30fa1 0xaa40cf818b0a12 0x25324abc9031142)))) (q (q (q (w 0x67c0c589598ee6 0x22a24adc8a10552 0x1e524adc95b12b2 0x24d442b495d8a3e) (w 0x16944a6495f8f92 0x8944ad85d112b2 0x72c4a881fd050e 0x17443d541498292)) (q (w 0x22a4450819f0552 0x1e9c143828b0316 0x1f3411b8750844b 0x21060e288408b4b) (w 0x8924a6c02709b1 0x7f4113822d0b16 0xa1c2e88956844b 0x9e44af49518516))) (q (q (w 0x16241ef8951051a 0x89c0fe8225045a 0x23bc3eb81ee844b 0x9ac15182a9038a) (w 0x255e3a0875512a3 0x8dc3bb89510fa5 0x254629d815512ae 0x17443aa82370fa5)) (q (w 0x13d24a8c53b12a2 0x117c3ec495789ba 0x154c2b4821092b3 0x257e1ce831292b7) (w 0xa9a4b0c58709b9 0xd5c24a49638392 0x17962f2800692cb 0x314064804111e5))))) (q (q (q (q (w 0x118c1f8404181d2 0x259e0d184ba818b 0x1d524b4c2790545 0x25442bd87ef046e) (w 0xa2c497822892a3 0x14ec0a4822492d7 0x94116414992a2 0x153c2bd877b0fd2)) (q (w 0x5264a881fd0292 0x20b2112c14f0459 0x1f5c34647e98aea 0x25462e9877703be) (w 0xaa4153828b1151 0x25b413587d092db 0x77c340496f8552 0x77c3eb868e92e3))) (q (q (w 0x75c4b785d10ef6 0xb9c265496f8292 0x1f2428f892112e7 0x209c2c987ab0b02) (w 0xaa413587d30fde 0x25440a4815903ae 0x16407349218292 0x77c3eb867a92a3)) (q (w 0x25bc49082370e82 0x72c11641498292 0x168c0c581fd045e 0x147c29e47d78ab2) (w 0x16244a34921873a 0x69c21b851a928f 0x15642d985b511da 0x15d42c9855f0422)))) (q (q (q (w 0x25d613c822692df 0x25e62e489778256 0x39a4bdc51f0a71 0x25f61498227039a) (w 0x16e20e1c1c3044d 0x25ca4bfc50b0b36 0x77c34749738a3e 0x260e0eb829e9303)) (q (w 0xa9a4c2c1df0cfd 0x84c42f49878fee 0x2626135870690bf 0x2624450854f0459) (w 0x262e080810301fe 0x1c0c2ba89890421 0x40c4c586db046e 0xa9a0a4c14901fe))) (q (q (w 0x62c0e1c28b0386 0x17444c4c26f04c2 0x26360a482390e72 0x1cf24c7c0250025) (w 0x26360a48239131a 0x264613782610315 0x80c1fa80270025 0xf4a4c9c58b0ad6)) (q (w 0x265e2db8995882a 0x1cf24ccc3b90e7a 0x24e42b285570b66 0x266439680810fba) (w 0xa2c0c581eb0346 0x55415482a3050e 0x52411c87390e52 0x174439e47dd931a)))))) (q (q (q (q (q (w 0x52411c87dd1273 0x1cf40d185b28fbb 0xa8c143828b0316 0x153c49c87390552) (w 0x52411c87dd0ab2 0xeb446047dd931a 0x238417d803d0096 0x62c47f8153067e)) (q (w 0x263c012846308ce 0xfdc14682870516 0x162c4c9822b045a 0x1ce43ee872f07ef) (w 0x5240aa82390e52 0x5e40c182768fbb 0x23064c887d284ef 0x24e63ee87cd0386))) (q (q (w 0x3a4064803f00a5 0x19c1cb88f2931b 0x35c06d80b900aa 0x21ca02ac0e9131a) (w 0x13843df82cd0596 0x1dd43e582bd0642 0x25c05383d70e02 0x246417c83a300aa)) (q (w 0x1b41018363007a 0x1abc19f83b90012 0x10dc215879b011a 0x16dc20a84350876) (w 0x1dd43bb87cb02aa 0x117c13c81d70e02 0x68c0c6828d0d9a 0xa1c0c581eb0d1a)))) (q (q (q (w 0xaa43e681c30546 0x1f4c3ee81491272 0x147426e40558fba 0x2e62e887d2814f) (w 0x1f4a02ac7dd00aa 0xa1c0c581a30b66 0x23043e682a90546 0x15642a787cd0386)) (q (w 0x1f7405c87dd00aa 0x2e6146822680ab 0x1ddc02a83f70f51 0x1563ee81550f9a) (w 0x164c2b780371301 0xb141ea40d78a76 0xee43e0878d01b7 0x164c2b8856f01ae))) (q (q (w 0x15cc3ce80550b0a 0x1542c285930ade 0x1fd206bc0550ba6 0x165c2aa8557126e) (w 0xbe62c28213104e 0x164c17c856f0f55 0x1542c280d70ba6 0x8dc392405582aa)) (q (w 0x8cc3a940d78e76 0x35e06b82f98472 0x164c2c089730e69 0x1cac39e85d30ade) (w 0x5640ef8679006e 0x52402a80d70a76 0xf5c49288f887af 0xf5e0a4805501ae))))) (q (q (q (q (w 0x1d321fbc92501ad 0xfdc2c9858112e6 0x174c0ac80370e86 0x35c29d81df0cf6) (w 0xf5c11980550292 0x1d1c492882687ef 0xf5c11985d307ee 0x1560a4805501ae)) (q (w 0x16142c9856f0e0d 0x8cc38186db0ba6 0x52402a86d70472 0xcac43c863080ab) (w 0x158425d4149859e 0x1d321fbc5b107af 0x16d229dc6c90132 0x1f023bbc8ef107e))) (q (q (w 0x23823eec78d058a 0xa446948798052 0xc1e15b83069183 0xb6a182c2b70609) (w 0xad416e42db856a 0x546080815085bb 0x14b20a9c10102a5 0x140c28d452d8a0a)) (q (w 0x49e07f81268a37 0x4a2092c0ff0249 0x15bc2ec412981fe 0x234e2c188648bb3) (w 0x2432420c0ff1081 0x13ec28948e18a0a 0x4ee07c813a8a27 0x4f209fc0f9027d)))) (q (q (q (w 0x3ec0fd413d81f2 0xf0e15883c283f7 0xb3a168c2ad05a1 0xabc17842cf855a) (w 0xbd615782f485e3 0x126a179c2af05e5 0x3dc08c449b89fe 0x46e07b811a8233)) (q (w 0x21aa440c5771101 0x15dc458486b8afa 0x23a62e688e89163 0x23ba1fbc57707ed) (w 0x1624445427384e6 0x23be0c389069117 0x24da1b9c45b06e5 0x13f448748f38b0e))) (q (q (w 0x1fd610987f491f3 0x1a25ec0f70979 0x176c00345e38bc6 0x1e2f080068bb7) (w 0x5da2f0c60b02ed 0x18440bb460b8c1a 0x7ee30e81fa82ef 0xcaa306c6410655)) (q (w 0x191c19546118c86 0x1906324832a8c3b 0xf0a195c64b0655 0x196c24d43c38c9e) (w 0x191e32f849a8c87 0x126a324c6590935 0x195c24d464b8cba 0x189633586248937)))))))) (q (q (q (q (q (q (q (w 0x1782300c66b0c01 0x19ac30645e18cd6 0x126e335849a8c1b 0x176a327c66d0cc1) (w 0x19b430545db8cda 0x184633686108c17 0x17ea324c66d0c91 0x19a430245fb8cd2)) (q (w 0x18c633486308c0b 0x190a31dc6690c75 0x199c31946438cd2 0x1e33380068c67) (w 0x18720bbc66702ed 0x195431a461d8cce 0x18f632a863c8c6b 0x19022f1c6550bc5))) (q (q (w 0x18b431546418caa 0x17fe31685fe8c57 0x188a304c62d0c11 0x18b430d46238c5a) (w 0x18b63b980128c37 0x4a19ac3350025 0xad400942b98572 0x195636e8012856b)) (q (w 0x4a32bc7710025 0xadc00942ab8556 0xaee15d8012856f 0x4a197c32f0025) (w 0x1c3c009433b8676 0x196e3b480128cb3 0x4a32ec7590025 0x1dec009465f8eba)))) (q (q (q (w 0x199e3b080128cc3 0x4a334c7410025 0x1d94009466b8eda 0x1b7639480128cdb) (w 0x4a33ec67d0025 0x4419f40138d3a 0x1a76370833e8023 0x1a72006c00d067d)) (q (w 0x1bfc316433f8dfe 0x195607a86548c5b 0xaaa32bc6fd0cad 0x41415d42ab8dbe) (w 0x191e07e86468577 0x126a325c0fd0c95 0x3f4324449b81fa 0x190e07e86428c93))) (q (q (w 0x196a32cc6d30cb1 0x1b9432e465b8dea 0x197e374865e8cbb 0x199a330c7070cc1) (w 0x1b6c33446678dda 0x19ae37c866a8cd3 0x1b72336c6f10cd9 0x19d433e469d8dae)) (q (w 0x4e34a80128ceb 0x9ca33ec57311d1 0x222c11342738af6 0x1b862c587f48dbb) (w 0x12ea387c10f11bd 0x20f410347298a16 0x7d443a4741821e 0x824086875983ee))))) (q (q (q (q (w 0x44421475d841e 0x5823b0c7cd001a 0x162426c45d98bb2 0x25e44944765828a) (w 0x6ac2da47698a3e 0x8d43f2476d8a36 0x7cc10447718502 0x19623bdc2350ee7)) (q (w 0xd3441247f58102 0x129c25484fb032a 0xf0417485dc9117 0x1cd246fc3e707d6) (w 0x1db42d848e98a3e 0x241e1ee835b0edb 0x14fa01fc03f0191 0x7ac4a5490d873a))) (q (q (w 0x243e15482a303ca 0x794492c28b054d 0x62a49bc90f1322 0xa8c13981c511de) (w 0xeec43948ef8552 0xe641894873877a 0xd740d3851a9273 0x157c2d985b50422)) (q (w 0x111c1fc435d8ab2 0x25e642982089297 0x16dc2da81a3107d 0x26362c188f4907f) (w 0x21d6097813510e9 0x23be135857b11dd 0x159410881a7024d 0x62a4c7c5b70b6a)))) (q (q (q (w 0xa7a4c9c1eb03ca 0xa04360499984f2 0x147c09984c69337 0x112c425499d8932) (w 0xe3c1ca832a933f 0x268e2b285b89343 0xfd24d2c50d0a6d 0x4cc49449a78ac6)) (q (w 0x10542cd85b49353 0x14e24d5c4810b8e 0x56a4d6c4fb09fa 0x21f24d7c0f901ee) (w 0x21f62d0846d0792 0x1c0c3e689930d19 0x26ce17d84dc9363 0x26d632086630a25))) (q (q (w 0x8aa4dbc1f9043d 0x162c0fe89b9851a 0x26f620b83d09377 0x105c4dfc44b0905) (w 0x128409f815a9383 0x27163ed83d29387 0x26fa4e3c5a30b69 0x67c09349bf8832)) (q (w 0x272e09984c89393 0x273614084550b91 0x1d824e7c43d05a5 0x170a4e8c46f08da) (w 0x274e29b897f92fe 0x8824eac5450439 0x26542dc49d78262 0x276e2cf828493b3)))))) (q (q (q (q (q (w 0xa3414f49dd8c56 0x27861ca848693bf 0x14da4f1c27d0b8d 0x1bca4f2c4fb09fa) (w 0x279e07b80fd094e 0xfc24f4c2790549 0x6d42e249eb88de 0x6d42e449ed8366)) (q (w 0x27544f649ef8366 0x129a4eac1b30362 0x3dc0ae49f189fe 0xdc426249f381f2) (w 0x9a435849f586d6 0xe2432249f784d6 0x15ec13588a093f3 0x27f617a831093f7))) (q (q (w 0x27fe28084fd0b85 0x134a500c34f0949 0x142c2d84a0385f6 0x12141b485c2940b) (w 0x13ec4f84a0788a6 0x44006865a93e3 0x282e1e288049413 0x240a506c58b045d)) (q (w 0x171a481c26b0e0e 0x111c1f84a0f84f2 0x284e2b583f29423 0x171250ac2df1421) (w 0x4415b4a178b3e 0x4400686669433 0x27441f84a1b8f4e 0x287e099815c943b)))) (q (q (q (w 0x1902510c4550d9d 0x1912511c4530896 0x26f2512c4530896 0x74c45449bd8776) (w 0x7564a281d511ce 0x22a608180ff0421 0x2862473c69504d2 0xcfa50cc2f705fa)) (q (w 0xaec15b8103111a 0x134c0e78150944f 0x94c3ef4a2989b2 0x28ae1e582b88fbf) (w 0x1212516c05900d5 0x8417849f593ea 0xb3c31a8662945f 0xda41b284c48cc7))) (q (q (w 0xc2a4fac9f51463 0xbac09d4a3385be 0x28de1cc8480946b 0x28e600385ed0139) (w 0x1aa51dc39b0909 0x4ac113405180a2 0x28fe1d18492947b 0x74402f4a4188d6)) (q (w 0x11940e8c0e501c6 0xe8c1d480111487 0x290e19b8a42948b 0x290424685cd0889) (w 0x1c8a523c01108d6 0x290c52385d3124e 0x1fd403a807d148a 0x1c7c01980370cb2))))) (q (q (q (q (w 0x10402380c89487 0xa0401f80e900a6 0x11d4385809906c6 0x161438a84150856) (w 0x146c2c988270b32 0x9dc07489270ade 0x1c7438686d10d2e 0x13ac12982050d6e)) (q (w 0xfe0d784470b2e 0x7bc01f82710e45 0xa8c15381a10cee 0x264439140478ba6) (w 0x1b4c38f804703ca 0x11e2e982a70546 0x11c029c31f0925 0x201a023c5d30b2e))) (q (q (w 0x290c02341a18b9a 0x13ac4778722808f 0x1c24369871f0b2e 0x14a023c5d3008e) (w 0xdc33b403f807e 0x92c0f782a880a7 0x80c48c424b82fa 0x196414a86d30b0a)) (q (w 0x92c2cb84e50066 0x1c22125c5d3006e 0x1c8c4778861007e 0x92c0bc81c50552) (w 0x165c27580370cee 0x1c7c52180470ba6 0x44046403f8da6 0x1c4c3f387150fda)))) (q (q (q (w 0x105421d84350856 0x62c15481a30b6e 0x1c2c14582871322 0x1c7c4778709046a) (w 0x249c01f87210da6 0x92e0198658808f 0x9cc0f7427780fe 0x9ac15481c5100f)) (q (w 0x12d427089189487 0x16cc2ac85610aca 0x62c1548517033e 0x1c2c14582871322) (w 0x15dc5218709046a 0x1c7c2e88047006e 0x11e01f87210da6 0x1c22125c07d0495))) (q (q (w 0x11c391427784ee 0x8d40e1870a808f 0xa8c4c8826b0e12 0x1c7c02387230ba2) (w 0xfe01f87210da6 0x1f9a023c0250cb1 0x243c4034919882a 0x1744135896d0386)) (q (w 0x682403c6d30e3e 0xcc41d9496d8b0a 0x2401e4a4588ea 0x68c0f74a47811a) (w 0xa8c2db828b1493 0x24dc43082710876 0x292e38f86d30ba2 0xa340e189910545))))))) (q (q (q (q (q (q (w 0x293e1e68a46949b 0xf141fa80270fe9 0xde45228a518b16 0x1c4c21a8495091e) (w 0x29242db4a45949e 0x29345224a498552 0x201c2e889371496 0x201e01f86d30e3e)) (q (w 0xa8c32c802f1485 0x290e2e8826b00fe 0x15bc41387e70e29 0x290c38482350e42) (w 0x1744403870b082a 0x111c17387f89487 0x160424787150e36 0x1c442b781a1104e))) (q (q (w 0x7143bb4a458ba2 0x15ec13582a30552 0x291439082350e12 0xfc369871f1486) (w 0xfe2e888070e16 0xd5c256c4ad0ed9 0x165c2cc867d0ab2 0x1c2411a87210342)) (q (w 0x15e421a84950112 0x1c2c2e8803f0e26 0x1624112403f900e 0x16660428696844b) (w 0x19f639082350e15 0xc1a403c2c5061d 0xfd42338a43804e 0x80c0234a4587e6)))) (q (q (q (w 0x2532023c22b044e 0xfc391494d804a 0x151c10b84c8807f 0x1fd210bc3e507d6) (w 0xb9c10b4a4b8066 0x160438d8a4b0e22 0x26342c98715118a 0x8d439087230b9e)) (q (w 0x121210bc03f0e2e 0x19dc077839b118a 0x2944019802f0e22 0x263604386970fea) (w 0x1212053c0a70b91 0x26343854a4f889e 0x85e01f8717042e 0x85c2b9898d0cf9))) (q (q (w 0x164a10bc03f0e2e 0xe6c388467d8b9e 0x23142c58046931b 0xfc38b8897008f) (w 0x294e1cc848494a3 0x294c52ac0370e21 0x294433b804714af 0x382023c03f0e2e)) (q (w 0x1adc33b815300b2 0x8ac07580ef0b12 0x1f403a80770d2e 0x11c11380250cb2) (w 0x19f2023c03f0e2e 0x2946391867d8ade 0x19dc017807d0cb1 0x2966075869701da))))) (q (q (q (q (w 0x1a5c1258a530e21 0x115452c8483083e 0x1c5c023828d0d6e 0x11e10b8713007e) (w 0x215a52cc84d07e9 0x160438d87d9042a 0x1c8446287230cfa 0x1c4c01f8717046a)) (q (w 0x11c3858715042e 0x85e22883e6842b 0xcc15c4a5b8132 0x13ac49f4a5d8796) (w 0x29462c18a50927f 0x1c2c11a8721042a 0x2143844047808e 0xdf41834215808e))) (q (q (w 0xf2c1fa83f314bf 0xb8c2624a618b06 0x1fc32c45218a42 0x3bc33b802f14c7) (w 0x299e04c87d894cb 0xbc019898d0ced 0x299420f848714c6 0x1c2438982150d2e)) (q (w 0xfe01f8717008e 0xfa10ac02707e1 0xfe02387090112 0x11e2eb862f059d) (w 0x2636077839f090d 0x298e0e6858902a5 0x16e2532c5170b71 0x167c4124a698346)))) (q (q (q (w 0x17242e3836d0a4e 0x167c2e34a6b87ca 0x29be0f5829e94db 0x29c6075845514a5) (w 0x1642539c9110fa9 0x21a426a4a758b02 0xf141fa4a7789a6 0x29ee041865894f3)) (q (w 0x29da53ec3990a7d 0x29fe2c084df093a 0x2a062c084df0b21 0xa82541c5250b85) (w 0xdcc1ba42a18346 0x19121b9c52505c2 0xf141ee43758bf6 0x2a1e16284a8950b))) (q (q (w 0x1ada544c993053d 0xf72545c28d08aa 0xa1c4204a8d85ae 0xb141ec48a19142) (w 0xff420083d2951f 0x3e407d821c9523 0x2a562e887789527 0x2a5e15682af1149)) (q (w 0xaaa54cc0ed112d 0xac41ea4a9b80fe 0x120a54ec75b055a 0x11462288a9f81d6) (w 0x103e205840f091d 0x236a550c3870919 0xe8c24648db88ce 0x161c5014aa388ce)))))) (q (q (q (q (q (w 0x124c1bd80e6954b 0x93413480b486f7 0xab4157830e849b 0x2aa62c383f4954f) (w 0x2aae15982ad04e9 0x16da556c1a70249 0x161c4024aaf84e2 0x15e421f85b8900b)) (q (w 0x2ace1d384929563 0x2ad61f9837d07e9 0x19f255bc5cf0545 0x15bc4134ab98ab2) (w 0xa9a55ec5cf1577 0x160c4674abf84f2 0x5341c1852c9583 0x12e2561c4d909a6))) (q (q (w 0x25ba562c88105b6 0x111c245496f84d6 0xabc43d4ac7870e 0x15e44e74ac98562) (w 0x1d5a565c3c5139f 0x7cc2a64acd8066 0x2b4615982b1159f 0x123a569c7f7053d)) (q (w 0x25942db4ad58ba2 0x2a9e5538acc95af 0xa9a566c3a90919 0x2a6a56cc16d0396) (w 0x127425c4a9b8066 0x2b7601982aa95b7 0xaa2419c5d11065 0xc3c3ab4adf83da)))) (q (q (q (w 0x2a6e15682af1536 0x16d4570c2530411 0x8d40f987790af2 0x2a7454a8ad10b36) (w 0x1cfe39f8a9b0e4e 0x2a7439f84350ef1 0xf742b185b08e7f 0x2a562bc835306ae)) (q (w 0x2a6e39f85930ee9 0x2a763b382af11c5 0x1dac2738aab0e19 0x15c43938767153a) (w 0x1cfc3ba8a9b0aea 0x1d9e438876a8aeb 0xacc15785750b02 0x1dd42cb873f0eea))) (q (q (w 0x1cfc3ba85d30e7e 0x1cfe27385948aeb 0x20123b5c19f1161 0x2b243b148718796) (w 0x94c3bd4a9b8aea 0x2a1616b8a84953b 0xacc15788050ecd 0x15d43b18a970eae)) (q (w 0x1d5a3b3ca9b0ebe 0x15d43b18a9715ba 0x2a6c3af87670796 0x1d5e13c82308aeb) (w 0x80c1e588050dc1 0x2a5e1e483f28ecf 0x12ca54dc2030459 0x15542b384b9155a))))) (q (q (q (q (w 0x20455382aa9557 0xab415883d50eb6 0x2ab62c58230954f 0x2b4621a857907b9) (w 0x296256ec1450459 0x29662c58025004e 0x23d2467c58b119d 0x161433e4ae38b0a)) (q (w 0x2be057825095cb 0x197a128c7e10441 0x2b9e3cc800d0022 0x28aa574c07f0cbd) (w 0x161c1f883f30606 0x2bae03e865e9457 0x8420e4c1c90a59 0x205a090c12103fe))) (q (q (w 0x1624114481783c6 0x23362c088cc95db 0x135426b85870609 0xd3c1fe832a95df) (w 0x282e2c38a0a869f 0x2bc613d827f1049 0x32579c49d0ec9 0x87a57ac3a30752)) (q (w 0x23041134af78fc2 0x1d663ac82089183 0x1212542c57d1509 0x2bee1cd8af981da) (w 0x17c180838507f1 0x7dc00b8a3895fb 0x28e6104820f03e6 0xb4a579c4e315e5)))) (q (q (q (w 0x275c08c42d38866 0x183c2f185fb0136 0x841f44aff90aa 0xbca580c09b0442) (w 0xb9c2644b0386ca 0x1b82582c0fd01f2 0x147c26346e191e6 0xb1404486e691e7)) (q (w 0x2c1e07e80f70952 0x2c2607e80f7150d 0x1fc585c0310ca9 0x2c3e03f8654961b) (w 0x89a489c14b1225 0x231c3734b118516 0x21437580890d26 0x1b4402a86ef0b16))) (q (q (w 0x107c54f4b13961a 0x2143738693162b 0xa3435984550112 0x1543778b13045e) (w 0x2a7a589cb0d0da2 0x2c5e20f8a9f88aa 0x3dc07c8b1302b9 0xf9a586cb0d0da2)) (q (w 0x3e4479480b9016 0x17344b748f381fa 0x8dc4f9496f8df6 0x1c0458686d90da2) (w 0x146c2d9496f92de 0x93c09089f3886e 0x9cc0f188170eee 0x25bc13582a90546))))))))) (q (q (q (q (q (q (q (q (w 0x17442bd86fb01ea 0xa8c13987f68eef 0x9ac37d80f50552 0x25bc14086b292df) (w 0x88c589cb0d0db2 0x3e44b786b30132 0x3e658686d901f6 0x3e4375857b104d)) (q (w 0x1b645898a9281f3 0xec3714223961a 0x11544d583991627 0x8dc368857b0502) (w 0x1ddc377896f0d66 0x2c3436c822304d6 0x280a07cc0f90e02 0x173c07c4223893a))) (q (q (w 0x25be0a38b0e81f3 0x1b9c18188b90dd5 0x136c16f8089161e 0x120245cc7770dde) (w 0x1bca4d5c5b9082a 0x13a427186e3160e 0x1bac46486e69407 0x156c2c3808909ae)) (q (w 0x1b444b78a031172 0x1bbc58686d9046e 0x3bc44b48b98eee 0x7b434986731193) (w 0x1ddc377829f010a 0x260c4d74b0784d6 0x9e42e08b070da2 0x9ac28e88b91526)))) (q (q (q (w 0x23cc37b80f90e02 0x19ca45ccb0d0db2 0x75c0f6853d073e 0x1b4411b89ae8ce7) (w 0x5b2339c1d70ce6 0x1b444b78a03023a 0x9e43fb8a93046e 0x273435986fb01ea)) (q (w 0x3e438088b90ce6 0x1ddc37788f30dee 0x19cc14f8b0d0db2 0x3e4380826b1172) (w 0x1ddc3778b0d0db2 0x4761ad82da81f3 0x23c207cc0f90e09 0x23cc37b4673888e))) (q (q (w 0x4823bbc5810d67 0x1532090c57f04ba 0x26242da425d8776 0x1bec07a86f30aee) (w 0x22e636c859b0e0a 0x279c423c253108d 0x3ec45c849f041a 0x1b5407b81bd0e0a)) (q (w 0x3ec2a685d101f2 0x1c141dc899501fa 0x22e620e89e081fb 0x1b5407b80fb0415) (w 0xc4368496f81f2 0x1f432a896f0472 0x3f4377888f0d26 0x1c0407c86d50772))))) (q (q (q (q (w 0xb3c319862081fb 0x2b94382469384b6 0x2c1437b498981fa 0x2c2437980fd09be) (w 0x9e40eb88928de7 0x3ec54989af040e 0x3e436a823301ee 0x1bcc37184f10da2)) (q (w 0x1b6407e859701fa 0x1c1407e85cf1312 0x3ee21d85b481ef 0x23d207ec5cf0b2d) (w 0x3dc37385cf0eee 0xde424a46e38e0a 0x1684546876c8de7 0xde41d98475078e))) (q (q (w 0x2b545268495152a 0x15e437d80f5126e 0xd142134777886a 0xd942a1887a9127) (w 0x16244894989940e 0x1b445828b129227 0x1b8c380896f0472 0x19524d7c0f90daa)) (q (w 0xc1232ac08105fe 0x13541bf86550062 0x2bcc24e814509c6 0x26bc37b437f8b12) (w 0x3dc37383df06fe 0x8d436c82390da2 0x1b54371870112de 0x17443bb437f81f2)))) (q (q (q (w 0x166c29789aa8cab 0xa2c2e385c91322 0x514227822704f2 0x279c28588f30dee) (w 0x15e437d80f506fe 0x195437782390da2 0x1b544b782350db2 0x1c1407b86e701f2)) (q (w 0x3d6371870107be 0x1c1407a8abd0dd5 0xdfe2238a1281ef 0x200a32ac1d70551) (w 0x75c15246e3893a 0x8b41018b0a8dcf 0x8d436886d9028a 0x3e436a896f0472))) (q (q (w 0x1bac2c380f70e02 0x2b5a07ac6b301ea 0xacc32540f7886e 0x190e159864281f3) (w 0x126a323c2b30c8d 0xacc324449b8566 0x19260448ae88567 0x2a32325c58114ed)) (q (w 0xd5454a46b38afa 0x1b562bd88328da3 0x233236cc58b1055 0x13ec1a746eb89ca) (w 0x1b8e27186e2869f 0xd72377c00914c1 0x13ec4da435d8a9e 0x1bee2bd898e8def)))))) (q (q (q (q (q (w 0x24da380c1e315b1 0x161c57e47058ba2 0xdce22d83728eef 0x135e26b855b09b5) (w 0xdca26dc44f0fa9 0x43c0de43738716 0x105c20e832a9007 0x9d624c82749057)) (q (w 0x1532419c10f143d 0x45c10548cd8c8e 0x22661dc889891e7 0x1642023c0f5008d) (w 0x26542d845918b0a 0x25be1ad85b6926f 0x8fe11e823f0439 0x1c5a4c7c2e70989))) (q (q (w 0x26ae3a487af1352 0x2324d7c7bd1411 0xb9c1f449b58012 0xb0428684a493c3) (w 0x7e411044a58a8e 0x63c08d49e78126 0x115422786c29407 0x117c140885a9413)) (q (w 0x3bc3484a138132 0x3b43374a1f8ce2 0x19d250fca1f01d6 0x2936345800d0022) (w 0x14f2379c6f3091d 0x2a0a530c1b10376 0x65437b4a778a86 0xf0a549c5370a7a)))) (q (q (q (w 0x7404f43c38802 0x28aa04fc21f043a 0x143c4124a9588d2 0x3d425484a7069a) (w 0x161c17d88fa8953 0x167422b85c291f7 0x2b6631f82f295af 0x2ba602a803b007d)) (q (w 0x3d422b845b1049 0x12141a2848295fb 0x10607a8040960b 0x1d7247cc0f511f1) (w 0x3d443a475d81ea 0x222e07a888a90eb 0x1a2ebc0f50bad 0x3d42ed400781ea))) (q (q (w 0x21ce07a88728bb7 0x17722f2c0f50bc9 0x3d42f145dd81ea 0x215607a88548bc7) (w 0x183a30ac0f50c29 0x3d42f0460f81ea 0x182e07a860a8bc3 0x237a0bbc0f502ed)) (q (w 0x3d441248df81ea 0x29ae07a8a6a904b 0x28e2578c0f515e1 0x3d43ac4a3981ea) (w 0x3d607a8afe8eb3 0x4f257fc07d1085 0x194a583c5e30c0e 0x224e4498b098c3a))))) (q (q (q (q (w 0x8b2111c4e10445 0x138c26a4b0b8b76 0x1c52586c49d028a 0x1a3a587c7a1021e) (w 0x1722589c78d0736 0xe6429e4b1988b6 0x44006866c9637 0x17941954b1d8f66)) (q (w 0x2c862c583f2963f 0xd644b74b238796 0x2c96087820a92df 0x2d242cc56510b1) (w 0x8aa03dc07b0822 0xfc2208c56b0aba 0xa82593ca2b060e 0xd9c29b42a18356))) (q (q (w 0xf92594c5250b86 0x2042595c45b05c2 0xc0c26c48118bb6 0x21ca596c587028e) (w 0xb1c24383d30712 0xafc58f4b2f857e 0x2b762c48adc9663 0x1604599c67d0fa1)) (q (w 0x16dc20a83d8966b 0xa6c3e882c50a06 0x51426e4b37852e 0x13a455289529673) (w 0x226a4a9c5070a0a 0x254c38f8239021e 0x16dc3e849538f9a 0xa6c2818953082a)))) (q (q (q (w 0xa5c59b8789166a 0x14242bb85b292a7 0xb6c2594aa58a06 0x1ef455287d0966f) (w 0x254e14b829b12a6 0x2c3259dc39b0625 0x111c51b4b3d8b12 0x14242bc85b2967f)) (q (w 0x254c3cc87d10a06 0x28ca4a9c29b052e 0xb42694a33857a 0x141c2828b4189aa) (w 0x2d1604487389687 0x14140a7890b09b9 0x16940af490b8a0e 0x75c09581670e3e))) (q (q (w 0x2d1c01384dc968f 0x141c2828b431216 0x2d0e03c862c9217 0x2d1e28385090ada) (w 0x242c5a3857b0fa1 0x242e4a98739166a 0x254e322863b05e5 0x242c5a3c54f12a9)) (q (w 0xa5c14d85030a12 0x2d2618183f89217 0x142414b855712a9 0x242e48585030536) (w 0x16ca4aac23702b5 0x2d2e28185090af6 0x2d3614b829b0fa2 0x2a940b0810f135d))))))) (q (q (q (q (q (q (w 0xce419982390fa2 0xc438f4b4f867a 0xa5c14d81d7169e 0xc1a5a7cb4d0e72) (w 0x24843c44b518076 0x75c0f68a4d0076 0x248619e83390666 0x8b25a9c90b0f8a)) (q (w 0x140c2848203168e 0x2d560998882968f 0x54c11c8b470ea2 0x2d3c3168b530e3e) (w 0xa5c14d8279030a 0x2d3439c890b0f8a 0x2d1e1198b54852f 0x1f1413c816b0e3e))) (q (q (w 0x165c5a687391216 0x2d3614d82970f9a 0x8b4012816b02a5 0x1d442c285930aae) (w 0xa5c3e68597169a 0xa5e485829b030a 0x12ca485c56f0b65 0x141c28182d70afa)) (q (w 0x140c284890a969b 0x3bc20f84869217 0x4cc1148750969f 0x57c38f4b538256) (w 0x2d66113875096af 0x75c5ab812b0266 0x24fa5abc71f052e 0x173c3e8493f8b06)))) (q (q (q (w 0x110c2dc85d496b7 0x1ce42bf8089010a 0x1545ad87cd0472 0xccc284829d16ae) (w 0x1ef438f8503067a 0x9c422185b0853b 0x11dc3e88aa50aee 0x140c19e83330a12)) (q (w 0x15245a984c696af 0x1d442c5820903e2 0x147c3f3877b1436 0x9ac2d88739082a) (w 0xce419985090aee 0x94c02a8503067a 0x2d5c3d982a30fa2 0x1ef414b87cd0f32))) (q (q (w 0x13d25a9c29d0e3e 0x140c25a84bb05ae 0x4925abc57d0a0e 0x1f440bf8aa504d6) (w 0x1ef425f8b5316ae 0x13ac5a64b53853a 0x2d5e4138a1a969b 0x1e625aec4eb0b2d)) (q (w 0x16c420a84350fce 0x2d7e2b885090a06 0x110c58d8b4d0f11 0xcf419c8333163a) (w 0x140c2d8851f16be 0x9c45ab85710a12 0xccc0eb87d1154a 0x15c414e833d0672))))) (q (q (q (q (w 0x18b214ec7bd16a6 0x4cc0af4aa58102 0xa8a5a9c237169b 0x61414b8b5b1206) (w 0x1f44481890a96af 0x27ec3e84b5f830a 0x2d8e0eb8b5296c3 0x1c7c3a88b570f9a)) (q (w 0x5fc0938b6096af 0x2d5e14e849f16ae 0xa5c0eb8a3d02b5 0x1c7c11c829d021e) (w 0x2cca5b0cb570e72 0x2cce5b087cd0b0a 0x1d445b0c2331065 0xa745ab87391666))) (q (q (w 0x58214ec9210e3e 0x179456c4921821e 0x246c3258b1c95b3 0x2d5e101862c9667) (w 0x1f440c289031695 0x1ef42a784b49697 0x4ac083810f09aa 0x140c282815f02c2)) (q (w 0x49425a4b658a0e 0x135c0138aee96cf 0x141c19c850502ca 0x59601d829d0f8a) (w 0x59438f823916c9 0x14140eb8b330f9a 0x141c19e83390666 0x57a0b2c29d0f8a)))) (q (q (q (w 0x2840724b338466 0xf9c3658073088e 0x2d9650980930782 0xc3a5b4c2df1145) (w 0xf0c17a8645057e 0x14942a683e10802 0x285c2cf821f0b8e 0x12f407c863f04f6)) (q (w 0x17742f185e5000e 0x1006017862c8787 0x13843c483c300da 0x43c084810d0f7a) (w 0x75c599813102c2 0xa743e2876f09f2 0x1c7c11981ef03e6 0x2d640c2817f02ca))) (q (q (w 0x20ec31643c3852e 0xf0c266814f1077 0xa5c0b2829d0f8a 0x13345998750899b) (w 0x75c38f83c30256 0x133604983e68787 0x5960b2816b0785 0xa743e28297129d)) (q (w 0x18b214bc1650e72 0xac07343c380fe 0x2d6602a803e9667 0x1bfe37f807f056d) (w 0x1bfe37f81650e71 0x1bfa468c4e511a1 0x5945a246ff804e 0x10542dc87d0968b)))))) (q (q (q (q (q (w 0x1e9c1dc890307a6 0x614284854f0b0e 0x110c2dc4b6b8a06 0x1f445a585d10af6) (w 0x140c19e83330a12 0x59c012815096db 0x1ce45b584dd09a6 0x6142828165052e)) (q (w 0x1bfc14e87c50a0e 0x16c20b2cb450f32 0x59e28185090af2 0x2b4214bc8b30439) (w 0x162459c429d878a 0x129a37fc5070a0a 0x21d2253c1970336 0x9d259cc1f503ee))) (q (q (w 0xb9c5394b45858a 0x2dae03e862c94e7 0xfd21edc3db0b71 0xb41834b6f805a) (w 0x2dc65ad8596805b 0x1e245b9c2e711c5 0x43c1034b758ff6 0x2de60f98ae096ef)) (q (w 0x1ce433e85850ea2 0x2dee2e7890b04d6 0x10024b9c13312e5 0x9a4356440180fe) (w 0x2df60ab84c684d3 0x1e9a5bdcb7b0fa1 0x1f142b7882716ea 0x2dc427687bd166a)))) (q (q (q (w 0x2b8c3a84b358fa2 0x9c439c84430466 0x2d7c2b7890b0b62 0xcf419985090fa2) (w 0x2cd45ac871f0a06 0x1202485cb5b16f6 0x2c6a59ac399089e 0x14344124b5b8986)) (q (w 0xac1834b5f8a1e 0x114c29485c296e3 0xc4c1a5848696eb 0x4ac1144b7b8722) (w 0x12361d7848c8453 0x2dfe30781310bb9 0x9c45c0c5770b71 0x1f1416f86fe9707))) (q (q (w 0x59e21a81668dff 0x16da5c2c5270c1d 0xf4c104841504a6 0x2e260a28226970f) (w 0x14f45c5c1950a6d 0x2e3e20e8486971b 0x141c28185770975 0x4f430586029723)) (q (w 0x2e5614682a69727 0x2d2e3e885d11695 0x162c52c8b431489 0x17941b6832a9687) (w 0x5c1a5841b0b96 0x83c1e983e50a8a 0x25e404b80910412 0x13e422f83b90fb2))))) (q (q (q (q (w 0xb144bc4b978ede 0x1ef424a83190f12 0x23fc2b685770b5a 0x162c04683cb0406) (w 0x94c3658b970f4e 0xaa413c828d0d5a 0x141c28482a710c2 0x1e645a5873902ca)) (q (w 0x2aba18cc5d102ce 0x2e1a2d6c5d10876 0x2e1e0f985030772 0x2e5e485877b0f99) (w 0x20225cccb4b0e72 0x16cc14a854f0aaa 0x1e9c5cc8253054a 0x1e6418c8751170e))) (q (q (w 0x61428485d102ce 0x1ce40b285030312 0xc663d987d11696 0x2d2e5ac80310785) (w 0x1e6423a891915a9 0xce42e88167172a 0x1d441ef8165067a 0x242c3e68739046a)) (q (w 0x2b720b3c7d11696 0x2ba45a18a5916ae 0x8d43a881670f4e 0xc645ac8b4b0e72) (w 0x59e3d9890b0f9a 0x224481808516d9 0x15042634319830a 0x2ba628f88f10f67)))) (q (q (q (w 0x89c5c4812b0f8a 0x21ea5a1c167089e 0x9e43ed88570dfe 0x1bfe0b3844f1686) (w 0xa40a985891075 0x61414680e7044e 0x2d9408680f49687 0x1dbc27c81bd1006)) (q (w 0x9e40f9890b0f9a 0x1f625a5c27f04f6 0x1e640ee815b0436 0x42412b86ad1562) (w 0x2d2c12985030a12 0x59412982a50baa 0x242c0b3844f08ee 0x2e5c13c83190e72))) (q (q (w 0x12a25a5c3190e72 0x13e427087bd021e 0x2a742dc4b578ede 0x140c2848b35082a) (w 0x2d9648587cd02ce 0x13742a78b570f12 0x1f1416f836d09ae 0x4b443d85410b3e)) (q (w 0x171c5aa87d10256 0x220c3ed85c9133e 0x14145a187511696 0xce423b84710a0e) (w 0x59c22783df067a 0x2d2e38f83190e72 0x225c1c380510d15 0x1ab443c80eb090a)))))))) (q (q (q (q (q (q (q (w 0xa9c2ea8271044e 0xce4199817f053e 0x242c0b3847702ca 0x1dc43a8844f0d96) (w 0x242c3e681670d96 0x134a5b6c3190e72 0x149c3e2858916ae 0x1724283850510ae)) (q (w 0x10545c1805096af 0x5fc59a83b109ee 0x140c19c83330a12 0x242c0b3847702ca) (w 0x137426988790f12 0x1f5434587c50b12 0xdb45ab878915f6 0x21ec2a0859f05be))) (q (q (w 0x17244cf85c70fa2 0x1d445b682790fb6 0x1c7c5a586cb0ee2 0x113c28383390a0a) (w 0x1ce448587cd02ce 0x16a45b248798632 0x59414f82a70baa 0x1bfc3a8803b0f12)) (q (w 0x11dc18c873910f2 0x13722d4c90b02ce 0x1f145b282df0a9e 0x215c3e8812b10f6) (w 0x16a413c88830fb6 0xec3c485070a0a 0x1ce443c86ff0ea2 0x16a60b3844f0632)))) (q (q (q (w 0x8d438f86ff0ea1 0x16a448587cd0472 0x16a418c87388b53 0x1bfe04d85dc8b53) (w 0x21e60db81bf098d 0x8ac39c81f10411 0x16a43d3858b141a 0x3bc134829e9697)) (q (w 0x59c44b816702ca 0x9a4200868a84d3 0x9a43bd873884d3 0x242c3e68b4b0ea2) (w 0x283439c440184f2 0x1c7c20082390b4a 0x16a43d3890b0f9a 0x9e4134440184f2))) (q (q (w 0x89c0a1883a84d3 0x1e9c13c883b8b16 0x1d42200c4010b52 0x1ce42008b4b8ef6) (w 0x9a648587cd04d2 0x1f142c38b6909b9 0x141c282812b0266 0x10062d487a702ce)) (q (w 0x8e413488b30411 0x1f3418c87390e3e 0x15dc3de42699216 0x2bec01a868a96af) (w 0xa34365803b0f12 0x1e9c5a581671076 0x1f3418c87390b52 0x26ca134c2691216))))) (q (q (q (q (w 0x4ac09987c50b0e 0x2762282c5070a0a 0x140c2848555076e 0x20ee0f888908d17) (w 0x1f43458b490c59 0x223c35688570f8a 0xa3423987db0fa2 0xce42c5829f04f2)) (q (w 0x1e9c23b8165067a 0x59c13482530b52 0x94c0b289988c5b 0x2e043e8468b84d2) (w 0xcf419985090886 0x94c0b384770a06 0x141434588829123 0x1f3411c85a90f4e))) (q (q (w 0x1a2e18c87391216 0x1a2c16d8b910fa1 0x43c3de81070666 0x1f340f982390416) (w 0xc6439c83cd1216 0x14fa316c62d0ea2 0xa34239468b8336 0xcf419c88cf044e)) (q (w 0x2a924ccc16708ee 0xf142c5899916de 0x1f441ed84ba9333 0x200c09287bd0afa) (w 0x141c281850902fe 0x1ce4129890b0f9a 0x105451b417f8e3e 0x14242bc85b907b7)))) (q (q (q (w 0x1d42283c1670a06 0xc64134899902fe 0x1e9c38f862d0f32 0x2d5c2dc417f8b52) (w 0xf543c48415058a 0x1f6c01d87d107a6 0x140c284829f04f2 0x5fc134825302ca)) (q (w 0x1e2428387d08c5b 0x94c31687990076 0x1f120bfc17f04d2 0xb7c17d85490992) (w 0x1e9c28283f1043a 0x9a60bf84470b52 0x1ffa282c4550d95 0x26ec2824507858a))) (q (q (w 0x5fc2d487a702ce 0x614481829e8c5b 0x3ac40a418582ca 0xb1c597821f0bb6) (w 0xf4c1ec854b077a 0x107c2d4876f09f2 0x1e241e1801b02ce 0x16940c2827904d2)) (q (w 0x242c356862d0ea2 0x14120c2c71f010a 0xf0e22381671686 0x1e220b2c165053d) (w 0x9e413488830802 0x9a648587cd0472 0x9a40b282710fa1 0x1d440c287390e3e)))))) (q (q (q (q (q (w 0x1ef20b2c17f0786 0x6f4104810f1122 0xf0c3a881f302ca 0xf340c287390472) (w 0x1c7c0bf890b0f9a 0x2d401580e282cb 0x1b2c0438081154a 0x5943cc83f108aa)) (q (w 0x1e9c0b3833d0312 0xae0bf84470b52 0x5960b388390a09 0x616015803116d5) (w 0x89c1fc814516a1 0x223c36583b7051a 0x1e9c19c858b08aa 0x59c0bf84470b52))) (q (q (w 0x6260c286ad0056 0x1f442dc854f07e5 0x8244478253076e 0x140c284823503e6) (w 0x5fc22385a90f4e 0xccc221890b0f9a 0x59c23b833d079a 0x61435683190e72)) (q (w 0x1d440b2818882cf 0x596015817f02ce 0x5943cc80311549 0xdb429e402b8056) (w 0xbcc010815e82cb 0x5fe1b2816482cf 0x6161b883670a79 0x2b5c2a685271385)))) (q (q (q (w 0x1844304806f0b3a 0x59c31c863f0bb6 0x5920c4c01f055a 0x179431f81671606) (w 0xee43ec83e5003e 0x59655387d90126 0xf420b3c09b0bc9 0x1532134c2cb1402)) (q (w 0x5d6280817503f6 0x24a40ad810b11f1 0x1874329842483f7 0xcce58183e48633) (w 0x2c7a19cc5410b89 0x4cc4d489e709fa 0x5840d8813e867b 0x840ae43c382ba))) (q (q (w 0x9ac2e886fa8803 0x16e42cd85c289f3 0x57c0b7813e8a07 0x46e1e18a030236) (w 0x277c15485d10d89 0x2e4367450584d6 0x17f408d45098eaa 0x16962ed85e30c06)) (q (w 0x16a60ae8a0302bd 0x18b612d81770c41 0x2a4c30484c30785 0x1ab60ae82af0656) (w 0x19b2365c10b02b5 0x198237dc14f00fe 0x13e43ee807f0066 0x1da428f89aa8e3f))))) (q (q (q (q (w 0x1bec1164739897e 0x29aa37dc1fd0b12 0x77442a832504f6 0x5942f18ad913de) (w 0x1ebc37d87490126 0x7c553871f0e72 0x127c3ec83b907ca 0x62239cc2c5059a)) (q (w 0x14f41b6851f02ca 0xb341dc83e50fb2 0xebc33c81df058a 0x1cf42e88495070e) (w 0x127c39c8731113a 0x62604286a482cb 0xf4c1a5841502c9 0x2b620b2c3b907aa))) (q (q (w 0x1bc0038175067a 0xc9c19484ff0a9a 0xb3416281650a02 0xf4c1ea834b154e) (w 0x1f641dc83e5003e 0x17e4302811a800f 0x16a20b2c60d0c8a 0x46a0bac54d0432)) (q (w 0x126c32385f90c12 0x15341ff8164864f 0x5962d2806f064e 0x191c2fe83ff02e9) (w 0x153431e80f882eb 0xc9619283ff05e6 0x11c193c01702b9 0x2c7a194c2e70266)))) (q (q (q (w 0x16a21d7c2c705c2 0x18dc2a685ff0982 0x524167806f07fe 0xffe00f834b008e) (w 0x58435681df0741 0x130c56b860d0c9a 0xd2c1ff801702ba 0xbb417387d9003e)) (q (w 0x46a1d0c3b907ca 0x18bc31b86010bfe 0x144c29b411b859e 0xbcc581836d03ba) (w 0x180c303864f0c7a 0x46c00b81610786 0xb1c170816487ff 0x7c1a583b907fe))) (q (q (w 0x1f641dc83e50742 0x254c1b68b188743 0x57410d8219064a 0x24c1948047002e) (w 0x5d2192c34b003e 0xb1c1d785e50bc6 0x7c04983290772 0x77453541758696)) (q (w 0xe840ba832487ff 0xc963ec83b907ca 0xe8613585d10551 0xf4c1ea8aa70649) (w 0x2102192c0070772 0xe8410882a30b46 0x126e13586d50ba2 0x15342bf81f10f9e))))))) (q (q (q (q (q (q (w 0x13fc3d887370f76 0x105400383250a02 0x1e01583b907a6 0xc96176812f1049) (w 0xb1c170817502c9 0x7c1a583b90faa 0x57410d8b1882cb 0x11c4a9801706da)) (q (w 0x5d600f80930652 0x23e40fd810b1115 0x7ee24c84c30a56 0x24a42e4812f0509) (w 0x2442a6859f03f6 0x18ac2f2849900de 0x7c1dc882b12a6 0x253c354406f882e))) (q (q (w 0x2c6413c80850d36 0xf94037844d06da 0x1b2a0fdc41f0772 0x86c14f860f03ae) (w 0x2c6413c827b04fe 0x17942ee882b06da 0x7c4fb81fb0126 0x7ee20f83b907ca)) (q (w 0x1b742ab81a30a05 0x162413c822b053e 0x11341b687351632 0xee41f2872500de) (w 0x107c34c8271082a 0x2552037c02b0e7a 0x86c307810b03b6 0x2c64078827b04fe)))) (q (q (q (w 0x17dc1b2836d090a 0x24c2f285dd1056 0x2a9c0fd806f14ce 0x1f641dc83e5003e) (w 0x214358406f883e 0xd941b6853683f7 0xb34162806e8653 0x113408d406f8696)) (q (w 0xf940ba801f0292 0x130c4a9411b954e 0xa7c13c85c906da 0x5c0b0815d03ae) (w 0x7c55389f70236 0x145c36e411b87ca 0x1ae439a8503051a 0x524048844d06da))) (q (q (w 0x15dc1f2801f008e 0xffa261c02b0e66 0x5840eb829f04f2 0x1c9413884c3002e) (w 0x5d408d873d0d32 0x1bc0b283e5154e 0xee41f287d9154e 0x107c20b834b082a)) (q (w 0x1cdc04286aa80df 0xf54003841f00de 0x215a003c3b907a6 0x1ebc037cae912ee) (w 0x46e39887490df6 0x254c0d3836d0a05 0x15ec4fd8769024e 0x27dc04286b10d36))))) (q (q (q (q (w 0x105c20a849f154e 0x7c4ff841f083a 0x2442f2882a824f 0xa342e486b906da) (w 0x254a0b2c01f04f2 0xa7c0eb876902fe 0x1a6406b827102ca 0xb1400f81270e7a)) (q (w 0xf541f289ff059a 0x2a9c1dc858d0fb2 0x46c20f841d082e 0x1f9c0038055046e) (w 0x59601587d6824f 0x16240bac14f09b1 0x130e04286a682ff 0x1aa22d2c0330d3d))) (q (q (w 0x12bc2d287d502fe 0x4c0b285b90956 0x2144fd807f0246 0x5962bd88e705be) (w 0x7ec0b280850d35 0x10541dc83e50986 0x46c093841f13ee 0x5960038055046e)) (q (w 0x5fe2da88870545 0x15642cd8a0f0455 0xa2c080818a895f 0xac115822d050e) (w 0x25ec0ac8ae88987 0x145c26185890e6a 0x35c25785b90a16 0x2c420acc5770b1a)))) (q (q (q (w 0x16e428b818b10ce 0x5642b281030402 0x35c34c857704e2 0x107c0b2873d0e66) (w 0x8dc08d858d082a 0xac093800700aa 0x13fc2a640078fce 0x814003411b8a02)) (q (w 0x4240c8820e824f 0x5962cf89e282b3 0x16960ac89ef0c1d 0x171c1b6859d0655) (w 0x4240b045f78b92 0x17dc141860f0bf3 0x5222d2c1650b4a 0xb9c176851f15ae))) (q (q (w 0xebc13d884a8c03 0x43c0848047097a 0x7c0f98093037a 0xf541a587d907ca) (w 0x18ae08683b907a6 0xd2c2d24637837a 0x17942ee83d307aa 0x1f641dc83e5003e)) (q (w 0xf9400f8aa71022 0xa8a2d2c7d90772 0x1d2c363864d851a 0x190c11e860e8c9f) (w 0x166c2a688d70b8e 0x180432785770b6a 0x824087810904a6 0x16940fb80910416)))))) (q (q (q (q (q (w 0x17441f287d9154e 0xf4c1ea834b082a 0x4fa327c9ff0772 0x6c4305860311e2) (w 0x5742a281f50322 0x434105820f02c2 0xf9400f89ff0c9e 0x18aa09fc3b90fb2)) (q (w 0x4fc0f981bd0236 0x172209fcaa70772 0x9ec536462b8a4e 0x7cc08484bc8c9f) (w 0x4fe09f80068d5b 0xb3410581f70b49 0x1b2e1dc83d5021e 0x127436e85170975))) (q (q (w 0x1b1414686010f5e 0x41c08685a50122 0xaf41f287d9154e 0xee41e983d50696) (w 0x1b2c3d685770e92 0x22ca300c02b0f62 0x1804105815d12ee 0x1ec455386370e92)) (q (w 0x1ab608786ac8c03 0x4fe003813f0c01 0x75c300c12b02bd 0x1b3c146829f044e) (w 0x24410482530eaa 0x96a36ac7d903ee 0x187c1e183250836 0x56430785e10c0a)))) (q (q (q (w 0x5740b081f50362 0x7c086820b041e 0xf541a587d907ca 0x16920acc3b907a6) (w 0x1f3c55381590daa 0x4fc00387cf0c6e 0x8e4398413f954e 0x49e093813f00aa)) (q (w 0x4fe2cf823d0b8d 0xc96415862304b5 0x1a4a36ac13f13fe 0x82409f86d505c2) (w 0x43408485a503ee 0xf5444783e5154e 0xee41e986cb083a 0x5642d2469393fe))) (q (q (w 0x2a9c349820b03ee 0x2a9c003863713fe 0x1a093c12713fe 0xb3a003c1270472) (w 0x194c306863305c2 0x49e1a584250ca2 0x15320acc64101f1 0x9c434d45a581f2)) (q (w 0x7740ec860e8c67 0x183c0d8815c8c6f 0x21d40ad8aa70bba 0xd2c0234653954e) (w 0x6f2349c3d307aa 0xba41d746cb821a 0x740ae46d5857e 0x14fa200c40107d2))))) (q (w 0x1bee4d0832b069a 0x117c2238ad50d89 0x4044c84739889e 0xa3415181c3044e) (w 0x39cc02b0e72 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,6198650996004206845993),(6,1053962173398220935),(8,1053962173398220947),(9,85771705958428),(21,235),(22,1035941177416278183),(31,11274756136),(32,17614137118975289423986906532566769681),(35,247610980104290664207699984388),(40,62871669684270893469147278),(41,110512193208336),(42,15099961385),(55,12281765982),(61,116010960257179),(79,688320656035441644330211852306),(83,74357461319984126634999870),(87,75564874335441879278280851),(92,12282282143),(98,123709756727494),(107,1116992775226073129),(109,55531042127945),(122,9683563503006389360226722564636575695824484450308),(123,1153060607928934588),(124,222108194734179),(125,77380587633871626576560285),(126,16980582632),(140,10773348923201055662084),(141,7181320242),(142,130306356609221),(144,125906632220841),(146,98967590600869),(147,144296340871766825958790567160883603275780),(148,125356406571173),(157,10846928735012546469894),(158,10847144907794660253702),(159,6308732987),(164,2150183033198643116711202311913476),(168,819750800968704134),(169,1035923583082487942),(172,262474119626695511910847709250),(177,855787294636171429),(178,6308716575),(179,123615875086332472095555588),(186,74357498236005667501957255),(187,1806001728584532012),(191,9445872510600199241822),(194,6375989296),(196,123157449801756),(208,139104933036257),(220,252231819058339855),(222,66524144902180),(225,17181368495),(228,16040706225),(232,8191282197671789592710),(234,9445786907568770375825),(253,16912916508),(266,14899929223),(267,436896998113927190),(273,9076870067985376272585),(274,127005875388551),(275,12752183462),(276,1107989974220161063),(279,135252682399925),(287,274752016621166630),(291,1270082716897075218),(293,110512194166824),(294,981888634763567250),(296,3468379729814993813526),(302,549493036716564530),(303,1053946228331790493),(305,9335106447525834768546),(306,9335106447525364908189),(308,454917444139106381),(313,1153060604975915181),(314,463926291520200745),(315,110512193306664),(331,423372453591834662),(334,1139534415213011140),(336,140753394712749),(341,9798991939),(345,216060880781411),(346,108312768168070),(347,109412279795846),(348,116009349562502),(349,15234908294),(359,11953940561512800755716),(360,11953940565911115702276),(361,9003024534998502449353),(365,116561924391109),(366,125358017413317),(376,12027664488512367419398),(377,12027736546106405347334),(378,12027736550504854511622),(380,1116992766971650089),(386,963883583378350214),(387,1035941177416278150),(396,262472305979671133941301526556),(402,17614238568164229386743455046382747676),(403,310779163365916677),(404,7248404551),(405,15053020595190753755202),(407,112710814679174),(409,807167736690847856388574085126),(410,113810326306950),(412,7382786110),(413,120407396073606),(414,1148625866756142866285768114191956277628813316),(415,119860593524899),(423,15053034108739421585474),(430,9445872512250003554485),(441,5839118409),(442,10810269458237556883522),(445,9445746397715132563615),(447,135254360088671),(464,139103321890992),(471,144294679154210597108698960016868626284550),(481,88859811129697549787889670),(491,9261364533069014925476),(493,121502545199177),(504,14899929286),(507,77380587570812985120686244),(511,17614177713508382806548700204819161129),(512,3210102794783983697927),(514,118210252169394),(519,140752589643931),(520,14161526967),(550,463924093772251215),(552,436899747228540957),(582,1013431976714641553),(589,76473561155699288189608114),(594,55530907869257),(595,55531914371117),(596,2150185511497016057562679470309412),(598,5192923331761572835453108523466949),(599,138000991666270),(603,1062977070777794724),(606,1182075619436198885535255141489211091575685124),(609,135252212596908),(614,423386199232012307),(619,1071984270166769830),(621,463924093772251209),(636,9335079445721897148584),(641,76473561164703736517214302),(642,9334876759546456178718),(643,454910297179234340),(644,138549605613598),(649,1639370194458083372),(653,130307430383788),(656,56631426146377),(662,16040706222),(669,8486322015906839584791),(698,1491011),(712,1153058410180968631),(715,17181909224),(716,99517076930588),(722,14905518706793661481010),(724,88255274432912840850718724),(726,139104060448925),(731,1153060608667254972),(733,1071984270166614182),(747,1751936540138848260),(748,1121531001148145705),(749,1769950938648330244),(750,1787965337157812228),(751,140750106255527),(752,1751958533056086060),(753,1823994134176776196),(754,1842008532686258180),(755,59380406575172),(757,3252503),(759,3350807),(763,123314344733815953424924734),(764,252230719412477993),(765,3252517),(767,3350821),(768,91812979408937),(770,3252519),(772,3350823),(773,1769972931565568044),(774,14352044320389790793794),(775,1783483730447679532),(776,14499618272979467206722),(777,1153045214095081631),(778,1842030525603495980),(781,3350833),(782,14794766178158820032578),(785,3350845),(786,3187007),(789,6308741167),(790,3910984495092619116572),(792,3252549),(793,1139514621787815964),(794,3318085),(795,1783483730447704105),(797,3252551),(798,3318087),(800,14942340130748496445506),(801,218259904036963),(802,14610298737421724516418),(803,224307217989731),(804,12147802196),(805,9187550532977523703905),(806,140750106321055),(807,6308716599),(809,17614360175957282580105972675921362948),(810,17181409329),(811,9798991979),(812,92368775725096),(813,125354124558436),(814,109960961769544),(815,116558031536212),(816,16912629894),(817,13466573575556983988228),(819,117657543163990),(820,100065357119542),(821,126453636186214),(822,123155101302880),(825,14966276199),(826,80274013601808),(830,16980582646),(837,43984559145005),(841,247613700556333189396416217092),(846,98965845491764),(854,144290690881961556985304696379937570996228),(857,1031445275242807497),(862,86871217586206),(869,544965795038699525),(872,1153060607123661005),(874,2150158273491421285300415744196626),(876,968374537145360519),(878,1053969319149887660),(880,8597151127729539006632),(881,8523427204579471057065),(883,140750240579633),(885,139104932913353),(887,1121522765482492051),(889,140752589652175),(891,32946918338680239438708780),(893,1010191112170163809142515974192),(895,119989097627488584571437060),(896,1153049059701104804),(898,9335106467317178187921),(903,486444288851746857),(911,68917073743758467355287621),(916,9003042556542897651821),(924,9445872497403575918679),(927,1121531563521925289),(928,3726548580653097984041),(939,1107986125593821247),(940,2150098844208216303406460382003204),(942,2150098844208216303406460382289926),(944,1117012568181407864),(946,8560329705973257527465),(947,968384433085546643),(949,9335097462319832506541),(950,77380587633871626778149068),(952,544983387359059999),(953,32989107380277),(955,69823399128548118870745222),(957,66524480462901),(985,67627347927078),(1002,463922444504809545),(1004,51682885672982),(1005,6308913214),(1006,1135032463845400645),(1007,9445872513900344090685),(1008,51682885394454),(1009,279253966913970198),(1010,3210012722792375951391),(1011,6174728277),(1012,140754199961781),(1013,391859901523484703),(1014,123709488226505),(1015,16443154552),(1016,17249017952),(1017,9445872512251077689564),(1018,117109263745064),(1019,1053947327709200543),(1020,51682885673030),(1021,140754200109225),(1022,9445854462113405796406),(1024,117109263073320),(1025,544991083940454441),(1026,127008023134409),(1027,55531042054214),(1028,1108009217821393055),(1029,60479448473622),(1030,60479448473670),(1031,122060220735623),(1032,19949268407121976427069444),(1033,5637570588),(1035,1053944579265732770),(1036,109956800512052),(1037,16712114228),(1038,100061195714612),(1039,136347495596084),(1040,139104663568468),(1041,139104663273524),(1042,262470492037476332793191841836),(1043,140754200461527),(1044,139104663568436),(1045,123314344747336099095494722),(1046,140754200461495),(1047,968384434159239314),(1048,135252212596799),(1049,3800484173536549052457),(1050,1153060609606779061),(1051,104465886945415),(1052,100616656642183),(1053,98417364107317),(1054,55529901023268),(1055,5192923329947815094563755007525026),(1056,1053947328648847525),(1057,136349240836216),(1058,135254360244403),(1059,1153060607592603709),(1060,123709488152735),(1061,6308978750),(1062,14161469606),(1063,9335052421375286984858),(1064,104464276152462),(1065,5704810547),(1066,1819512527466643500),(1067,6912983102),(1068,1153060608667254963),(1069,51682885484566),(1070,118209782366374),(1071,14429905059),(1072,140754468339869),(1073,141303956029526),(1074,136905708339413),(1076,1121523314164293729),(1077,8560320698775009566884),(1078,45633759543349),(1079,108307264643142),(1080,127008023060627),(1081,262468981064678267941168398340),(1082,2150190453584585897409895756611588),(1083,270246767659229220),(1084,56631426015279),(1085,53332153090118),(1086,1139531116677685405),(1087,76473561146694288360972484),(1088,9335097462319832735908),(1089,279253966913970214),(1090,67077524930641),(1092,3726494533608741871654),(1094,76473634987712128990462130),(1095,53332018872349),(1097,2150165702038314504837535380291612),(1098,53332488560672),(1099,53332622442513),(1100,454914145738465353),(1101,414377898720796708),(1102,8412616116498780954676),(1103,8412616117598292582454),(1104,73753108933009770930413745),(1105,6510157894),(1106,53331213467716),(1107,8523296573793340145704),(1108,134153036538019),(1109,454910296977907782),(1110,382843355480367140),(1111,109960827248721),(1112,9335097462319832473764),(1113,6308741171),(1114,436895898602676292),(1115,9224227824150620070042),(1116,53332018831392),(1117,6715317457704702353462),(1118,135254360342623),(1119,7674638263315883761806),(1120,927845989125062799),(1121,135252682399795),(1122,963862685744357416),(1123,53332153114653),(1124,53332622417937),(1125,122056462196878),(1126,15053092659383337893938),(1127,122060220833975),(1128,136904701550793),(1129,136904768676053),(1130,136905708339381),(1131,8188051503),(1132,1013430876867526815),(1133,1013430876867518663),(1134,59380406312996),(1135,119989355976491107170304004),(1136,16040648878),(1137,6913040454),(1138,495452589698629654),(1140,126455917699124),(1141,5192923331761572817436508843057330),(1142,9445872513349582291125),(1143,77380587561805233492656290),(1144,8188125278),(1145,454894352247177221),(1146,140754200477909),(1147,1121523316177813670),(1149,1040455223679312073),(1150,135254360244371),(1151,118210789040275),(1152,55531042054180),(1154,9003074083391569952837),(1155,5192923331761572835450359744471250),(1156,9076838540034976899143),(1158,59378527240209),(1159,9445786911418470383761),(1160,56630419439654),(1161,8781695141208258961583),(1162,1121531563521925321),(1163,1153045214564933789),(1164,14831771733),(1165,16712007905),(1166,9445786908669221552285),(1167,67627347927110),(1168,454894352247160873),(1169,16912916552),(1170,140749770719407),(1171,1153060607928934601),(1172,60480052568102),(1173,59380540940324),(1174,486445391383273513),(1175,140750240473255),(1176,126458132217908),(1177,54432000286788),(1178,138552827691103),(1179,77380587633871627313913938),(1180,6510157892),(1181,5839167556),(1182,55531176370249),(1183,136904567349449),(1184,16711999717),(1185,140753394696365),(1186,9445786911417061073041),(1187,1040435979809603759),(1188,463922444504735766),(1189,1108003719927611487),(1190,1108013067185963143),(1191,127006345191605),(1192,999903582626242705),(1193,2150187984958800258232302042628102),(1195,5030646720144626139966433471561894),(1196,47834460315670),(1197,124807187701924),(1198,126458065182804),(1199,4899504145),(1200,8781690634858913120422),(1201,140753528930479),(1202,1153051811836035277),(1203,73752924623199418436657316),(1204,17181409343),(1205,1153056756819443887),(1206,139104932864183),(1207,1153060606586691772),(1208,954842291477291049),(1209,463918595274367017),(1210,12282282047),(1212,382843355748827189),(1213,7248601136),(1214,122058073039007),(1215,76473561092628545058742366),(1216,138548129177641),(1217,12752224305),(1218,900799095143538729),(1219,9445786904820662419615),(1220,436896998047211552),(1221,12282405027),(1222,53332488200209),(1223,495452590436966473),(1224,1139539361270186146),(1225,1053944579265675409),(1226,14831755346),(1227,9445872506200004403282),(1229,954849988058800183),(1230,56631627276329),(1231,6510305342),(1232,15053020599039849799746),(1233,9335151509363249086643),(1234,60479918178381),(1235,138005219827910),(1238,876592),(1239,1026940575633997924),(1240,1116994974048518160),(1242,116560313417863),(1243,279253966913716243),(1244,135252212596895),(1245,118209782390943),(1246,53332421550148),(1247,53332421115933),(1248,53332421550112),(1250,51683221217342),(1251,9445872510600199241915),(1252,125356205211813),(1253,463924642386993193),(1254,60479649538079),(1255,1139527817807634633),(1256,9150589481488032718968),(1257,76473561092628545058619472),(1258,30790016966703),(1259,2066283061725517496327),(1261,11732683208271681929246),(1262,15089990629686820323358),(1264,463918595878494230),(1266,876624),(1267,391843957598109715),(1268,140750106263615),(1269,118211393142943),(1270,8187682863),(1271,6308634671),(1272,7181475876),(1273,5192923331761572794916313897599148),(1274,463924644199129120),(1276,980480551227314684194674253890),(1277,139100503318692),(1278,98531217821736868141146118),(1279,876638),(1282,9445872513900345000045),(1283,67076719501344),(1284,117658348167263),(1285,127008023158985),(1286,118210252169397),(1288,14430027871),(1289,5838921759),(1290,14429184071),(1291,7382483003),(1292,70730204196258027646017698),(1293,981902380337037398),(1294,9150553446643297149048),(1295,711654512695975969),(1296,138549069095007),(1297,14942340134597927993410),(1298,14610298741271156064322),(1299,5132058769975424581210929393451142),(1300,609136625549358428175966994566),(1301,127008492937378),(1302,7674638264415529607308),(1303,12027664488512367419431),(1304,56631426162767),(1305,109414628065353),(1306,727939875633203098366972854311),(1307,53332622934089),(1308,170855674911267638880812326918),(1309,436900845800652817),(1310,12752183335),(1311,1153045214564835529),(1312,1153045213558153375),(1313,126457663258823),(1314,9076834035888882860232),(1315,7822320306145646051472),(1316,77380587498732848007151760),(1317,117111478616104),(1318,981897982155816976),(1319,53332153073696),(1320,136903627440168),(1321,53332622778400),(1322,92368708108328),(1323,6198759084045000572960),(1324,14429905031),(1325,436896998114123807),(1326,118211661602978),(1327,1035950523265114246),(1328,5369094183),(1329,9113515823514512384134),(1330,76473782561666368001245357),(1331,423386199433338911),(1332,76473782561661418051346605),(1333,2150168177918503760565026880471084),(1334,6308741179),(1335,104466222522513),(1336,53331213148189),(1337,463922444504735782),(1338,1153058410180968679),(1339,6308913231),(1340,135254360367302),(1341,815243902067982376),(1342,59380138057776),(1343,1121527164602982497),(1344,1153058410180960485),(1345,8188051535),(1346,1031445275377049801),(1347,454917444139032612),(1348,8633932013791847137425),(1349,7047480487254344589352),(1350,9003042553245503996105),(1351,55531511914569),(1352,6376087637),(1353,33249149793584996378312770),(1354,1040455223410442399),(1355,135254830178519),(1356,53332622434321),(1357,135252212498579),(1358,103911969447989),(1359,53332488216605),(1360,123709958094929),(1361,1013430876867518665),(1363,67),(1364,127008023134406),(1365,8560320690527531335848),(1366,968378385771675814),(1367,1153060608667254941),(1368,9335178530960543547549),(1369,1153045214564835473),(1370,135254360342735),(1371,139104932577468),(1372,16980599033),(1373,140754468937943),(1374,16980582615),(1375,17181311039),(1376,136904097587413),(1377,74357498236005669179801735),(1378,626471412913719610253556383908),(1379,1153045214429700177),(1380,6510272579),(1381,1139528917520589001),(1382,1013431976714674377),(1383,549493036112338997),(1384,1139534415078768836),(1385,8633922999994583105695),(1386,139103322226908),(1387,7382720599),(1388,252563344724350999821138575364),(1389,9003056070092773687460),(1390,127005875388585),(1391,140750106206353),(1392,103907607355442),(1393,140754200207543),(1394,16980582583),(1395,981901280825409620),(1396,6912983078),(1397,116558769733716),(1398,1040435979809603750),(1399,589329584920792348176835461254),(1400,262470492037476332793527459884),(1401,1040457421293019305),(1402,8634089656273023344775),(1403,3468379733113595944982),(1404,436900846270406673),(1405,436900845800644625),(1406,262472003526792244406432153644),(1407,136349979033720),(1408,3210102794784923336711),(1410,53332622811168),(1411,252559716987521837668862312452),(1412,12876304794493026664514),(1413,9076870068535266042022),(1414,9076870067985376010409),(1415,8412679160296561352741),(1416,12282355878),(1417,1135017066924613713),(1418,436900846605951005),(1419,53332018454557),(1421,60479649685552),(1422,1008926177124515936),(1423,262470492037476332790507159556),(1424,122060220809399),(1425,122060220588179),(1426,454894352247177257),(1427,8191322755910046335110),(1428,8188166223),(1429,47834259382345),(1430,8560329705974398263431),(1432,17614096571487847391846150224063021060),(1433,999908531435200647),(1434,53332488675401),(1435,604186074354943536047022768328),(1436,2150190453584401461496005454520324),(1437,53331213451281),(1438,1071983720276615337),(1439,122602056810569),(1440,9076870068535266394247),(1442,3800484189480675614761),(1443,463904850171043881),(1444,9076838537839242788999),(1446,463901551636119593),(1447,436895898468065297),(1449,544992183452041257),(1450,3800308533151081603113),(1452,15100870713),(1453,3800466168484962107431),(1454,140754200338633),(1455,269902968825080357342314709038),(1456,463926290647785513),(1457,797203661410721833),(1459,604186074354943536044875022504),(1464,1035941177416278159),(1465,56631627538505),(1466,67077122302031),(1467,3726512549656854413353),(1468,103907607371829),(1469,53331481927712),(1470,4058747620857078947877),(1471,17613609726801645310645872814238875652),(1474,1783486482448072748),(1476,127006345191593),(1477,60478508638253),(1478,7382630445),(1479,436895898468458528),(1481,262474118076930293647676858374),(1482,140749770719391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111c39c8ad50e91 0x95c1074739889e 0x145c4d147518212 0x26442c486dd0456) (w 0x39c01481cd02a6 0x1b142bb828d044e 0x17443a487ad0de2 0xee41e984150e72)) (q (w 0x1c22f844f088e 0x80c33047398056 0x7340a985890456 0xa3411380e70052) (w 0xf7c39c8755126a 0x179239cc007088e 0x82c166834f03ee 0x43c1e983d50e1e))) (q (q (w 0x117440883e88ed3 0x1da416681f706d6 0x2a9c1dc83d50416 0x1ce40878401021e) (w 0x117611c80070772 0x19441f480930bad 0x49e1a58425024e 0x2f4356809300e5)) (q (w 0x2c0408d86cb04aa 0xee41e981f30412 0x49a05ec239037a 0xf5454880bd089e) (w 0x2c0408d86cb07a6 0x2f611c83b903e6 0x4cc5aa85c10995 0x4cc2df88cc824f)))) (q (q (q (w 0x2f2212c221043e 0x200c22e8007154e 0x4cc26540bd88ba 0xdac1b3831088bb) (w 0x1d244fd87308baf 0x113c00346518f6e 0x28c04880728ed3 0x16f428f85a480e7)) (q (w 0xb3c31a85fc8147 0xfa400e83110b52 0x1696000836b06ce 0xba42d4801d07d1) (w 0x169432081490bfa 0xa453141498002 0x39c284822f0b4b 0x8be3aa86cf051a))) (q (q (w 0x1532284c5610965 0x2b5439845fd8b7e 0xee41e98415088e 0x1e2604989b68edf) (w 0xfa22fec1f90bfa 0xb1c0ae82f30432 0x17f42a685e5002e 0x86622d83b901f2)) (q (w 0xc9e4f383270bc9 0x5c3ccc1dd02c1 0x17f42cf85e515fa 0x4b409980f90432) (w 0x18441958639064e 0x2a9c1dc81490c82 0x7c424d47a788b6 0x15ec3d3811b0f62))))) (q (q (q (q (w 0xd2c20a8a910ede 0x8dc1dc83d307aa 0x3cc061449b8056 0x540b0819103b6) (w 0x91c2f28afd002e 0x3e410c85fd0b3e 0x17c4193812d0266 0x187419585f50c72)) (q (w 0x116c18c86410c22 0x117c24d87cf0292 0xf4c1ea8a910696 0x5611b8aa70772) (w 0x492079c2710d31 0xac0c540f98a2e 0x62e01587f68293 0x9920edc02b0db9))) (q (q (w 0xac12f42198056 0x97e015891c848f 0x2512132c02b1081 0xac4c3449b8056) (w 0x1b7601589908bfb 0x23ba131c02b04c5 0xac487476f8056 0x1eee015883e8f4f)) (q (w 0x323dec02b1325 0xac008400d8056 0x75601581d48023 0x2a223e2c02b1431) (w 0xac38247cd8056 0x1f4601588a08e0b 0x2bd23ebc02b102d 0xac56947f78056)))) (q (q (q (w 0x1da60aa87688057 0x39a3ffc2f307d1 0xa34113822b0b4a 0x5439c45a583fa) (w 0x55405e8007089e 0x6260c48730802b 0x14049833d0ffd 0xcf6454876e800b)) (q (w 0x141239cc26b0af6 0x13e43a486511392 0x40436e422f845e 0xa340e182a3044e) (w 0x1cf439286b90ba2 0x113c22f822f0e62 0x5540038447017a 0x1f9c20a8015093e))) (q (q (w 0x141656a873c845f 0xee43db871f07a9 0x543f38415093e 0x842328c1550ed2) (w 0x2c0420081f1020e 0xb1400285dc8803 0x18ec20083d5059a 0xee40c484230c8a)) (q (w 0x1f9c1fe8aa7017a 0x1da400a822f046e 0x9ac0aa800708b6 0x194427c86510af6) (w 0x1f9c20a8015093e 0x1414398400582aa 0x105422380bd000a 0x55400387690fce)))))) (q (q (q (q (q (w 0x560088668800b 0x1fdc05ec0110cc1 0x19aa0c4c3a90746 0x2b52117c011001a) (w 0x113c3d883d3082a 0x1c22380050f9e 0x2c02002c3b902aa 0xc2a003c1f3046a)) (q (w 0x1a72200c36b06ce 0xa9a27cc011001a 0x9843eb4505851e 0x1c7e00886588ca3) (w 0x1eec09085a313e5 0xe840f182730fae 0x1f5a090c57b04d6 0x1da615482a3050e))) (q (q (w 0x98436e87d71249 0x138c56d47f78ed2 0x2f600680bc8fff 0xfa240ac4c10279) (w 0x153240bc09b05d2 0xa440a44815902a 0x19445ca42918526 0x4400680128527)) (q (w 0xee436a83d48ca3 0x2bcc3d6483f8836 0x2bcc3e448418f5e 0x3438f48678fba) (w 0x221e01d878c8e3f 0x1d5200ac00d0029 0xa1c0a4486790ce 0x22460e186dc9117)))) (q (q (q (w 0x1d92450c5230a79 0x23362748add0ad2 0x4f213bc00504ed 0x27844f38789036e) (w 0x1c2c40b85e50126 0x190419585a50c0e 0x111c22f84570d6e 0x20fa2d2c03f0e1a)) (q (w 0x1a5c45986b700e6 0x253c0428279051a 0x1c6c1dc83d30e1a 0x20fc2cc48e785ce) (w 0xf94473870b0126 0xd2c16385a50fb2 0x1c4459583d507a6 0xee4386870904ee))) (q (q (w 0x5145764277800a 0x4862e881208b33 0x1da22d2c07501c9 0x9fc40a42938526) (w 0x205610f82210b7e 0x4a149c5d10525 0x239e042807f0062 0x1982477c0310cd9)) (q (w 0x79c0c548f98062 0x17f2481c2a30552 0x240c13782610fae 0x1a72481c5d10faf) (w 0x242e34c807d0062 0x239a445c28b1115 0x239e47787e7083e 0x23be2bd88a90241))))) (q (q (q (q (w 0x23e2473c8e711f2 0x9dc03f88e704d6 0x1fdc04c872491cf 0x1cc4463890a921f) (w 0x243a485c8e704ee 0x174435c89590dae 0x1b5c39e890b1206 0xf5213bc27711ce)) (q (w 0xb1c59848e7858e 0x243e304813c9217 0x1a7a48ec5270b89 0x4ec49449358076) (w 0x253e01d8742928b 0x162457988e11619 0x1f2437c829292ab 0xa4c08080b892ef))) (q (q (w 0x9e441b4987910e 0xb9c5798976906f 0x6dc2e2499185be 0x132c2a0801d0276) (w 0x25544bb851f131e 0xa4a4bbc99107d2 0xb144bb87dd0dea 0x184430180050772)) (q (w 0xab422d84570696 0x111c4be803b1276 0x2b543674293930e 0x117c22384150526) (w 0x169404642938fce 0x9dc10283cd051a 0x113c22f86c5088e 0x115c1a58319016e)))) (q (q (q (w 0x1f9c22782ad08b6 0x240a149c93b0526 0x1d243aa83198db6 0x117c22782930d76) (w 0x169629385388527 0xa342e886dd0545 0x1c8c38586d312fa 0x117c14987170d6e)) (q (w 0xa4e0028447089e 0x25de0818add0df1 0x221c4c3c6e50fed 0x17443fb49918076) (w 0xc24173886712ee 0x17444c8486785be 0xee41f28867110e 0x2772433c93b0526))) (q (q (w 0x4a40b64977836e 0x196c579866a8253 0x244408806d0062 0xb9c42084170daa) (w 0x24ec15682c7058a 0xf9400f82df10ce 0x5b614987d90772 0x2b7410180310cb9)) (q (w 0x20dc33548118f0a 0x254c1b6807d0b92 0x23343d786a9082e 0x1eba408c2df1022) (w 0x20444478781119a 0xb7c00f816d00de 0xa4c1dc87d907ca 0x219c49d834b055a))))))) (q (q (q (q (q (q (w 0x24441f863282db 0x174435d83e502fe 0xa4c1dc87d90632 0x227c2bb82ad082a) (w 0x5b43aa893b0612 0x1b401886689023 0x1d2420b83e50daa 0xab414983b91022)) (q (w 0x5b44a7816d1276 0x1b74524416d8fce 0x1c8c38285d10386 0x140b6870b0da6) (w 0x20461dc83d3082a 0x82441bc1970231 0x20ac0fb85ff0416 0x2cac16382c50daa))) (q (q (w 0x260a41fc4170772 0x1724420c53d04f2 0x1bc4a9836506da 0x24ec391883f04e2) (w 0x1c2c386841d082e 0xa4c3ec83e5003e 0x204438b888f0d2e 0x5b413b83b9007e)) (q (w 0x5b61dc83d3000a 0x16fc2a680db0c8d 0xb9c40a821f0c12 0x7cc11a83b907c6) (w 0xcac1a2830a8527 0x239c04985e51216 0x1c002829307d2 0x5b410985750772)))) (q (q (q (w 0xa4e22d845704ee 0x18f42a684c105e5 0x88410f86070b7e 0xbce22d83e3102a) (w 0x82c1a58017163d 0xbcc1f4809307aa 0x1422b845b0526 0xee400381f3046a)) (q (w 0x5b413b82130aea 0x183c13f85f68527 0x5c0cb85e50bba 0xd2c51c820b027e) (w 0x1fe43ec809307aa 0x1c0f982350526 0x1dc410985750772 0xee41e9816d04ee))) (q (q (w 0x1f0c13c8598800f 0x13f4280898f0b8a 0x4843e7416d89fe 0x1bf42e1844f0f62) (w 0x1c38e84fd0a02 0x9de0038737000a 0x7cc3a781f102d9 0x13fc1dc85010a9a)) (q (w 0x1c002871d04ee 0x1401d871c82db 0x16003816d0f0e 0x1da412f81e3048d) (w 0x5b647084d4800f 0x3ea13bc1d311c1 0x9dc3b240fb8b9a 0x15a411384e70b76))))) (q (q (q (q (w 0x209213bc585045a 0x51413b4293831a 0xbce2738a7484ef 0x1b321a2c11f1161) (w 0x11ac3b043e388a2 0x1146487882a87d3 0x166620f80850d5d 0x23e22dfc51f123d)) (q (w 0x62c15145f780fe 0x12e408e84b48c7b 0x1db44b285b0823b 0x1cfa3b2c995096b) (w 0x4dc263473f8b02 0x13b448d47698a46 0x20562e782f29023 0x3f241fc5410951))) (q (q (w 0x298458340fd89e2 0x10ac21b84f890cf 0xa8c28b818a919b 0xb9c18748e78b66) (w 0x247e00b8978921f 0x1f1c0a28b1112a9 0x143f887d292ab 0x259423b85d492cb)) (q (w 0x264e10188429323 0x9dc3e484db110d 0x105c1d783d49333 0xebe55383b9083a) (w 0xf9440b80930902 0x113c1dc83990fb2 0x26643aa8887102f 0x221e4c889650772)))) (q (q (q (w 0x1f4a199c3330901 0x4544124965800a 0x26663fd87829323 0x26644d1c4ed0b2d) (w 0x1f243ee890e9333 0x1e3448d84e709da 0x231c00386b09353 0x205c3aa40078e0e)) (q (w 0x1e344d487b7000e 0x2594003c8870ff6 0xbbc1768b1e902f 0x1449e878a85db) (w 0xee43ea895485df 0x1e2c2e887b5089e 0x174440b4887800a 0x145c0b4802a92ab))) (q (q (w 0xaf425984b90b56 0x142bb87031276 0x24ee53386cc82d3 0x1f1c24e84e302d2) (w 0x25543da844f09b6 0x221c3a9878b0772 0x1440b82ef0f7e 0xbbe227885682d3)) (q (w 0x82c349801707a9 0x5a601d81688d27 0x1ed2443c0590291 0x1d824aac5d1089e) (w 0x1b324d4c42b086e 0x26ae381890308be 0x123c520842b0ec1 0x1e2a4d9c78b124e)))))) (q (q (q (q (q (w 0x1b724dbc7b5124e 0x11943b049c392d6 0x26cc3da49c99482 0x26cc4db89c89367) (w 0x1d4a4d9c7b50f16 0x1b340b487f714ce 0x1ed44d587031206 0x29aa4d5c005102e)) (q (w 0x1c0c3fb49b7872a 0x1f5c227893a9393 0x205c4d589c90ea6 0x5a60b480050e06) (w 0x145416a85090b61 0x65c31645098aee 0x29fa4d5c23d1277 0x173c0b449c991c2))) (q (q (w 0x25b43d74817902e 0x20b43fe49d98e9a 0x277e08384b893bb 0x16143a588110e91) (w 0x27741dc80db0cfa 0xee426d48118ade 0x1d3437c87f693bb 0x20442b782f313ba)) (q (w 0x13c44c34811902e 0x15bc40887fd0b22 0x85c3644591902e 0x277437c87d70a76) (w 0x15bc40b82f30772 0x1afa10bc5910426 0x1fec37287d714b6 0x164440b82170772)))) (q (q (q (w 0x1ff648c84b4842f 0x1fec24f85590f02 0x1fee2b789990b26 0x1eb433e85590ff9) (w 0x1b123fec56f16e6 0x246c37887d70fd6 0xb9c40b87fd09da 0x205c2c882170ff6)) (q (w 0x14ec4ac86c88fd7 0x1fac3d786f91206 0x84c2b7881705e6 0x38210bc2170b22) (w 0x196403a86dd038e 0x9e415182a70066 0x273435b86d305de 0x1ab20e3c7110a3e))) (q (q (w 0x26c34942ef821a 0x8cc0f983b90126 0x71c1f382f396c2 0x71e55383b9089e) (w 0x1c4438b8b5d0ec9 0x71c2c985590772 0xbcc11041c78ade 0x8cc09981f3154e)) (q (w 0x291a0e3c217038e 0x98413885fd0f7a 0x1adc47382f384de 0x1564369856f0132) (w 0x1c6428f88e50cfa 0xc2410283cd16e6 0x49c1f2453b85ce 0x2ae42da41278466))))) (q (q (q (q (w 0x8241e98253082a 0x7143dd45918ade 0x14ea3b2c2a30d5b 0xee40e382e7024e) (w 0x160433e41c7842e 0x16423f5c71b0a77 0x1fac11981f30772 0x105c36a83e48b23)) (q (w 0x113c04983d307aa 0x1b5622787d90772 0x1fae3548a810d4d 0x71e0e382170b21) (w 0x1d0c2c084e50b1d 0x163e2b78ae50e9a 0x163a2c8c2bd07a1 0x10540bf458f927a))) (q (q (w 0x113c3f582710fce 0x163e2c788c70ade 0x71c2c7853b13b1 0x1a6c31980fa8b1f) (w 0x15bc2ac85850e92 0x1fae019866881f7 0x2b9434d874300fa 0xee426d83b9111e)) (q (w 0x250a3fdc58f038e 0x24dc25a851b0b5e 0x1d243a184eb124e 0x165c33e85590b0a) (w 0x126a3fec56f0772 0x1aec4da803d05e6 0x3ec05b83e508be 0xee41e686db0cfa)))) (q (q (q (w 0x1ff41738309040a 0x85c2c787fb15ca 0x2b5c17640fb838e 0x26542da41c790f6) (w 0x19f41dc85590ade 0x126447484c685db 0x1cac0998b5d0e66 0x9ac38487250e6a)) (q (w 0x19f42c0858505da 0x62a176c0fb042e 0xbce1d082a304e6 0x5242d181ff11d5) (w 0x1cca2c7c8a904e6 0x1c921aec35d1132 0x1fee384873512e6 0x16d420a835d11da))) (q (q (w 0x16142c085590ade 0x9ac3fd435d8cfa 0x19f42c0858506ba 0x173c07d821705da) (w 0x85e156890a81f7 0x9ac1d081e50b1d 0xd763a8875c85db 0x163e10788470e1d)) (q (w 0x2b3c39b89951069 0x140427f85850e9e 0x13fe2e785590772 0x15bc09088ed0679) (w 0x19f2090c26b0b9e 0x49207dc0fb09fe 0x2b643fc41a5834a 0x26c049844f154e)))))))) (q (q (q (q (q (q (q (w 0x23cc3b083630fb2 0x223c35784310882 0x13fe07d83b903e6 0x1fe608781f30415) (w 0x3ec00281690e42 0x1ff604c89588ff7 0x16da408c09b07cd 0x1b340c581a309fe)) (q (w 0x218438187fd089e 0x223c35782710546 0x1407d83b90466 0x1e9c54c868c89ff) (w 0x1934366844f0e06 0x211e44581da902f 0x1f1c381881704de 0x5a439084ff0ea6))) (q (q (w 0x1cea27fc0fb000a 0x1c0c0b484ff0ede 0x24f424f80fb000a 0x222c0d1899689ff) (w 0x1c0c1dc82a30552 0x1d4c448876f800a 0x1c0c4d986cd0ffa 0xee427f80db000a)) (q (w 0x1d9443044ff81f6 0x246446386af04e2 0x13fc3df85770e06 0x222a3b2c0fb000a) (w 0x62c1f148178ed6 0x1c0c15182a904e6 0x107c04286af04d6 0x1eea1f1c0850d5e)))) (q (q (q (w 0x23ae15181c51232 0x205e15188170551 0x1b7444589631225 0x205e24e881704de) (w 0x1eec25d84150b21 0x7142c8c517033e 0x1c0c15182a90c7a 0x7cc3668ae10aee)) (q (w 0x1543df83b90ffa 0x18f600281690e42 0xaa40e285911115 0x1d4c44885770546) (w 0x127438183b90c7a 0xe822c8c0050f7e 0x164439d826b11d6 0x1efc2bb87650f6a))) (q (q (w 0x143e3870309fe 0x8cc3fd44ff81f6 0x3ec00281690e42 0x1f6404986928b23) (w 0x8cc1dc81f31022 0x1455381690e42 0x3ec27f89550b22 0x53c4c94591800a)) (q (w 0x18f62c482270456 0x171c2938525107d 0x29aa3b2c1650b92 0x6343f3841d082e) (w 0xee431e82791116 0x143da87c70e06 0x255455385910ea6 0x1407d84ff0ba2))))) (q (q (q (q (w 0x18f61cf84808b23 0x18f43ecc0370d19 0x143c587b50b32 0x17444aa85910e76) (w 0x164600280fb09fe 0xebc0ed80930ea5 0xee443d83e705d2 0xebe07d80050f8e)) (q (w 0x67c25d82bd07a9 0xa6c1d785770a2e 0x1f1c49e87bf093a 0x1ed42c883b90fce) (w 0x1427f89550ba2 0x1b543a9429b81f6 0x222c0c68a6a875f 0xa6c14f8279075e))) (q (q (w 0x9c43f3841d082e 0x2a9c1dc88c70d5e 0x143da89550e06 0x3ec27f85d10b22) (w 0x12cc07c84b88537 0x8e401f40f98aee 0x13fe01d86e4875f 0x3ec14d80050f95)) (q (w 0x8cc4b48b548537 0x16463e581690e42 0x16462c8876f0ea5 0xf8c4d987fd0d99) (w 0xa8a1f1c5910e76 0xcf42ccc1231116 0x1d4a19ec70313f6 0x20a439d833d07c6)))) (q (q (q (w 0xa6c3e581690b22 0x1bc3a9433d81f6 0x16460998ae887c7 0xf8c3e581690e42) (w 0xa6c07d833d12aa 0x8cc3b9433d800a 0xf8c0e1875287c7 0x94c3e581690e42)) (q (w 0x9ac39d87030dba 0x1f6231ec0fb067a 0x1ed420f848301de 0x1abc31e85d112aa) (w 0xcf413880fb0f16 0x3240218040867b 0x326002833c8083 0x222c36687e50ea5))) (q (q (w 0xcf613c87030316 0x226415e84b70f7d 0x68c2db841507a2 0x1ed45ac833d033e) (w 0xa8c15484f509b6 0x55418484bf0772 0x5a60b487208c7b 0x1f2c064829b0c7a)) (q (w 0x2644f0463d81f6 0x1f440c587530d9a 0x1ed41d082a304e6 0x1cec38183b909b6) (w 0x32414d863d1052 0xe74188463d81f6 0x2d6419e82a71362 0x55417388c70f6a)))))) (q (q (q (q (q (w 0x9ac35781690e76 0x18f4137826104e2 0x3ec3e580c90536 0x174426d87b482d3) (w 0xa6c07d83b902d2 0x1362064c0050192 0x3432e40fb82da 0x6bc1ae41698022)) (q (w 0xa6e235837a82db 0x2c2a19ec2d510fd 0x4ac26b435d8b12 0xa440ed437b8a3a) (w 0x16c42b08b6689b7 0x1b5617782068c7b 0x1dbe2d883570ed9 0x6823e8c08715d5))) (q (q (w 0x161c11141a18b06 0x1f9e2b88a808447 0x11a3fdc2b110e5 0xf040394047855a) (w 0x204622a8a9880e7 0x1c2a414c2af12a5 0x13ec5af43198632 0x12be2b284ae907f)) (q (w 0x239a176c57705d9 0xab437d48738aee 0xbbe11982ee855b 0x165a254c9f10951) (w 0x15741ee835b095a 0x23d42ac84350b62 0x23ba256c5cd0ade 0x174417645cd84d6)))) (q (q (q (w 0xab64d682ac85db 0x1bee2d0842b0969 0x14e21f4c46507d1 0x2b4072487f8336) (w 0x22c418e84ba91cf 0x99428b85b30ac2 0xaa415182871116 0x15a44b542658aee)) (q (w 0x1674412431d8ab6 0x23ae10b830e9163 0x123a476c18d0c1d 0x8aa477c42b08ca) (w 0x104a47ac55b0ad2 0x9e42e4490b8166 0x135c2b4851d0462 0x162443d82df09b2))) (q (q (w 0x271c0a4487b889e 0x16d2131c57b04c6 0x163a49bc5610aa6 0x16842d8458f821e) (w 0x10bc21e871e927b 0x254e21f8aae9287 0x1eee15281e50f75 0x94c319816d0db9)) (q (w 0x1a5421f865e82db 0x8b24acc00f0016 0x12124b1c1030202 0x1ef4035496b9312) (w 0xccc1df89a092e7 0x14bc28143338902 0x6fc2f049878a16 0x96c45985030c3e))))) (q (q (q (q (w 0x82c285850f027e 0x264e087870f041e 0x136a4cac10d0785 0x39a4cbc58912c6) (w 0x10dc573405b80b6 0x138443549998856 0xb6425d49ad893a 0x5b24d9c5790a2a)) (q (w 0x5b63a786db0aea 0x1ab615186ad0551 0x8c24e3c3930a6d 0x170c13c851d0b76) (w 0x113c43d85430fb6 0x10ec35045bb8b12 0xe4c1a8487b886a 0x101a160c50d0582))) (q (q (w 0xd4622b83bf0b3a 0x2b5c195850d138d 0x95412b88548a1b 0x23cc164883c938f) (w 0x149c28642c9822e 0x7dc08a85e50eb2 0x1912286c209041e 0xf9c46f83bf094a)) (q (w 0x70241ec44f06e6 0x6e44ea852714c2 0x96c30f85e104fe 0xe6459a8a530182) (w 0xfaa30fc44f027e 0x276604d82210042 0x2cf416f851d1019 0xe4c29e480d95e6)))) (q (q (q (w 0x3400882b493bb 0x16ea4f0c2d9067e 0xac41f249e3828a 0x42407a42af855e) (w 0x174435640f5821e 0x3d24fbc27113e7 0x3d6109857503e6 0x2806217843d09f1)) (q (w 0x2e12501c3bf07cd 0xe4c29f853d0a22 0x237a1c9c6450c6e 0x278a04bc5dd012e) (w 0xf0426644e989d2 0x12144df89f8899b 0x4b444149e3960a 0x24241f249f984fe))) (q (q (w 0x258c36e817e9213 0x2b542e884470386 0x258e21a85890af2 0x24263ed89090b91) (w 0x9e414686c508be 0x162411682270ad2 0x2866040866c941f 0x286251cc1df02bd)) (q (w 0x258e4b18a0f029e 0x2b54129844702fd 0x283e334877b0ba2 0x29263bd825313e5) (w 0x2924385816d13e5 0x283c00d800b0062 0x20421a89630af2 0x1b3414087e482db))))))) (q (q (q (q (q (q (w 0x2b5424a86d107d2 0x258c0b687530ba2 0xbc1d9416d886a 0x13e41e386fb0d66) (w 0x174424a86f30da2 0x10d42bc80810d3a 0x794153416d82da 0x17044ee8af087d3)) (q (w 0x6dc30a445788ae 0x279c3c484cd084a 0x200c17783c10126 0x6f43bd819703e6) (w 0x10940188716884b 0x1dec352801b04aa 0x1ec455380871432 0x275e04d89d68fcb))) (q (q (w 0x28a212c1f3084a 0x1e2409883e10bc6 0x8fc50b813f043e 0x200c086842504f6) (w 0x28a212c1f3037a 0x285c10f85c707c2 0xbbc2f1827b0b3e 0x115a051c1f313ae)) (q (w 0x279c3c484cd02ae 0x1f943a440a38146 0x258c0b687310f6a 0x138c258870082db) (w 0xf1c37d85b115a2 0x1b7423a83e18b42 0x115e56a89f30de6 0x8d436d83190ba2)))) (q (q (q (w 0xc6621a803f0af2 0x1b4436e83e10ec1 0x174424a89f30de6 0x15e421a83190e06) (w 0x1d2218cc0d7007e 0xc6618c87b5046a 0x10d42e8890308ad 0xfc18c86d70e62)) (q (w 0xf7c4b1816d01ae 0x23745bb416d8af2 0x14ec0b64319821e 0x10c1cb806687c3) (w 0x1674350882501d2 0x4fc2d685250a4e 0x6340d185c90b8e 0x1b0413c888b08be))) (q (q (w 0xa8c154868112e2 0x1fdc382864d0e26 0x17443748797154e 0x1c4a021c2530192) (w 0x1dc436087d7084a 0x2a9c0218745046a 0x174439686e90f2e 0x1dc43a240438192)) (q (w 0x1ba448187f70d82 0x2412033c5d10192 0x1df4486895f0a16 0x15dc24e881709c2) (w 0x83c083810f0f26 0x1ba4382868112e2 0x1d1209fc7910ba2 0x1c4c021813f0ef6))))) (q (q (q (q (w 0x1cb43c88067075e 0x3241f0879b0192 0xf1c1ee40438a76 0x11c2033c579085e) (w 0x4fe07280e1070a 0xfa1c2c39f0d0d 0x1f7c5bb43978466 0xf7222bc1f3125a)) (q (w 0x17f436244718ac6 0x1c0609284ba8963 0x26422f828115ed 0x10bc21e8b1c8f13) (w 0x1f9616b80668fbf 0xcfc00682b507b9 0x1bec2b180810da2 0x10d42bc84b5092a))) (q (q (w 0x2376017833a8df7 0x122a482c4350de5 0x1bcc37d492d8746 0xbc15a4963886a) (w 0xecc3b080670102 0x10d437984950da2 0x1c141d949dd8e06 0xb9c488812693cf)) (q (w 0x86c3ed41278266 0x244653989490faa 0x27ce1c88421090d 0x216e140809910b5) (w 0xebc507c0890e61 0x133413d86d49433 0xbba36ac1f313ae 0x1b5410389d714da)))) (q (q (q (w 0x1b564ff81f3099a 0x1ae03581a900a1 0x1adc0d4c7bd1459 0x1a5c07780eb0cee) (w 0x1b4c13882610dba 0x19e40d486b893af 0x1b7434c80ef01d6 0x6a636b827104c2)) (q (w 0x1dc4385888b054d 0x28b435b4a498da6 0x1b7433b87bd1492 0x1b4c384889704c2) (w 0xdc3434a5b889e 0xc6452988970f06 0x1e62531c44f04a6 0x27fc0b286150216))) (q (q (w 0x42c51686b88217 0x6bc3de89bf0656 0x98436e86790d32 0x1ccc36b889704e2) (w 0x12144c48a5b14c6 0xd7c1ab83410a16 0x27fc56481ab0a36 0x22443a5410b889e)) (q (w 0x94c18c86d50dea 0x275c0d48ac9089e 0x146c1ab835f0216 0xc12085c50b0356) (w 0x13dc26a84d3029a 0x1b7438d814d939e 0xf7c369871f11e2 0x12142978a628353)))))) (q (q (q (q (q (w 0x1bd44e141ab889e 0x94c36a858f0e96 0x23a40a686dc860b 0x6a418284f90dae) (w 0x113c56485c30a3a 0x15842b1859b0b42 0x42c2d888590ab2 0x9ac2c6857907be)) (q (w 0x1ef402e80508217 0x6a633b8387029b 0x1b4c1968897090a 0xe9427b84d286bf) (w 0x1ef402e805106ee 0xd7c077867700bb 0x9bc36e871b0d2e 0xcb436988f112a6))) (q (q (w 0x53433c435f889e 0xe7c4a9826f0dba 0x6ac24286d7070e 0x113c2e1851d06be) (w 0x15842cd85a30b4e 0x15e4196876d0ab2 0x17433c41ab8b1a 0x9bc36e869901de)) (q (w 0xc1436b88e912a6 0x170c28e835f0356 0x15642c6844f1592 0x168c2cd85650ac2) (w 0x15e4196876d0b4e 0x6a202ec10b04d6 0x2314241848101de 0x1a5c130826f0dba)))) (q (q (q (w 0x10541ef86d31286 0x2212085c43d087e 0x13e45bb83190a8a 0x43c10741a9935e) (w 0x9840a686dc8357 0x19e436b814d84de 0xe12182c387073e 0xc140d586f5029a)) (q (w 0x113c24083870352 0x10f4085826b04a6 0x17420a843f085e 0x6a63de82a680bb) (w 0x163406b86d71121 0x174135803f075e 0xc161d7858e80bb 0x5fa1afc3af0e1d))) (q (q (w 0xe1602e8579089e 0x16cc28d818d136d 0x171c4cf87db0b36 0x25a422789ff1592) (w 0x105421e844f0902 0x17602e8579070a 0x19ec1c2c0370e85 0x3ce13580f2874b)) (q (w 0x1f843ae801f07c9 0x1d4427e81b50a96 0x11fc29b853f0412 0x1ef42fe452f855e) (w 0x11c623885b48b4f 0x1ac28a812507ed 0x292435b85fd80b2 0xe1c33b82d703ca))))) (q (q (q (q (w 0x294c24288970e22 0x9bc36986dd089e 0x9ac384810b04e2 0x14160f285048217) (w 0x3bc07586770d6e 0x1b7413886970216 0x1d44412410b8da6 0x2c144ff8ac9137e)) (q (w 0x113c0b284851312 0x19bc01b869e8edb 0x1b740d7876d0f33 0x113c44b8a5304e2) (w 0x1be4141885690b3 0x1a5437289ad0eda 0x9c4529885901fe 0xcc35e4859889e))) (q (q (w 0xe92442c6bf0102 0x276c47843a58386 0x1b541d2494390ae 0x113c44b8a531592) (w 0x25dc47843a584a6 0x254e195885715d2 0x1b944d689bf0df2 0xe9436e80ff0d2a)) (q (w 0x2c144c4885914a6 0x2b244ff86d5090a 0xe961388253089e 0x79442d89250e49) (w 0x21642fe86b890b3 0x10541c3867903ca 0xb5c2418485112e 0x1b5c52986dd0e56)))) (q (q (q (w 0x9c4085844f074a 0x89a1d2c26b04de 0x225c33c45fd8296 0x1b5c44586dd07d2) (w 0x16341d283af01ae 0x9ac137810b089e 0x216644583e8874b 0x3440758a1f0c66)) (q (w 0x249636e826f04e2 0x82437b85451505 0x108429784190ea2 0xe12297cac9089e) (w 0x3bc33d852f166a 0x1b7412981c30c66 0x3ac05c86b48387 0x70c08086950db6))) (q (q (w 0x94c2278ac90daa 0x166c50241c384e2 0x19e428286b8870b 0x1b5c07780eb0dba) (w 0x42c24f81c301e6 0x70e02e83a504d6 0x3bc36e83e90cf1 0x35c07986d71116)) (q (w 0x9ac1d281c3075e 0x174085858d04de 0x23c42a187d48217 0x2b2421286d48387) (w 0x19fa1d2c44f13fe 0x158c54686e50f76 0x171c13c85790b6a 0x225c20a85b50b36))))))))) (q (q (q (q (q (q (q (q (w 0x1742bc8a530906 0x294a212c10b089e 0x10fc50f4505889e 0x15e435687a70c9a) (w 0x14fc0c586e68dab 0x10542db850b0a2e 0x11c2373c399166a 0xe7c02944718af2)) (q (w 0xb5c23884150902 0x216c35b86e70e22 0x113c36986d50e16 0x1eee0eb89e88dcf) (w 0x142c2cd853f0b8e 0x2cd420a85b70b6a 0x19ea4b4c44f0732 0x1054240839f006e))) (q (q (w 0x113c3a182d708e2 0x256407586b492ef 0x25dc36a817f0c9a 0x32437383a512d2) (w 0x5fa326c44f0af2 0xdc33c417f8af2 0x2244acc72b0dcf 0x113c20a8481073e)) (q (w 0x15e4326896902fe 0x1094085805d089e 0x5fe45486d680bb 0x15e40bf86d51039) (w 0x1741d7803f046e 0x17608580c9084a 0x1eba085c1770c51 0x2bf444588f1128e)))) (q (q (q (w 0x7cc0fa850f0e92 0xc641a681f10a8a 0x1ec43b1874116ee 0x25ea0bbc1af0de2) (w 0x1c0218cc8f1070a 0x18f42b084f505ae 0x12fc4bd850b0b62 0xfa21c2c58d0af2)) (q (w 0x12c422f885704f2 0xfa60eb81df0d0a 0x1eb41f087af070a 0x9ac39883af02ee) (w 0x94c13786f10dba 0x1bda212c05d0e2e 0x2b5c29e83470ea2 0xfa4258c51f12f6))) (q (q (w 0x1f7c1b183e10f5e 0x1cc41d78177084a 0x9bc13586dd0d4a 0x1c5c378876304e2) (w 0x283a0bbc25300ba 0x1743d68717060a 0x10961f087ae87d3 0x12640978ad70951)) (q (w 0x6ac12a84250a3e 0x8141b187631112 0x1f7c5078655021e 0x5dc38b87ad07d2) (w 0x1eec2e243e980ba 0xf843d7851f070a 0x16dc2da85170b36 0xe160bb805d0af2))))) (q (q (q (q (w 0x12c21f0c05d07c1 0xd8c1f087af0caa 0x1d8c10283850fbe 0x127c0bb805d0e2e) (w 0x5de02e83e9141e 0x1cc418283850f59 0x5dc352843f0116 0x17450c805d0e2e)) (q (w 0x271c13f862a80bb 0x13343bd88f30bc6 0x1c6438681f313b2 0x22e1ef88c50e3a) (w 0x5de14c85fd0db9 0xe7c1cc8a550ced 0x82414688c2860b 0x121406080eb0d6e))) (q (q (w 0x1c6c2c483050902 0x2314045870b00de 0x1a5a045c80107be 0x22e0458305810e) (w 0x25e46f8091012d 0x1a721c2cb09084d 0x2241f0c0810066 0x1c3a1f4c0c91032)) (q (w 0xfa40d58253130e 0x196a0d5c4150af2 0x6ac3c180810066 0x1214241808b14a6) (w 0xfa6060820e8357 0x12041af853502c1 0x1f321afc10f07d2 0xa340bb822b0402)))) (q (q (q (w 0x1cd439283e98b12 0x1a72212c6790d72 0x2240408679005e 0x22c0d5835f01de) (w 0x109e0be87cc86bf 0x2ba43dc81db02ee 0x1bd414682270256 0xe940448732887f)) (q (w 0x1a1c363843f0e96 0x6ac07780eb06be 0x113c045847700ba 0x1aac2bc89928357) (w 0x10fe01b866e86bf 0x120459a839f0f31 0x1aa40bb835f082a 0x1a541d2869b00de))) (q (q (w 0xd7c044869886bf 0x22c23b805d010e 0x21c353408b8356 0xd7c227808a86bf) (w 0x13340b3408b8356 0x1f844ec4167855e 0x133415785e502ce 0xe54210848082cf)) (q (w 0x215c0db89428357 0x295c33b44a995d2 0x14d61ef88c5112e 0x1144bd819b0185) (w 0x3540e3885503ba 0x4bc2a1859f0122 0x215c47884a91016 0x190428f859115d2)))))) (q (q (q (q (q (w 0x12141c7861d0c52 0xa12022c4830832 0xa7c3b687bd0476 0x150c3ed88d704f2) (w 0xf9c00f88288123 0x5dc04840c387ca 0x1cac3c283a50e86 0xe7c52986e50cfe)) (q (w 0xedc5468089090a 0x187431480450186 0x1064529838f13fe 0x15e42418485082a) (w 0x1a7a022c44f154e 0x21c3544091810e 0xb5c19080d589c2 0xb7c52988f10122))) (q (q (w 0x224c1df859d07ca 0x12141c389ff12d6 0x11406482af0906 0x11dc02e808b0a6a) (w 0x113c5824045889e 0x1dec4004045808a 0x5dc1f4870a82ef 0x3ac06086770d6e)) (q (w 0x2cd4369804501de 0x17446281c30e36 0x5de18283df08ee 0x71e146842703b5) (w 0x5841e181dd15e1 0x1f6c2f28939002e 0x181c19581c30782 0x86c1ff423b8c82)))) (q (q (q (w 0x24e400b832702c2 0x8ec1f3832b02ce 0x304297432786e6 0xffe36b84248787) (w 0x27400182d11271 0xba411d83e7064e 0x187431785ed1146 0x6ac07584190c1a)) (q (w 0x12044ff8aa70192 0x24e2001c3730732 0xefc11dc3850696 0x7740af4327954e) (w 0x28e4078434b8c16 0x86c13d834b0bea 0x9042a6434b81a6 0x17cc1598625050a))) (q (q (w 0x34e06980f10bea 0x12ec25b849d09e9 0x58415e850b020e 0xc240ef83130a7e) (w 0xdcc553823a8483 0x3244ff83990902 0x6fc1a580d2870b 0xe142ce899f15ae)) (q (w 0xc19383e70482 0xe6424083730386 0x16342bc80c913fe 0x5dc022808b093e) (w 0x3bc0294003889e 0x1d0a029c711060a 0x1d0a069c59100de 0x22439583a507d2))))) (q (q (q (q (w 0x1afc077867f0dca 0x34e069878501d6 0xd4413c80a1027d 0xe3c06183fb133e) (w 0x27fc23b83df0902 0x25644e382088143 0x170c0448641037e 0x150c1df8a770fb6)) (q (w 0x4fe0d58aa70a96 0x16442268ad712a5 0xf0c05041778a3e 0x2aac27086c90e6a) (w 0x3ac24f8a8d0112 0x19c2182c2d70356 0xc1420a80a1006e 0x6ac069813f02ee))) (q (q (w 0x14c553857913fe 0x11dc02e808b0006 0x113c02280eb01de 0x286043843e80bb) (w 0x2a3404480d51555 0x120429e84150a3e 0xb5c050839f03be 0x11402985790122)) (q (w 0x113c045800300ba 0x136c13781c68007 0x3ac33c86b9008b 0x204c029c6d701de) (w 0x113c0e189310a0a 0xfc1d7858d01ae 0x1caa02ec0c90006 0xebc02e808b87c2)))) (q (q (q (w 0x1dea001c0890006 0xe64240805d8182 0x10644d0409194a6 0x187a050c4850906) (w 0x7cc0de877b022a 0x34e4ff809106be 0x1bdc06ac9d50b49 0x6f43bd8113138e)) (q (w 0x284320816711e6 0x25ac0f989ff137e 0x2a9c49a80a1960a 0xccc28f8ad68227) (w 0x12044ff863f1342 0x1a1c01c8782827f 0x17409f816711e6 0x7cc4ec8aa701de))) (q (q (w 0x21c0698113126a 0x294c04540d38006 0x4fe01a86788227 0x34c34c811301de) (w 0x34e0018089010e 0x1a22089c2830b91 0x19ec33f84e900de 0x59e5298035112e)) (q (w 0x24943eb87f70d75 0x5dc56f8a1e82ef 0x13a435441778fae 0x7c2a583e4860b) (w 0x30441e850d0412 0x27fc3a5869b0592 0x7c04e42c986e6 0x7dc3f085ed07ca))))))) (q (q (q (q (q (q (w 0x1064104861d0a96 0x2a9c0d580eb0182 0xa3401a8a1e803f 0x7c3548145044e) (w 0x2cd40e183730592 0x1b220fbc9ff154e 0xb2635f84e900de 0x51457480350d11)) (q (w 0x3bc16480b90256 0x1bc18242c981d6 0x7dc4a782c90d3e 0x34c043800302ce) (w 0x13a4529872a82cf 0x1a64037893100a6 0x34c04381670e4a 0x4fa029c0030112))) (q (q (w 0x3bc00180890122 0x65c30f40d394a6 0x7cc4ff877b037a 0x34e06980c91026) (w 0xb8454984fd003d 0x2a9c104854b07ca 0x120420c80c10356 0x70c1ff401f8732)) (q (w 0xc04486d702ee 0x294c07580ef003e 0x34c029849f016e 0x70c40686a8803f) (w 0x7c02980870d36 0x1caa00fc00301a6 0x7c0448aa70142 0x19fa029c0030076)))) (q (q (q (w 0x3bc01d80a1806a 0x14e00f800300a6 0x14c069c0871269 0x282029c01f0006) (w 0xc242803b073e 0xd433a40a1803e 0x221441c808102cf 0x34c07580ef129e)) (q (w 0xc00f80530142 0x3c0058166803f 0x3bc044813e80a7 0x22404386988143) (w 0x7c00182350142 0xd433740a194a6 0x294c07680eb010e 0xd433d40d38006))) (q (q (w 0x59e01a8670827f 0x51401a8a730d11 0x59c14682270256 0x34c00180a1027e) (w 0x1aa209fca5301de 0x1a440e1828d1712 0x34c09f80870d36 0x1caa050c0a10006)) (q (w 0xc069c0890076 0x4fe00f82350142 0x30c45389750fb5 0x1a7c20c806f0f0a) (w 0xec0aa87870e86 0x2840018087071e 0x120c2428b05027e 0x34e11a80d28187))))) (q (q (q (q (w 0x1d0c04382c90d3d 0x28406180d30076 0x1bfa001c003003e 0x113c001401f8126) (w 0x1d3442d86c88007 0xa3451e84ca8127 0x1c5c39881270e92 0x117c362851f05ce)) (q (w 0x22400187810386 0x2b42050c0030f5e 0xc2c3ea82bd076e 0x12542478387088e) (w 0x24f2061c2e7086a 0x1b4429b81690a16 0x147c3798495070e 0x34e21a85790186))) (q (q (w 0x4bc2cf81dd0215 0x2ba447883190952 0x23bc38280928217 0x111c36883b3045e) (w 0x10d4379848f092a 0x28406980938df2 0x1bea050c0a10ba2 0x1bcc493871f0fca)) (q (w 0xc38b84350ba2 0x150447840d38142 0x14f4093c45b1462 0x19b209fc51f0962) (w 0x28404080030066 0x5de2e8896282cf 0x2b1c29e41ab82ce 0x2df40fbc51f0632)))) (q (q (q (w 0x147c10782090a92 0xd241a180188593 0x1cc51888250ca6 0x55c2a285410b3e) (w 0x2ba4478810b026a 0x122c22389ff0b22 0x2a9c56b8537070e 0x7dc0ec81dd0a3e)) (q (w 0x94c28582c901e6 0x2d642bc84710b62 0x10d4359856305ae 0x34c0b381ab0ba2) (w 0x1bcc11740198142 0x15e42e885b10a2a 0x1acc2b182d700ce 0x643d784350356))) (q (q (w 0x1b9200cc0a10006 0x86c265406796e6 0x1b12039c51f11ca 0x132c22f812b0172) (w 0x1e04173851f0386 0x15044c740a18006 0x1d24039851f0b8a 0xec3c082e70142)) (q (w 0x1afa050c0190006 0x1ca069c6e51206 0x6401d80d305ce 0x30a039c0a10502) (w 0x117c03740c38ba2 0xec061874301a6 0x1ce05080730032 0x117c2a0898f01a5)))))) (q (q (q (q (q (w 0xec28f88570b8a 0x1ce05080730032 0x642e8803b0125 0x6603980030f5e) (w 0x5b2049c287116d 0xc00c858d0112 0x661a086448007 0x1e2a050c7bd157d)) (q (w 0x25540e140c38b2e 0x34e2e7878b0f8e 0x1f1c085c44f0385 0x34c06185970f6a) (w 0x185a061c4f30006 0x5dc06140d38bc2 0xc064881e8187 0x1143464167840a))) (q (q (w 0x121407580ef0d9a 0x11622783990e06 0x1143a980d70ff1 0x1cec3da80870d5e) (w 0x30c0b380030f7e 0x116001878b0e42 0x1120b3c84b0ec9 0x12b4022c0c30a76)) (q (w 0x1160bb80448187 0x2a1a0b6c39913c9 0x4432b4177821e 0xe0407341ab801a) (w 0x162c1bf822a83ef 0x9e42e2428793fe 0x1d3c27e8501050e 0x10ac21b81aa850f)))) (q (q (q (w 0xa1e14387a48357 0xf4a164c3b707f1 0x4b45bf42e190da 0x2960528248825b) (w 0xfcc1fa846f060d 0x72e0e5892e8493 0xc1619883370765 0x168418286b30edd)) (q (w 0x1e6c41083c70856 0xc662158ad4860b 0xc9e198833713cd 0xcce08181050ad9) (w 0xc621a4c26f0b6d 0x324397434b88c6 0x32441043518e5a 0x32432f435f8f52))) (q (q (w 0x138440b437f8006 0x147c41f87a30f42 0x14f429f85270a4a 0x1b0c1c3832702ca) (w 0x123c4778495088e 0x77c3af842b07f6 0x1a0c2e887f70e2a 0xc9e1a586ed0e0a)) (q (w 0x1c0c18288590db9 0x16d4137882d092a 0x174419380c91042 0x1e6a182c5a10856) (w 0x1e521c2c5d113ba 0xc02183a580de 0xc1418c84470192 0x10ac41a8477064e))))) (q (q (q (q (w 0x1ba2182c5d10b42 0xebe37683278192 0xf0e4fd826b0b31 0x17121e3c4671259) (w 0x9c40a643e58f66 0xb7c28e8956829b 0xffe2338a3e87d3 0x10962e8889104c9)) (q (w 0x1094213c85f0dd9 0x13845b344258192 0x1b7409f831d0f2a 0x1e3c4b8826f0b5e) (w 0x1cb41ff870504ca 0x2b9c43d86e90e26 0x17444938aa7060a 0x15dc24f8b59086a))) (q (q (w 0x262c1e1413f884a 0x58209fc5d1027e 0x1a0c587826583be 0xc765ac87150e5e) (w 0xffc212c0110119 0xc76064831c887f 0x1c4c3c989711241 0xd445ac8705063a)) (q (w 0xc14493843b087e 0x174409f8739086a 0x4fc39c843f075e 0x10d42e88927060a) (w 0xfd209fc03b0876 0x32450d831d8b16 0xadc15c8ad115ce 0x1bcc19f8011056a)))) (q (q (q (w 0x17440198927027e 0x224407b413f860a 0x174437984950766 0x2b9a182c705027e) (w 0xeba21fca1b0192 0x116e182844d90be 0xe141828003084d 0x4fc4b6845b079a)) (q (w 0xe162bb8240860b 0x11343fb83c30e71 0x291c2e88305086a 0x10ec22687f70e0a) (w 0x174409f8305086a 0xc1621d8a46827f 0x1e4c1fb810702c1 0xd5c1a989711242))) (q (q (w 0x2d6457387130e5a 0x123c23186f3092a 0x3dc1d943538ba2 0xf0e2e886f3153a) (w 0xf0c3b08ae101ed 0x125455d8b5903e6 0x174424784630de6 0x163c1c2874a8787)) (q (w 0xf0c3a1870b0cf6 0xe1c55d8b59027e 0x22c21c2c5d1092a 0x5942e385250332) (w 0x77c48685c902c2 0x3dc14086dd035e 0x13e435c86790682 0x1cdc39287090e56)))))))) (q (q (q (q (q (q (w 0x111c2318469070a 0x15d4182848f0de6 0xf0e2e88b59027e 0x125436b84f9075a) (w 0x174424784630de6 0x4ac2c380a687ef 0xa045a38297045e 0xcfc15b82bb0d7a)) (q (w 0x34008871f002a 0x11a41fb8385075a 0x123c379844708c6 0x2d642e8813f092a) (w 0xcfc59340a7879a 0x10dc1d38489001a 0x95425e42978856 0x87c3bd8131011e))) (q (q (w 0x43408781091106 0x1af40f982811136 0x4438f80150ca2 0x119c4d481ab001a) (w 0x4fc2ba84930c26 0x10545ac85d11576 0x6ae215843b086e 0x29c1e682970609)) (q (w 0x6ac23388cc852f 0x174405382970926 0x119c55983c2814f 0x174421a89990dd2) (w 0xad414e41ab814e 0x2b9c0068011067e 0x1b441d94297875a 0x1bcc231829706a6)))) (q (q (q (w 0x29c0d58495091e 0x119c55940a78ba2 0x56c099822e8357 0x1c7c00a815115de) (w 0x12ac0d581c9001a 0xbb42d98211020e 0x5240f7824f03fe 0x3dc35681c50856)) (q (w 0x5fc0eb82730546 0x15ec1d0873904d6 0x4fc5ac80a7040a 0x10ac21240a78ba2) (w 0x17341d98495086a 0x29c0f18861006a 0x153c3f941518ba2 0x1e2c45587be8357))) (q (q (w 0x7fe1c3877b0f36 0x1d0c3a2889f0619 0xa5e44e830c849f 0x93c0ff872b0e5a) (w 0x4fc2b084d509c6 0xaa412981cb0b9a 0x17440f182a703a6 0xa5c39541cb870e)) (q (w 0x7fc2bb85cd1046 0x72c2d88577049e 0x6ac1fa8a4505be 0x1b441ab808d0796) (w 0x54421b8495070e 0x21842e68abb027e 0x17440f182a904a6 0x1dec3814151814e))))) (q (q (q (q (w 0x94c36e86db0dae 0x174455d813f01ee 0x111c4e241cb8b9a 0xecc24a8493082a) (w 0xad41408ad10cbe 0x543eb82b90d7a 0x72c19f8011001a 0x17441a5813f02a2)) (q (w 0xfc2053c0a7006a 0x119c249815186ee 0x13e2053c5d1014e 0x138439c89af021e) (w 0x58411785871452 0xdc52681df16a6 0x1f1401d8b590e3e 0xcfc09f80150576))) (q (q (w 0x249c3b0800d0022 0x2aec05383ff0696 0x15644d340158ba2 0x114c29285c8814f) (w 0x78e14684048397 0x2be2d18261015d 0x60e0be818303dd 0x7be15b82b907dd)) (q (w 0x7fe3a380c90e89 0xc62117c39d0481 0x1994289424f88ca 0xe544d242978c2a) (w 0xc162c289b885db 0xc362c2867d0f39 0xc6606480030f21 0xd4e397800306a1)))) (q (q (q (w 0x68625681a1075d 0xe16082810112c1 0x60408089c911ed 0xb764f082dc8743) (w 0xfd21d7c2fb0709 0xf142c588cf14be 0xfde1e4833e8787 0xf621ffc4391599)) (q (w 0x12045118405857e 0x1b7c42a86151056 0xbac26544258dfa 0xef41e944278272) (w 0x39c1c083f08873 0x232226c27908de 0xcfc23680e5015a 0xf34102800f089a))) (q (q (w 0x21e4412444d84f2 0x1bf436f85470776 0x223c19283d288b7 0x82c11e819708b6) (w 0x7cc37e86df0ef6 0x199c35a844d0682 0x232192c00b001e 0x17c183848d019a)) (q (w 0x39c07283f10702 0x604005800f08d2 0x160c33e8706889b 0xc94238c70308b7) (w 0x12fc13c844d0de2 0x3c33386b5040a 0xc42192c3cd0016 0x1bc40eb839b16b6)))))) (q (q (q (q (w 0xf3425f844d053e 0x3c005803b0cba 0x1bc41cd8310889b 0xfc416f830711b6) (w 0x334065844d01be 0x2c01d865d097e 0x23600783cd011a 0x3c065c45b0ccd)) (q (w 0xe0407140cd8016 0x109206fc3f103a2 0x11a4378839b0c9e 0x82c0cb80df088e) (w 0x23406688430ef6 0xec32e813703e6 0x2c33a86b50cce 0x2363698205001e))) (q (q (w 0x1b4c046806300a5 0x2361928b471106 0x199c046823508e1 0xc1a046c00b001e) (w 0x2b041fa846f0636 0x3361e2858310ca 0xcdc1c080b501c5 0x2c00783ed060e)) (q (w 0x11bc19f40b5830e 0xc6c43540df88da 0x37c1f883f3016a 0x3fc04387071366) (w 0x37e25f83c5020a 0x1bc40c3c0ef1475 0xfc433a844708d2 0x92400980b5006a)))) (q (q (q (w 0x1b4c01d80870cba 0xf1406f865b1066 0x8d4005800f097e 0x23432f80cd1086) (w 0x12fc005800f0cce 0x1cc383408d8d6a 0x2d1c32c4073897e 0xaa413c816b016b)) (q (w 0x165c10482530546 0x2c0f987070b9e 0x68438340cd801e 0x33438140df8de2) (w 0x19c32d407380e6 0x19e007800b09da 0x19c48d810b0de1 0xe5c381803b0cba))) (q (q (w 0x2c0078073046a 0x3243834067811a 0x23403386e900e7 0x23618484fe80cf) (w 0x3c01a895f0ce9 0x1cc06540cd8016 0x2d2039c00b001e 0x2d6140800b001e)) (q (w 0x2522065c5cf0e0d 0x209c376809908be 0x2d4046865d0196 0x3c039865f0ae6) (w 0x1bb2039c0670016 0x24437840998f12 0x5ac707002a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139102516093015),(2,8120885333),(3,9298280502372676067413),(6,119860593524871),(8,119860593524883),(9,85771705958428),(10,16980386007),(12,14610744602581732540482),(15,14647106643980540108804),(21,846773498512949407),(22,1035941177416278183),(31,11274756136),(32,17614137118972266888013882983750803473),(33,1139537711398125655),(34,9335079439123485098071),(35,30225949719762040749342724),(40,62871669684270893469147278),(41,11342733328),(42,15099961385),(45,999912929481711761),(46,4464530930843183751197),(51,6014102481675577892894),(53,62871669742819887648219278),(55,12281765982),(57,9187212692076701868085),(61,116010960257179),(69,117110068543540),(70,13490266275),(72,36573585135071333026537501),(73,1126003273486491802),(75,119989355976491107170377732),(76,963859934213496863),(79,688320656035441644330211852306),(80,1153023770061054015),(81,9683563503008383506481303096422649240713706119172),(82,36874525164759746403885085),(83,16846086342),(87,9334908288042517389459),(90,532363485084398258684042846237),(92,12282282143),(94,138553096519884),(97,76473745596111829108850775),(98,123709756727494),(100,16979255381),(102,92919671889988),(105,1373656164356964396),(106,59377386446895),(107,1116992775226073129),(109,55531042127945),(111,16711442528),(121,139100904914972),(122,144294180105450492389471091393669242175492),(123,1153060607928934588),(124,76473118411324069168709800),(125,9076843046387410387110),(126,139104932667561),(133,56631359103049),(137,60479448145951),(140,10773348923201055662084),(141,7181320242),(142,73753035317191154599526564),(144,1139547610023370914),(146,98967590600869),(147,56630687965263),(148,70126110063690805182537894),(150,2150098843603716459575852614696964),(157,10846928735012546469894),(158,10847144907794660253702),(159,16980385975),(164,102266259734690),(166,76472232868517244210266257),(168,122060220801231),(169,1035923583082487942),(172,262474119626695511910847709250),(177,855787294636171429),(178,6308716575),(179,32040260885465215476727839),(180,981897982156275784),(182,7181443145),(186,74357498236005667501957255),(187,3726683702386955296809),(191,134153036390452),(193,102816216842384),(194,6375989296),(195,436900845800628241),(196,1135030815786934473),(197,105014904504479),(210,103915929796773),(212,1153025970695061649),(213,1153060609405583580),(220,252231819058339855),(222,66524144902180),(225,56631157776457),(227,8523242539399945379985),(228,16040706225),(229,6510207038),(232,8191282197671789592710),(234,1153021021282099345),(237,127006345191596),(241,118209782366367),(247,9076798001590748463238),(251,999912930085945503),(253,16912916508),(255,1139528367697477686),(266,14899929223),(267,262470492295739760873408970758),(268,1139514621251829917),(273,1071983720276877513),(274,127005875388551),(275,12752183462),(276,1107989974220161063),(279,614092012409910539361928421393),(285,2150175606465544527030389649719324),(287,274752016621166630),(288,5030641765661987169987461875310609),(291,103915527094429),(293,110512194166824),(294,981888634763567250),(295,139103322202271),(296,3468379729814993813526),(302,549493036716564530),(303,1153022121733275805),(305,77380587498728999716487330),(306,30789077336081),(308,454917444139106381),(313,1153060604975915181),(314,463926291520200745),(315,136904701305001),(323,7181353014),(328,860288145685758111),(329,428359293447726618612752400430),(331,32947139744644019507281964),(333,1153045213558063263),(334,1139534415213011140),(336,140753394712749),(341,9798991939),(342,15052980062794107363376),(343,6308945987),(345,216060880781411),(346,108312768168070),(347,109412279795846),(348,116009349562502),(349,15234908294),(352,454914145067278348),(356,1108007568553853011),(359,11953940561512800755716),(360,11953940565911115702276),(361,9003024534998502449353),(365,116561924391109),(366,8043739796121383928005),(368,414377898989256757),(374,60479918317645),(375,2150098843603716500108249126813702),(376,12027664488512367419398),(377,77380587521250846613717151),(378,12027736550504854511622),(380,1116992766971650089),(386,136901480038559),(387,1035941177416278150),(390,136903426236500),(396,1139533859148005463),(398,118211594469559),(403,139102449328215),(404,7248404551),(405,15053020595190753755202),(407,112710814679174),(409,1126035163149123747),(410,113810326306950),(412,7382786110),(413,120407396073606),(414,76473561146694288360972489),(418,9335097462319832473769),(420,1153060608667254957),(421,139103322202327),(423,15053034108739421585474),(424,1139528367697461300),(425,1139528365549494324),(430,1071984270166646950),(431,1139547061610004600),(441,5839118409),(442,10810269458237556883522),(445,1044962120431427623),(447,1139490979067142231),(450,1071983719337214115),(457,980480550969006219568494362665),(459,92362802389045),(464,1121523316177526881),(466,1035944474809450580),(471,1071983719337238691),(481,8486470664937690030214),(483,9445746396616157946057),(491,9261364533069014925476),(493,121502545199177),(496,117111478714420),(497,32989040255017),(498,60480052248614),(500,5030646718633210493919930423828551),(504,14899929286),(507,968389932187484323),(511,1013431975708008605),(512,52232104517700),(514,50583239761993),(519,140752589643931),(520,14161526967),(531,495452588758982663),(540,6174711827),(543,9335034403677772824780),(552,144296673199048180279921125094338419023878),(555,42540427933790799723709887949314629673),(558,495452588557656105),(568,14429741176),(589,1153024869572796561),(594,55530907869257),(595,55531914371117),(598,139104932864213),(599,16845824094),(602,77380587633871626778190044),(603,1062977070777794724),(606,1182075619436198885535255141489211091575685124),(609,135252212596908),(614,51682885427219),(619,1071984270166769830),(636,981897982156111924),(641,76473561164703736517214302),(643,454910297179234340),(644,77380587552798586611278025),(649,1639370194458083372),(653,130307430383788),(656,56631426146377),(662,16040706222),(698,1491011),(712,56631157514281),(715,17181909224),(722,7248150575),(723,9445570729838854267025),(724,88255274432912840850718724),(726,139104060448925),(731,1153060608667254972),(733,8560329682331609342039),(735,8255234118),(742,139103321890985),(747,6375989321),(748,1121531001148145705),(749,1769950938648330244),(750,1787965337157812228),(751,140750106255527),(754,1842008532686258180),(755,59380406575172),(757,3252503),(759,3350807),(763,16912916649),(764,252230719412477993),(765,3252517),(767,3350821),(768,91812979408937),(770,3252519),(772,3350823),(773,1769972931565568044),(774,14352044320389790793794),(775,1783483730447679532),(776,14499618272979467206722),(777,1153045214095081631),(778,1842030525603495980),(781,3350833),(782,14794766178158820032578),(785,3350845),(790,3910984495092619116572),(792,3252549),(793,1139514621787815964),(794,3318085),(795,1783483730447704105),(797,3252551),(801,218259904036963),(802,14610298737421724516418),(803,224307217989731),(804,12147802196),(805,9187550532977523703905),(807,6308716599),(811,9798991979),(812,92368775725096),(813,125354124558436),(814,109960961769544),(815,116558031536212),(816,16912629894),(817,13466573575556983988228),(819,117657543163990),(820,100065357119542),(821,126453636186214),(825,14966276199),(830,16980582646),(837,43984559145005),(841,16617074155171688346061500627671990278),(846,98965845491764),(854,9445872510600199241890),(862,86871217586206),(869,544965795038699525),(872,1153060607123661005),(876,968374537145360519),(878,139100905914530),(880,8597151127729539006632),(881,8523427204579471057065),(883,110512998613008),(885,139104932913353),(887,1121522765482492051),(889,140752589652175),(891,32946918338680239438708780),(903,486444288851746857),(911,981897982156013608),(916,9003042556542897651821),(927,136905574113449),(936,252230719211118621),(939,1107986125593821247),(940,2150098844208216303406460382003204),(942,2150098844208216303406460382289926),(944,1117012568181407864),(947,968384433085546643),(948,56631425949743),(949,9335097462319832506541),(952,544983387359059999),(953,32989107380277),(955,69823399128548118870745222),(957,66524480462901),(964,47832514355231),(979,1153024870982107281),(985,67627347927078),(990,102266460979345),(994,8043748802220925706402),(998,855787295776981137),(1000,10537189460),(1002,463922444504809545),(1003,1153060604170485919),(1004,136352931708944),(1005,6308913214),(1006,1135032463845400645),(1007,9335061429123894853728),(1009,279253966913970198),(1011,140754200355045),(1012,140754199961781),(1013,110513133600822),(1014,123709488226505),(1015,16443154552),(1016,17249017952),(1018,117109263745064),(1020,454894352381419561),(1021,32039670540121858879045636),(1022,47834460512287),(1023,9003051565391419875492),(1025,544991083940454441),(1026,127008023134409),(1027,55531042054214),(1028,1108009217821393055),(1029,60479448473622),(1031,122060220735623),(1032,6509813777),(1033,5637570588),(1034,1139547611298848937),(1036,109956800512052),(1037,16712114228),(1040,139104663568468),(1042,262470492037476332793191841836),(1043,140754200461527),(1045,123314344747336099095494722),(1046,140754200461495),(1047,968384434159239314),(1048,135252212596799),(1049,3800484173536549052457),(1050,1153060609606779061),(1051,10773348932546904498180),(1052,100616656642183),(1053,98417364107317),(1055,32946955232168386186657838),(1056,103361475641407),(1057,136349240836216),(1058,135254360244403),(1059,127005875339426),(1060,123709488152735),(1062,14161469606),(1063,9335052421375286984858),(1064,104464276152462),(1065,5704810547),(1066,1819512527466643500),(1067,6912983102),(1070,118209782366374),(1071,14429905059),(1073,141303956029526),(1074,136905708339413),(1075,252563948965760251819355848708),(1076,1121523314164293729),(1079,108307264643142),(1080,127008023060627),(1081,77380587633863377756111007),(1082,2150190453584585897409895756611588),(1083,270246767659229220),(1084,56631426015279),(1086,1139531116677685405),(1087,60477233561645),(1088,9335097462319832735908),(1089,279253966913970214),(1091,6862963503626974273679),(1092,3726494533608741871654),(1093,105015642783906),(1094,76473634987712128990462130),(1095,53332018872349),(1098,53332488560672),(1100,454914145738465353),(1101,414377898720796708),(1102,8412616116498780954676),(1103,8412616117598292582454),(1104,56630217932847),(1105,6510157894),(1106,53331213467716),(1109,454910296977907782),(1110,382843355480367140),(1111,109960827248721),(1113,6308741171),(1114,436895898602676292),(1116,53332018831392),(1117,6715317457704702353462),(1118,135254360342623),(1119,7674638263315883761806),(1120,927845989125062799),(1123,53332153114653),(1124,53332622417937),(1125,122056462196878),(1126,9335065932723052249140),(1127,122060220833975),(1128,136904701550793),(1129,136904768676053),(1130,136905708339381),(1132,1013430876867526815),(1134,120407396073617),(1135,119989355976491107170304004),(1136,16040648878),(1137,6913040454),(1139,999919526551478429),(1140,126455917699124),(1141,262470492295739760873476079622),(1142,1783520567308533806),(1143,1153060607929049247),(1144,8188125278),(1145,454894352247177221),(1146,15235268791),(1148,16912818322),(1149,1040455223679312073),(1150,135254360244371),(1151,118210789040275),(1152,55531042054180),(1153,1139534412125585567),(1154,1153060607929000143),(1155,5192923331761572835450359744471250),(1156,74357461319966529617059902),(1157,75566055071195379099197599),(1158,59378527240209),(1159,56630687899716),(1160,463922444504735799),(1161,8781695141208258961583),(1162,1121531563521925321),(1163,1153045214564933789),(1164,14831771733),(1165,16712007905),(1166,8187789359),(1167,3136216739298148655109),(1169,16912916552),(1171,1153060607928934601),(1172,60480052568102),(1173,59380540940324),(1174,9445746397716005118153),(1177,54432000286788),(1179,1153060608063275196),(1180,6510157892),(1181,3910984495092619059228),(1183,136904567349449),(1184,16711999717),(1186,727941992360327176379422801926),(1188,463922444504735766),(1189,1108003719927611487),(1190,1108013067185963143),(1192,999903582626242705),(1197,124807187701924),(1198,126458065182804),(1199,4899504145),(1202,138555108810837),(1203,73752924623199418436657316),(1205,436900846740561952),(1206,139104932864183),(1207,1153060606586691772),(1208,954842291477291049),(1209,7674683293264038183052),(1212,382843355748827189),(1213,7248601136),(1214,122058073039007),(1215,76473561092628545058742366),(1216,138548129177641),(1217,12752224305),(1218,900799095143538729),(1222,53332488200209),(1224,17614319690372888063741565640496234533),(1226,727939572774482334459797487621),(1227,127005875339423),(1228,9335065932723455115348),(1229,954849988058800183),(1230,56631627276329),(1231,6510305342),(1232,15053020599039849799746),(1233,140754200338601),(1237,3910993503941141241884),(1239,1026940575633997924),(1240,1116994974048518160),(1241,9335083949870810767524),(1242,116560313417863),(1245,118209782390943),(1246,53332421550148),(1248,53332421550112),(1250,51683221217342),(1251,14905446626656480772125),(1253,463924642386993193),(1254,60479649538079),(1256,9150589481488032718968),(1257,76473561092628545058619472),(1258,30790016966703),(1263,9003056068993060732965),(1264,1031444175731146949),(1265,980480551227332694194465800221),(1266,876624),(1269,118211393142943),(1270,8187682863),(1271,6308634671),(1272,7181475876),(1273,436891499951816733),(1274,463924644199129120),(1275,9335151503315934920861),(1276,252231819259666473),(1278,98531217821736868141146118),(1279,876638),(1280,9335047913926496256052),(1281,51683154124822),(1283,67076719501344),(1284,117658348167263),(1285,127008023158985),(1286,118210252169397),(1288,14430027871),(1289,5838921759),(1290,14429184071),(1291,7382483003),(1293,981902380337037398),(1294,9150553446643297149048),(1295,711654512695975969),(1296,138549069095007),(1297,14942340134597927993410),(1298,14610298741271156064322),(1299,5132058769975424581210929393451142),(1300,609136625549358428175966994566),(1301,127008492937378),(1303,12027664488512367419431),(1305,109414628065353),(1306,727939875633203098366972854311),(1307,53332622934089),(1312,1153045213558153375),(1313,126457663258823),(1317,117111478616104),(1319,53332153073696),(1320,136903627440168),(1321,53332622778400),(1324,14429905031),(1326,118211661602978),(1328,5369094183),(1330,76473782561666368001245357),(1332,76473782561661418051346605),(1335,104466222522513),(1336,53331213148189),(1337,463922444504735782),(1339,6308913231),(1340,135254360367302),(1341,815243902067982376),(1342,59380138057776),(1346,1031445275377049801),(1349,7047480487254344589352),(1351,55531511914569),(1352,6376087637),(1353,33249149793584996378312770),(1354,1040455223410442399),(1355,135254830178519),(1356,53332622434321),(1357,135252212498579),(1358,103911969447989),(1359,53332488216605),(1360,123709958094929),(1361,1013430876867518665),(1363,67),(1364,127008023134406),(1366,968378385771675814),(1368,9335178530960543547549),(1370,135254360342735),(1371,139104932577468),(1373,140754468937943),(1374,16980582615),(1377,74357498236005669179801735),(1378,626471412913719610253556383908),(1381,1139528917520589001),(1383,549493036112338997),(1384,1139534415078768836),(1386,139103322226908),(1387,7382720599),(1390,127005875388585),(1393,140754200207543),(1394,16980582583),(1396,6912983078),(1400,262470492037476332793527459884),(1404,436900846270406673),(1405,436900845800644625),(1407,136349979033720),(1417,1135017066924613713),(1418,436900846605951005),(1419,53332018454557),(1421,60479649685552),(1422,1008926177124515936),(1424,122060220809399),(1425,122060220588179),(1426,454894352247177257),(1428,8188166223),(1430,8560329705974398263431),(1433,999908531435200647),(1434,53332488675401),(1435,604186074354943536047022768328),(1436,2150190453584401461496005454520324),(1437,53331213451281),(1439,122602056810569),(1440,9076870068535266394247),(1442,3800484189480675614761),(1443,463904850171043881),(1444,9076838537839242788999),(1446,463901551636119593),(1447,436895898468065297),(1449,544992183452041257),(1452,15100870713),(1454,140754200338633),(1456,463926290647785513),(1457,797203661410721833),(1464,1035941177416278159),(1465,56631627538505),(1466,67077122302031),(1467,3726512549656854413353),(1468,103907607371829),(1469,53331481927712),(1476,127006345191593),(1477,60478508638253),(1478,7382630445),(1479,436895898468458528),(1481,262474118076930293647676858374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa045a3803b0da5 0x1c1a0d0c6e50197 0xa8e3788249802a 0x21c00980b508aa) (w 0x2c007865f0342 0x210c11a80670132 0x266005800f00e6 0x2b3a05ac0cb00cd)) (q (w 0x85c26087fb0b3a 0x33418882c7057e 0x26437e8053073a 0x87c04a808f1106) (w 0x2d1c369806703e6 0x210c11a80b50cba 0xa04005800f00e6 0x1614261405380ce))) (q (q (w 0x2c334810302f6 0xdfc3834067801e 0x19a442f86ed00e7 0x3c033c0671086) (w 0x1cc42140998016 0x3c0298066816b 0x15ec0bf40538016 0x1c1c033c6d704d6)) (q (w 0x164404c405380a6 0x2c007808d0cb2 0x23602984530dca 0xb8c262854116e9) (w 0x14e0298529011a 0x3c039408d81be 0x92433340738016 0x1bc4046884300e6)))) (q (q (q (w 0x14e005800f00a6 0x289a039c4011049 0x3c26e830107ee 0x23608281010016) (w 0x19aa061c0c3064d 0xe8406140cb80a6 0x3244108703102a 0x1c1c005800f06fe)) (q (w 0x30e18480530df2 0x1a743e8805d0025 0xe6452984810112 0x2c007865f0132) (w 0xb7c43784ba8027 0x161c04683850a2a 0x274c28f851d0df2 0x1c1c34a857704e2))) (q (q (w 0x4c2408415083e 0x199c1cc810501fe 0x336005800f0186 0x33432d82c51271) (w 0xc42066c00b001e 0x34c0f0410386da 0x11c4066801281a7 0x2c00780c30cce)) (q (w 0x2c00780ca8027 0x23447083ee819b 0x15e422381810b0e 0x1c1c08280ff1366) (w 0x4c2278667078a 0x3c065800b001e 0x9ec50b408d8016 0x1da429b883f02f7))))) (q (q (q (q (w 0x1b7c33584990a3e 0x114c22580990732 0x3c009808d0cb6 0x9fc41f417f8016) (w 0x6862e2853704f6 0x1374124c2df0621 0x41408081a10a3a 0x112c04c83990dbe)) (q (w 0x166c046865b08a6 0xf140bf85870666 0x3c009844f0cce 0x23638385790016) (w 0x3c32d82c50625 0x23437483990016 0x5fe11a87e28133 0x2a4c28e83850195))) (q (q (w 0xafc16f836b0896 0xe6436f83130622 0x127c04686e90026 0x3c06186670132) (w 0x160407d40138016 0x40402986f909ca 0x1312046c181020a 0xfc204cc4c7145e)) (q (w 0xbec1d7852d0706 0xdfc33380530df2 0x210c00986e50302 0x30e383800b001e) (w 0x30a065c20500cd 0x4e00986e5011a 0xa045a3408d81be 0x37e1aa848e8187)))) (q (q (q (w 0x14f2080c429091d 0x23405a41059542 0xa8a046c00b001e 0x3c04686670026) (w 0xa34118400b8016 0x1484412400f8b16 0x6dc2a08245032a 0x2ba429e88f10a6e)) (q (w 0x197c20e84170a3e 0xaac32b841507ba 0xe6400582b9056a 0x1962009c3990902) (w 0x4c0b485910076 0xa0435e8849163a 0x162c2c386690cd6 0xae415b83f50a9e))) (q (q (w 0x2c197833b066a 0x2c15b83f1088e 0x134c0e7852c8027 0x18ec04c408d89b2) (w 0xadc1fa40b58c8a 0x7ba0c0c00b0572 0xadc1f841a1888e 0x19ac0058857088e)) (q (w 0x4e0c080130b0e 0x19a20c0c5650455 0x7be11981cf95ca 0x7bc59281f3039d) (w 0x26bc27580f8839f 0xad415d8661039e 0xcbc19a8155040a 0x198207cc00b0676)))))) (q (q (q (q (q (w 0x3e40e7c84306fe 0xcbc19a80131436 0xcec0b4800b0676 0x3e6005832f066a) (w 0xcd419d803b02d1 0x3e432c800b065e 0x1984044843e81f3 0xcbc19a833b0026)) (q (w 0x3e607c869d0016 0x4c50d80c90cc1 0x2c19d832f066a 0x67e0cf896682d3) (w 0x7be2c084e710c9 0x19ac0858ad11639 0xae415a866103de 0xcbc19a80131436))) (q (q (w 0x197c07c800b0676 0x2b44330424582d2 0x197c00582b9056a 0x11433042a382d2) (w 0x19ac2c0808d09be 0xc2415b82bb0216 0x286c12281690cbe 0xcd41518b1d0026)) (q (w 0x3e4005833b065e 0xcbc0098a1b039e 0x4e005833b066a 0x199a07cc46707e5) (w 0xbc333416980fe 0x91628383d0839f 0x2a5a151c1e5048d 0x8040a442ab88da)))) (q (q (q (w 0xe0c1f742bb8986 0x2a5a171c58709a6 0x11b44f0432588c6 0x6440c7820e864f) (w 0xcee03b82b68667 0x1f24099898102bd 0x1c8c3f885930b02 0x198447c802f16b2)) (q (w 0x1d5423b84ad0102 0x11dc25687f1105a 0xde41aa84f8867f 0xcfc1a8437f8812) (w 0x1cf42b7873d1576 0x173c41343858ba6 0xe8639e839b9036 0x1844512859d11e1))) (q (q (w 0x8c21d7c6390c76 0x131409582df108a 0x27d405a4231898e 0xe6c1a840b59172) (w 0x1cc21cdc73d079a 0x113c2c843f7870a 0xe84392872f0803 0x1c2440d85cf105a)) (q (w 0x1cd439e84ad0e62 0x1cac1cd872d11a2 0xe6c07e873c8737 0x137c43240fd8e56) (w 0x3f408587350b02 0xe6e39e83df06a2 0x3f40f7810b0e69 0x7be39e83df06a2))))) (q (q (q (q (w 0xc240f7839b0089 0x1cf41ef835101fa 0x3f41d0872e81fb 0x121445c8a2481fb) (w 0xd461db88bc83df 0xe6e2d485fb1449 0x1cf207ec0fd07ed 0x1cec1ef83a186a6)) (q (w 0x5439e4385870a 0x13e21c2c3850e5e 0x63c49543c7878e 0xb221fbc50f12f6) (w 0xec38442c985be 0xbec4718734884b 0x13942cb444d85be 0x192c2a9859488b7))) (q (q (w 0xe6429b44718b02 0x122e07e873a8913 0x262094c1790251 0x77429f448d875e) (w 0x97c15187a68953 0xfcc206856c84bf 0x161c2be83c500ee 0x162c1fc42a3893a)) (q (w 0x12ae00a8352881b 0x5461a9837f02a1 0x1ae433c806901c5 0xe1c24380eb01de) (w 0x1a64205837f082a 0x1cc41aa84f90862 0x54639e8151119a 0x122a1bfc583152d)))) (q (q (q (w 0x11bc27c415182a2 0x1ae44a8840b88da 0xed420f848701d6 0xa6407985d10e62) (w 0x16842dc85b10dba 0xd4c36b83370662 0x5441c380fd0e76 0x1f141bc83f08533)) (q (w 0x1cec1a986d709f2 0x2d3c079437981fa 0x158439886790b72 0xde419e83a90756) (w 0x1cb41c385770532 0x1cec1a98151150a 0x88c474415181fa 0x11544e982238a3a))) (q (q (w 0x1a64079887d0d72 0x3f439d83530aee 0x14dc40288e88533 0xf2407e873b06a6) (w 0xeae07e873b06a6 0x544285835706f2 0x14241e34151870e 0x1cec1a985d10696)) (q (w 0x102c1f8435781fa 0x1cec1a988110d72 0x1f1437383b581fa 0xd5c39886d7078f) (w 0x122e07e873b06a6 0x47c1388039009d 0x158425b85b9034a 0x145419e82d506c2))))))) (q (q (q (q (q (q (w 0x16403540398aee 0x2c5c35c404f83ca 0x9c436e80f3009e 0xd4c542872d0dae) (w 0x1c22027c0fd0e76 0x2640ee87350dc6 0x27bc3928541104a 0x11544e685c302ca)) (q (w 0x184431c830907be 0x221a035c7270e6e 0x21f442780510166 0x75c03586b90816) (w 0xeac29c8395071e 0x16e428585170446 0xfec2bb86d7009e 0x3f439d83530792))) (q (q (w 0x2d3c14c404f8b42 0x122c0278679073e 0x1cb41ab87310072 0x3f439d8353150a) (w 0x3bc373403982a2 0x1a6420a804f890e 0x232028c0390862 0x1cd42c382fb093a)) (q (w 0xd4c1ef82230132 0xcdc18480fd0e76 0x1cdc1fd86110c72 0xe3c44785470e4e) (w 0x1a643968051072a 0x14601c8431085e 0x125c24e848d0e69 0x1c9c1e68443067a)))) (q (q (q (w 0x15dc18483df0e6e 0x1cec1a9822308ee 0x1ae1c7839501fa 0x2b2c16b87c50641) (w 0x2dc035804e8167 0xd4c059872d082a 0x13e07e873b0dae 0x13c34c8441078d)) (q (w 0x3f439d86d706a6 0xe601c815100a2 0xd4c01c80150e61 0x1cea01cc0fd0e76) (w 0x2ba2027c0fd0956 0xd4c39281331422 0x1232028c0fd0e76 0x170c4e98541072a))) (q (q (w 0x12041a183ae80d7 0x150c20a809907a2 0x28442e1806b0a82 0x1c9c1da8679029a) (w 0xc241ef86d70e6e 0xe427087350aee 0xbdc1b1804f0e62 0x88c196833706f2)) (q (w 0x1ae07e873b06a6 0x1ae03583e10e59 0x150413c858b0461 0x164447885c90e4a) (w 0x2ce07e873b06a6 0x1cec1a98a011509 0x11e41e9414d81fa 0x22e405a8a930a8e))))) (q (q (q (q (w 0x2a4c1a683d8816b 0x2d423e847b0a6e 0x1cb4059844b08a6 0x1cdc393806b029a) (w 0x1c2424f830907be 0xe4270873509de 0xd4c111804f0e62 0x131201cc0fd0e76)) (q (w 0x151c1f7804f85be 0x29741a9406b876e 0x2ce36b80fd0e76 0xd4c01c844d0e65) (w 0x109201cc0fd0e76 0x20142c5873500a2 0x1cec059835307ea 0x76a01cc03901fa))) (q (q (w 0xafc45a405194de 0x114c1c484808167 0x12742718b2c816b 0xbb40bd8824829b) (w 0x147c24c83f70ed2 0x6961818aa882a3 0x12120edc58b1535 0x28440c341e581de)) (q (w 0x1a7401780270cf2 0x1cc404588130102 0xc1a045c3cd070a 0xa3441c814503ee) (w 0x28944f141878172 0x72c0a88a9283ef 0x1cdc39388e90732 0xd120a8c99f0e6a)))) (q (q (q (w 0x36a111c49d09c6 0x113c4b542318bce 0xfd418d8a428533 0xc3ad42d7956a) (w 0xbfc0ba42ed8ef2 0xc0c0ba42ff8b12 0xf2444641758b12 0x20e04180128643)) (q (w 0xd1638980c90e29 0x1cb439d80050e5d 0x1e6c06487a886af 0xcd6040833486f3) (w 0xbce13585d105e5 0xfd21a4c5190691 0x1b642c58add060e 0xd7e2b7835e8713))) (q (q (w 0x26621d5c56f1029 0x10d43ef43b5886a 0xf462c188d4878f 0xcea1f0c469119d) (w 0x11b41bf40ff81fe 0x32e06581208677 0x2ba090c5770679 0x15cc19f40af8512)) (q (w 0xcf611989f88513 0xa5a19fc43b13ed 0xc04171429789f6 0x916162824485c7) (w 0x25a1bfc2af11bd 0x8cc22b4097855e 0x1060748040855f 0x59a07ac23301e9)))))) (q (q (q (q (q (w 0x554117416793e2 0xfbe1968444845f 0x46e08d81590a99 0xadc15c831d0cd1) (w 0xade064879282b3 0x33a15cc391171d 0xa3c0c582470092 0x11a406f8612819f)) (q (w 0x324001879481bf 0xc7610c8ab0851f 0x102e39180030e25 0x1eaa080c4650201) (w 0x13c43ee878d121e 0x1f242b9879d0ae2 0x15542a782d709ce 0x1096391891b09ce))) (q (q (w 0x1f243e08b730f19 0x246c27884e709da 0x209a21dc7ab0e46 0x109423b843b0fe2) (w 0x184c1bb80bc884b 0x37e424833b01be 0x1f242c085d90b25 0x260424784470faa)) (q (w 0x109402a83ad06aa 0x1e34144879d0772 0x1d5219dc0df0f56 0x1f9c41687c9169a) (w 0x105444c87c10ae2 0x2f41d386f31302 0x1e34144879d0676 0x1eac21280550312)))) (q (q (q (w 0x2de439e418981be 0x1c1c1d981d50936 0xcc419b842500aa 0xc7c2cb41d58312) (w 0x1a402f41d583aa 0x1fa44be80e3136a 0x103c08081d50eaa 0x62419b8465122e)) (q (w 0x1a603f866080bf 0x37c3d589190f39 0x119423580bd0866 0x17e02f84950926) (w 0x11d206fc99d0f91 0x124c24a840907de 0x37c3aa88ff00fa 0xc7c18d80330cc2))) (q (q (w 0x10945ae845b0f82 0x37e2cb828900be 0x20b42b880db0f81 0x1eac1dc87fd0eaa) (w 0xa243ce805f0d9e 0x1f0202fc0df0f1a 0x15c43aa80df8ff2 0x1cf402f88270dc2)) (q (w 0x55403f807700f2 0x1562cb842500aa 0xb5c1fa83030cc1 0x165c2c188270aaa) (w 0x11dc3f8805f00aa 0x2b4216841280ab 0x1de02a896480bf 0x1f2406f894112c9))))) (q (q (q (q (w 0x1e639e83970e46 0x1c8c03b84010f6d 0x107c0fd407980f2 0x28dc48a878c81bf) (w 0x1e43e485810fde 0x1edc4b2858d089e 0x1dc3db80df00ee 0x29cc49140df80f2)) (q (w 0x37c391813300f2 0x1e603b87b7089e 0x80c06fc02f0cc1 0x1982071c0790eaa) (w 0x1ac4012810180fa 0xee4071822d111e 0x1e43aa89650b0a 0x1b3a071c0770f6e))) (q (q (w 0x53c113828d15f2 0x1d543c6810b0f92 0x1edc1cf844f00f2 0x1ac203cc03300ee) (w 0x1a3c03c8101118e 0x1de03b87b701c6 0x259403b87cf000d 0x1de0778486800f)) (q (w 0x85a03cc37f0c1d 0xf641e983bb077a 0x1f3c080c0b501c7 0x2243ce878d0036) (w 0xe3408185ca8313 0xf4c07182810a86 0x111c234868f0d9e 0x296410a80df0eaa)))) (q (q (q (w 0x1f3c3c681890f6e 0x1c3d5801b0012 0x2c6a081c0890f3a 0x21720c4c36d1302) (w 0x4cc2d441d583fa 0x17fc31d81fb85ea 0xb1c0c4882b0c8a 0x2c4c59d8311058a)) (q (w 0x1de43e78417083a 0x8dc347878d000e 0xb1416381fa8313 0x17ec31d83130622) (w 0x2ec06c41fb8c8a 0xc440fd836f00ca 0x108c20d80e9073a 0x21422382810d62))) (q (q (w 0x1edc42482150d9e 0x7543aa82370312 0x37c01380250d1e 0x1f3c019878d0206) (w 0x17dc39182050ef2 0x1c3d5801b0012 0x9e03480890f3a 0x107c22380ef0905)) (q (w 0xbc35882150d1e 0x1543db808500d2 0x1c3d580270fa6 0x27a013c0890f3a) (w 0xef41958af10bde 0x1cc2032c54b0776 0x1cac16283851272 0x1cb2034c73d0072)))))))) (q (q (q (q (q (q (q (w 0x1cf41a980690116 0x131a034c0fd0e76 0x1cca05dc523025e 0x4fc39e40d980d2) (w 0xe439e40e98e62 0x40e2bb8a648073 0x105420f873d01e6 0x6820c4c4af0902)) (q (w 0x78c1138203029e 0x162422a86b9051a 0xe640c441a18dae 0x1cac1ab88470342) (w 0x1b5c39680d90072 0xe8206cc0fd01d2 0x3f439d81898116 0x27206cc0d90343))) (q (q (w 0x1f542f7801d0782 0xe4423e832b14e6 0x7ee2088b20813b 0xc6e06c806f0e69) (w 0x260c58d431f88aa 0xa3439e80f311d2 0xcc606c831f0d72 0xcc420f81890e59)) (q (w 0x62644a80fd0e76 0xfe4014818702a5 0x162c208822712fa 0x3640c3c28d01ce) (w 0xc2418f86b9167e 0x49c1df809c8663 0x1cdc24087d51292 0x1cd418f82130e4e)))) (q (q (q (w 0xcc4397818901b2 0x276198872f089e 0x62404e847b0635 0xe601c872a813b) (w 0x3c204ec0e9013a 0x27a06cc60d0be6 0xe6a074c54b077a 0x38c15f82c70262)) (q (w 0x1c94393873707b2 0x3c604e80fd01ae 0x17ec2ee81310b51 0x3f406b87250e4e) (w 0x3c42404127813a 0xe64034841f016a 0x12a409287288313 0x149c2928825031a))) (q (q (w 0x1cf42bb80f313a6 0x1cd420a8417093a 0x1cdc2c8864f0902 0x1a439987250e4e) (w 0x3ce1cc809d0e12 0x3cc229847b01e1 0x62449c82bd057e 0x1cc438480690e5a)) (q (w 0xb1c17a830e81e3 0x46c0fc81270002 0x147c2e085bd01d2 0x114c2f5863b1526) (w 0x270415c81ef08aa 0x1cdc1cc80f114a6 0x1403487250e4e 0x1c2406b87310e5a))))) (q (q (q (q (w 0xe407e873b013a 0x1a600b81608073 0xec01cc1a10071 0x134c51984b281af) (w 0x14744748587093a 0x17142a180b281e3 0x127c2bb80f11526 0x267c045872d0e4e)) (q (w 0x24e2079c3990e7a 0x20fc14b8127857e 0x170458d8537032a 0x2d41cc84810896) (w 0x1cc4393827b04fe 0x22c39680d70e56 0x13520c4c09d0e4a 0x16ac3ff818b02c6))) (q (q (w 0x1f5c2bb82230a3a 0x138c39e8a9301e6 0x22740a88587093a 0xf6415e82bf058a) (w 0xe6424084550d72 0x1cb401c87270dae 0x22c05a8189133e 0x27439280d70e56)) (q (w 0x227449c41638e62 0x1cc4045872d0313 0xa5a0d0c0d70e56 0x5ec29b827f032a) (w 0x54647481510a7a 0x10740d0849f09c6 0x1c9401c81630e5a 0x1cc41cc808b013a)))) (q (q (q (w 0x5420d0c0d70e56 0xe6404e8725097e 0x7be0ca8b1a82a3 0xe64285829701e2) (w 0x9ec39e8577093e 0x88e04e872504fe 0x134c28a830109f1 0x88c29b851d01e2)) (q (w 0xe6414086b910fa 0x12742c3873d0aee 0x1c9424f81510e6a 0x3fc3ff409d813a) (w 0xc2c27c82bd0642 0x147426982df0602 0x72c0798a930a2a 0x161c0a6849d013a))) (q (q (w 0x127c2bb81510e6a 0x1cf420b841d0e4e 0x58c396841f0d32 0x1cc41cc808b0072) (w 0x6240d080d70e56 0x1cac398808b0e5a 0x3f439d83a101ae 0x22ac16480da8073)) (q (w 0xd4c00a80388117 0xe607e873b0e7a 0x14dc29e819501a5 0x34e1c08b70813b) (w 0x170c12b836915e1 0xeec1a1877b0fb6 0x120444783d90a86 0xbc0b440d7883e)))))) (q (q (q (q (q (w 0x3ce1358ab681e3 0x3f649388ef1435 0x3fe21584371435 0x320a6c26b0071) (w 0x7da07cc32501f2 0x107c3ce415196f6 0x5a600182b682c7 0x6263ed8a7715e1)) (q (w 0x23c20d0c1a50025 0x20400941f78b7e 0x9ae03f80128447 0xade3d580070f39) (w 0x70202fc46500bd 0x14ac09b81c193aa 0x4a09bc27f0372 0xc3e43882c98066))) (q (q (w 0x4a18dc07f0591 0x1d9c009431f8406 0x8aa198c0330076 0x94113431f863e) (w 0xd4e3e283f88677 0x1e7a147c28f0f45 0x5a43d043558632 0x182c313828482d3)) (q (w 0xd5e02a87b6850b 0x9de13b83ab0ea9 0x1d52003c0c9000d 0xda60038747157a) (w 0xf140d2808102b1 0xda43a281598016 0x1d1c022875486df 0x234413b894106de)))) (q (q (q (w 0x1a8a1b4c3690e8a 0x1521b7c6a10192 0x76a1bbc36912da 0xdfe2c088fd10d2) (w 0x684009814f1099 0xc320d0c36906fe 0xf521bfc0c9008a 0x5de16281770a8e)) (q (w 0x89c06f814f0079 0x1b3c182828d0406 0x37c408868e860b 0x68415b83050102) (w 0x250413b836906fe 0xc1633e87aa81bf 0x37e0d080df0b02 0x2041b4c02f0025))) (q (q (w 0x234437582b686ff 0x1e7a06fc1a101be 0x6863db80c9157a 0x5643cf804506ad) (w 0x9dc0d0879111a2 0x37e06f83771282 0xfaa0acc4491405 0x1e7204dc09b05d2)) (q (w 0x139c2c088650756 0xf341d582b68343 0x246c3cf41a18342 0x724268812884ef) (w 0x1604238808d11c2 0x1554171894107a2 0x684273873f0aa6 0x4a639f856f06ae))))) (q (q (q (q (w 0x3820d0c0890071 0x1fc12680130046 0xf140d282228393 0xe41cb87f8849b) (w 0x250439180270f82 0x4a406f85810cfa 0x1c44162871281bf 0x4400680128253)) (q (w 0xb8e21884410023 0xba6217843d0021 0x4ac5c981af01f5 0x1d415a4377897e) (w 0x4203ac3dd0826 0x1f400943818752 0x2160428038870b 0xe361e4846d1215))) (q (q (w 0x1c8a1cdc9e107b9 0x541a243a1895a 0x8421d0c3a10e46 0x2a4a133c12304ce) (w 0xe6405a84810896 0x42c5258710874f 0x37c38d83a10e2e 0x1c8c5288715068a)) (q (w 0xe8400287208743 0xeae00287148753 0x1d217bc2f713d5 0x29643854075901e) (w 0xd4c1e586588773 0xcb419b83830da6 0x162c04684d302ea 0x159c402408d85f6)))) (q (q (q (w 0x27bc29e408d811a 0x5438b41758a4e 0x1fd402e83b886a7 0x131413c83388773) (w 0x34c38d80e70a3e 0xfcc1f8858705be 0xce622384550d6e 0x120404483b90071)) (q (w 0x1c441cc833914a6 0xf141d087211496 0x1c4a044c0870d2e 0x1420543398756) (w 0xefe1d087208773 0x14f21e0c55107ad 0x1e5a1ebc52713da 0x10a1f7c7cf0006))) (q (q (w 0x1ba41ef835505e6 0x10e0018a130d82 0x7740c443f5800a 0x177449c82c300d2) (w 0x564405836d0726 0xbb41f783e707d6 0x133404d8237000a 0x267a04dc44f0c9e)) (q (w 0x7740ae88250436 0xb0c034801703b2 0x1417683ef1272 0xdcc227864f046e) (w 0x267c10d815e80d3 0x1a400f83930c6e 0x1417683ef06e6 0x26c227864f046e))))))) (q (q (q (q (q (q (w 0xc43e8406987ea 0x2cd4529805d06de 0x10c22783df0072 0x1400180690772) (w 0x10c01886488087 0x10e00280690772 0x33a034c19912f5 0x62c0f588bf01ba)) (q (w 0x33e10880388137 0xe203fc07f0071 0x15fc01c40dd8af6 0x6660fe803882b3) (w 0x492091c1230071 0x9cc01c4125840a 0x8464ad803883fb 0xe210dca0d0071))) (q (q (w 0x29ec01c42739376 0xf9e41a80388587 0x26d21fac6490071 0x173401c4205840a) (w 0x32e06580388813 0xe2131c2630071 0xbcc01c43d187a2 0x20e041803885e7)) (q (w 0xe20eac1d50071 0xc6c01c4027804e 0x3c607880388637 0xe2079c0f30071) (w 0x72401c426b84d6 0xe613380388393 0x99e166885311e5 0x102e3cd80df0f29)))) (q (q (q (w 0x103e3c78a130d81 0x111c20a89c50f1d 0x1b0c14083a30926 0x4fc0ff80ff1482) (w 0x9e414d44258ba2 0x3a62e880d101d2 0x1b0c04a8281043d 0xeec19585ef01d2)) (q (w 0xf641e982bf0a96 0x10943bf875f01c6 0x7fc20a80ff06c6 0x3a609f878f0f4a) (w 0xcae5ac82350811 0x3a609f81ff01d2 0x1f6c0b382691321 0x149c29285c70a82))) (q (q (w 0x25434982698b92 0xa0410f87db011e 0x10fc361864f07f6 0x2b5449380fd088e) (w 0x7cc184875f0f4a 0x1e3c19580e90de6 0x3f62e8813f03fe 0xe0c2c884dd0f45)) (q (w 0x177c248844706fa 0x145c21f82630746 0x4fc0ff86ed0a2a 0x24dc2db84090e2a) (w 0xf9c2d08559029a 0x249c28d42638ba2 0xe0e2e8814d0b6e 0xa5421f846b1259))))) (q (q (q (q (w 0xe0c0bc83490542 0x16dc2d085a304c6 0x174407e814d07ce 0x1ab207ec0e9027e) (w 0x98e2e880dd029a 0x1e3c0b482c50461 0x16dc28580fd0efe 0x1ab207ec0e90ba2)) (q (w 0x174437680fd0aee 0x3a41318b7901d2 0x4fc0ff86ed0656 0x83a07ec2b701d3) (w 0xfa425b4263923e 0x14f418885530256 0x57c15e81070a16 0x994486839d045e))) (q (q (w 0xc242c681df12be 0x111c42b429582aa 0x4fc3d542a1891e 0xd7c19f432b8f3e) (w 0xe0e27682768693 0x1bb435183490f55 0x3dc37980108693 0x32436040f78ba2)) (q (w 0x324361439d8006 0x3243d143e78d82 0xe8c1c043e98816 0x153c2ac80748703) (w 0x23ec23186f9064a 0x2b2c3e44075878a 0x2a8c03a80108813 0x29e203aca0b0812)))) (q (q (q (w 0x14c197440985fa 0xb4c2a784090102 0x32169c075078a 0x3617e87ed018a) (w 0xb4c1e280f90025 0x3415a40c58102 0x14c062854f07ba 0xb4c03a83c50102)) (q (w 0x10a43f68010801b 0x272a006c00d0866 0x1df4173821d0a92 0xcc1fa40538266) (w 0x93c520801080eb 0x249c03a87710d82 0x1e543c780430efa 0xe7203ac5d10816))) (q (q (w 0x7fa062c3191206 0xf7c18c8003027e 0x53c040866081f3 0x940a98755044e) (w 0x3e43ce8755044e 0x1eac1f08754829f 0x93e3ce87b70d9e 0xd2c379896f05b9)) (q (w 0x3421a86dd0ba2 0x1d143a386db053a 0x6042dc400d827e 0xf1c58e83dd06b6) (w 0x162c36e8ab50556 0x1d243788579078a 0x343cf86c50f22 0x2e243e4400d849e)))))) (q (q (q (q (q (w 0x14f41a386f716e6 0x53c1b98ad70a72 0x3407c875505da 0xec0a7800c8303) (w 0x3407c81810f1a 0x104440482b6801b 0x1edc36787550b16 0x3a207cc3cd056e)) (q (w 0x53e1e680e9802a 0x1c5c10d823902bd 0x1c0a7879f0e92 0xaec0f3829e829f) (w 0x1e7c3a486dd0b16 0xf340a780e90de2 0x6fc00680f9000e 0xa0c13f81b3036e))) (q (q (w 0x3613c81af02de 0x25ca074c07d039d 0x1d8401e83ad0096 0xc9455a80610712) (w 0x5f40bc83cb0e06 0x162c42182030986 0x2bfc58a86ae80c3 0x34403087b508aa)) (q (w 0x1d4c3d48a590612 0x2541104061800e 0xd3403240f98262 0x992098c3d307b2) (w 0x32c3d5414f846e 0x5e65b0871482df 0x105407f83630081 0x94c36e81af096a)))) (q (q (q (w 0xd40b586830552 0x240c1a485590d86 0x5e43d5835f0cfa 0x1d7c37687a502de) (w 0x174c3d080df0f46 0x11dc13b832b0e8e 0x9bc2d340418f52 0x1b0a057c49b015e)) (q (w 0x199c01e80af0186 0xa24065833f040a 0x2d742c9855f0f56 0x1bb419585d30e8e) (w 0x15c423b80df0f46 0xe0c38a87a90082 0xf63d484770082 0x1e8a020c3050f51))) (q (q (w 0x1e7c50480df10ae 0x1f5c3618281007a 0x16143a386ed0b9e 0x1063d587a90082) (w 0x7f40e281830291 0x3cc0a680f10552 0x1ea402086ed0b9e 0x75c58d40af8f56)) (q (w 0x147c3d585cf054e 0x2d72079c0df0f46 0x1e7c079877f10c6 0xe5c41987a1007a) (w 0x1e8c0208715015e 0x2d1a079c7a901be 0x2bc07980ff84f2 0x37c3d180410e2a))))) (q (q (q (q (w 0x2b943d440418f52 0x10602087470f56 0x8d40dd81bf1105 0x3ce0ec853d015f) (w 0x1e7c351841f1319 0x68407e878f010a 0x3c607886830082 0xb220b5c1d91141)) (q (w 0x1754152416f8102 0x606227880a82f3 0x1c520d7c0150e45 0x5920d9c1af0772) (w 0x22438b41b788aa 0x2261dc87150366 0xefa0ddc9a10a6d 0xebc17840898112))) (q (q (w 0x14dc1948399072a 0x223c34b41bf8a3e 0x6fc28585b904e2 0x150c01080150e2e) (w 0x2ba447881f70b36 0x224389870d0e3a 0x1c39185770e2a 0x46a0dfc0890e26)) (q (w 0x16e4281859b0a4a 0x6440c78876838b 0x14fc29280af104a 0x9c40e2850b0a6e) (w 0x223c2408697082e 0x193c38b83990166 0xce4386871d002a 0x1c8401f80890e26)))) (q (q (q (w 0x2ce0f9871b01be 0x6240de819712f1 0xe64240841d079e 0x5405987170776) (w 0xce424f870d0e3a 0x1c8404487130e22 0xfc0df871b01be 0x1a5a059c7230aee)) (q (w 0xe64240841f010a 0x1c4419c80150e2e 0x37c39080890e26 0x2cc39181bf0e36) (w 0x12bc1378a648167 0x15dc059870b108e 0x6fc38d86d30e46 0x28a456182148167))) (q (q (w 0x161c046c2fb011a 0x224270849d068a 0x23fc514418f8e46 0x1962004c5870012) (w 0x138424e8009129a 0x2ca004c2fb0b0e 0x2ce0df871b031e 0x2a4c2858341166d)) (q (w 0x112c22983990a6e 0x1c44059849f0e1a 0x1bda0c7c5770112 0x12cc16d834103de) (w 0x63a0dfc49f0a16 0x1c8c004849d0a3a 0x12cc15e88a4831f 0x127426982df0aee))))))))) (q (q (q (q (q (q (q (q (w 0x1c442c38723031e 0x87438541c58012 0x7c40a485c11226 0xc842d0838d0912) (w 0x142c28b85150e3e 0x4ac22a86b7038a 0x63c26984d50602 0xfc36987230aee)) (q (w 0x1c442c3849d0166 0x6bc38b418f8012 0xfe20c7c18f038b 0x2a2c11384cf0822) (w 0x73e2c384470e2e 0x2cc0e7813f0e45 0x974308418f831e 0x7409e86030566))) (q (q (w 0x1c4a0f3c21d043e 0x7be05980891522 0x1a5c00a841f0e2d 0xf5410b801b0106) (w 0x17141b881ef07a6 0x1c742a2854b03f2 0x1c4c00487110166 0x1c8c0c7870b0112)) (q (w 0x298422880e28107 0xd4c0f7c39908a6 0x12fc059870d0e3a 0x87410f801d0e46) (w 0xfc0c7870b0106 0x22438980090e22 0xd4c0f788828107 0x20c0bf8883003a)))) (q (q (q (w 0x2cc386871d0e46 0x24388803f097e 0x37c39080890e26 0xc4a041c18f0e16) (w 0x112c2298a93057e 0x6bc38b818f8732 0x2438880830b82 0x127c04487130e1a)) (q (w 0x1c340c740098166 0x1c6c28f80890e26 0x63e2e884908107 0x41628f81950209) (w 0x185414b834f0809 0x111c386871d020a 0x63a082c0890e26 0x41429b8723070e))) (q (q (w 0x41638b851f088e 0x63e05984471541 0x127c05980830209 0x2cc2eb80090e36) (w 0x1c6c28f8a168107 0x1c2c0c386b6820b 0xc24082827b04fa 0x29843d94105888e)) (q (w 0x147c1cc818787ae 0x147c0c341af8e36 0x1c5c38d818f030f 0x240828083035e) (w 0xe4418540838166 0x7ec3854105857e 0x6be4c1853c831f 0x182c2a086390131))))) (q (q (q (q (w 0x1eca0f7ca170b8a 0xd4a0d8c9ed0362 0x182c30c81e1073e 0xd9c0d881ef047a) (w 0x1c744bd85370322 0x7e628f872307be 0xd3c1a689330131 0x182c30a82970c72)) (q (w 0x63e0bd818e8133 0xe1c1cf88d90e2d 0x18644bd853703c2 0x1c340c7860b0132) (w 0x7bc13c86b7088e 0xf7c04487130a3e 0x9e40c740998e3a 0x14dc2a082970b8a))) (q (q (w 0xc8c1b58367098a 0x26628f84470132 0x6161b38b8b0309 0xf4a0c7c8d90d6d) (w 0x147c23c848d0a8e 0x7ec0c7871683f7 0x14440ca853d070e 0x6141ef870d0e3a)) (q (w 0x65604487130a3e 0x63c38b839503f5 0x6140ca8537070e 0x1c4c1ef870d0e3a) (w 0x17120c2c51f0112 0x1bdc0fd8403001a 0x6c41b3897b068e 0x147c0c28099030e)))) (q (q (q (w 0x1c4c1ef870d0e3a 0x1c6c059849f0112 0x712004c0830012 0xefc059800908aa) (w 0xc5c1b087c48013 0x1c4c00483aa8107 0x1c82004c3bf0112 0x38a04cc3a10366)) (q (w 0x1c4c38e82c30036 0xafc1ba40b38112 0x61600b81190776 0x76441801d02fd) (w 0x156c2b382df07f1 0x14dc1d381bf020a 0x1c3438d84f50a3e 0x1c8c2bb80070e2a))) (q (q (w 0x127c240844b088e 0x1c5c1cc8009082a 0x22438987110132 0x220c0e7870a820b) (w 0x170426984dd0256 0x161c20283a70a3a 0xe84082849d0602 0x1c3401f83990902)) (q (w 0x26438b8415093e 0x1c4c00387150e22 0x110438f83630112 0x41639180090862) (w 0x223c1ec80b50309 0x1a5c44d82e1032e 0x1c3401f871d020a 0x1c5c0048415093e)))))) (q (q (q (q (q (w 0x22438987110132 0x8fc09c81e6820b 0x9643858173047a 0x1c3401f871d04e6) (w 0x22438980070e2a 0x6440cd8a7c8273 0x1adc082849f0272 0x150c2a580e3153e)) (q (w 0xf6415f861d0c42 0x2d438e888f0776 0x26438b8009082a 0x1c3438880890e26) (w 0x6740c98a7c8273 0x1c440b880a9018e 0x194139870a8153 0x18742f881390152))) (q (q (w 0xf641de83bb057e 0x1c54386871d111e 0x1adc05a8105000e 0x1c5c0048415153e) (w 0x1c4c01f87110132 0x2ca054c6970112 0x26438b80b5020a 0x2405484150e22)) (q (w 0x150c339806a8133 0x2420a83d30a3e 0x232035c0890e26 0x23604c849d09c2) (w 0x1ae046806b0e35 0x95c229813103f1 0xb8c34b877301ae 0x273435b82f70636)))) (q (q (q (w 0x162c38d870b0a3e 0x1c3438e806b0b0e 0xfc1848009082a 0x22438983a10e42) (w 0x1439180990e2a 0x22438983a10e42 0x2241d4871280d7 0x10ac3f6871e811b)) (q (w 0x1ac38b8009086e 0x1c8c04c808d0e2a 0x1ae16f88068013 0x22438981290461) (w 0x92c00487190e22 0x1c6409489388133 0x1c5c04487110012 0x26428587230b5a))) (q (q (w 0xd9440340998496 0x107c1ec40a98626 0x22438980150e2e 0x1a5c391808d0e2a) (w 0x21e448e40b38132 0x2014412871b018f 0x150c1db83bb1652 0x95412b84a10946)) (q (w 0xc6c170889b111e 0x1c5400a8717083e 0x1c3401f8723011a 0xb2c04c86970e3a) (w 0x22405981290e26 0x3f2004c0090e32 0x1d201fc3cd0192 0xf2044c5d10542))))) (q (q (q (q (w 0x22201ec0c9007e 0xe0447783e70502 0x5bc01e85d1092a 0x111c1408856807f) (w 0xe8c520849307ce 0x5bc03a803f076a 0xfe00a803d0ba2 0x312044c5d11209)) (q (w 0x1ba407e84770f12 0x1f52046c015007a 0x11744e585470b82 0xb9c046800900a6) (w 0x14e07e877d00ea 0x22401f8015007a 0xa6c360408d846a 0x245a382790502))) (q (q (w 0x1d45b987931346 0xf402083790efa 0xfc2e8808d002a 0xd7c35640898112) (w 0x23600a800b0ba2 0x15e42da85a101ed 0x23411a80530ba2 0x5401e83b5007e)) (q (w 0x23654e80538112 0x14541d980a10541 0x12542ac800b096a 0xf41da867d0356) (w 0xde41af85d1002a 0x22401f8075011a 0x14c1308015007a 0x4404088dc80a7)))) (q (q (q (w 0x14c24a86d10766 0x2c00a803d076a 0xfe01f85d10112 0x19c17981a1081d) (w 0xf601f8015007a 0x11201fc13f0ea5 0xa52029c035006e 0x5542c682410a9e)) (q (w 0x2260b186b080eb 0x1d1a046c8bb0e89 0x1a0a04cc745000a 0x110a050c6810192) (w 0x1d1a059c32d066e 0xd5a062c03d027e 0x53401340c9957a 0x15ac08380ce81ef))) (q (q (w 0x69411b81610aaa 0x9a082c0310012 0x75c082412981ba 0x86c3a487b5053e) (w 0x22082c0f70192 0xa7c5b181398062 0x1d2408287af01ee 0x41606487b50436)) (q (w 0x4a4067810702b9 0x8dc099821d03e2 0x1ed413c80310012 0xbc34241298192) (w 0x4ce083816103be 0x161c0ac8845019d 0x2a43fd41598606 0x24041ec81110846))))))) (q (q (q (q (q (q (w 0x5643d682c501b6 0x8dc04286a50266 0x4a43d787b10036 0x3243da80330f02) (w 0x2a609c8791020a 0x2a43a4802503a9 0x3dc07881a104d6 0x2a400a80268153)) (q (w 0xbc13540a981e2 0x2cec20f866e8193 0x19fa07bc2c507b2 0x1a1a082c69f169e) (w 0x41407b86a7169e 0x3de04280a9115e 0x1a6a088c88b0435 0x402094c66f029e))) (q (q (w 0x27940948133883e 0x41c0918111020a 0x69427a4105915e 0x844067811d0ad6) (w 0x1fc009801b020a 0x19c0a680dd0012 0x9c07b8085079a 0x19e054858d01e2)) (q (w 0x33e35f8a9f0d3d 0x27f2033c0c900cd 0x294c31d845316a6 0x215a06ec39902a2) (w 0x1b0413c879508aa 0x664139821b044a 0x25c407780dd0e8a 0xbc3cb801b0d02)))) (q (q (q (w 0x2a9c0d0877d0d42 0x2a403380850012 0xc6c03383f501e2 0x1df420f869e80cf) (w 0x3de018801281bb 0x257458d410580fe 0x19e08280668223 0x107c01780770d19)) (q (w 0xc6c3c583990d5e 0x210c04280a900ce 0x19c0d0879b00fe 0x22450f848280cf) (w 0xac0c1807a80ef 0x1dc0c581c901c2 0x15ac1e484470072 0x4c01182d7042a))) (q (q (w 0x33418d807f09e6 0x2af42c181a1010a 0x32406f881b07a2 0x2a4078810500ce) (w 0xae09f80268047 0xac3a2803d004d 0xae0d08023000a 0x68401583790fa5)) (q (w 0x152015c02307be 0x1ba015c02b0196 0x42c40c4039889e 0xac0d087910636) (w 0xae01180070046 0x8a02ac1990449 0x10c0134067800e 0x8c205831b1032))))) (q (q (q (q (w 0xac3ca80550e8a 0x8e0d0806707ea 0xda2013c10b0e99 0x3da015c0df0dde) (w 0x14f202ac0df0dde 0x15401580091302 0x147c1ab83090732 0x10455e80df0f92)) (q (w 0x22015c58d000e 0xec3e0875516c2 0x1043c6893f0662 0x37c3e4858d000e) (w 0x10455e80230056 0x22015c58d000e 0xf1416b405581ee 0x2af4015879d11a6))) (q (q (w 0x1e32033c0df0b06 0x104085807782de 0xd5c06f87c90b1a 0x117203dc067056e) (w 0x147c200878105ce 0xa24004858d0082 0x794344407f80ce 0x9bc130818b0352)) (q (w 0xe6450986c910e6 0x1ebc3c286a9089e 0x37c066804500fe 0xa242c680670082) (w 0x173c33e80870ab2 0x241c2d8404580f6 0xba4018833480ff 0x37c06689a300fe)))) (q (q (q (w 0x173c033858d06be 0x1ec33e855d0ab2 0x1d0c01387488063 0x10406f8031008a) (w 0x2b8c144858d00ce 0x1faa013c07b0b9e 0x5bc01340318102 0x242ac82ae804f)) (q (w 0x2d7401d867d0f26 0xd7c011810b0efa 0x102c2e780670082 0x1d1401e87910b1a) (w 0xac013807b061a 0x113c4678040804f 0x29641e1402b888e 0x11611e8a168083))) (q (q (w 0x18b41058549094d 0xcc57f40679276 0x3448e407b804e 0x1d1c00181fe80ff) (w 0x1f40178668810b 0x3261e085b88153 0xfba065c58b0ead 0xa3c1f440cd800e)) (q (w 0x3860058a2a81bf 0x20a078c1b50361 0x43407a4083862a 0x3de158818881eb) (w 0x22082c1e90011 0x138c004411d83da 0xd601a80088247 0x2201dc03b0011)))))) (q (q (q (q (q (w 0x51c00441298282 0x5160a280088283 0x2208fc11f0011 0x5540a940098286) (w 0x4960aa81248287 0x13d20a3c15509ed 0x69c092414d82aa 0xd520a7c4b90966)) (q (w 0x24e20a8c3df007a 0x76c0094153855a 0x5661eb882482ab 0x1b3a0aec0870d5d) (w 0xcec00941639426 0x9e42b4890882e7 0x16240a28227045a 0x21604287548307))) (q (q (w 0x8e411a83df0306 0x20402a418588be 0x140c5c6c10313 0x62a0c2c239030a) (w 0x26520c1c18308be 0x25e30280970002 0x2b5c423852711d9 0x5944ff80970726)) (q (w 0x25e109800b08be 0x25c0c5c39d0d9d 0x25e1b98aa70306 0x58e1ce81630d75) (w 0x25c0b187710109 0x25e0c2800507be 0x58e3be80030f19 0x1f2204bc097000a)))) (q (q (q (w 0x25c1ef8183851e 0x140e18162812f 0x58c22f818a82c7 0x74c1134097812e) (w 0x51424e80fb09aa 0x58e52c838481f7 0x111c2a0804f07e1 0x147c14088570b8a)) (q (w 0x260048226809f 0xfc40c2c0d301cd 0xb61be802c8317 0x1eda0c7c14502a9) (w 0x9c3da83df06aa 0x5e00b81bc8327 0xb820c9c1930f3d 0x107c44d41958472))) (q (q (w 0xbc20ccc10f0472 0x11c31c84c90646 0x10e42ed854710ea 0x226c086888f07b2) (w 0x8e40ca825704aa 0x23fc0168b22808f 0xf409f8742805b 0xf409f8744832b)) (q (w 0x1d5406186ce827f 0x4140d6419d8f92 0x1e1a082c11f0092 0x644345411f82da) (w 0x2a6054867a8343 0x4120d3c0171271 0x48c07d41058a2e 0x69c1cc886681f7))))) (q (q (q (q (w 0x228a0d4c2130aea 0x7340a141ab85d6 0xe2c17283108363 0x144c33189bc8367) (w 0x14e41c7819b0dee 0x1e720cdc53d1636 0xa40d8413f827e 0x6c601a8a1e8053)) (q (w 0x2a4a0daca2314a5 0x22e428f858b0116 0x114c36086c90d76 0xe641fd887d08aa) (w 0xa34473408b888e 0x111c04587551442 0x2e34412408b94a6 0x22e428f818702f6))) (q (q (w 0x115422986c10d92 0x17120dfca530732 0x104c13c851f0b36 0x21f405688e70f92) (w 0x121c2238415037e 0xf241fd839914a6 0x1aea045c16d0116 0x190c2de80fb159e)) (q (w 0xf3c1628a930d8e 0x1b0420e8a250626 0x114c1cc8587097e 0x26c0e841bf88aa) (w 0x6fc0568b4911ce 0x121c223841502da 0xfec19b839914a6 0x22c00585870792)))) (q (q (q (w 0x784162895e8117 0x61c58d8b8d1526 0x20ac354861b0a3e 0x26e1cc82b9083e) (w 0x238c494817b1469 0xd3c37b88250c12 0x3c42448b8d0842 0x4443ca895d0d42)) (q (w 0x294c24384530136 0xfec04dc16d0732 0x3c60a280b8815b 0x5b40df80b100a9) (w 0x111c20a8089109e 0xfec1cc8a53090e 0xec404580ad0792 0x22e5538477066e))) (q (q (w 0x20da056c07d00a9 0x6f43bd80db058e 0xf2c02a40b18626 0x161c529844707f2) (w 0x121c1fe809b0602 0x2b4553839914a6 0x22ba045c08b0022 0xd433f4111806a)) (q (w 0x2b434f80dd131a 0x2514549408b8116 0x220dfc51f030e 0x3c434d41c3851a) (w 0x107c1e786910162 0xe641898455090e 0x128c06a40b194a6 0x8d43bd81bd138e)))))))) (q (q (q (q (q (q (w 0x3c404681a705a2 0xc4c05886c10d42 0x11542fd86310136 0x121c5128a230896) (w 0x47c553839914a6 0x22e056808b0682 0x22c06e8111090d 0x24ec3bd408b815a)) (q (w 0xc1c206409b837a 0x162c004831e8163 0x38c00d80128013 0xd433d40d580fa) (w 0x222a0e2c6bb1022 0x167c0e585270526 0x2413c85c70b92 0x27fc20e8417038a))) (q (q (w 0x716005808b08f6 0x1274091851d1681 0x161c162889f1526 0x6c0df874d0626) (w 0x107420b882b0c12 0x72c29288408037 0x1d5431983850036 0xa34004401b816e)) (q (w 0x2a9c0e2801b037f 0x22c23d89ff08fe 0x6f40cb825a8037 0x26a0e2c6230ef6) (w 0x11ec32781cb04fe 0x9fc05785c88393 0x20aa0e7c09b039b 0x6c32781c50392)))) (q (q (q (w 0x11ec4ff8aa7016e 0x49c578401b8116 0x2d406a4127971a 0x1e0a00dc01b02da) (w 0x3b433f8269020a 0x9b43c68455036e 0xa34445899f0d7e 0x1e1c553800904f2)) (q (w 0x356005801b0116 0x41623d864f039d 0x6ba0e2c787016e 0x176a0d7c2790b82) (w 0x27c2f483d9002e 0x7cc11a8aa7003a 0x9c43c640178872 0x11f422a8017035e))) (q (q (w 0x120204fc1c507be 0x1d0c0e2809f0222 0x6e045801b01aa 0x3b404fc0350d01) (w 0x26004828d0d82 0x7343cb80b70135 0xc4a06ac47b0c9e 0x153410586470942)) (q (w 0x6a409e80710c12 0x8d42cf817b0a3e 0x298404d8a6103e6 0x6bc00e817f1106) (w 0x1e5c05b879d04e2 0x35451b847d046a 0x1df404580090e8a 0x48c4ef40098036))))) (q (q (q (q (w 0x271c3a6820d093a 0x15dc54983d70a3e 0xaf415f889f1446 0x2a3c3aa854b0a86) (w 0x1d0c34d888f07b2 0x6e2258453154e 0xf4c1db82490819 0x11ec23e801b088e)) (q (w 0x241ef82870116 0xedc02d80b080e3 0x3c414681c30cfe 0x1a7c35f80ef111e) (w 0x11f422a801b00e2 0xf7c143844708f6 0x28da00dc08b0012 0x6c202dc743011a))) (q (q (w 0x2400d805b037e 0x1aac082401b8116 0x22c004801b00ba 0x17615f806480b7) (w 0x11f41098575024d 0x5b42e0844b08a6 0x1a7c077809c80e3 0x9ec2e080710f0e)) (q (w 0x11f422a801704fe 0x22c004801b00b6 0xe6434f407187be 0x1c44ff80d70902) (w 0x6c02d82130aea 0x3bc04f401b8012 0x22c004801b0d42 0x6e15e83128013)))) (q (q (q (w 0x8b414580250285 0x12ca012c56911ea 0x105c203401b8036 0x167c50b82430896) (w 0xb1c14b86f70ff6 0x125c2908313057e 0x12245c6850b0036 0x2a9c0d5851f02d6)) (q (w 0x22b200dc399093e 0xaf416d8881020e 0x9402dc577029e 0x6c3a680258b16) (w 0xf7c14380090472 0x1634004814d0aee 0x2614457853c80e3 0x1c401287428117))) (q (q (w 0x1634004814d0472 0x1c612f868e804b 0x17543c6858b052a 0x8e423b80250eaa) (w 0x96005858d0012 0x1d343a5889f04e9 0x115414686c6813f 0x18b2058c06f053e)) (q (w 0x9c40584045808a 0x147c5a28b1b03ae 0x2c40bb87b88163 0x1f245a287c08163) (w 0x2ce459240b18162 0x147c1fb82671252 0x27c05887850f06 0x2411c8aa7004a)))))) (q (q (q (q (w 0x6a012c3df050e 0x224080401b8aee 0x56200dc1ab0036 0x150c1dd8255057e) (w 0x223c17083d9016a 0x1aa4044c41f0ea2 0x8e455383990036 0x131a00dc58d029a)) (q (w 0x11c28f8547026a 0x1a7c06e8785111e 0x94553849f0036 0x6e00483df050e) (w 0x6ac5a281330d4d 0x1aa40cc87b8813f 0x1a7c0cc87828163 0x9400d80b1013e))) (q (q (w 0x6e1ef82870012 0x17e2012c97f0911 0x1494412809f83ba 0x105420b841d004a) (w 0x11540db848102ea 0x22ca012c3990472 0x1d62058c1f10196 0x42441280cb8366)) (q (w 0x98c0a580b1040e 0x94c10c8417083a 0x6dc012848102ea 0xf7c143823908aa) (w 0x362012c00b0732 0x121c24084050896 0x16a058c399016a 0x8b422383f9099e)))) (q (q (q (w 0x40c2b18565095e 0x2c420a8271108e 0xf7c1438aa7004a 0x15dc05480b70b0e) (w 0x2411c839900ea 0x96005801b093a 0x8e41cc807500e1 0x942ea87550016)) (q (w 0x9600484770b1a 0x41c293862d040d 0x9e40d688b30b92 0x63428b81eb0092) (w 0x19fc138884700a2 0x8e422a81b71022 0x1802024c00b016e 0xa340e38227130a))) (w 0x8e402486bf04e2 0x1d0c3c680090016 0x6c1ef8287004a 0x4b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139102516093015),(2,8120885333),(3,712789),(4,64987585124560023427915816),(5,163),(6,66526896447535),(7,968374537145335967),(8,14631420108),(9,1196166),(10,16980386007),(11,299609297974135983731527557150),(12,14610744602581732540482),(13,4665486587137224593219791429746741),(14,4464391319804625461255),(15,14647106643980540108804),(17,52),(18,38053512622355030711817221807245017141),(19,249),(20,126455045546025),(21,959367333997715551),(22,8486470657789723467923),(24,117111478730806),(26,1187880),(28,100612226949207),(29,1646632),(30,16980385847),(31,1139547060267057206),(32,1035946126091026615),(33,9335092899337248251959),(34,4058761111314794643484),(35,90552633032895921610238892869950751911388113319206918),(39,118204412649503),(40,1040435980145189009),(41,1139536064345677911),(42,1196072),(46,1182056566781074917685370278238697729460371486),(47,9224385467181551575197),(48,9150125539249365631007),(50,144294014499642934287875593490955531288606),(51,262473815956209904226111176732),(52,56628070424613),(53,109408185655369),(55,12281765982),(57,17614197995914661580137761797780652076),(59,16913178696),(60,2150168177011292778917105923964932),(61,13490167928),(63,67078330253359),(65,4787225613019065034864830427971724),(66,117659958976566),(68,17614238548355677416435408875318222877),(69,7379346208309811675177),(70,7822239228153448603702),(72,36573585135071333026537501),(73,1126003273486491802),(75,900806795013578805),(76,963886880704634934),(77,36573917014325177474203676),(78,33249371109465787843543056),(79,30789882716201),(80,1139528367697166352),(81,9683563503008383506481303096422649240713706119172),(82,36874525164759746403885085),(83,16846086342),(86,1286184),(87,544996581498593327),(89,1008927826794635420),(90,53332488609865),(92,12282282143),(93,56631425884201),(94,138553096519884),(97,463901001746030623),(98,139103322161238),(99,67077122310191),(100,626471413061293559543624073380),(101,17613873435268019023489616462645395460),(102,8121049175),(103,7379409283993362464840),(105,126457260597391),(107,2454434034650100118298766803902493),(109,55531042127945),(110,7822320292946741272648),(111,1139537163924963430),(112,15503966423),(113,3911124121526622298118),(116,117658281451606),(120,127005875232808),(121,4464472384048028049449),(122,2150150837085366486082543937691666),(123,32040002613043131822039084),(124,2066283061725517570055),(125,1108012517295579176),(126,1013427578130604118),(127,860244157368016937),(129,9335178527112722612397),(130,299613529620369029503843049500),(133,56631359103049),(137,60479448145951),(140,10773348923201055662084),(141,2474706541639984282934696663859250),(142,11879456808),(143,13422649441),(144,9335097462319832735945),(145,128108608659496),(146,94569073385513),(148,100617059360808),(150,2150098843603716459575852614696964),(152,148380726114667955120609724848963498377246),(155,463901551636135983),(156,1105960),(157,10846928735012546469894),(159,15101231188),(160,127004801294376),(161,1035923583015108649),(162,127005875298344),(163,1117020815994978345),(164,102266259734690),(168,1139477232621379639),(169,15052980062794107396144),(170,118209782268038),(174,136353737015324),(177,14429905053),(178,6308716575),(179,3726665677542347014175),(180,1139536064412590180),(182,7181443145),(183,1745097),(185,12752183442),(186,6308888623),(187,454910296507981865),(188,9298276029015256432816),(189,7382458423),(191,544969643463712790),(192,60479649800214),(193,126458199482470),(194,8486502182988188991647),(195,6912868399),(196,1744936),(197,8486502191234593308831),(199,1040449723704590376),(201,15034138720),(202,139103322046536),(204,36573732722541318520512541),(205,2231312673729128237146325234614276),(206,9298194941130070990889),(207,9003042556542897758381),(208,5369208877),(210,127008023134343),(211,4464548955137432264709),(218,122407650382615780560224288),(219,6510043167),(220,252231819058339855),(221,123314492370835432303968322),(222,66524144902180),(224,33247747687899261145759758),(227,8523242539399945379985),(229,6510207038),(237,118209782268051),(241,118209782366367),(247,2231327530823025293630213061984300),(251,6912983110),(258,116558702633013),(273,1745030),(275,12752183462),(276,1107989974220161063),(279,74962403858579429693661201),(285,2150175606465544527030389649719324),(287,274752016621166630),(290,454914145604149284),(291,103915527094429),(294,15503909077),(296,3468379729814993813526),(305,382838957433856005),(314,463926291520200745),(322,32038858770779428822024222),(323,7181353014),(328,860288145685758111),(330,74357387060061144063746065),(332,53332153065504),(337,8523427206779434082451),(341,135254628819103),(342,15052980062794107363376),(347,16913187028),(352,454914145067278348),(359,11953940561512800755716),(365,116561924391109),(368,414377898989256757),(369,139103053660317),(372,139103053717710),(375,2150098843603716500108249126813702),(378,12027736550504854511622),(379,118211393167519),(380,1116992766971650089),(383,8560329705973458854023),(391,15503909065),(398,76473782525628771802038429),(399,135252682399878),(400,76473634987712128990503090),(402,135255031505111),(403,69219231389185426411004063),(408,14430052535),(409,30789882748973),(414,30240126918697),(424,135254359400531),(426,1139533865389334624),(430,1071984270166646950),(439,1139528367697264668),(441,5839118409),(443,40878466961410816648955313014438158342),(444,1139547059529613432),(445,1044962120431427623),(447,1745041),(450,1286278),(457,980480550969006219568494362665),(461,73752924596189917716562126),(466,1035944474809450580),(481,8486470664937690030214),(493,121502545199177),(497,32989040255017),(498,60480052248614),(499,1139528367697281054),(504,14899929286),(507,6913040429),(511,1013431975708008605),(514,50583239761993),(518,999917328870719671),(520,14161526967),(531,495452588758982663),(540,6174711827),(558,495452588557656105),(580,60480388079689),(594,55530907869257),(599,16845824094),(606,1182075619436198885535255141489211091575685124),(614,51682885427219),(619,1071984270166769830),(698,1491011),(712,56631157514281),(722,7248150575),(733,8560329682331609342039),(750,1787965337157812228),(754,1842008532686258180),(765,3252517),(772,3350823),(775,1783483730447679532),(778,1842030525603495980),(790,3910984495092619116572),(794,3318085),(802,14610298737421724516418),(807,6308716599),(869,544965795038699525),(878,139100905914530),(891,32946918338680239438708780),(903,486444288851746857),(936,252230719211118621),(942,2150098844208216303406460382289926),(944,1117012568181407864),(949,9335097462319832506541),(953,32989107380277),(955,69823399128548118870745222),(957,66524480462901),(990,102266460979345),(998,855787295776981137),(1000,10537189460),(1004,136352931708944),(1014,123709488226505),(1020,454894352381419561),(1021,32039670540121858879045636),(1025,544991083940454441),(1029,60479448473622),(1032,6509813777),(1040,139104663568468),(1042,262470492037476332793191841836),(1045,123314344747336099095494722),(1047,968384434159239314),(1048,135252212596799),(1053,98417364107317),(1055,32946955232168386186657838),(1057,136349240836216),(1059,127005875339426),(1060,123709488152735),(1064,104464276152462),(1066,1819512527466643500),(1086,1139531116677685405),(1087,60477233561645),(1089,279253966913970214),(1092,3726494533608741871654),(1095,53332018872349),(1098,53332488560672),(1101,414377898720796708),(1105,6510157894),(1113,6308741171),(1120,927845989125062799),(1124,53332622417937),(1125,122056462196878),(1141,262470492295739760873476079622),(1144,8188125278),(1146,15235268791),(1150,135254360244371),(1151,118210789040275),(1160,463922444504735799),(1172,60480052568102),(1180,6510157892),(1189,1108003719927611487),(1199,4899504145),(1213,7248601136),(1214,122058073039007),(1217,12752224305),(1222,53332488200209),(1227,127005875339423),(1229,954849988058800183),(1231,6510305342),(1232,15053020599039849799746),(1237,3910993503941141241884),(1240,1116994974048518160),(1251,14905446626656480772125),(1256,9150589481488032718968),(1269,118211393142943),(1273,436891499951816733),(1283,67076719501344),(1284,117658348167263),(1288,14430027871),(1290,14429184071),(1294,9150553446643297149048),(1297,14942340134597927993410),(1301,127008492937378),(1307,53332622934089),(1319,53332153073696),(1324,14429905031),(1328,5369094183),(1332,76473782561661418051346605),(1336,53331213148189),(1352,6376087637),(1353,33249149793584996378312770),(1354,1040455223410442399),(1356,53332622434321),(1359,53332488216605),(1363,67),(1366,968378385771675814),(1370,135254360342735),(1378,626471412913719610253556383908),(1396,6912983078),(1405,436900845800644625),(1407,136349979033720),(1418,436900846605951005),(1421,60479649685552),(1425,122060220588179),(1426,454894352247177257),(1433,999908531435200647),(1434,53332488675401),(1436,2150190453584401461496005454520324),(1442,3800484189480675614761),(1443,463904850171043881),(1456,463926290647785513),(1467,3726512549656854413353),(1478,7382630445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20aa024c1770e95 0x18b430a82630196 0x11540db848102ea 0x5dc363405b8732) (w 0x71c0bb868680e3 0x57a038c00b00e2 0x228c58d82df06f6 0x16c038407583be)) (q (w 0x2c05b8847031a 0x15942ab8a6880e3 0x9c403840a9853e 0x2a9c1ef82870092) (w 0x1634012814700ea 0x12600482390036 0x2402481770f81 0x4ac1ae4049804a))) (q (q (w 0x77c04588890a3a 0x11540b3406380c6 0x71c02886bf04f2 0x2c08780630cfe) (w 0x1d0c3c1878d04e2 0x163401281470092 0x6c0048239154e 0x12612981c6804b)) (q (w 0x1a42031c3990111 0x1ac402d826f038e 0x18c423800b031a 0xa5402dc66f0016) (w 0x94031869b0b0e 0x2a9c1ef82870036 0x16a038c0090472 0x1a6c038814700ea)))) (q (q (q (w 0x8e4553858d00c6 0x6c1ef82870012 0x12433f405b804a 0x1d0c4c680cf05c2) (w 0x9402d869f01ba 0x2c00482390036 0x9608782448037 0x2c6c29f836d0ded)) (q (w 0x68411f81571146 0x3cc3bd81bd0136 0x26a024c2390732 0x1fec08d405b836e) (w 0x281c5a3801d00c7 0x26c082859f04f6 0x107420b86cb03e6 0x2dc038c239067a))) (q (q (w 0x24553811f1006 0xafc02440758036 0x120401283d91522 0x2dc08f80258732) (w 0x6c0048075154e 0x1c640180708093 0x1d655380b70f0e 0x1e1c13d833d0135)) (q (w 0x55c1564089816e 0x72c2f281bd07b2 0x22400e8883133e 0x2a9c36580750872) (w 0x2400d80490472 0x107c35580708093 0x124004801b154e 0x1d654f805a80e3))))) (q (q (q (q (w 0x1d44447805d07b1 0x1d401280b50472 0xf7c038816d067a 0x96004801b154e) (w 0x288c09883430a6d 0xf6400b84530b82 0x1dcc06b8a9f138e 0x1a7c06e833d0ea2)) (q (w 0x6c02480250f0e 0x2411c8aa707be 0x1a0402883a48037 0x2c6a012c4551532) (w 0x82a024c52703b2 0x56a02ec2091356 0xa1409581dd0212 0x1740f881f5001e))) (q (q (w 0x1e5c13c80250d82 0x6c3be80490e8a 0x8ea007c0090472 0x9c4007899f0396) (w 0x1df405b8797154e 0x3e00d879d0036 0xa440a482010455 0x11bc19340258016)) (q (w 0xc942ac805e8093 0x2ccc206405f8792 0xfe01e803e80e3 0x1e6a03ac4611049) (w 0xd434640898312 0x2c609c8afe8117 0x1ed4044841f0d5e 0x287407f81848113)))) (q (q (q (w 0x29643a987c70092 0x1b3205ac2d902de 0x2c943df80b50186 0x29643a982f903e6) (w 0x20412680130f8e 0x1e6c41083c507ba 0x17205ac7d3082a 0x2d1c13f81f30f96)) (q (w 0x1d4c17c80b5083e 0x2d420f86af02c6 0x69202ec7b50112 0x14542dc8aff0ac6) (w 0x1743e38a2b13a2 0x107c3578271082a 0x15dc3da8089016a 0x1a3202ec00b0fa6))) (q (q (w 0x1abc57f8811005e 0x2d402e86cd083e 0x1efa017c7b50112 0x1ec3c5405d82ee) (w 0x107c357802f00ba 0xbe3da8089016a 0xbc03dc0150fa5 0x2260058a94805f)) (q (w 0x702017c027005d 0x2d613f81b914c2 0x10342b580291559 0x1c43bb402981a6) (w 0x17c3b0407181ce 0x2c123405f8fda 0x33e00586dc8197 0x1f3206ac00b0f79)))))) (q (q (q (q (q (w 0x2c42340d98016 0x3b600581c681bb 0x20a079c00b0639 0x2c41740838016) (w 0x2254077808a8017 0x1e2c3da86af005e 0x3fe28f8b1a8117 0x2ad415582e90735)) (q (w 0x1241ee4101878a 0xf144f583f105d2 0x1241f681848093 0x161c3e38b4704f2) (w 0x1263cd88210202 0xfcc23982a30025 0x161c1e281a5156a 0x1b3406187c7020b))) (q (q (w 0xf0a024c79b0092 0x162c52c8101020a 0x1e6c41080490ea6 0x2d8412687c68093) (w 0x9341e141018f7e 0x124080875314b2 0x101441240498f36 0x112c229825504ae)) (q (w 0xe641f184810203 0x1dd43e5802f067a 0xd644e841058f16 0x14414f8071033e) (w 0x3740a5826f0206 0x159414688f50aee 0xa4073405183c6 0xa422384808053)))) (q (q (q (w 0x104411380510053 0x1d4c03086cd051a 0x1e2c1cc802f020a 0x1e2c3da804900ba) (w 0x1263e986af0116 0x285422e40518076 0x1a340ef853c80bb 0x1f62038c51f006e)) (q (w 0x1443e38071073e 0x2c92028c7b50092 0x142038c1f30466 0x12603d8049061e) (w 0x1460f888311165 0x3fa045c0b10091 0x9c406c40b183be 0x3fc065817881ff))) (q (q (w 0x2c434689b100b2 0x111c07380e50156 0x1d4c5a3848104f2 0x1ed40248399005e) (w 0x164146802880b3 0x22c3c58399005e 0x1e6a014c7b50f8e 0x30c03087530082)) (q (w 0x1f1c04580290d9a 0x1f400540298f16 0x1d4c04585911422 0x1f1c014804902c6) (w 0x25404785dc8017 0x1b34234818a8053 0x1d4c5a382790502 0x22c024800b02c6))))) (q (q (q (q (w 0xffc02f40418f8e 0x30c3a9405988d2 0x1b343e3808b02c6 0x124005804100b2) (w 0x10604380488017 0xbc240835107a5 0x1e6c1cc800b0b0e 0x1ec3da878b0082)) (q (w 0xbc187800a805f 0x293c3d4400b804e 0xbe3c583990016 0x572020c0f10ea5) (w 0x4a024c6cd01d6 0x48c26b80810282 0x16428e818080b3 0x42c3e387d306f2))) (q (q (w 0x1e202cc00b0f52 0x149c1068115022e 0x1efc0f9880b0c9e 0xb7c22787cb00b2) (w 0xfac3c5800b0f52 0x10400587a9089e 0x2c3d4810b0f8e 0x1f4c1bc80490f16)) (q (w 0x4b2020c02f0016 0x43412884cd0c9e 0x8cc107844f0212 0x1dd43e5800b0f52) (w 0x3bc35740418082 0xa7c0d189b101e6 0x8ac0be826f0aca 0x1f1c2c480dd0296)))) (q (q (q (w 0x1d4c14682270216 0x1f4c1bc87a90082 0x124017878b0016 0x2c3e98379005e) (w 0x2c3e9837902de 0x2c0b78378805f 0x20442140418fa6 0x232434640498066)) (q (w 0x2c3d4844f006a 0x1f4c1bc80870d5e 0x43410740598016 0x108420c8645003e) (w 0x21c1bc401f8466 0x7a02fc00b0fa6 0x1dd402f86af06e6 0x2c3d4802f0f96))) (q (q (w 0x113c51b878b00b2 0x7e00587a90f16 0x9bc01584af0205 0xa34054822a805f) (w 0x16606e826f0b12 0x1ea457d80530d19 0x1b3400583790f16 0xde4015802f00b2)) (q (w 0x1ea408587c701ba 0x1e2c1ed878b0016 0x1d4c00583790056 0x7e02087d3003e) (w 0xe6422780c10909 0x1c3cd801f02ba 0x2cd43c5800b0f52 0x12400587a90f16))))))) (q (q (q (q (q (q (w 0x2e00587d306f2 0x2c3da803f0fa5 0x230442881728017 0x9c005401f851a) (w 0x1bdc0ec85a48017 0xae59c8b76804f 0x288a017c9f30369 0x30405f8a370582)) (q (w 0x2bc05a402f805e 0xfe005823503e6 0x84c2ba802f138d 0x111c1dd80f6805f) (w 0x1260c8887e8083 0x82c08c802f00cd 0x2c0d3823503e6 0x1a8a017c60f0bf6))) (q (q (w 0x1f3a029c6b10006 0x209201ec287007a 0x1a41074027804e 0x3143d5405f8666) (w 0x126024805e80c3 0x17e17581350995 0x122033c0450eb9 0x243c740498a3e)) (q (w 0x1e52034c00b0f22 0x1d1203cc00b0036 0x65c0de407b8036 0x44a03ec00b0ef6) (w 0x954104408b88aa 0x1843cf409583ea 0x2be09f87908153 0x2c6005801b0ef9)))) (q (q (q (w 0x7640c383950335 0x1df205ac51f008a 0x1e9205fc77f000e 0x6543c040c1819a) (w 0x32e01e87b0818b 0x2a40028003027d 0xc8c16740cd86aa 0x2154142863503de)) (q (w 0x4bc00683e481cb 0x124033400d8a56 0x1742c840678a3e 0xae022802a80bb) (w 0x63a022c0150ea9 0x1ac09f40ef94b2 0x1f0402a818911fa 0xec2c380150f1a))) (q (q (w 0x543e4406b8152 0x1ae054806b01e3 0xeec07b807f00e5 0x25406d8543094a) (w 0xb140058aa700fa 0xd44af868480e7 0xec3c082c5006b 0x1ac3d681890f22)) (q (w 0x741bb888280d7 0x1dcc140825504ae 0x2b404486b10d9e 0x11411a803d002a) (w 0x48c2c380ef093a 0x3c400580a900d6 0x41c562403d8152 0x1edc2bb800b037a))))) (q (q (q (q (w 0x127407d8749049a 0x1ebc09185870076 0xf6035803d0326 0xf40028189015d) (w 0x21c029406b8016 0x1dcc20f810080a7 0x2c11a8aa701ae 0x36c056836e81b7)) (q (w 0x10c0348399007e 0x11dc15b80bf0182 0x2c0c484bf00d6 0xec004403f8076) (w 0x12fc035803f0087 0x25a01fc00b0312 0x2c3a281450172 0x2c002803f0312))) (q (q (w 0x29c435140698076 0xec361877f015a 0x1a43a381450172 0x10c01f84bf00d6) (w 0x2c25f806b0312 0x5442278910807f 0xadc0c180bf010a 0xec01f81890016)) (q (w 0x1c01c80ae8087 0xfc0c480430306 0x2e3401740078016 0x147c1cc877302f6) (w 0x7cc09b80a90f4a 0x1dfc11a803f0f46 0xbe01d800b000e 0x47429e839f0141)))) (q (q (q (w 0x33c28f829f03ae 0x1e8c05c828d0252 0xbc04282b70152 0x2c0c48007007e) (w 0x4ec30489a08073 0x22c04e859d0042 0x2a6447881f715d2 0x1b0c50481b70a3e)) (q (w 0x1e8c3d28aa70072 0xbc00380a9007e 0xec0c48008800f 0x1ac2004c00b000e) (w 0xf2017c6a5002a 0xe600383df009e 0x11a406988cb00a9 0xfc3db86cf1092))) (q (q (w 0x109c25e4043800e 0x147c039806d058e 0x543d88013006a 0x95c1058043018a) (w 0x2bc102877304aa 0x2b401780390312 0xf7c01e81f3154e 0xec0058007046a)) (q (w 0x1143a4402f8012 0x26003802f0012 0x296402a802d02a9 0x1c004803f0076) (w 0x167c12a80a4800f 0x87c0de808f05de 0x2a9c0f9828101f2 0x2600580070472)))))) (q (q (q (q (q (w 0x1ebc3a480c30d89 0x24354402d800e 0x147c02e8006805f 0x2a9c58a8066806b) (w 0x147c04580070472 0x115457481f70042 0x88c3a240218016 0xd43a786bb0042)) (q (w 0x241c286a88073 0xe4364874d0f86 0xce187802d0066 0xcc00a819d000d) (w 0x20a019c331061e 0x29c0928121009a 0xb542dc80c90ac2 0x21f417180110a2a))) (q (q (w 0xcc17b800704e2 0x17040dd40398aee 0x112c00b86150262 0x107c03e809508a6) (w 0xcf455386a901ae 0x2c3e180070472 0xe403887b88077 0x1e5401d87c9000e)) (q (w 0xf7c01a87af02de 0x39201dc03301a2 0x150c2a38001018e 0x11c024809507b2) (w 0xe434d808d111e 0x3441ef8aa7093e 0xc2428f874f0066 0x1c11c80310e8a)))) (q (q (q (w 0x2ec01540018016 0xfdc16681991252 0x43a582750932 0x2a9c3aa80310e8a) (w 0x1d3c00580070472 0xec3a687490a3e 0xd40224001861e 0x5442482fb0f92)) (q (w 0x7a000c0330002 0xcc17b8001006e 0x6c4cd8b468003 0x4003800b00f2) (w 0xd401786c8803f 0xb400f811f010e 0x1c000819d002a 0x55c30a8152803f))) (q (q (w 0x267c0de807d012a 0x8e419e81cb1106 0x242015c00b000e 0xac13c818b088e) (w 0x1ebc03c80870d52 0x1e143e187c9002a 0x2c000801f006a 0x403d800a803f)) (q (w 0x77c1bf867a805b 0x1d24016851f1636 0x43a18007008a 0x93400fc01f0e9a) (w 0x26004805a805f 0xc60058007067a 0x26a019c30113d5 0x38422380358c9e))))) (q (q (q (q (w 0x1e5c0038037867a 0x4005801b003e 0x2440054039805e 0x2a4c41f84888077) (w 0xec229844b0b82 0xe6401c802b04f6 0xaac01980110682 0x2c400f8587154e)) (q (w 0xc43608007067a 0x2c000801b0f2e 0x149400c4031805e 0x171c2e480bd0b3a) (w 0x384553844708ce 0xa040bf8029064a 0x161c55387b70d9e 0x1c01886cb003e))) (q (q (w 0x14941c940198016 0x193c2e385c90b3a 0x23aa01cc007154e 0xe4230845905ea) (w 0x23c01485e50c7e 0x1b1414080f902fe 0x2a9c00c8015018a 0x7c25f82390002)) (q (w 0x2bc36583df03e6 0x2c003802f0062 0x661ef80310196 0xc400f80890f6d) (w 0x32c01b40298032 0xc400583df000e 0x1040704037803e 0x41c25d82bd07aa)))) (q (q (q (w 0x6f424e85770a2a 0x1cc3b987ad04ae 0xcc0088341006e 0x2bc00f85870556) (w 0x1c11c80cb005e 0x5400c800b07be 0xc40008029018a 0x1d24126802c8033)) (q (w 0x6600c801f008a 0x1a8200fca590445 0x11545388a37001e 0x7c058801b0d82) (w 0x6410980010016 0x2a9c05b8066801f 0xf7c00c8213050e 0x6e00580070472))) (q (q (w 0x2540718423004d 0x17c00d86a50092 0x147c5a2846108b2 0x2a9c3d7806f001a) (w 0x8e400c8213050e 0x2bc0008781000e 0x62006c3df0016 0x20ec190401b82c6)) (q (w 0x8e416d80110976 0x15dc000800b000e 0x106c03f80748023 0x82c44d854500a2) (w 0xd0402581ad020e 0x8e404a818d154e 0x12ba014c00b000e 0x2cc2dc85631296)))))))) (q (q (q (q (q (q (w 0x7ac01480110602 0x15dc14a85170d0a 0x1a940bb87ad093a 0x3406e826f0036) (w 0x1edc362801f015e 0xa1c2c580010f02 0xf7c00780190426 0x3600580070472)) (q (w 0xc442e4853302bd 0xb7c223812b04f2 0x23fc59181db063e 0x5452c878d0026) (w 0x2c0038239001a 0x600c858b0002 0xa340f1820302e5 0x1b3a000c0190002))) (q (q (w 0x400586c30006 0x133407a81bc8007 0x4060844f0c9e 0x36003833d0016) (w 0x3e005800100a5 0x20fc013834d1271 0x112c2e08489171a 0xac01d827b08a6)) (q (w 0x5bc3bf8399001e 0x1c553833d001a 0x21400580010182 0x28a007c00b0002) (w 0x1dc084810d06e6 0x30455387f9037a 0x8e400080a9019a 0x214007800b000e)))) (q (q (q (w 0x64a007c00b0002 0x26419e87a50012 0x2c0038001001e 0xcf43d280348013) (w 0x400580070132 0x1e9404d4011801e 0x40078099067a 0x18a009c00b000e)) (q (w 0x2d400e8017083a 0x4c0b8827b0b3e 0x1e940f98239154e 0x1c04c878f0d96) (w 0x4422584530012 0x40c9800b001e 0x3c00080990ef6 0x170429b40118016))) (q (q (w 0x5c09880650686 0x107c229825707b2 0x2a9c06b8773111e 0x64c04c80070472) (w 0x2c007878f0f4a 0x1c400480110002 0x1c000800f0132 0x2640c9800d0016)) (q (w 0x260058001001e 0x2c000800f01fa 0x34002813e801b 0x26005800f0012) (w 0x15142e1853102c1 0x2c11c8b250e1e 0x3622a8007021e 0xc146808102e5))))) (q (q (q (q (w 0x3b40a1400d801a 0x25f407380cf00ae 0x3e05c828d000e 0x1bc20a80590305) (w 0xc0078447146e 0x1dfc1178a710d06 0x1eac2bc858d02de 0x400580070472)) (q (w 0x3400440038012 0x21c351800302d2 0x40c987ab0016 0x403080010f1e) (w 0x265c270876a8007 0xa3406f829f11ea 0x14f41f3877f0a3e 0xe7c0ef8811045e))) (q (q (w 0x64c00382390b1a 0xdbc13880090016 0x1eac2bb8003079a 0x4074400d8002) (w 0xf341b7800d0142 0x3600087ab0006 0x22241f3812b0171 0x1c11c81df1022)) (q (w 0x2400580010326 0x22241008228801f 0x162414f81d701aa 0x840b380df04f2) (w 0x2c11c8aa708aa 0x43c00483cd0002 0x2ac0494011800e 0xf9c14680d90b46)))) (q (q (q (w 0x5a400780a10022 0x2c1b78271001a 0xf343d587a50012 0x3600081930006) (w 0x374285897b0305 0x23d40eb819f0976 0xf9c083828d053e 0x226c2bb8253057a)) (q (w 0x5a417083d9153e 0x64c0068199083e 0xc1e687ab0012 0x2c00382390002) (w 0x2c00183cd01fa 0xa340b940038002 0x240b78081012e 0x1f42006c00b0006))) (q (q (w 0x37c270849d05fe 0x1e74057844f00de 0x340048003000a 0x9a007c00b0002) (w 0x10640758299013e 0x3c1b78a9f0842 0x1e743cb8aa702ca 0x1c11c80af089e)) (q (w 0x40068003000a 0xa7a007c49f0016 0xf9c14680250ed6 0x16ec0a580cf001e) (w 0x37c24e858909c2 0x24057844f00de 0xc002800d0f3a 0x162007c0010016)))))) (q (q (q (w 0x2fc04b8b35082a 0x2bc227806f01be 0x14006879d0012 0x46000800b0006) (w 0x52c44480cf1305 0x1bc06f82270256 0x1c11c80af089e 0x4400787930012)) (q (w 0x3400180050f3a 0x1b02000c00b0002 0x413c828d02ce 0x440078793021e) (w 0x2455380af089e 0x340018005000e 0x230016 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h44 h52 h56 h58 h59 h62 h63 h64 h75 h76 h80 h92 h96 h108 h120 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u74 := (R (R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92) u108 108)
  have u68 := (R (R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92) u108 108)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1274 121),(R u37 Z2287 37),Z3498⟩,⟨(R u76 (R u74 Z489 74) 76),(R u63 Z1572 63),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3907⟩,⟨(R u85 (R u65 Z868 65) 85),Z1808,(R u37 (R u21 Z2720 21) 37),Z4011⟩,⟨(R u85 Z1065 85),(R u101 Z1997 101),(R u121 Z3027 121),Z4105⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1365 u59 59) u155 155),Z2344,Z3602⟩,⟨Z618,(R u96 (R Z1654 u92 92) 96),Z2551,Z3950⟩,⟨Z924,(R Z1865 u108 108),(R u56 Z2812 56),Z4031⟩,⟨(R u85 Z1104 85),Z2033,(R u121 Z3137 121),Z4125⟩⟩,⟨⟨Z261,(R u21 Z1458 21),Z2375,Z3661⟩,⟨Z687,Z1724,Z2610,Z3970⟩,⟨Z967,Z1905,(R u57 Z2923 57),Z4052⟩,⟨(R Z1154 u151 151),(R u57 Z2080 57),(R u63 Z3231 63),(R Z4146 u62 62)⟩⟩,⟨⟨(R Z352 u69 69),(R u96 Z1530 96),(R u63 Z2402 63),Z3811⟩,⟨(R (R Z771 u75 75) u80 80),Z1770,Z2676,Z3992⟩,⟨(R (R (R Z1015 u4 4) u52 52) u148 148),Z1957,(R u121 Z2939 121),Z4084⟩,⟨(R Z1203 u32 32),Z2183,Z3323,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1311 u10 10) u58 58) u154 154),(R u101 Z2304 101),Z3506⟩,⟨(R u76 (R u74 Z501 74) 76),(R u96 Z1582 96),Z2463,Z3911⟩,⟨Z894,Z1818,(R u101 (R u85 Z2746 85) 101),Z4017⟩,⟨(R u85 Z1073 85),Z2016,(R u121 Z3040 121),Z4109⟩⟩,⟨⟨(R u65 Z126 65),(R Z1389 u92 92),Z2356,Z3610⟩,⟨(R Z644 u5 5),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3954⟩,⟨(R Z934 u66 66),(R u37 Z1885 37),(R u63 Z2823 63),Z4037⟩,⟨(R u85 Z1110 85),Z2048,Z3197,Z4130⟩⟩,⟨⟨Z287,(R Z1470 u157 157),Z2383,Z3668⟩,⟨(R (R Z697 u10 10) u142 142),Z1728,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3974⟩,⟨Z979,(R u37 Z1909 37),(R u57 Z2927 57),Z4056⟩,⟨(R u85 Z1159 85),(R u121 Z2102 121),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R Z4152 u62 62)⟩⟩,⟨⟨(R u68 Z386 68),(R u96 Z1538 96),Z2415,Z3854⟩,⟨Z779,Z1774,Z2683,Z3996⟩,⟨(R u68 Z1027 68),(R u37 Z1961 37),(R u121 Z2943 121),Z4088⟩,⟨Z1220,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3424,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1336 u92 92),(R u101 Z2320 101),Z3522⟩,⟨Z525,Z1591,(R Z2485 u80 80),Z3940⟩,⟨Z899,(R (R (R (R Z1843 u4 4) u44 44) u52 52) u164 164),(R u56 Z2769 56),Z4022⟩,⟨(R u21 Z1078 21),Z2022,(R Z3100 u92 92),Z4115⟩⟩,⟨⟨(R u76 (R u68 Z175 68) 76),(R Z1393 u75 75),Z2365,Z3635⟩,⟨Z657,(R u37 (R u1 Z1677 1) 37),Z2586,(R Z3959 u62 62)⟩,⟨Z944,(R u101 Z1891 101),(R u56 Z2863 56),Z4041⟩,⟨(R u21 Z1130 21),(R Z2058 u120 120),Z3205,Z4135⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1496,Z2389,Z3742⟩,⟨Z724,Z1737,Z2639,Z3981⟩,⟨Z983,(R Z1931 u166 166),(R u121 Z2931 121),Z4060⟩,⟨(R u85 Z1169 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u96 Z3306 96),(R Z4159 u62 62)⟩⟩,⟨⟨(R u1 Z421 1),(R u96 Z1542 96),(R Z2429 u127 127),Z3897⟩,⟨(R (R Z798 u12 12) u32 32),Z1787,Z2693,Z4000⟩,⟨(R u21 Z1046 21),(R u37 Z1972 37),(R u121 Z2974 121),Z4093⟩,⟨Z1235,(R (R Z2218 u75 75) u108 108),Z3446,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R Z61 u4 4) u10 10) u130 130),Z1355,Z2333,Z3546⟩,⟨Z531,(R u96 Z1636 96),(R u57 Z2490 57),Z3944⟩,⟨Z906,(R u68 Z1851 68),Z2799,Z4026⟩,⟨(R u21 Z1083 21),(R u56 Z2028 56),(R (R Z3104 u92 92) u108 108),Z4119⟩⟩,⟨⟨(R u68 Z186 68),Z1409,Z2370,Z3644⟩,⟨Z679,(R u101 (R u65 Z1703 65) 101),Z2591,Z3964⟩,⟨Z956,(R u101 Z1896 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4045⟩,⟨(R u21 Z1141 21),(R u57 Z2067 57),Z3209,Z4141⟩⟩,⟨⟨Z334,(R (R Z1522 u32 32) u62 62),(R u63 Z2398 63),Z3767⟩,⟨(R Z748 u143 143),Z1755,Z2644,Z3985⟩,⟨Z994,(R u101 Z1936 101),(R u121 Z2935 121),Z4080⟩,⟨(R u56 Z1189 56),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3318,(R u56 Z1189 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z1553,Z2437,Z3901⟩,⟨(R u21 (R u1 Z842 1) 21),Z1797,Z2700,Z4004⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R u121 Z2978 121),(R Z4099 u62 62)⟩,⟨(R u57 Z1251 57),(R Z2222 u75 75),Z3488,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1277 121),(R u37 Z2290 37),Z3500⟩,⟨(R u74 Z491 74),(R u63 Z1573 63),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3908⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,(R u101 (R u85 Z2736 85) 101),Z4012⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),(R u121 Z3028 121),Z4106⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z1367 u59 59) u155 155),Z2347,Z3604⟩,⟨Z619,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2560,Z3951⟩,⟨Z927,(R u37 Z1873 37),(R u56 Z2813 56),(R Z4032 u62 62)⟩,⟨(R u85 Z1106 85),Z2042,(R u121 Z3138 121),Z4126⟩⟩,⟨⟨Z262,(R u21 Z1461 21),Z2377,Z3663⟩,⟨(R (R Z692 u10 10) u142 142),Z1725,Z2613,Z3971⟩,⟨Z970,(R u37 Z1906 37),(R u57 Z2924 57),Z4053⟩,⟨(R u85 Z1156 85),Z2086,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z4148⟩⟩,⟨⟨Z353,Z1533,Z2409,Z3816⟩,⟨(R (R Z772 u75 75) u80 80),Z1771,Z2677,Z3993⟩,⟨Z1016,Z1958,(R u121 Z2940 121),Z4085⟩,⟨(R u96 Z1213 96),Z2188,Z3325,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1312 u10 10) u58 58) u154 154),(R u101 Z2311 101),Z3517⟩,⟨(R u74 Z504 74),(R u96 Z1584 96),(R Z2482 u108 108),Z3913⟩,⟨Z896,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2753,Z4018⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u56 Z2017 56),(R u121 Z3041 121),Z4111⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1390 u75 75) u92 92),Z2358,Z3612⟩,⟨Z647,Z1659,Z2574,Z3955⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R u63 Z2824 63),Z4038⟩,⟨(R u85 Z1111 85),Z2050,Z3199,(R Z4131 u62 62)⟩⟩,⟨⟨Z289,(R u85 Z1475 85),(R u63 Z2385 63),Z3670⟩,⟨(R u74 Z703 74),Z1729,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3976⟩,⟨Z980,(R u37 Z1910 37),(R u57 Z2928 57),Z4057⟩,⟨(R u85 Z1166 85),(R u121 Z2106 121),(R (R u63 (R Z3237 u59 59) 63) u191 191),Z4156⟩⟩,⟨⟨(R Z403 u80 80),(R u96 Z1539 96),Z2417,Z3866⟩,⟨Z781,Z1775,Z2687,Z3997⟩,⟨(R u68 Z1034 68),(R u37 Z1969 37),(R u121 Z2944 121),Z4089⟩,⟨(R u96 Z1222 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3425,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1341,Z2325,Z3524⟩,⟨Z528,Z1596,(R (R Z2486 u80 80) u108 108),Z3941⟩,⟨Z900,(R (R (R (R Z1844 u4 4) u44 44) u52 52) u164 164),(R Z2778 u62 62),Z4023⟩,⟨(R u21 Z1079 21),(R u56 Z2023 56),(R (R Z3101 u92 92) u108 108),Z4116⟩⟩,⟨⟨(R u76 (R u68 Z176 68) 76),Z1396,Z2366,Z3637⟩,⟨Z660,(R u37 (R u1 Z1678 1) 37),Z2588,Z3961⟩,⟨Z945,(R u101 Z1892 101),(R u56 Z2869 56),Z4042⟩,⟨(R u21 Z1131 21),(R Z2060 u120 120),Z3206,Z4136⟩⟩,⟨⟨Z305,Z1500,(R u63 Z2390 63),Z3746⟩,⟨Z730,Z1749,Z2641,Z3982⟩,⟨Z985,(R u101 Z1932 101),(R u121 Z2932 121),Z4062⟩,⟨(R u85 Z1170 85),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u96 Z3309 96),(R Z4165 u62 62)⟩⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z1544,(R Z2432 u127 127),Z3898⟩,⟨(R (R Z802 u12 12) u32 32),Z1788,(R Z2696 u120 120),Z4001⟩,⟨(R u21 Z1050 21),(R u37 Z1974 37),(R u121 Z2975 121),Z4094⟩,⟨(R u57 Z1239 57),(R (R Z2219 u75 75) u108 108),Z3469,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨Z88,Z1358,Z2336,Z3551⟩,⟨Z532,(R u96 Z1641 96),Z2511,Z3945⟩,⟨Z908,(R u68 Z1854 68),(R Z2802 u120 120),Z4027⟩,⟨(R u21 Z1085 21),Z2029,Z3105,Z4121⟩⟩,⟨⟨(R u76 (R u68 Z187 68) 76),Z1447,Z2371,Z3645⟩,⟨Z680,(R u101 (R u65 Z1704 65) 101),Z2592,Z3965⟩,⟨Z957,(R u101 Z1898 101),(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4047⟩,⟨(R u21 Z1142 21),(R u57 Z2070 57),Z3210,Z4142⟩⟩,⟨⟨Z335,(R (R Z1524 u32 32) u62 62),(R u63 Z2399 63),Z3769⟩,⟨(R Z749 u143 143),(R Z1760 u66 66),Z2645,Z3986⟩,⟨(R (R Z1011 u52 52) u148 148),(R u101 Z1937 101),(R u121 Z2936 121),Z4081⟩,⟨Z1194,(R u74 Z2161 74),Z3319,Z1194⟩⟩,⟨⟨(R u65 Z450 65),(R u63 Z1566 63),Z2439,Z3902⟩,⟨(R u21 (R u1 Z847 1) 21),Z1799,(R u37 (R u21 Z2710 21) 37),Z4006⟩,⟨(R u85 Z1061 85),(R u101 Z1988 101),(R u121 Z2979 121),(R Z4100 u62 62)⟩,⟨Z1256,Z2276,Z3491,Z1256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1288,(R u37 Z2296 37),Z3501⟩,⟨(R u76 (R u74 Z497 74) 76),(R Z1574 u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u85 (R u65 Z875 65) 85),Z1813,(R u101 (R u85 Z2742 85) 101),(R Z4013 u62 62)⟩,⟨(R u85 Z1068 85),(R u101 Z1999 101),(R u121 Z3029 121),Z4107⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1385,(R Z2353 u62 62),Z3606⟩,⟨Z621,(R u96 (R Z1656 u80 80) 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3952⟩,⟨(R Z930 u66 66),(R u37 Z1879 37),(R u63 (R u56 Z2814 56) 63),Z4034⟩,⟨(R u85 Z1107 85),Z2044,(R Z3155 u127 127),Z4127⟩⟩,⟨⟨Z264,(R u21 Z1462 21),Z2380,Z3665⟩,⟨(R (R Z694 u10 10) u142 142),Z1726,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3972⟩,⟨Z971,(R u37 Z1907 37),(R u57 Z2925 57),Z4054⟩,⟨(R u85 Z1157 85),(R u121 Z2093 121),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z4149⟩⟩,⟨⟨(R (R Z375 u4 4) u136 136),Z1536,Z2412,Z3817⟩,⟨(R (R Z773 u75 75) u80 80),Z1772,Z2681,Z3994⟩,⟨(R u68 Z1021 68),(R u37 Z1959 37),(R u121 Z2941 121),Z4086⟩,⟨(R u96 Z1216 96),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1313 u10 10) u58 58) u154 154),(R u101 Z2316 101),Z3519⟩,⟨(R u74 (R Z510 u66 66) 74),(R u96 Z1585 96),(R (R Z2483 u80 80) u108 108),Z3915⟩,⟨Z897,(R (R (R Z1841 u4 4) u52 52) u164 164),(R u56 Z2765 56),Z4020⟩,⟨Z1076,Z2018,Z3052,(R Z4112 u62 62)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1391 u75 75) u92 92),Z2359,Z3613⟩,⟨Z648,(R u37 (R u1 Z1666 1) 37),Z2579,Z3956⟩,⟨Z941,(R u101 Z1889 101),(R (R Z2856 u120 120) u127 127),Z4039⟩,⟨Z1128,Z2052,Z3203,Z4133⟩⟩,⟨⟨Z293,(R u85 Z1481 85),Z2387,Z3689⟩,⟨(R u74 Z704 74),Z1732,Z2629,Z3978⟩,⟨Z981,(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4058⟩,⟨(R u85 Z1167 85),Z2117,Z3302,Z4157⟩⟩,⟨⟨Z406,(R u96 Z1540 96),Z2421,Z3868⟩,⟨Z786,Z1782,Z2688,Z3998⟩,⟨(R Z1037 u92 92),(R u37 Z1970 37),(R u121 Z2945 121),Z4090⟩,⟨(R u96 Z1225 96),Z2213,Z3427,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1347,Z2329,Z3525⟩,⟨Z529,(R Z1605 u127 127),(R (R Z2487 u80 80) u108 108),Z3942⟩,⟨Z901,Z1847,Z2796,Z4024⟩,⟨(R u21 Z1080 21),(R u56 Z2025 56),(R (R Z3102 u92 92) u108 108),Z4117⟩⟩,⟨⟨(R u76 (R u68 Z184 68) 76),Z1398,Z2367,Z3639⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1692 65) 101),Z2589,Z3962⟩,⟨Z946,(R u101 Z1894 101),(R u56 Z2875 56),Z4043⟩,⟨(R u21 Z1133 21),(R Z2061 u120 120),Z3207,Z4138⟩⟩,⟨⟨Z308,Z1506,(R u63 Z2392 63),Z3756⟩,⟨Z736,Z1750,Z2642,Z3983⟩,⟨Z989,(R u101 Z1933 101),(R u121 Z2933 121),(R Z4063 u62 62)⟩,⟨Z1180,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z3311 u120 120) u127 127),Z1180⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z1546,(R Z2434 u127 127),Z3899⟩,⟨Z830,Z1791,(R Z2698 u120 120),Z4002⟩,⟨(R u21 Z1057 21),(R Z1983 u167 167),(R u121 Z2976 121),Z4097⟩,⟨(R u57 Z1242 57),(R (R Z2220 u75 75) u108 108),Z3470,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1363 u59 59) u155 155),Z2340,Z3559⟩,⟨(R Z533 u12 12),(R u96 Z1647 96),(R u121 Z2516 121),Z3948⟩,⟨Z920,(R u68 Z1860 68),Z2806,Z4028⟩,⟨(R u21 Z1086 21),(R u56 Z2030 56),(R u63 (R u57 Z3117 57) 63),(R Z4122 u62 62)⟩⟩,⟨⟨(R u68 (R Z190 u66 66) 68),(R u21 Z1449 21),Z2372,Z3649⟩,⟨Z681,Z1712,Z2593,Z3968⟩,⟨Z959,(R u101 Z1901 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z4048 u62 62)⟩,⟨(R u21 Z1143 21),(R u57 Z2074 57),(R u63 Z3225 63),Z4143⟩⟩,⟨⟨Z336,(R u96 Z1527 96),Z2400,Z3773⟩,⟨Z764,(R Z1761 u66 66),Z2646,Z3990⟩,⟨(R (R (R Z1013 u4 4) u52 52) u148 148),(R u101 Z1939 101),(R u121 Z2937 121),Z4082⟩,⟨(R u56 Z1195 56),(R Z2164 u108 108),Z3321,(R u56 Z1195 56)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R u63 Z1569 63),Z2444,Z3905⟩,⟨(R u21 (R u1 Z849 1) 21),Z1800,(R u37 (R u21 Z2716 21) 37),Z4007⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R u121 Z2980 121),Z4103⟩,⟨(R u121 Z1265 121),(R u37 Z2278 37),Z3495,(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1310 u58 58) u154 154),(R Z2299 u173 173),Z3505⟩,⟨(R u76 (R u74 Z498 74) 76),(R u96 Z1580 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3910⟩,⟨Z883,Z1814,(R u101 (R u85 Z2745 85) 101),(R Z4014 u62 62)⟩,⟨(R u85 Z1069 85),Z2011,(R u121 Z3039 121),Z4108⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z1388 u75 75) u92 92),(R Z2354 u62 62),Z3608⟩,⟨Z622,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3953⟩,⟨(R Z932 u66 66),(R u37 Z1880 37),(R u63 (R u56 Z2815 56) 63),Z4036⟩,⟨(R u85 Z1109 85),Z2046,Z3193,Z4128⟩⟩,⟨⟨Z267,(R u21 Z1467 21),Z2382,Z3666⟩,⟨(R (R Z696 u10 10) u142 142),Z1727,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3973⟩,⟨Z972,(R u37 Z1908 37),(R u57 Z2926 57),Z4055⟩,⟨(R u85 Z1158 85),(R u121 Z2096 121),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z4151⟩⟩,⟨⟨(R (R Z379 u4 4) u136 136),(R u96 Z1537 96),Z2413,Z3823⟩,⟨(R (R Z775 u75 75) u80 80),Z1773,Z2682,Z3995⟩,⟨Z1022,(R u37 Z1960 37),(R u121 Z2942 121),Z4087⟩,⟨(R u96 Z1219 96),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1314 u10 10) u58 58) u154 154),(R u101 Z2317 101),Z3521⟩,⟨Z524,(R u96 Z1587 96),(R (R Z2484 u80 80) u108 108),(R Z3916 u62 62)⟩,⟨Z898,(R (R (R (R Z1842 u4 4) u44 44) u52 52) u164 164),(R u56 Z2766 56),Z4021⟩,⟨(R u21 Z1077 21),(R u56 Z2019 56),(R Z3099 u108 108),Z4114⟩⟩,⟨⟨(R u76 (R u68 Z172 68) 76),(R (R Z1392 u75 75) u92 92),Z2361,Z3632⟩,⟨Z656,(R u37 (R u1 Z1672 1) 37),Z2580,Z3958⟩,⟨Z943,(R u101 Z1890 101),(R u56 Z2862 56),Z4040⟩,⟨Z1129,Z2055,Z3204,Z4134⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u85 Z1488 85),(R u63 Z2388 63),Z3703⟩,⟨(R Z721 u80 80),Z1735,Z2630,(R Z3979 u62 62)⟩,⟨Z982,(R u37 Z1913 37),(R u121 Z2930 121),Z4059⟩,⟨(R u85 Z1168 85),Z2122,(R u96 Z3303 96),(R Z4158 u62 62)⟩⟩,⟨⟨(R u1 Z420 1),(R u96 Z1541 96),Z2426,Z3896⟩,⟨Z792,Z1785,Z2689,Z3999⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),(R u121 Z2973 121),Z4092⟩,⟨(R Z1231 u120 120),(R Z2217 u108 108),Z3430,(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1349,Z2330,Z3545⟩,⟨Z530,(R u96 Z1634 96),Z2488,Z3943⟩,⟨Z903,Z1850,Z2797,Z4025⟩,⟨(R u21 Z1081 21),(R u56 Z2027 56),(R (R Z3103 u92 92) u108 108),Z4118⟩⟩,⟨⟨(R u76 (R u68 Z185 68) 76),Z1403,Z2369,Z3641⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),Z2590,Z3963⟩,⟨Z954,(R u101 Z1895 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4044⟩,⟨(R u21 Z1140 21),Z2064,Z3208,(R Z4139 u62 62)⟩⟩,⟨⟨Z331,Z1517,(R u63 Z2394 63),Z3765⟩,⟨(R Z747 u143 143),Z1752,Z2643,Z3984⟩,⟨Z990,(R u101 Z1934 101),(R u121 Z2934 121),Z4079⟩,⟨Z1182,(R (R (R Z2142 u10 10) u58 58) u170 170),Z3317,Z1182⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z1551,Z2435,Z3900⟩,⟨(R u21 (R u1 Z836 1) 21),Z1796,(R Z2699 u120 120),Z4003⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u121 Z2977 121),Z4098⟩,⟨(R u57 Z1245 57),(R (R Z2221 u75 75) u108 108),Z3471,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1364 u59 59) u155 155),Z2342,Z3598⟩,⟨(R Z534 u12 12),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2541,Z3949⟩,⟨Z922,(R u68 Z1863 68),(R u63 (R u56 Z2811 56) 63),Z4029⟩,⟨(R u85 Z1103 85),(R u56 Z2031 56),(R u63 (R u57 Z3118 57) 63),Z4124⟩⟩,⟨⟨Z258,(R u21 Z1452 21),Z2374,Z3651⟩,⟨Z685,Z1723,Z2594,Z3969⟩,⟨Z962,(R u101 (R Z1904 u69 69) 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4051⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),(R u63 Z3227 63),Z4145⟩⟩,⟨⟨(R Z349 u69 69),(R u96 Z1529 96),(R u63 Z2401 63),Z3774⟩,⟨Z766,Z1765,Z2675,Z3991⟩,⟨(R (R (R Z1014 u4 4) u52 52) u148 148),(R u101 Z1941 101),(R u121 Z2938 121),Z4083⟩,⟨(R u56 Z1201 56),Z2170,Z3322,(R u56 Z1201 56)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R u63 Z1571 63),Z2450,Z3906⟩,⟨(R u85 (R u65 Z862 65) 85),Z1801,(R u37 (R u21 Z2719 21) 37),Z4008⟩,⟨(R u85 Z1064 85),(R u101 Z1996 101),(R u121 Z2981 121),Z4104⟩,⟨(R u121 Z1268 121),(R u37 Z2284 37),Z3496,(R u121 Z1268 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
