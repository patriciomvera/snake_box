import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353990062096) (lf 57349) (lf 57349)) (lf 3154452519) (lf 127008023109831) (lf 128108608413863)) (node (node (lf 13490266249) (lf 116560312827956) (lf 13490266249) (lf 13490266249)) (lf 12684992677) (lf 5302181903) (lf 9372022478413690945710)) (node (node (lf 12147925139) (lf 15435915366) (lf 12147925139) (lf 12147925139)) (lf 134702859460757) (lf 1098999269653364884) (lf 1144052309766652090)) (node (lf 270233571774595084) (lf 17114325179) (lf 105785658228184424664121374) (lf 3260715))) (node (node (node (lf 2483200005) (lf 15771861020) (lf 2483200005) (lf 2483200005)) (lf 57727112241189) (lf 110514274869385) (lf 57731139051561)) (node (node (lf 96217938927759) (lf 15033983072) (lf 96217938927759) (lf 96217938927759)) (lf 4058562945784431820814) (lf 1712209) (lf 1007667)) (node (lf 1237015) (lf 34088618868758) (lf 1108007568553951382) (lf 572024230268092478)) (node (lf 52231030431767) (lf 581699) (lf 140202699579551) (lf 3227973))) (node (node (node (lf 4764803079) (lf 136350046027806) (lf 4764803079) (lf 4764803079)) (lf 128104984289445) (lf 12175328519692063703106) (lf 16712016041)) (node (node (lf 936828446616682632) (lf 125357748158536) (lf 936828446616682632) (lf 936828446616682632)) (lf 11879702697) (lf 15101206733) (lf 2056371)) (node (lf 10134659209) (lf 12819325083) (lf 16846119067) (lf 3293443)) (node (lf 1297054836638056464) (lf 97926090784102505085681668) (lf 15101296848) (lf 3227987))) (node (node (node (lf 40133315338245) (lf 98967321215016) (lf 40133315338245) (lf 40133315338245)) (lf 1925293) (lf 14027432133) (lf 15906676941)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 14295916691) (lf 16577781975)) (node (lf 120407060603027) (lf 103916399665309) (lf 69825498701915) (lf 3178785)) (node (lf 88255274414894044026257412) (lf 47834058006599) (lf 128108474179749) (lf 3285391)))) (node (node (node (node (lf 9518817198302440767492) (lf 86871887822876) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 8486430125394151096454) (lf 9076843046387410583718)) (node (node (lf 9887797121270329483268) (lf 126455917625396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906349229) (lf 4058707078566841466894) (lf 16040730801)) (node (node (lf 117110136283283) (lf 16643981419) (lf 117110136283283) (lf 117110136283283)) (lf 1098981675319574676) (lf 1761367) (lf 999484)) (node (lf 846763051944411276) (lf 140200551866527) (lf 123710025195679) (lf 3178813))) (node (node (node (lf 10000343173) (lf 92369580261406) (lf 10000343173) (lf 10000343173)) (lf 57727112224777) (lf 114912455598217) (lf 128108608659625)) (node (node (lf 113810124955783) (lf 15436636262) (lf 113810124955783) (lf 113810124955783)) (lf 16040468655) (lf 44535388905489) (lf 67076786634802)) (node (lf 47830836371463) (lf 8120639529) (lf 1794139) (lf 1148555360443678942)) (node (lf 122606218076303) (lf 1630403) (lf 9371950412022486253726) (lf 3211591))) (node (node (node (lf 9597689991) (lf 548899) (lf 9597689991) (lf 9597689991)) (lf 1044931881915957412) (lf 1925325) (lf 893035)) (node (node (lf 1204243) (lf 136352864600136) (lf 1204243) (lf 1204243)) (lf 11879702673) (lf 14027399313) (lf 9224480056518695862450)) (node (lf 10067542152) (lf 9224227824150620029082) (lf 121510733455517) (lf 3178761)) (node (lf 811043) (lf 125907840344261) (lf 15504023779) (lf 3293535))) (node (node (node (lf 9731907719) (lf 116559507521576) (lf 9731907719) (lf 9731907719)) (lf 128655344124076) (lf 14832738501) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 139652339056726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 8043744303020015894674) (lf 16712122612)) (node (lf 981871590655615122) (lf 103915996946589) (lf 53332690001951) (lf 3195173)) (node (lf 99517145063557) (lf 56629748359175) (lf 9003056068993060733092) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 44535120437257) (lf 66527500755045)) (node (node (lf 95118293082253) (lf 139650057355316) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 14027448463) (lf 130857723298000)) (node (node (lf 12147925125) (lf 139654620758136) (lf 12147925125) (lf 12147925125)) (lf 4228325415) (lf 51682885648454) (lf 69827243663455)) (node (lf 990895282651824268) (lf 12752224432) (lf 140202833862863) (lf 3211583))) (node (node (node (lf 11074117765) (lf 109961766567966) (lf 11074117765) (lf 11074117765)) (lf 3837174991453258285064) (lf 1044945627757707400) (lf 128108608430249)) (node (node (lf 1187857) (lf 1925315) (lf 1187857) (lf 1187857)) (lf 12819226767) (lf 123709085573321) (lf 2007251)) (node (lf 10671546515) (lf 4094124083) (lf 14967087323) (lf 1148553160883421374)) (node (lf 999886538786652302) (lf 46734412161093) (lf 53332622835744) (lf 3342663))) (node (node (node (lf 13355835527) (lf 14362001443) (lf 13355835527) (lf 13355835527)) (lf 1044931881915941000) (lf 1794243) (lf 1941739)) (node (node (lf 5570207763) (lf 125358553464916) (lf 5570207763) (lf 5570207763)) (lf 1450157) (lf 5839167571) (lf 16443547861)) (node (lf 50029859676187) (lf 4094124061) (lf 121510330736797) (lf 3227925)) (node (lf 55528357437477) (lf 125907571875973) (lf 55531981545509) (lf 3228003))) (node (node (node (lf 110512261111943) (lf 126455112319016) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 14832738445) (lf 13503584176538449985582)) (node (node (lf 46732801122323) (lf 15772418144) (lf 46732801122323) (lf 46732801122323)) (lf 270246767524986916) (lf 46734747664404) (lf 2056315)) (node (lf 1286173) (lf 8523341883) (lf 69825364451415) (lf 3211559)) (node (lf 125906229502117) (lf 98531217785703672605851654) (lf 61029942616135) (lf 92368640737296)))) (node (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (lf 126455515504774) (lf 468414498119122952) (lf 66527500754985)) (node (node (lf 918828892453707908) (lf 14228676692) (lf 918828892453707908) (lf 918828892453707908)) (lf 3154436111) (lf 16040845519) (lf 130857454665904)) (node (lf 117108525670533) (lf 4228177943) (lf 423386199232135190) (lf 69827176546398)) (node (lf 34636831121431) (lf 1556656) (lf 122610245099679) (lf 3326271))) (node (node (node (lf 13221798021) (lf 125354929586206) (lf 13221798021) (lf 13221798021)) (lf 92919941079177) (lf 745549) (lf 136904835899593)) (node (node (lf 2951695242168969052172) (lf 17047249022) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1450033) (lf 14027448465) (lf 2023635)) (node (lf 14429642887) (lf 8254906427) (lf 14967070931) (lf 3195139)) (node (lf 18144022470673) (lf 46734143692805) (lf 123709958095056) (lf 3293515))) (node (node (node (lf 7305658333200028598407) (lf 876579) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483375) (lf 5436448837) (lf 1941613)) (node (node (lf 10134659219) (lf 136353669906516) (lf 10134659219) (lf 10134659219)) (lf 1450129) (lf 5839151123) (lf 16712130791)) (node (lf 87421711769747) (lf 4094009373) (lf 995415378645057692) (lf 3326231)) (node (lf 55528894341157) (lf 7822338331541218279556) (lf 486445941139456068) (lf 3309933))) (node (node (node (lf 110512261111941) (lf 139649252048936) (lf 110512261111941) (lf 110512261111941)) (lf 7315234829) (lf 6376005711) (lf 17114718415)) (node (node (lf 46732801122309) (lf 15301697636) (lf 46732801122309) (lf 46732801122309)) (lf 270246767524872212) (lf 134705007206597) (lf 8523833435)) (node (lf 33537050976269) (lf 8523341855) (lf 52232641437727) (lf 3326247)) (node (lf 1026915284316102788) (lf 113812943986823) (lf 495453140528414758) (lf 109960827043856))))) (node (node (node (node (node (lf 155653) (lf 15771762704) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 118211393151111) (lf 9076870068535266394310)) (node (node (lf 7379454313395251101828) (lf 117659824472116) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611185293) (lf 7449862223) (lf 16040960209)) (node (node (lf 14295408787) (lf 15772467302) (lf 14295408787) (lf 14295408787)) (lf 134702322458773) (lf 1098995421161226388) (lf 8255283261)) (node (lf 103914386186389) (lf 12819226783) (lf 105785658223678075989245982) (lf 3309867))) (node (node (node (lf 4630683653) (lf 136349911810076) (lf 4630683653) (lf 4630683653)) (lf 26940786663433) (lf 128107132035271) (lf 66527500509225)) (node (node (lf 113810124972175) (lf 15301640259) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 53331750412361) (lf 811091)) (node (lf 2080563219) (lf 34088216215574) (lf 1108003719927611542) (lf 140204310388927)) (node (lf 3468267126628559306774) (lf 680003) (lf 140202699514015) (lf 3293509))) (node (node (node (lf 2617434119) (lf 139648580960286) (lf 2617434119) (lf 2617434119)) (lf 128104447385737) (lf 1695949) (lf 15638012073)) (node (node (lf 936845489248256140) (lf 126457259802696) (lf 936845489248256140) (lf 936845489248256140)) (lf 11879702697) (lf 123709085556881) (lf 1859795)) (node (lf 10067542152) (lf 16845889723) (lf 9224371956933029675162) (lf 3318163)) (node (lf 303139) (lf 97926681079912863791333380) (lf 1859683) (lf 3277139))) (node (node (node (lf 40134925950981) (lf 11274838056) (lf 40134925950981) (lf 40134925950981)) (lf 1532079) (lf 14832771277) (lf 15906676909)) (node (node (lf 12013723795) (lf 14362173526) (lf 12013723795) (lf 12013723795)) (lf 483379) (lf 14698602707) (lf 2039929)) (node (lf 102815008776339) (lf 12685058221) (lf 53332690034719) (lf 3211553)) (node (lf 99517413531813) (lf 56630151028807) (lf 9003074085041039229124) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 6912598055) (lf 8486466157489704943750) (lf 9076870068535266164902)) (node (node (lf 86321394720901) (lf 12080472116) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 14027448519) (lf 15906709713)) (node (node (lf 10537312389) (lf 16644923512) (lf 10537312389) (lf 10537312389)) (lf 1098977826827436180) (lf 52232641470535) (lf 8188166204)) (node (lf 990878240020267148) (lf 140200551768223) (lf 123710025162959) (lf 3244349))) (node (node (node (lf 11074084997) (lf 98966650126366) (lf 11074084997) (lf 11074084997)) (lf 57728186064937) (lf 1044949476249747652) (lf 16712016103)) (node (node (lf 113811198828687) (lf 876611) (lf 113811198828687) (lf 113811198828687)) (lf 12819226791) (lf 53331750395921) (lf 2023669)) (node (lf 5838725143) (lf 66524279119913) (lf 6376087635) (lf 1148555360443678910)) (node (lf 105014031999119) (lf 1728707) (lf 1843297) (lf 3227975))) (node (node (node (lf 10134560903) (lf 1597475) (lf 10134560903) (lf 10134560903)) (lf 8560081976655523119240) (lf 1695939) (lf 909419)) (node (node (lf 1543675923) (lf 139651399532616) (lf 1543675923) (lf 1543675923)) (lf 11879686313) (lf 15101206673) (lf 16712114405)) (node (lf 1228936) (lf 1548349) (lf 123709890928845) (lf 3326217)) (node (lf 1351717) (lf 112713432342661) (lf 1053968771944571074) (lf 3318163))) (node (node (node (lf 110510650499207) (lf 117659019165736) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 15906480325) (lf 69826438291535)) (node (node (lf 1220629) (lf 125359358771296) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 1744981) (lf 136905708437736)) (node (lf 981886983952629915) (lf 851282596235411612) (lf 69825498701903) (lf 3227941)) (node (lf 125906229469349) (lf 56630687948871) (lf 9003074083391570215076) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 109961632350236) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 468418346611163204) (lf 57731273498697)) (node (node (lf 112710479126669) (lf 13422362691) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 14966972615) (lf 130857723297968)) (node (lf 14295408773) (lf 4228325399) (lf 51682885648406) (lf 69827243663423)) (node (lf 1302559) (lf 12752224432) (lf 123710025097375) (lf 3244351))) (node (node (node (lf 13221601413) (lf 116558836432926) (lf 13221601413) (lf 13221601413)) (lf 3837174995301750325256) (lf 1044949476249747592) (lf 16712016101)) (node (node (lf 44533509529617) (lf 16643981379) (lf 44533509529617) (lf 44533509529617)) (lf 16040583343) (lf 14027448521) (lf 2007219)) (node (lf 14429642899) (lf 4094124059) (lf 14832853203) (lf 9408965512754617893054)) (node (lf 999903581552459926) (lf 55530505183301) (lf 6510329888) (lf 3162443))) (node (node (node (lf 11208417415) (lf 15033172003) (lf 11208417415) (lf 11208417415)) (lf 385069) (lf 1925339) (lf 1958123)) (node (node (lf 1812127763) (lf 126458065109076) (lf 1812127763) (lf 1812127763)) (lf 11879653521) (lf 6107603027) (lf 16443547829)) (node (lf 10404224882845128286226) (lf 33538661785629) (lf 1008927827197329612) (lf 3211543)) (node (lf 29139809902597) (lf 125908377247941) (lf 59930430971973) (lf 3309923))) (node (node (node (lf 9731907717) (lf 11275165736) (lf 9731907717) (lf 9731907717)) (lf 4094009381) (lf 15906480269) (lf 17114718439)) (node (node (lf 29139004465157) (lf 136354475212896) (lf 29139004465157) (lf 29139004465157)) (lf 270246767524986900) (lf 46734747664404) (lf 1040507)) (node (lf 18143888236565) (lf 69823216705567) (lf 52232909938719) (lf 3227943)) (node (lf 125906229436549) (lf 98531217821735768159698950) (lf 57731273252903) (lf 98965710602256)))) (node (node (node (node (lf 1409359877) (lf 125354795368476) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 468418346611163144) (lf 57731273269289)) (node (node (lf 25840603766799) (lf 14362001475) (lf 25840603766799) (lf 25840603766799)) (lf 7449468967) (lf 14966972559) (lf 129757943038128)) (node (lf 117110136348821) (lf 34088618967078) (lf 122609976533143) (lf 69827176546366)) (node (lf 52229017165847) (lf 1540272) (lf 140202699612319) (lf 3350935))) (node (node (node (lf 1105927) (lf 126454441230366) (lf 1105927) (lf 1105927)) (lf 128104447402149) (lf 647235) (lf 136904835899561)) (node (node (lf 114908697059469) (lf 116561655005256) (lf 114908697059469) (lf 114908697059469)) (lf 26941189333009) (lf 123709085556937) (lf 2023603)) (node (lf 118208171532435) (lf 4501284810151336230938) (lf 16846151899) (lf 3227907)) (node (lf 53328528793629) (lf 55530236715013) (lf 15101313244) (lf 3342667))) (node (node (node (lf 1122313) (lf 1925155) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 7315529805) (lf 7315693645)) (node (node (lf 10403094675) (lf 139652204838996) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 102157552558725185994768402) (lf 16712130775)) (node (lf 102815008792731) (lf 11658617006051033448476) (lf 1008927826794610844) (lf 3277083)) (node (lf 55528894275589) (lf 8412634141899923931268) (lf 486445941139456036) (lf 3342701))) (node (node (node (lf 11342585993) (lf 12080144436) (lf 11342585993) (lf 11342585993)) (lf 11879686309) (lf 7449747535) (lf 17114718383)) (node (node (lf 10182836931262867980292) (lf 15772450916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103915996995733) (lf 121510330671253) (lf 8523833403)) (node (lf 270233571774644244) (lf 69823216607263) (lf 69825364418591) (lf 3162411)) (node (lf 1026919682362613892) (lf 127008023060679) (lf 468430992672604198) (lf 116557896908816))))) (node (node (node (node (node (lf 155655) (lf 136349106503696) (lf 155655) (lf 155655)) (lf 2751782919) (lf 127008023044231) (lf 9076870068535266394278)) (node (node (lf 24740957921293) (lf 123157382692916) (lf 24740957921293) (lf 24740957921293)) (lf 15906218149) (lf 6375989263) (lf 16040960177)) (node (node (lf 99516339626131) (lf 136354877866086) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 9003002017000365523092) (lf 999532)) (node (lf 103914386186381) (lf 17114325167) (lf 123710025195735) (lf 3326251))) (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 57727649128487) (lf 128106595147913) (lf 15638257893)) (node (node (lf 113811198713999) (lf 15302418532) (lf 113811198713999) (lf 113811198713999)) (lf 12819243183) (lf 53331750412305) (lf 811059)) (node (lf 5838659603) (lf 3825639465) (lf 1108007568553853078) (lf 140204310257855)) (node (lf 3468267126628559273998) (lf 811075) (lf 8265145767599913156766) (lf 3342661))) (node (node (node (lf 4764917767) (lf 11274616867) (lf 4764917767) (lf 4764917767)) (lf 128104984289417) (lf 1679555) (lf 9150634525732254580904)) (node (node (lf 936845489248256136) (lf 13422649416) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879702673) (lf 14027432081) (lf 1859763)) (node (lf 10067542152) (lf 12550824091) (lf 123709890978005) (lf 3326211)) (node (lf 319523) (lf 97926681115943859833552900) (lf 6913040483) (lf 3211615))) (node (node (node (lf 40134926016521) (lf 13087604776) (lf 40134926016521) (lf 40134926016521)) (lf 1925295) (lf 15906513101) (lf 15906480301)) (node (node (lf 14161207443) (lf 15772336214) (lf 14161207443) (lf 14161207443)) (lf 417811) (lf 14430134419) (lf 136905708437736)) (node (lf 120409073901723) (lf 12685058205) (lf 53332690001999) (lf 3293473)) (node (lf 95119098552453) (lf 56630687899719) (lf 9003074085041039229092) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (lf 6912532487) (lf 1646665) (lf 9076870067985174806694)) (node (node (lf 95117487743109) (lf 15772057652) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488437388) (lf 14966989007) (lf 15906513073)) (node (node (lf 12147990677) (lf 17046683755) (lf 12147990677) (lf 12147990677)) (lf 9002857884217955877012) (lf 52232641470487) (lf 884796)) (node (lf 990895282651873428) (lf 1144019321196232862) (lf 140202833862871) (lf 3309885))) (node (node (node (lf 13221568645) (lf 10603749406) (lf 13221568645) (lf 13221568645)) (lf 2066251531580122365960) (lf 936859236700815496) (lf 15638257865)) (node (node (lf 927837190414786694) (lf 1925187) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 53331750363153) (lf 2056437)) (node (lf 5838659591) (lf 1531963) (lf 8255168603) (lf 1148555360443547838)) (node (lf 122608365592727) (lf 1859779) (lf 53332689952801) (lf 3260743))) (node (node (node (lf 11208302727) (lf 13422362659) (lf 11208302727) (lf 11208302727)) (lf 1044928033423917192) (lf 1794255) (lf 876643)) (node (node (lf 1812111379) (lf 117661971955796) (lf 1812111379) (lf 1812111379)) (lf 11879686313) (lf 8265082710607389065360) (lf 16712114389)) (node (lf 1212552) (lf 33539064504349) (lf 123709890928797) (lf 3326221)) (node (lf 29140078370853) (lf 125908377215173) (lf 1876069) (lf 3342687))) (node (node (node (lf 11342520455) (lf 123156577386536) (lf 11342520455) (lf 11342520455)) (lf 3288703013) (lf 13758931085) (lf 69826438291503)) (node (node (lf 29139004465171) (lf 126458870415456) (lf 29139004465171) (lf 29139004465171)) (lf 1482805) (lf 5704925252) (lf 16712122600)) (node (lf 981886983818403986) (lf 1564735) (lf 53332689936415) (lf 3309861)) (node (lf 125905424130181) (lf 56630687883271) (lf 9003074085041038983332) (lf 85771570872336)))) (node (node (node (node (lf 1597587) (lf 116558702215196) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 360328107062231048) (lf 57731273498665)) (node (node (lf 112711552868493) (lf 13423370312) (lf 112711552868493) (lf 112711552868493)) (lf 7449485359) (lf 16040714439) (lf 1071986469257216176)) (node (lf 14295670933) (lf 3825524759) (lf 47834259308566) (lf 69827243532351)) (node (lf 18144022454295) (lf 1556668) (lf 140202833862815) (lf 3277119))) (node (node (node (lf 11074183301) (lf 117658348077086) (lf 11074183301) (lf 11074183301)) (lf 3837174995301750308872) (lf 1044949476249731208) (lf 15638241481)) (node (node (lf 1771031555610981269512) (lf 16644595832) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 16040452239) (lf 15101206735) (lf 2056439)) (node (lf 10671546503) (lf 8254890043) (lf 16846135515) (lf 3162371)) (node (lf 999903581552459918) (lf 42336097181701) (lf 53332622835744) (lf 3195211))) (node (node (node (lf 13355901063) (lf 15301640227) (lf 13355901063) (lf 13355901063)) (lf 483373) (lf 1053962173398220994) (lf 1925347)) (node (node (lf 3422740499) (lf 14227955796) (lf 3422740499) (lf 3422740499)) (lf 1450153) (lf 5704933395) (lf 16443416757)) (node (lf 10404368998033204142098) (lf 4094074925) (lf 1008927827197329564) (lf 3277079)) (node (lf 55528894308389) (lf 117111747289221) (lf 59930430971941) (lf 3342691))) (node (node (node (lf 11342520453) (lf 15771959336) (lf 11342520453) (lf 11342520453)) (lf 7315234853) (lf 1695823) (lf 16040911055)) (node (node (lf 46731190509573) (lf 139653010145376) (lf 46731190509573) (lf 46731190509573)) (lf 252230719546621972) (lf 5704810516) (lf 1007707)) (node (lf 33537319477275) (lf 4228243487) (lf 69825364451359) (lf 3260711)) (node (lf 810742502202318980) (lf 118211393167559) (lf 61029808365607) (lf 9664225296)))) (node (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 468418346611146760) (lf 66527500738633)) (node (node (lf 43432789811215) (lf 14362894422) (lf 43432789811215) (lf 43432789811215)) (lf 4228243471) (lf 16040714383) (lf 1007715)) (node (lf 117110136283269) (lf 34088618967062) (lf 1108007568553951430) (lf 69827176415294)) (node (lf 52231030448159) (lf 1597507) (lf 140202699579599) (lf 3178821))) (node (node (node (lf 1543577607) (lf 10604077086) (lf 1543577607) (lf 1543577607)) (lf 128104984289447) (lf 745551) (lf 128108474212521)) (node (node (lf 114908697059465) (lf 117661166649416) (lf 114908697059465) (lf 114908697059465)) (lf 26941055115281) (lf 14027432137) (lf 2056419)) (node (lf 118208171532423) (lf 12819341499) (lf 14967070875) (lf 3252619)) (node (lf 53328528793617) (lf 55531042086981) (lf 123709958095056) (lf 3211601))) (node (node (node (lf 22541129293831) (lf 16643981347) (lf 22541129293831) (lf 22541129293831)) (lf 1433773) (lf 7315497029) (lf 7315693613)) (node (node (lf 12013707411) (lf 123159664394326) (lf 12013707411) (lf 12013707411)) (lf 434227) (lf 14430150867) (lf 17114783975)) (node (lf 120407194837147) (lf 12685107381) (lf 1826911) (lf 3293467)) (node (lf 88253503491431971867082756) (lf 8412670172895966150788) (lf 468429893160960036) (lf 3211631))) (node (node (node (lf 13490069641) (lf 13087703092) (lf 13490069641) (lf 13490069641)) (lf 12685025453) (lf 6375989319) (lf 140203773452495)) (node (node (lf 10182981046450943836164) (lf 136354743648356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 99517816152213) (lf 1098999269653364932) (lf 17114816731)) (node (lf 270233571774644236) (lf 11732696719070832476190) (lf 69825364353055) (lf 3195179)) (node (lf 1026919682631049348) (lf 118210990497927) (lf 495453140528185382) (lf 117657408552976))))) (node (node (node (node (node (lf 286727) (lf 139647641436176) (lf 286727) (lf 286727)) (lf 6912548903) (lf 7896134315035445444742) (lf 8781695141208057757862)) (node (node (lf 42333143965709) (lf 125356405981236) (lf 42333143965709) (lf 42333143965709)) (lf 12684992653) (lf 7449731087) (lf 16040927409)) (node (node (lf 117108525670547) (lf 139653412798566) (lf 117108525670547) (lf 117108525670547)) (lf 1098981675319574692) (lf 1098999269653250196) (lf 8188166204)) (node (lf 103914386137229) (lf 17114325151) (lf 140202833862875) (lf 3178801))) (node (node (node (lf 9463472261) (lf 10603487262) (lf 9463472261) (lf 9463472261)) (lf 31338833174537) (lf 128107132035269) (lf 128108608659657)) (node (node (lf 96217938911367) (lf 15435874371) (lf 96217938911367) (lf 96217938911367)) (lf 11879702671) (lf 53331750395977) (lf 679987)) (node (lf 2080563207) (lf 8120639541) (lf 9076798001593970114710) (lf 140203773386943)) (node (lf 122606218076311) (lf 1614019) (lf 9371954918371161129118) (lf 3162439))) (node (node (node (lf 4765048839) (lf 12080021539) (lf 4765048839) (lf 4765048839)) (lf 792726454291169416) (lf 1794253) (lf 1925227)) (node (node (lf 936845489248239752) (lf 15772221512) (lf 936845489248239752) (lf 936845489248239752)) (lf 1450159) (lf 15101206729) (lf 1728691)) (node (lf 1228948) (lf 16845856923) (lf 123709890977949) (lf 3350935)) (node (lf 417827) (lf 117111747322053) (lf 106993846205060452603936802) (lf 3277151))) (node (node (node (lf 9740205138888510980100) (lf 109962437656616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1925307) (lf 14027432077) (lf 1067481769849749676)) (node (node (lf 14161240211) (lf 136353804124246) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 14698569875) (lf 136905708437736)) (node (lf 837756402579759250) (lf 12684992669) (lf 69825498701911) (lf 3178789)) (node (lf 125905692598437) (lf 47833655336967) (lf 8707908163813707907236) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 88859811084653856798556166) (lf 40136939708425) (lf 1908841)) (node (node (lf 112709673787525) (lf 136351522422836) (lf 112709673787525) (lf 112709673787525)) (lf 1433647) (lf 16040730831) (lf 15638077617)) (node (node (lf 14295474325) (lf 17047576702) (lf 14295474325) (lf 14295474325)) (lf 1098981675319459988) (lf 52232641372183) (lf 2089087)) (node (lf 990895282651873420) (lf 12819341489) (lf 123710025162911) (lf 3162431))) (node (node (node (lf 10000375941) (lf 13087522846) (lf 10000375941) (lf 10000375941)) (lf 3837174995301750325284) (lf 8560226109437932765320) (lf 15638257833)) (node (node (lf 927837191354310790) (lf 1597547) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452263) (lf 12396576851988690042896) (lf 2007267)) (node (lf 10256777031044682629126) (lf 4228358203) (lf 549490837693284378) (lf 1148555359906676926)) (node (lf 855771350710796430) (lf 1613893) (lf 6510329936) (lf 3293511))) (node (node (node (lf 13355786375) (lf 14227767331) (lf 13355786375) (lf 13355786375)) (lf 1044931881915957384) (lf 1925327) (lf 1007723)) (node (node (lf 3422724115) (lf 123159530176596) (lf 3422724115) (lf 3422724115)) (lf 11879686289) (lf 1728595) (lf 16712114357)) (node (lf 32437673631771) (lf 4094124085) (lf 123709890863261) (lf 3178773)) (node (lf 24741763391493) (lf 117111478853765) (lf 59930162520133) (lf 3195235))) (node (node (node (lf 13490004103) (lf 125355600674856) (lf 13490004103) (lf 13490004103)) (lf 4094042157) (lf 15906611405) (lf 13503516619794991923246)) (node (node (lf 46731190509587) (lf 15033262176) (lf 46731190509587) (lf 46731190509587)) (lf 33538661720085) (lf 5704925204) (lf 16712106216)) (node (lf 981886983952621714) (lf 4228341791) (lf 69825498701855) (lf 3326245)) (node (lf 99517413499013) (lf 98530627489893313900199942) (lf 1892455) (lf 86871082516496)))) (node (node (node (node (lf 106662426886276) (lf 117658213859356) (lf 106662426886276) (lf 106662426886276)) (lf 95668787273862) (lf 3837283095438648967176) (lf 66527500755017)) (node (node (lf 918828891648401540) (lf 14227767363) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 13893165199) (lf 130857723101360)) (node (lf 99516339626117) (lf 4228276247) (lf 51682885550102) (lf 69826438225983)) (node (lf 34636831121435) (lf 12752224432) (lf 140202699612375) (lf 3309887))) (node (node (node (lf 13221666949) (lf 123155906297886) (lf 13221666949) (lf 13221666949)) (lf 97318121824421) (lf 647245) (lf 15638241449)) (node (node (lf 2951623176328392572936) (lf 17046683715) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 8781505959783715618958) (lf 123709085573265) (lf 2023651)) (node (lf 14429708439) (lf 4228341787) (lf 14832853147) (lf 3187075)) (node (lf 999903581552427150) (lf 55531042054213) (lf 6510215200) (lf 3244363))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 385059) (lf 1679437) (lf 2056427)) (node (node (lf 5570224147) (lf 15772319828) (lf 5570224147) (lf 5570224147)) (lf 11879653521) (lf 6107619411) (lf 17114800375)) (node (lf 10404369013426501148690) (lf 4094074909) (lf 1008927827197264028) (lf 3293463)) (node (lf 55528088969221) (lf 125908377182341) (lf 59930162274341) (lf 3178861))) (node (node (node (lf 13490004101) (lf 136350717116456) (lf 13490004101) (lf 13490004101)) (lf 7315365933) (lf 5436465223) (lf 16040911023)) (node (node (lf 46732801187861) (lf 126459138850916) (lf 46732801187861) (lf 46732801187861)) (lf 270245118056103956) (lf 121510330785941) (lf 1007675)) (node (lf 33537319477269) (lf 8523341871) (lf 69825364418639) (lf 3309863)) (node (lf 1026919682631073957) (lf 127007486189767) (lf 495453140528414790) (lf 13087408144)))) (node (node (node (node (lf 2483134469) (lf 10469859356) (lf 2483134469) (lf 2483134469)) (lf 22542605918217) (lf 114912455614661) (lf 66527500738601)) (node (node (lf 87420906365063) (lf 15033172035) (lf 87420906365063) (lf 87420906365063)) (lf 7449600047) (lf 8781650092566125265038) (lf 1007699)) (node (lf 7822230220957683957892) (lf 30789681332246) (lf 999917328870719638) (lf 69826371108926)) (node (lf 52228882882575) (lf 565315) (lf 122609976598687) (lf 3195205))) (node (node (node (lf 2617319431) (lf 15771877406) (lf 2617319431) (lf 2617319431)) (lf 97318121808009) (lf 876635) (lf 16712016073)) (node (node (lf 792713258540826760) (lf 123158724870216) (lf 792713258540826760) (lf 792713258540826760)) (lf 1369121227842879504) (lf 114912724066449) (lf 2056403)) (node (lf 963857191810515078) (lf 12685107355) (lf 14698569883) (lf 3260675)) (node (lf 53328528777233) (lf 55531042021381) (lf 15101313232) (lf 3293521))) (node (node (node (lf 40134925950983) (lf 17046683683) (lf 40134925950983) (lf 40134925950983)) (lf 1532077) (lf 7315496973) (lf 13429720636300764741676)) (node (node (lf 14161191059) (lf 125358687682646) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 14698586323) (lf 17114783959)) (node (lf 102814874558611) (lf 12685107357) (lf 53332690034775) (lf 3326235)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 486445941139210276) (lf 3244399))) (node (node (node (lf 110512261177481) (lf 109963242962996) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 7449731143) (lf 140203773452463)) (node (node (lf 10537312403) (lf 139653278580836) (lf 10537312403) (lf 10537312403)) (lf 134702859460773) (lf 990909030104334484) (lf 17114816699)) (node (lf 270231922305826828) (lf 12819325087) (lf 105784551419033653416149022) (lf 3244331)) (node (lf 1368103) (lf 127007083520135) (lf 131407277777095) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1442489c3e50a21 0x5a48ac3eb0aca 0xc3a48bc06900e6 0x7a4182c3050d66) (w 0x1bcc38e4919822e 0x144a48ec3791237 0xa0c0c4491f89a2 0x1a7c27649218502)) (q (w 0xe1413449238e0a 0x1a7c38e49258702 0x24a62368096924f 0x1472495c3650611) (w 0xc7a496c6df0b3a 0x145a497c5fb0d4a 0x15bc48e493187ca 0x179c35785ec9267))) (q (q (w 0xddc100831a8bcf 0x1d9c3bf81df04b6 0x1cd439d87370e7a 0xad405645ed8012) (w 0x1aec3628604926b 0x1ae435f8728926f 0x24ee350831c9273 0x162422a493d8e3a)) (q (w 0x1a9c289493f8b26 0x141c35884fe9283 0x141e16e831c89ff 0x134427749438256) (w 0x251e36f8520928b 0x44400b4949826e 0x1bcc384494b8202 0x4c409a8016929b)))) (q (q (q (w 0x25460958514929f 0x15ec289495389a2 0x14924aac4d10256 0xfd428fc51f0d72) (w 0x1aac18445258b16 0x25661e7850292af 0x1f843ba495b823a 0xdfc1c182688eeb)) (q (w 0x257e2e285f692bb 0x14424b0c1150a01 0x18fc465496389a2 0x259637486ef0dae) (w 0x1bb637786ab0dd9 0x6ba377c7eb0f69 0x16844a34967870e 0x20ac440889109ba))) (q (q (w 0x1a8c2ee49699106 0x25b631e85e292d7 0x18224b7c32705e9 0xfec291497187f6) (w 0x25d62c7852092e7 0x14444bbc69f0e31 0x25ee1e384fc92f3 0x147a4b0c6d512c1)) (q (w 0x1844475497d87fa 0x260631f86ec92ff 0x260e40681151029 0x9a24c2c753025d) (w 0x249446d49878596 0xa6418d498991ae 0xf1c27f4299853a 0x263616a839a9317))))) (q (q (q (q (w 0x25ba4c7c4c70b81 0x1b6c474496f85ba 0x45443049918dae 0x45443f499390d2) (w 0x45446c49959176 0x1d0c3ab4997911e 0x224408a88da8e87 0x1e0c3e587b88eaf)) (q (w 0x9a24ccc25b0882 0x1ba24cdc6530cf6 0x232445e899d8db6 0x2324367887e933f) (w 0x120424389789343 0x121e1fe80168903 0xe624bcc1e30609 0x1d1c3c249a3870e))) (q (q (w 0x1ac4291478584b6 0x269e26e8500934b 0x17724d4c387036d 0x16844a449ab8d4a) (w 0x43408788809293 0x118421949839306 0x1d1c3ac49ad8862 0x26be13d82688eb3)) (q (w 0x148a4d8c8b5002d 0x41c27f49b387fa 0x121a4dac3c70aa2 0xb5412844878752) (w 0x13c24dcc1eb136f 0x163c28f49bb89a2 0x26fe37c871c937b 0x96a4e0c6a709e1)))) (q (q (q (w 0x1b5c37447838f06 0x27162ca85be9387 0x271e19e82ab0719 0x27263188215049d) (w 0x124c298846908a9 0x150a4e5c5bf0b82 0x9420b0c4e702c2 0xe624e6c2cb03c6)) (q (w 0x16544d449cf85aa 0x2746356872c9353 0x274e09c8133002d 0x5a4eac10d0299) (w 0x4e4099882f905e 0x253c41a49d7826e 0x1a4a4ecc9d7113a 0xb5412749db850a))) (q (q (w 0x1b224efc64313bb 0x15444c549e18a6a 0x279603e814493c7 0x52a4f3c05b0299) (w 0x1b3437549e980fa 0x27b61eb850293d7 0x27be15582a30721 0x4844f8c0eb0291)) (q (w 0x27d6085814c93e7 0xbc24fbc3cd0bd1 0x1bbc3ee49f986ae 0x27f633789fb8882) (w 0x1dfc4ffc7e70e75 0x27fc3db4a018012 0xbc24ffc4410012 0x1f9c3db4a0385ba)))))) (q (q (q (q (q (w 0x281e2b38510940b 0xc22504c2e704d1 0xb7418d4a0b8696 0x283e0ea85dc941b) (w 0x17623a2c7470e89 0x8ba3a3c4ed0d46 0x3340a94a1183aa 0x285637987049427)) (q (w 0x177250bc0f709dd 0xe5a50cc1d50c42 0x199422a4a1b8696 0xea434c86930916) (w 0x1a6413f8690943b 0x28863488667143f 0x2572511c6ff04d1 0x28961cd839906ce))) (q (q (w 0x1b9a513c3b709d9 0x19643824a298d9e 0x1cf439d80089457 0x28b636585e28e7b) (w 0x28be17a86a709dd 0x1a4c34c84650ccd 0x28ce0ad81b29463 0x221a51ac34b0e11)) (q (w 0x1f9251bc87f076e 0x11743824a398f0a 0x28f617480169477 0x230251fc21304d1) (w 0x96a520c3bf0772 0x1dfc12d4a019402 0x2916352831a9487 0x291e277869f0e09)))) (q (q (q (w 0x9a23dbc7b70881 0xd841344a4986ba 0x1a7c384436186d2 0x150a525c4ed06d3) (w 0x293637e859b02ba 0x1c72527c2810611 0x1cd40044a518d42 0x195c51147358e6e)) (q (w 0x288e2ae85b28e6f 0x1152529c9331069 0x13445034a5582ba 0x296616e831e94af) (w 0xc7a52dc02d002d 0x17a252ec5150d4e 0x1a9c28a4a5f87ae 0x298e0ac818c94c3))) (q (q (w 0xbcc532c6a10e11 0x21ac2b3887894cf 0x180630086ec94d3 0x312535c1210285) (w 0x5740c64a6d80f6 0x29c60ac81ae94df 0x52a539c0eb028d 0x3dc1794a758242)) (q (w 0x36c0d84a7786ae 0x29ee0dd85b294f3 0x1b2253ec4dd0a41 0x50a53fc347068a) (w 0x2a0e0908a8180b6 0x1bbe22086ef0f89 0x2040a64a858b06 0x2a260908514950f))))) (q (q (q (q (w 0x2922545c69f0a21 0xb5c5364a4986c6 0x2a360df85b294db 0x2952547c48b0d31) (w 0x24fc0db81b3092e 0x13742814a558752 0x2a4e07b89449523 0x2a561bc812b0645)) (q (w 0x2a5e34c84650d25 0x45c54cc27b03f1 0xd9418483070736 0x7e413d839a822f) (w 0x106254dc309006a 0x2a7643f861b146e 0x2a7e28a86a30bed 0xe641ca82c51491))) (q (q (w 0xe6c16789249543 0x7c44ae4aa3872a 0x2a9618383951536 0x2a9e0a781511331) (w 0x1ba2554c4c70859 0x19fc1344aab8d9a 0x2abe367899c955b 0x1472558c58b0a39)) (q (w 0x13c2559c4e30b0a 0xc1255ac3b712d6 0x9a255bc39b04f6 0x1cb21afc35f06ce) (w 0xebc2f54ab98b2a 0x1e7e3f5879e9577 0x97c17381f9060d 0x2a6e54d8306957b)))) (q (q (q (w 0x2afe335866d1331 0x52a560c6a30bf5 0xac1854ac3809a 0x2472562c111029a) (w 0x2b144a74ac78af6 0x2b261638398929f 0x2b365248acb92ba 0x2862567caa506c6)) (q (w 0x2b462e28a19876e 0x2b4e4ae83631549 0x6dc0d7858902d9 0x2b561cc8101054e) (w 0x14ba56bc4bb0b81 0xef4279415182a2 0x2b6632e870a89e7 0xb8c0a884f3157e))) (q (q (w 0x265426885f90646 0x15ec0fc830b01d6 0xd2c1b183790256 0x2a6c41885c51026) (w 0x2b3c37988c1022e 0x86c42688c50c66 0x1aec56282070c1e 0x54455f4adb8d56)) (q (w 0x2b6e31f8ada95bb 0x2b6c56fc63f118d 0x2b6c31f887e95b7 0xcea56dc3a107ca) (w 0x2b86171814f829e 0x2afc0eb865b0bb5 0x1aa409184d30012 0xde42e282070646))))))) (q (q (q (q (q (q (w 0x15d456e43238de6 0xc8c35384f3157e 0x96c3bf87e70e76 0x2b842fc86f315b2) (w 0xc2c0758115119a 0xde40fc828f0de6 0xd8c52488170b8a 0x237c41a83e90696)) (q (w 0x2b3c4cf8a9b022e 0x1b8c10d863f0c66 0x239410383a10c1e 0x2b1436d88e310a2) (w 0xc2a191c6ab0d76 0x220a279c5030bc2 0xc8e36d8adb0646 0xc8c47483e512c9))) (q (q (w 0x1b5c35586ed064a 0x24fc41543238db6 0x257239dc87d111a 0x1dfe1ca839b05a2) (w 0x221c49fc5c50bf5 0x2a5256ec63315b7 0x81c30785fb0d4a 0x2a5449f88de952b)) (q (w 0x18cc10386db0c1e 0x23a44a28756952b 0x7e41858a9501d6 0x86c3198a9b06c6) (w 0x1aec56286db0dae 0x2b545244a958d56 0x2b4c0a3836506ba 0x20ca4a7c94f154a)))) (q (q (q (w 0x258a552c835128a 0x235c2ac85bb0aba 0x2b3c224845311ca 0xc2c0758115154a) (w 0x2a6c08b836303f2 0x1b6c10d8a950c66 0x2a5635586bb158a 0x2b7254dc4b50b7d)) (q (w 0xc8c1038325152a 0x16fa191c6ed0c1e 0x163c28e4a958b1e 0x2a961ef83e51106) (w 0x1ac4552820715b5 0x2a9637486cf0d96 0x10342fd82271539 0x2b62113c8870b8a))) (q (q (w 0x134c0a84a9d86b2 0xcb454e8151957e 0x203416382d104d2 0x19a42a7846f0d2e) (w 0x115c26085f90b82 0x81c44884550de6 0x15742c685850b16 0xf7c1f288830a3a)) (q (w 0x1714552882b044e 0x2234423887b1116 0x1b2c358888710fa 0x16fa113c6e90d9e) (w 0x1702552c4b50b16 0x2b4e2608acf8a9e 0x2b562c285470b75 0xe6256cc3e50a29))))) (q (q (q (q (w 0x89a56dc72b0d0e 0x2202113c60f064a 0x1b343768227064a 0x89e19186e90d9e) (w 0x1b8c31f83251341 0x1dc4fa4add8dd2 0x2b8e192888695c3 0x2b72572c3571299)) (q (w 0x89e3768323044e 0x22244a78ac71075 0x1b6c48388e1064a 0x86c35586bb0dae) (w 0x2222191c8a91206 0x253e37486cf064a 0x253a56ec12b123d 0x246a113c2270646))) (q (q (w 0x18ac376432386da 0x52c0148146929f 0x2ba636586ea95cf 0x52c0a38101122d) (w 0x89e4a78226922f 0x2574575c2a30731 0x2572576c3631492 0x2bbe1ca839b059e)) (q (w 0x257416280a1056d 0x2bbc1b18a4915da 0x2bb65608514856f 0xc12578c15b0691) (w 0x632579c0290056 0x18644614af582b6 0x296c2814af78c46 0xe6a52dc6c705d2)))) (q (q (q (w 0x14c10b4af985a2 0x242a57ec2ab15f7 0xa944d74aff8652 0x2c060278608935f) (w 0xd8c1cd827b061d 0xe641638a48861f 0x4542814b03872a 0xc245798a3c960b)) (q (w 0x4344ea804b147b 0xe341c84b0786ca 0x183435e872a9613 0x1b141834b0b8dba) (w 0xb444924b0d8d5e 0x2512587c3950736 0x274c4738b1181d6 0x4441768997116a))) (q (q (w 0xc124e9c14d0296 0x19cc3944b139532 0x274e11389d2962b 0x146c2df84a1082d) (w 0xc2a20bc3b707be 0x183258bc6af0d8a 0x28c432284170dc2 0xb1c1cc8afd0566)) (q (w 0x2c1220bc8c911fa 0x236258cc6d509ba 0xd8c02d8b19082e 0x2b2c09f44179492) (w 0x23243108b17082e 0x34015802d00ee 0x23f402581410436 0x199a20bca4906c6)))))) (q (q (q (q (q (w 0x2b2e34b85c108de 0x2b2c26584c70105 0x2b2e16383990566 0x2c6e1cc82a90e55) (w 0x105c5654b1d924a 0x12c10d83631492 0xe6c5798b12882f 0x105e0a0821b082e)) (q (w 0x16fc2e085310ab1 0x17a452d86610d16 0xb45628b170bd6 0x1a62345c6d30056) (w 0x26252dc635098e 0x132c061869708e6 0xac41598a5b0106 0x2252dc2c70732))) (q (q (w 0x21455347458e8a 0x2160dc817b0302 0xc3c524868b14b5 0x105c3698b07147a) (w 0x2bfc10d81410096 0x5ee4e98227116a 0x239a187c5850a3d 0x11541878417928a)) (q (w 0x1a2e45a84b50982 0xb1c1cc82b30d2d 0x16a435589a4947b 0xb441348925157a) (w 0x29241ca839b0efe 0x1564221846f147a 0x1a2c2df85c10a62 0x198451e468b8436)))) (q (q (q (w 0x162c22a4a5b8982 0x105c565c51f061e 0x296e45a8a4914b6 0x26c55383590109) (w 0x6e40d281a3013a 0x27637086088137 0x5420d1c5c90c4a 0x19ac336808506b2)) (q (w 0x68c48286f30e42 0x147c565855d08ae 0x217445988b51212 0x24941968911082e) (w 0xa94168884104d2 0xe541cd877f06da 0x134027868b14b6 0x265c4a588051046))) (q (q (w 0x245c075810d022a 0xbb40bd814715ce 0x274c11388b515fe 0x5ee032841c82a3) (w 0xe520d2c9251591 0x1a2e1a5841786da 0x24420a8c32902a1 0x17142ee4721929a)) (q (w 0x245e1db84f4916b 0xc2a4a5c09f0189 0x1a5a4e9c6d303e6 0x17142fc4a5b8cb2) (w 0x2b261ff8432954f 0x251a527ca4f0615 0x2c09f4acb8b1a 0xf9449f4b07801a))))) (q (q (q (q (w 0x2c7e39b872a9627 0xc2c28183cd03f1 0x131c31684329643 0x2c964ae83989647) (w 0x16ea593c2a90e6d 0x2cae48d8b298aba 0x2cb612e826306d5 0x2362597c5c90c05)) (q (w 0xb42814b319526 0x44c59ac14d1667 0x223a59bc6b90d56 0x89c59cc3250652) (w 0x1bcc38d415182a2 0x2c8e1ff8b22844f 0x1cc4396867b0e6d 0x2cf61b6872c9677))) (q (q (w 0xf0c2208a050f41 0x2be61b18af8940b 0x1cdc13483890e59 0x1cbc35a8730967f) (w 0x1cc6174813e8e5f 0x2d06018828303f1 0x24a224ec49d1269 0x195c38049298066)) (q (w 0x1a0632986808e03 0x1022205c3a90815 0xeb42e544098752 0x101e1d484068b97) (w 0xf72274c3ab09d1 0xe9c1ec43dd874e 0xf6e1d383da87b3 0x27aa333c6510ccd)))) (q (q (q (w 0x43449549358db6 0x197e324865e9257 0x83a4abc6bb12ad 0xe8c26d420f838a) (w 0xf161cf83c489b7 0xfba1e1c39f0785 0xe841f943ef8742 0xfc61d083f087e7)) (q (w 0x19c20eec1c303b9 0xe7c1e046718c96 0x19be325866e8783 0x77a2e3c64d0b8d) (w 0x70c0f041df8386 0x272603889c883c3 0x297a4fbc6d113ed 0x1b545824a5f8da2))) (q (q (w 0x2c4e3098b12960b 0x28724e5c3a71395 0x15dc2404a1d84c2 0x2afe3258abe8903) (w 0x222f6c1c30bd9 0x1ce400447418e82 0x2639f80088e73 0x96a39fc77b04b5)) (q (w 0x1e0412d477b8efa 0x1df63d9844084b7 0x11023c0c7b50881 0x1eec22047b38f72) (w 0x1ed63e084da8883 0x171a26dc7c309b5 0x1f542e347b98fa2 0x1f063e785c68f77)))))))) (q (q (q (q (q (q (q (w 0x1e3a2e3c7d30b8d 0x1fa43d3478f8fd2 0x1cfe3f4873e8f4f 0x1da23bec7e90ef9) (w 0x1fac39c47698fd6 0x1dee3f5877a8e73 0x1f023c0c7eb0f01 0x1f9c3a847c18fd6)) (q (w 0x1dae3f3876a8ea3 0x1e823b9c7e70ee5 0x1f9c3d547a18fce 0x1ed63f387b48f57) (w 0x1eb23dcc7e70f71 0x1f8400447ad8fc2 0x96e3f0825a8013 0x1d923aec7cb0eb9))) (q (q (w 0x1f2c3d147658f96 0x1ebe3e587ae8f47 0x1f223dfc7cb0f7d 0x1f2c3a047c38f96) (w 0x1ece3e587b28e83 0x1dba3ccc79b0f31 0x1e6c3af476f8f36 0x1de63cd87788ebf)) (q (w 0x1d323a5c79b0e95 0x22c400b474d8f36 0x112e22580168f37 0x5a1d5c3ab002d) (w 0x212c00b43a7874e 0x1f2e45780168f93 0x5a1cec39d002d 0xeb400b43a98752)))) (q (q (q (w 0x11162228016875b 0x5a228c451002d 0x229400b47cf90ca 0x1f4e44a80168fa3) (w 0x5a3eac899002d 0x227400b47e19172 0x1fa645480168fcf 0x5a3f5c8a1002d)) (q (w 0x1fdc00b484b90fa 0x5e40880168fef 0x115200ac01508a9 0x4c22a400f801e) (w 0x11560e487ba8027 0x1f022e3c1c90b8d 0x7243dc47bb8392 0x1c3432c85ea8f73))) (q (q (w 0x1f0636885030d86 0xbc22efc1d50bbd 0x2c8a408c1d51356 0x187c460486580de) (w 0xb7c500487d8c46 0xbe417981d305c2 0x293c01581f8912b 0x544d848998616)) (q (w 0x2276485800f0026 0x228633084c10d21 0x22962c385910025 0xde4454c3271285) (w 0x22c61938a66915f 0x22e60f582e90615 0x26ae08181130f9d 0x131c591c6430865))))) (q (q (q (q (w 0x9c422e89989687 0x2d162ed85dd0c92 0x2d1e43f83e51111 0x2d2631786730d25) (w 0x145c26c83e70e79 0xedc4654b4b8a26 0x187447f4b4d91fe 0x18744184b4f9196)) (q (w 0x187445d4b519072 0x12d42dc4b5391a2 0x13841d34b558b22 0x2d6627f896116af) (w 0x2d6e43f861d110d 0xe62593c27d164d 0xac405f4b5d870a 0xd41834b5f854a))) (q (q (w 0x2af655e82e716c3 0x2d8e2ed869d0e09 0x27fe26a84d313fd 0xc145b2c1cb0bb9) (w 0x13d427680eb0d46 0x2da636d8aaa96cf 0x2dae10182091401 0x2af61738abd0611)) (q (w 0xb3e16782c504d1 0x20ca5b6c36d0721 0x15844df4b6f86f2 0x34e0698154937f) (w 0x16ca0aac207154d 0xb9c5784b718ac6 0x7140e1822e96e7 0x139409d80e896eb)))) (q (q (q (w 0x4140ac82e916ef 0x2de61fd860c820b 0xc725bdc45d09e9 0x3ac2784b7d85ca) (w 0x2e062b085b296ff 0xc725c1c5971139 0x81c2fd4b858d4e 0xde42b7871e970f)) (q (w 0x2e261fa892c8e3f 0x2e2e2cf85991139 0x10725c6c6a10635 0x81418f4b8f876e) (w 0x3c00987e09723 0x1ac4a54b93921e 0x2e5e1c38396972b 0x21521b9c3730e39))) (q (q (w 0x2e660e181c90bb6 0x2e6e40983fb1039 0x1c1a4bec13d12f9 0xd6a5cec6490c9e) (w 0xcd439f87898f12 0xdf412d8794866b 0x193c19a4b9f865e 0xf6a19ac70d0e0a)) (q (w 0x1c125d0c46d0066 0x167c28f4ba38c9e 0x2e9e37b8708974b 0x1b7c3994ba986a2) (w 0x256e36a895a9757 0x26c25d6c5511139 0x1c6a09dc13b027a 0x13b25d7c293052a)))))) (q (q (q (q (q (w 0x13b25d8c3a3073e 0x2e345d74bb3969a 0x1e1a5c6c2930522 0x147215fc2bf0e7e) (w 0x2ed6370878787f6 0x8c1e087450f49 0x19342ed43c1873e 0xa4c1488320976f)) (q (w 0x2eee149831a9773 0x8c25d1c6491745 0x1c325dec1c50386 0xef43a34bbf84de) (w 0x1142fd47478cb6 0xa541488aa69783 0x2f162e285da9787 0x17725e0c0431781))) (q (q (w 0xdb418d4bc78046 0x18b41fd809c9793 0x2f2e19c837c813b 0x17625e6c6730d31) (w 0x10e42574bcf8b8a 0x192c38c4bd1887a 0x19cc3974bd38c9e 0x2f5e1fd860297ab)) (q (w 0x10ba5ecc6730c5a 0x11ec38c4bdb8992 0x2eda5eec56b0b6a 0x128c20d4bb78c92) (w 0x2f8601c83a697bf 0x1f425f1c0210461 0x2f9600780150026 0x25ca5dfc271177d)))) (q (q (q (w 0x15bc48d4be789ba 0x1b7c339860a97d3 0x2fb61b6871c97d7 0x17725f7c2d9100d) (w 0x11a42ab4bf18b86 0x100424f4bf38a06 0x167c05184b90cea 0x2fd600a83a8893f)) (q (w 0x2fde22c845b1245 0xe1c59d82d1072d 0x1ecc3ec865e97f3 0x19ba5fec27717f7) (w 0x19cc3024bff8fca 0x4c3f34c018c5a 0x300e4728015001e 0x19cc29386c30c05))) (q (q (w 0x1cca602c62d07f6 0x30143018afd0d7a 0xfec370867317d6 0x4245278b2097d7) (w 0x2c864ad86d505d2 0x227425e83c70859 0x147429185970096 0xff426e86df1712)) (q (w 0x301e26e8526980b 0x147a604c4d309d9 0x2cea09dc13b1716 0x249458f4c0b924a) (w 0x106258fc2d1058e 0x81c1184c0d8776 0x1f8e3f1866e981f 0x14725f5c62d17d5))))) (q (q (q (q (w 0x11fc2fd4c119272 0x81c2e2861502aa 0x18b43398a969827 0x305e3398b1f182b) (w 0x147a5dac4dd1769 0xfec2194c1987be 0x12f444e4c1b8c5a 0x11a41ed4c1d8966)) (q (w 0x42460fc5010a06 0x174c3824c21801a 0xebc20c4c2389da 0x309e0098be0984b) (w 0x140c234800f07b5 0x15843d94c298a02 0x15843db4c2b8ad6 0x545c94c2d8ad6))) (q (q (w 0x16844194b93921e 0x16844184c2f91b6 0xacc5244c319196 0xade57782b71542) (w 0x9a2577c4ab0b6d 0x243a619c2d1058e 0x30d632986570e52 0x149a360c6c10615)) (q (w 0x292a61bc12107be 0x30ee5b38c398696 0x231c41882b70ff1 0x20cc15b87fa8ff3) (w 0xb641cd4c3d91ae 0x310616c8802987f 0x2fd61fa83fd17e9 0x256a621c1090751)))) (q (q (q (w 0xf2c21a4c4589ba 0x311e37a87048797 0x10c2624c15d0311 0x85a625c9ad07ba) (w 0x31363048603055e 0x1ae03584c90865 0x10aa2e5c6550b95 0x10aa627c433005a)) (q (w 0x2d841844c5187ba 0x314e025842c96c3 0x1c6262ac4e50755 0x2840614c578de6) (w 0x1b5c37242c98592 0x7763b781dc98b3 0x28e61058a390ce1 0x316e1d9865b0bb1))) (q (q (w 0xfba62ecbb1112d 0x1e8c3ec4c5f808e 0x8c630c65f0786 0x248a631c4ef04ee) (w 0x92a1dec65b077a 0x83418f4c658432 0x11ec23b85f698cf 0x31ae3ee867098d3)) (q (w 0x1c32636c56d0b69 0x165c28e4c6f8cb2 0x19cc316860298e3 0x2f6636f8bd898e7) (w 0x180630186010c09 0x12542044c758dae 0x101a2ffc5ff18ef 0x31e602a84930a36))))))) (q (q (q (q (q (q (w 0x1f3a63dc0e102dd 0x31f60988135158a 0x15562ad84470aa9 0x219a2adc7d70cbd) (w 0x9c04c4c7f80fa 0x16fa013c0c3018a 0x320e2c98c818962 0x6cc0d882b10159)) (q (w 0x321e3668502990b 0x5340a58b07023d 0x322e19388609913 0x52c080806f0f9d) (w 0x4440a64c8d828e 0x3234648c077191f 0x324e4a2886a991b 0x40464ac7cf0272))) (q (q (w 0x324464680eb1326 0xd8c55b4c9790c2 0x2b1c43c4ab7924a 0x1f3c099886b156e) (w 0x323464b814d00de 0x21d419388611922 0x325e414898110ee 0x21d41938b0310c1)) (q (w 0x2c0e64b898110ee 0x323409881350f9d 0x2c0c19388611922 0x51a581c98110ee) (w 0x15742884c8d9326 0x1b5444c814c992f 0x326643088691326 0x325264dc1590f9d)))) (q (q (q (w 0x3ac19388610222 0x20a264ac14b01b2 0x2b1c4354c9d958e 0x2be4566877e993f) (w 0xc9c56388611052 0x19cc58f4acd90ea 0xc9c43b4ca18dba 0x1a1c652c6ed1947)) (q (w 0xe545248861163e 0x21d41638c330702 0x329c36b8ca2994f 0xe041ca8a4910c2) (w 0x329e43a82c71866 0x163428e85ff0e51 0x36408f8c890016 0x5340a586ad0d62))) (q (q (w 0x1bb44e186d71556 0xd7c430832710ee 0xe641cd83851492 0x2c0c43a8ca71346) (w 0xe3409b8c929913 0x4e464f4c93867a 0x2cb4414810b0f9e 0x322443c8c930706)) (q (w 0x364075839b0732 0x21a4367814d0296 0x264a649caab0dd2 0x327e193814d192a) (w 0x43c09a8b2d0719 0x32a619e81151356 0x21ac654894510d1 0x5340a586db01d6))))) (q (q (q (q (w 0xe6c64f88771926 0x26a649cc890732 0x3c1bc880b08ae 0x162c3e788290216) (w 0x25144358139026e 0x16fc2e0855d0a62 0x218c42286ed0d1e 0x21d416c87f110e6)) (q (w 0x327e09080d901d6 0x21e464f8c9510ed 0x52c0a68c931912 0x26c32d870a992b) (w 0x1bb4319886f0137 0xc9c1bc857b10ee 0x202c414886b06ae 0x26ac08781350272))) (q (q (w 0x48464a88691326 0x21140a6814b01d6 0x21e4379887310c6 0x324c16c87f11912) (w 0x324e58881469913 0x21c264ac3b709e1 0x2c0c4338ad9129e 0x327e649812109a2)) (q (w 0xc9c4308a3515e5 0x1f3c3798c9f10ee 0x3224649804b0262 0xedc20c4c9d993a) (w 0x32a60278408993f 0x32ae29085230b16 0x10224bac13712e9 0x148402a848b129e)))) (q (q (q (w 0x1ac436d851d0b7e 0xd2c4a64cad933a 0x246c1b68395195f 0x37c02483aa9963) (w 0x25d40db814715ce 0xdb41bc8829026e 0x17f409b8c189967 0x21c41bc83111052)) (q (w 0x322438b8cb30dc2 0x15d43be43118aba 0x1dfc32f88290fae 0xd2c13b83b1076e) (w 0x12844a68705083a 0x21cc43188750b7e 0x1c6c241855d0de6 0x32744358cb10622))) (q (q (w 0x322402d8b0310ce 0x1a341cc43118de6 0x2b9c0158afd0bce 0x13c20a8083075e) (w 0x16c301860507be 0x1c6a346c4a10b92 0x132c34686f30cd2 0x1b8443385bf1966)) (q (w 0x4c00780828d1b 0x2c0257ec4cb0982 0x19842f34b01809a 0x3276015802d001e) (w 0x54658c6610d35 0x327404187cf05b2 0x1a342c28afd1602 0x172443a86e1154a)))))) (q (q (q (q (q (w 0x1a34566886a8d1b 0x185c30e887110de 0xc4430786ed10ee 0xc466448b0310ce) (w 0xe6c1c28a491915 0x1a3665388750732 0x1b2c4e14acd90ee 0xc4434688789917)) (q (w 0xf944a98828993b 0x253c65388711346 0x2c0c4338c9d10ee 0x2b3264ec31110f2) (w 0x3274435858d195a 0xc46581831110f2 0x1b1c3e7802d1609 0x2b1c4148c7d0262))) (q (q (w 0x218464686d50096 0xc444348c89064e 0x21dc435868d10f2 0x4cc01687ce959b) (w 0x21846468b190096 0x322443b8acd064e 0x3262566c31110d2 0x21a4430899309e6)) (q (w 0x1534572880a89e7 0xf6a63ec6cd0a02 0x13ec2e084610c66 0x21e459b86b918fa) (w 0x26a63ecaab0dae 0x164c41483790256 0x12d443785bf0aba 0x1a41ab87f10c66)))) (q (q (q (w 0x3ac4d580131016 0x140c2a2854b0a9a 0x1bcc2798c7d09fa 0x1aec36b886b10f2) (w 0x2aac5b486cd0d72 0xc444348acd0dda 0x211443a8b031912 0x17ea04dc87310c6)) (q (w 0x144428b86a3062a 0x21c431f886707ca 0x1ba44358a690db2 0xc9c43b89c316d2) (w 0xc46307809b10da 0x329418886cd1945 0xc5602681488623 0x532279c56f14f5))) (q (q (w 0x2840d74acd80e6 0x31f653485b29607 0x2742644c0ff0f9d 0x29a436b89c3070e) (w 0x2b6c3764c8d8aba 0x1b5c4e183870d5a 0x144c189871c95b7 0x2b6c43c84d10de6)) (q (w 0x21b41938877191a 0x21ac18888690136 0x4ac2b485128627 0x21ac26883131052) (w 0xc44434809b10da 0xd9c58e835e8627 0x2b6e3568875161e 0x51c291804f1911))))) (q (q (q (q (w 0x2c3e09b814b15ce 0x2c3c58ec9331051 0x1ba43588adb10f2 0x245c4334adb8db6) (w 0x21bc43480f70c7e 0x1ba456d880b0d96 0xeaa56dc6db0dda 0x2b6c1894b0f80de)) (q (w 0x21b4188832710ee 0x1b4c0fc43118136 0xba4070892b1242 0x12c57983050f9e) (w 0x4344ea8365028e 0x2b6e2b485b28627 0xc4e188831310c1 0x322629084930811))) (q (q (w 0x4d4646c0730f9d 0x32660a3814d0262 0x1a464ec1350295 0x44408087ce9947) (w 0xe5264ccca31932 0x1fc2652caf9124a 0x6ec0df88291932 0x329e09c814a9933)) (q (w 0x31ba656c569123d 0x1b1418285e50696 0x31be36989d303e6 0x32ce433861710e1) (w 0x1f3a65ac101028d 0x31ba65bccb515ce 0x32642d94c6f8222 0x147c027814a9973)))) (q (q (q (w 0x32dc65c855d14d2 0x20a42b785b2996f 0x21e465b8c7d026e 0xc4c4058c990d1a) (w 0x26c436831110c2 0x32644ce8c7c8d1b 0x21dc63ec6cf1386 0x21b4189880b0d1a)) (q (w 0x26e18888610136 0xc4601c85e103f1 0x522189c04f0291 0x12c0a6468d8272) (w 0x32de3e78c99828e 0x308a65cc137028d 0x1e741e14c238de6 0x293c0fc4cbb8e6a))) (q (q (w 0x16ca65fc30b197b 0x1bec38e4cc1837a 0x33162b485ae9987 0xe42663c6d50611) (w 0x2b044894cc9946a 0x198c0f885e49583 0x333653d88289997 0x1f3a191c3230721)) (q (w 0x1792667c0ff0216 0x18cc3734cd18b92 0x42c039814299a7 0x335e26e852299ab) (w 0x42608e81090f9d 0x122266cc4a10d2d 0x137427e44818902 0x1cbc154835e8913))))))))) (q (q (q (q (q (q (q (q (w 0x336e5128387072a 0x1772527ca4f0621 0xb3c1c84cdd876e 0x3386263869a99bf) (w 0x13ba671c4c70b7d 0x71c18d4ce58a56 0xd044d74ce7838a 0x1aa2674c39b072a)) (q (w 0x14f42dd4ceb8de6 0x18fc2ff4ced8a6e 0x33be36d86ed0e52 0x227c6778933116d) (w 0x147409b882d19da 0x14f429f85410a42 0x1d44fa4ced8db6 0xc241748be099df))) (q (q (w 0x36c1ce4cf1860a 0x229c5c3886299e7 0xe84307862b0c82 0x33de3738cf5874a) (w 0x33de67b86cd18b9 0x22dc2dd8a07113d 0x33b444d8cf70dae 0x14dc29e83a30742)) (q (w 0x33de33d872e99db 0xe1439782b5036d 0x33ce0898cf299f3 0x17da67dc6d518b9) (w 0x19a433988a70c22 0x1aa437988b70e52 0x228c1d283a30742 0x2ec444b86d119fb)))) (q (q (q (w 0x1aac67d887b05ba 0x225c679850099f7 0x14f429b8cfb1762 0x29ea67dc5410a7e) (w 0x3840a34cff8ad2 0x33b467d88b29a03 0x218c4dc88a299db 0x183c311861d00b6)) (q (w 0xe7c1d08413082a 0x4641e784fe882b 0x148435585009373 0xe8c1d0895099f7) (w 0x340e1fb860292a3 0x1772682c6dd0cfa 0x7ac1824d078c3e 0x2c5636e8b149a13))) (q (q (w 0x2f5a685c4dd1291 0x188c4314d0d8dc2 0x16c03a8d0f8832 0x1812688c39f0742) (w 0x16443974d13846e 0xe7268bc6791a2b 0x12d468cc015001e 0x347645684631a37)) (q (w 0x347e44d89511059 0x343a690c6d31171 0x1fd40a1805b00f6 0xe7c1d08415095a) (w 0xcfc1b2816c882b 0x228c68388629a1f 0xc140e581f303d2 0xe941cf839d1a1e))))) (q (q (q (q (w 0x343e6798d0119e6 0x2a22688cd111125 0x33cc0a383a30742 0x1072691cc5d1513) (w 0x153444f8d25895a 0x224c43181690c46 0x1dc03a81370fea 0x534573805b00e6)) (q (w 0x34041ce8d231136 0x33b462e8cf3073e 0xe8431184189a47 0x1b842914d27873e) (w 0xe7c0ea8d069a53 0x17246264d07874a 0x7d2695c6e107f6 0xf343e04d2d850a))) (q (q (w 0x34c616a89a29a5f 0x1062699c121028d 0x1b44451861d13ce 0x2a2444d84dd0a02) (w 0x2a26679839f0742 0x218c69ac0810291 0x228c1ce8d0701c2 0x2a2444983cd079e)) (q (w 0x33cc27f8d0f10f6 0xe7403b814c9513 0x534070839d1a22 0x1b844b94d0f828e) (w 0xe941d08b8692e7 0x225c5bf8d0e9a23 0x33b41cf83a31512 0x130468d4a899a46)))) (q (q (q (w 0x33a6674830496ff 0x1cba687c3cd0a05 0x314268dc6790b46 0x4641ce4c51989e) (w 0x124c2914d2381b6 0xe8428a4d378a42 0x1b6c2904d398746 0x316631f8c589a77)) (q (w 0x51a69ec07b0285 0x35060708d3f81b6 0x350e28084690a05 0x5325f9cbf30a01) (w 0x34943fa4d4580ea 0x16c03b80731126 0xe7c4f5860f029a 0x2fcc35c80e70756))) (q (q (w 0x39e366889f19e6 0x22cc35c8cf513d5 0x22cc3668b351512 0x27ae1ce8d231512) (w 0x39a679c4011259 0x33b454488b313d6 0x33b40738d231a02 0x3442073ca891166)) (q (w 0x39c62e49eb8c36 0x33d6367830881cf 0x2dfa669c6cb19a5 0xd043964b7f915a) (w 0x31ec69f4347868e 0x13b444b4d0182de 0xe7c1d1854d1a47 0x34fc55585589a7f)))))) (q (q (q (q (q (w 0x34044e285bb08c6 0x163468f4347868e 0x1aa21a3c3470b2a 0x33d443d8d0185ba) (w 0x5bc0858345067e 0xe941d18d41073a 0x35040b443458de6 0x2b9c1ce4345868a)) (q (w 0xd140d3814701b6 0x118c69f8558834f 0x69c2dd8aab0b7e 0x16fa1a2c347116e) (w 0x22dc0d385bb1a3a 0xe620d3c3450dae 0xd1e15c834586da 0x2a244598ced034d))) (q (q (w 0x15429040e781ce 0x18cc2e541a78a3a 0x350c087816d14fe 0x14f420284030026) (w 0x1b3426e81a70a46 0x44456813918ba 0x147a544c6db01ce 0x13c29144038806)) (q (w 0x4e4375814b0d62 0x2a2654480e70db6 0x1b9209ec13d0a4d 0x14c2914ced8db6) (w 0x1b943668d229a3b 0x1b641cf83a30c56 0x1abc3398c748dcb 0x31d636c862b0dce)))) (q (q (q (w 0x4a68fc6330dd9 0x170429e848d0982 0x1b40a54d3f8b76 0xd0409a81b69a83) (w 0x5a40b685930152 0x225c2a5854d0026 0x4445685371762 0x227c4568d3f113e)) (q (w 0x1bc64e416981ce 0x146269fc0e7193b 0x4ac1d083a30ad2 0x2a2444d8d3f105a) (w 0xb5c4a5451982d2 0x1b425084ad0fea 0x1b9c36588a29297 0x252c209860f0c26))) (q (q (w 0x281c41688b70dae 0xe7c1d183a112a2 0x146444989eb10c6 0x229c544889b01ce) (w 0x1f020b4c1690dca 0xbc417981cb01d6 0x1b96036824e8a33 0x52a3e0c6d11a1d)) (q (w 0xe8c680494b80de 0x25741c84a89874a 0x34fe1ab82f29a1f 0x14fe29f85370a01) (w 0x10c26a3c1150285 0x1afc0d34d4987fe 0x34e444d4d4b8d6a 0x218a6a6c1210272))))) (q (q (q (q (w 0x349e02d806d1a4e 0x353e16e83271a7d 0x349c6a6cd4d0295 0x35466a7880e9a4f) (w 0x349c449806f1a99 0x35361b28d089a4f 0x39c0b48d271165 0x5a60098b7e81cf)) (q (w 0x226c45b8ac71059 0x5a42c285870b12 0x17042dd84c1096a 0xf3427f4b7f915a) (w 0x13940744d27822a 0x354e099810105d2 0x355632180810869 0x218a68cc0131a31))) (q (q (w 0x189431b88a71a22 0xaac1cc4d578c1e 0x5a26acc2c30492 0x5a623184b5115a) (w 0x144444d8aa51a31 0x152c0b485bf0aba 0x22b41d08c5d0a8a 0x34620b4cb7f0746)) (q (w 0xa9434b4b7f915a 0x100e09c840298bb 0x106268cc4e10f81 0xe6a6adc39f0742) (w 0x1bf42a14d5d85a6 0x2f46424d5f8b0e 0x6c40a280490922 0xe941d18cea817b)))) (q (q (q (w 0x1b841fd860a99d7 0x358e32086ec9ac3 0x218a6b2c6cf0dd1 0x2604320889313d6) (w 0x27ae4a788a70dda 0x25ca6b3c4e3034d 0x48418e4d6989ca 0x35b604980c69ad7)) (q (w 0x12cc34c4d6f898a 0x35ce3a8878a9ae3 0x12cc31a83cd0855 0x86c3224d7587ea) (w 0x35e61bc89d89aef 0x147c037848d0859 0x4cc1ce4d7b8272 0xff41ce4d7d8272))) (q (q (w 0x39c6be852301d2 0x17dc0ec8a389aff 0x1aa42ee86f7127e 0x10ec1d0861119d6) (w 0xe7c45588490746 0xb744f588b3074a 0xb742ae8cfc8877 0x229c36e85cd0de2)) (q (w 0x2a2437988b70876 0x2882455c9eb1166 0x20b40dd880f0aa2 0x16bc44d84a11a16) (w 0x19cc45585110b66 0x341c45388630c5e 0x22b41d085cd0876 0x22dc0b4889f0746))))))) (q (q (q (q (q (q (w 0x27ac4598a890de6 0x2dfc33c86989473 0x1fd42a4855105b2 0x20b40dd81bd101e) (w 0x16bc44d84a11a16 0xe8c1d085110b66 0x27b2407c169113e 0x1b7c2908d7d0226)) (q (w 0x6ca4f6c6d109ba 0x33f60908b7f870e 0x226c4a88d39105a 0x355c407855d13da) (w 0x2a2437988b701ce 0x1052407ca391146 0x1f041eb88931afa 0x27ac4598169113e))) (q (q (w 0x105658c84dd022a 0xb41ed806f0739 0x350c4f6c415029a 0x226c26e8d531632) (w 0x39c1d183a10a22 0x27b251cc6d5022a 0x350c58c80e71aa6 0x27b608a86d509ba)) (q (w 0x34e44168cfd116d 0x27b444d8951140e 0x227c07383a30742 0x27b651c855d02d2) (w 0x21ea51cc0490285 0xe72407c80f13da 0x14724f6c06d00ea 0x203c6914cfd8812)))) (q (q (q (w 0x632407c39f0746 0x2a1c4494d07821a 0x22cc68488a30c3a 0x4546914d8193d6) (w 0x3604691c39f0746 0x94445c89ec9b03 0x277a4f6c1eb0da6 0x224c45380810426)) (q (w 0x27b4451861d0c22 0x360452482c11a46 0x183c4f588b3115a 0x228c69388969a47) (w 0x188c30f8bb11126 0x27ac4598d2310c6 0x85c3024d23901e 0x1b7433980a11472))) (q (q (w 0x48445b855d0362 0x34e45038511105a 0x10542e4889b12a2 0xe8c4318d11114e) (w 0x1fd46ab811501ce 0xe841cf8413095a 0x227c4078d271126 0xb5c4f640a182d2)) (q (w 0x104c25687f50142 0x45469388931aae 0x227c407839f0742 0x1b1c4b040a182d2) (w 0x1b5408a880f0616 0xe7c1d285dd0396 0x2ec444b80a11146 0x1acc6bf40a19a46))))) (q (q (q (q (w 0x203c27f8501079e 0x43c6a8441589ba 0x21ec5d8889701d6 0x27b64f588b30142) (w 0x105444d88ab0a21 0x228c21d88a70dba 0x22dc1d183a1079a 0x203c27f82dd19d6)) (q (w 0x21ec5d8889713da 0xb6406348ab8142 0x226c6be8033140f 0x1fd40a281211a72) (w 0x104c02d84a1095a 0x13fc45588931ab6 0x225c407839f0742 0x27b40b4889f1762))) (q (q (w 0x4842ae8b7e82d3 0x254469c8511105a 0x28341b6872a8feb 0x1b74339860503fe) (w 0x1bc437985c9116e 0x187454488a71146 0x28443d83270c2e 0x5a430789eb1166)) (q (w 0x35f44d9839c82d3 0x224c20a81130206 0x2ec444b84dd02d2 0xf3421d88a2882b) (w 0x1aac37084fd114e 0x225c40784dd082a 0x224c050887b1762 0x1fd445b416982d2)))) (q (q (q (w 0x5a444d8a890de6 0xe8c1d080a110f6 0x48418f40a181ce 0x5a608a89a681cf) (w 0x8ca20ac3cd0911 0x138c290443b83fe 0x17a469685e28913 0x10d23fac6b10d86)) (q (w 0x40c68c480f898e 0x22ae04089de905b 0xc2a4a8c0810295 0x169a4d9c1150daa) (w 0xdc0a649eb888e 0x40418549ed805a 0x1ca251cc6d303d6 0x185c2fb4a898b1a))) (q (q (w 0x313c23583dc96ff 0x250418f4bb18856 0x3c00a87d499d7 0x2dca688c8d70026) (w 0x4443ea4b738712 0x101462a4d198202 0x3156370851f0a42 0x348e07f810b0fa9)) (q (w 0x34e60f582e7060d 0x93a4c3c2c1130d 0x1452161c2130586 0x13ec1ee4d5189a2) (w 0x1b743014d57806e 0x2f9e3708be69ab7 0x35f633986dd0c15 0x35fe1b883771331)))))) (q (q (q (q (q (w 0x1d126c0c03903e9 0x29e26c1c0f101f2 0xd040b64a7981b2 0x361e4a0831c9b0b) (w 0x10526c4c33d04d1 0x138c63844158da2 0x4d40a24c718dbe 0x36166c281b09b17)) (q (w 0x1aac6c6c1030a05 0xd5c3844d8f8d72 0x364e1aa87089b23 0x12b46cac1bd0b69) (w 0x25ee2a5897a9b2f 0x1dac0968b9103bd 0x36663c18a430e82 0xd5417882750e19))) (q (q (w 0xc7c02385149b37 0x11dc1f84d9d825a 0x1d445c87c89b3f 0x1f7433748b980da) (w 0x368e1ef85169b43 0x7240e283e50bf5 0x369e582884e9b4b 0x70c2ee83af076e)) (q (w 0x70c66e4da98392 0x4443e44cdd8392 0x15743974dab8202 0x36be3d587de9b5b) (w 0x2f624bbc9770a25 0x34ac42a4db18b92 0x186430f884d10ae 0x34ae30788450c46)))) (q (q (q (w 0xd1e673834716e9 0x1f025bac3e512c5 0x1d2c0334ce789ba 0xc240f18a088e97) (w 0x2f5a504c85b060a 0x11742094bd78b92 0x36b63348dac9b67 0x149a6dac46b07b1)) (q (w 0x13443544db78d7e 0x215a6dcc1c9038e 0x2abc428862b1b4a 0x369631f884d0c1e) (w 0x36ee37985670e31 0x1f226d2cda50dd9 0x36ac0a6813300ea 0x36ac0a34dbd880a))) (q (q (w 0xedc30e8c3a9b7f 0x10146de8dbe9b83 0xc7c5418bbc9b7b 0x217419481c7038a) (w 0x21146958a839b4a 0x21742028dab1b7a 0x4842914bbd9b4a 0x71c0e28329063e)) (q (w 0xf62695cda510ba 0x31bc2f285e90cc2 0x1b4c31485c903d6 0x10344278cdd10aa) (w 0x155c6a6885498df 0x5a46a18da90a62 0x211463786d5022a 0x16ac3708bbd1a56))))) (q (q (q (q (w 0x31be3708bbd0a3a 0x15742c6891d10bd 0x35364ba851d104e 0x1b846a68c6f10a5) (w 0x36ac45c4853977a 0x7ac12882151173 0x215416a81a30da6 0x2114429860f0c3a)) (q (w 0x1b846d2885d1a56 0x32443e44853977a 0x21344b981390266 0x126400947c990a6) (w 0x4e4037851f135a 0xabc52483091b56 0x1b8442d86030c12 0x138c36186c70d62))) (q (q (w 0x214e31683fb0f92 0xc2c54181eb1089 0x370442a84ef01d6 0x36aa541cda510ba) (w 0x7ac124830b042a 0x183c311884505aa 0x21346e088551506 0x133c26e884f10a6)) (q (w 0x21743e486b10d8e 0x34e413447c99b4a 0x84c33188539492 0x17240f582490bca) (w 0x215442282d50da6 0x216c307861d0c46 0x214a541cda510ba 0xb5433182490426)))) (q (q (q (w 0x1b4c0f585e510b6 0x149a429c6290b92 0x4545434bbd8242 0x4544a2884e98df) (w 0x4840a38d2b81d6 0x21440e381c5063e 0x13845904d4d8f92 0x216c5248a089643)) (q (w 0x369442e8329108a 0x282433b86929413 0x337432c884f0daa 0x18bc16a8a831732) (w 0xca4422885310aa 0x34ac6d2885d1a9a 0x28c2504c7c910a2 0x343c4134a838ce6))) (q (q (w 0x2924541885f158e 0x216c16a88530586 0x2044e687c910a2 0x2114504884d0c62) (w 0x369442e8d4d0652 0x1b4c1ae8d388f93 0x1b4c03688b8904f 0x209c4c3863704a2)) (q (w 0xd1a429c85b03d6 0x214c42286190652 0x369442e87c910ae 0x2be40d28a48868f) (w 0x134c35441a5994a 0xfbc3d487810dea 0x142458c884f076e 0x21644248007038e)))))))) (q (q (q (q (q (q (q (w 0x17741d78b990cb6 0x17ec2fc847f0386 0xd1c42a86110392 0x369442e87c910ae) (w 0x27ec3384007838a 0x212412b86f30dea 0x11fc5cc865b10b2 0x18440e485fb0bf2)) (q (w 0x1f2442b834710aa 0x95e0e28da510ba 0x1aa46dc84cf1b4d 0xebc003885104ae) (w 0xd1c42a86110bba 0x369442e87c910ae 0x1e0e481c3038e 0x72616a862f049d))) (q (q (w 0x35c212bc0e7028d 0x71412b43478cf2 0x71c0e182f501d6 0xc9c0e1c007108e) (w 0x21545898856838f 0x18fc319862b109a 0x27c20e2c6ed038a 0xd2c1ca425780b6)) (q (w 0x212624685c08f93 0x1aa2429c5670b65 0x71c42e48578df2 0x7160038847038a) (w 0x2154426862119b9 0x211437686330c7e 0x2da442741c79ac6 0x7160e28851038e)))) (q (q (q (w 0xf620e3c1331ad1 0x132c2df48458072 0x213e26085c0909b 0x21740038327108d) (w 0x1b445d04007838a 0x716280819109fe 0x2fca003c0070385 0xd2c1cd41c38226)) (q (w 0x171e1d285c6908f 0x11523dcc3a50f71 0xe943dd4455874a 0x1eee2348d56874b) (w 0x34ea428c6cd134d 0x45468c485589ba 0x5a636a816890b3 0x2a9a42dc611127d))) (q (q (w 0xb645cb485d8c22 0x180636c860090bf 0xb0a45cc6d70e59 0xd9468342c38c5e) (w 0x269e36a8c20927f 0x305a4f8c11516b1 0x12d457e49fb8dba 0x2bf630a88b49413)) (q (w 0x181e30386b70c15 0x552305c2e91471 0x13844d341558c2a 0x27ee22489fa934f) (w 0x312a504c4c71411 0x23da51cc431006e 0x25ba5acc6190c3e 0x17145074b9983aa))))) (q (q (q (q (w 0x2e8600a8c26941f 0x280260bcaf71965 0xa4c19780cb1782 0xc7c11782f505e2) (w 0x1c10382dd141a 0x8bc13782f09403 0x280610382dd1402 0xb74500801b05e9)) (q (w 0x81c30a82310142 0x192c500c1d50b8a 0x11543544c2182aa 0x49418b8745184f) (w 0x144c48d83e707ca 0xee400380a10a22 0x134427684d1076e 0x32ce0ed82f4994b))) (q (q (w 0x32ea66ec4d1144d 0x81c18f4cbb800e 0x2c1452789b29a0f 0x45437486b90d76) (w 0xcbc198831a949f 0xa4c52285f89a33 0x17841ed4a45852a 0xeaa2f0cd430072)) (q (w 0x1b1c015889900da 0x34ae1f285f69133 0x23ec5f24d398b8a 0x34ee35184ee97cb) (w 0x3536263854d0b81 0x355e09c81330fc1 0x47a6b4c61f10f1 0x16026b8c0110016)))) (q (q (q (w 0x310a6d2c7810f8a 0x310e280811d823a 0x369e36f84e30a4d 0xc7a6d4ccbb09d9) (w 0x13b26d5c12505ca 0x1d3c07d4db99476 0x106a6dec0070e6a 0x36fe1f0896308f2)) (q (w 0x2b326e1c26d03c1 0x4cc65a4acd8222 0x1b5465e89b2996b 0x4546a24cbd822a) (w 0x371e0df85b69b8b 0x155c2824dc9895a 0x372e2228451074e 0x23a26e6c2d5048d))) (q (q (w 0x210a6e7c56f0ad2 0x373e6e788350ace 0x45436a88991b95 0x2fb65f683909133) (w 0x91a6e8c9331221 0x4c43f54dd38422 0x182c4d34dd5826a 0x140c54383da9baf)) (q (w 0x342418486c71a86 0x5326ecc1150daa 0x377608a8ddb8486 0x371412786e51131) (w 0x532372c1eb06ca 0x2044d34899847e 0x22640f5824f0dca 0x8e40a646e5822a)))))) (q (q (q (q (q (w 0x376408a8ddd0dca 0x374c13446e59b8a 0x372c229806d130e 0xc2c36382e917e6) (w 0xd8c1ae83650dca 0x371408a86d51bb2 0x1fbc0df88088dcb 0x6ec0de87ec9133)) (q (w 0x194c55648999132 0x1fda556c6dd0c1a 0x200c009800f002a 0x212642485ba9b8b) (w 0x372e092812d1b79 0x374e36f858d0a4d 0x3766260854f0b79 0x136a55cc3871571))) (q (q (w 0xa1c6c444db8a56 0x6c40c5818d0562 0x10c097452b8366 0x147a6c4c31d0636) (w 0x2aca6eec04b009e 0xc826efc6e107f6 0x1c626f0c3790256 0xfc26f1c6f90ae2)) (q (w 0x15dc4cc4de58f62 0x14126f3c0070ae2 0x212282c6af0d86 0x1c55f4085800e) (w 0x22560038894957f 0x2d125b5c00716d5 0x1c39a4b45800e 0x2600380088e6b)))) (q (q (q (w 0x27fa39cc0070e71 0x1c3a249ff800e 0x1cf6003873c8e8b 0x1e0a3a0c0070e81) (w 0x1c3c24783800e 0x290e0038a428f0b 0x1dea39fc0070e7d 0x1c12d477b800e)) (q (w 0x2d2e0038b4a84b7 0x266219ac0070669 0x1c15f4999800e 0xf0600383c0857f) (w 0x35fa5cfc007173d 0x1c6c14d7f800e 0x1e0038d989b07 0x17664cc83b30bb1))) (q (q (w 0x366607f810b1361 0x2f5a6f4c5310b4d 0x1d043c14bd78c4e 0x1f7e39e87de9bd7) (w 0x37b646f81d510d5 0x1a526f7cd830881 0x9ec34a4df18d02 0x1cd43a44df3850a)) (q (w 0x77c3a0876c9beb 0x3c00987ea9bef 0x11026fcc8f1002a 0xf842094dfb8e8a) (w 0xd7c1cd4dfd8946 0xc7c35285f89bff 0x82c1bb8a0c9c03 0x38160ea82f49c07))))) (q (q (q (q (w 0x381e14582890321 0x512704ca3f0c0d 0x147a705c1391bba 0x37da706cc550812) (w 0x37de17882f30042 0x1cc167808d017d 0x1bcc1798890811b 0x1442707c7090d42)) (q (w 0x1152708c57707c2 0x384e1f283e71b06 0x1b8410a84050c11 0x13bc25189fe9c2b) (w 0x385e1d883b90b6e 0x38662b2855f0f6d 0x30d270dc0f714cd 0x3c5c98e1d8dbe))) (q (q (w 0x38861d88dfa9c3f 0x13fa4f6c9ed07b1 0xd22711c3cf0226 0x13d2712c6bd0d8a) (w 0x1946204e2781ee 0xcac30e82b9046a 0xb5443a4e2983aa 0x253c4858e291c57)) (q (w 0x34344a288e49c53 0x195432986311c5b 0xcac0ea8a2e9c5f 0x38be4858e2f10ea) (w 0x622718c61f1c55 0x1e6c03e80e1012e 0x2b8464c814d028e 0x98407580f71042)))) (q (q (q (w 0x253c7174e338892 0xe3c71488c71c66 0x194c26386909c53 0x23ec3138e358ca2) (w 0x10ec3024e379c52 0x179221dc6550ca6 0x10ec35585e3108a 0x21d4195862300ca)) (q (w 0xae46e2862505aa 0x1944229844f0892 0x253c48584eb0caa 0x38a447d8e37118e) (w 0x21160ff860c8877 0x181221dc2d90875 0x2e3c5f24e2983fe 0x12b403286910c4a))) (q (q (w 0x21d416c8dc5099a 0x113c6fc86510ca6 0xb5446384530892 0x38de3118e2a971f) (w 0x253c48588c7171e 0x23ec3138e2c971f 0x10ec5c78e331c5e 0x253c1c786550ca6)) (q (w 0x2e3e2b3891a8877 0x246a620c4ad1881 0xd5c4104e2d8aba 0x38ce02784069c5f) (w 0x3ac0878e2f1161 0xb7418e8121028e 0x253c485836d064e 0x25ba21dc43b11ae))))))) (q (q (q (q (q (q (w 0x48410f814301d6 0xcac16e831d141a 0x18943024e2f80b6 0x38ee0ea82349c73) (w 0x2c1271ec6290bc9 0x32641848cf10d8e 0x344a71fc6d5022a 0x344e32a86530482)) (q (w 0x390630280570c05 0x140c5f08d130622 0xc2435d86c705d2 0x19543298261060a) (w 0x194c72043118daa 0xe3c71f4be18caa 0x52a720c43b111a 0x3ac2774e4380aa))) (q (q (w 0x8bc35381cb060a 0x8f443a8aff0636 0x183c44682b903fe 0x239458881429c8b) (w 0x1834202804f00aa 0x19543298be11c8a 0x2f92722c8d706da 0x112422986d31b82)) (q (w 0x3542723c8c7089e 0x10941fd88e514ea 0x39261ef890b1c8e 0xc2436480df0f35) (w 0x37e32a865716c2 0x3924306823d042d 0x2d8632a82650ca6 0xc14724cb1111c9)))) (q (q (q (w 0x85c72382371a1a 0x9943298b610c0a 0x390446b838f0caa 0x253c485843b111a) (w 0xe3c7208e4501be 0x37e4a7843b111a 0x2d863db87ab07e1 0x1aac3708e490611)) (q (w 0x10ec446838f01be 0x7e206fce4111ae 0xc12689c2611a26 0x1ee42e68d131622) (w 0x15c43548db90f6e 0x17bc456864709a2 0x1bcc38d84830016 0x101409e4d139236))) (q (q (w 0x15746898c03027b 0x994387891b071a 0x114c227844904ce 0x2bfc18d4d1386da) (w 0x18340ff821510ea 0x391632a8653080a 0x20fc7228add11c9 0x243c61a83870aba)) (q (w 0x235c4a7836d1a26 0x223436382db1c82 0x37c35d838f0876 0x323e5798c8e986b) (w 0xba461a879b071e 0x37e21d888d01be 0x2c4a21dc329045d 0x2c4446b4c35840e))))) (q (q (q (q (w 0x81c18d4d13822a 0x53411f81f89c83 0x323c1308d13060a 0x38c3cd4e45871e) (w 0x3264723c1470612 0x323c72286d31a26 0x18cc0fc4e45871e 0x1aec18382411c93)) (q (w 0x98436786ed0dd2 0x8ca120c38f191e 0x305c57f8e4b840e 0x16c037806d10ea) (w 0x32d43cd81390296 0x9044858e451806 0x113c22482b9191e 0x37c481838f08a6))) (q (q (w 0xe3e16e8e408483 0x141a720c36d0656 0x39047154507864e 0x90444680df1206) (w 0x52c06c814c9c83 0x3936192838e9c8b 0xc72727c24510ea 0x235a728c875064a)) (q (w 0x239436b8aab128a 0x1e6c09a8139071a 0x52c0a68e4501d6 0xdb413382651c9e) (w 0x90444680df1206 0x37e720890b0dda 0x48416e82d51ca1 0x22341b680df15ce)))) (q (q (q (w 0x186471540df8482 0x246c2ba8abe8483 0x5ec4634e2b8e36 0x114c22782d91b8a) (w 0x19542f183af0892 0x194c32886910942 0x37e46e388209c83 0x27542298449089e)) (q (w 0x12847208e350852 0x178c2f286911b02 0x1954328865304c2 0x113c16c8dc510ea) (w 0x2aea720c44908a6 0x194411a841d0396 0x1942568aff0caa 0x114c22784491bf2))) (q (q (w 0x393e0328e4a9577 0x18d44638abb02a2 0x371443a82b91c82 0x1124229844f05b2) (w 0x2aee68f890b0482 0x1482720c0650469 0x159c41f8c03026e 0x37e42d7855d0ade)) (q (w 0x18d43488e350942 0x114c22784490ca6 0x393c4634e358ca2 0x195c395890f1c6a) (w 0x1b4c446832b0ca6 0x90455d86ab0d62 0xb646e28d1f1216 0x114c22784490572)))))) (q (q (q (q (q (w 0x1e6a120c87501be 0x2aee722814b0272 0x1caa120c24111f5 0x344c1854e358dae) (w 0x10ec0e581d5111a 0x40c3cd4e4f8572 0x23941038e4e9ca3 0x1cac35586bb0dbe)) (q (w 0x38d448588750c2a 0x90432b865301be 0x394e1bc83209c6b 0x20fc57f8e55840e) (w 0x392a72bc121026e 0x21d402d8e4b8652 0x185472b82b90296 0x38d448786e30482))) (q (q (w 0x113c2298c0310ea 0xd3c3c14e578892 0x754103822e9cb3 0x90430a82b91cb7) (w 0x2abc6014e5d90ea 0x397e224844f08a6 0x242c72f8e5d1119 0xc9443a4e5d9cae)) (q (w 0x397c6b2888c9cbf 0x395c48586db1cba 0x114c22784491806 0x1bcc6528ade9caf) (w 0x113c2248df90ace 0x170272ec8d708a6 0x24ac72e85590d1e 0x395c2298449149e)))) (q (q (q (w 0x1b3c37486bb0dda 0x1e6a72ece35121e 0x52c7228c91026a 0x3784725883f00b6) (w 0x2c4c46382070c2a 0x38d448782410572 0x397457f890b1cae 0x32f271ac875040e)) (q (w 0x44c0a64e5792b6 0x81c192822e9cbb 0xae471a888d03aa 0xb5443a82410c2a) (w 0x38d636e872a8483 0x231a72fc7451bc9 0x1e145ff4c419882 0x17ac01b83d897ff))) (q (q (w 0x194422486d3060a 0x3ac0a64e618caa 0x9044a789029cc7 0x2f940328e3a9ccb) (w 0x183c3168625118e 0x38ee229844f0892 0x181447d86ab0bc9 0x8d40ff81cb03aa)) (q (w 0x38dc0328e678466 0xb646e286510572 0x242c16a88750656 0x195412089030c02) (w 0x194c224844f08a6 0x19443298e669cd3 0x36042f14e678caa 0x195432882610bca))))) (q (q (q (q (w 0x87c731896e9b03 0x180448582d510ea 0x90448186530caa 0x36045f28e4f00b6) (w 0xbb430289370d56 0x39a44638d0d11ca 0x1804485832b1cce 0x112422784530caa)) (q (w 0x240c16a88750ca6 0x85a49bc2b90482 0x17943558be197c2 0x8bc0e581d511f6) (w 0x99415c893703fe 0xb5443a832b0ca2 0x90448186011216 0x181249bc6530caa))) (q (q (w 0x23ec6c086ab17c2 0x99416a89371c62 0x240c300890b05da 0x24de32986550482) (w 0x37125f0c4d90d51 0x112415c82d91c76 0x9044818453089e 0x360607588b09a1b)) (q (w 0x3432718c10b0285 0x240a686c90b0656 0x343471dc2410c56 0x144a49bc93710ea) (w 0xb5449b4d0d824a 0x393e71a890e926f 0x398e3298657158e 0x399e08081110f35)))) (q (q (q (w 0x39a602a8051036d 0x404735c131028d 0x39be0a8809a9cdb 0x39b66488e6d0751) (w 0x4dc5738cb50751 0x39c473684069ce3 0x40c0a34e6d889e 0x39b449b888c9ce3)) (q (w 0x37c73188e49cdb 0x39b441f82411206 0x39b62ac85ba9cc7 0x323c573836518f2) (w 0x114c2248cb50752 0x9044818e6307f6 0x50a63cc937111a 0x7cc1d481330202))) (q (q (w 0xedc47d86d30bd6 0x106c209805b075e 0x13ac63c88f11882 0x22341ef86550ca2) (w 0x39944858e37126e 0x240c73183fb118e 0x25347274c418482 0x21641888c798696)) (q (w 0x24dc4468c4111ae 0x240c06f86530cae 0x39a441f43118482 0x37c4b189530aba) (w 0xc4420288e507be 0x22324a9c2411206 0x15402789371a8e 0xc464a988d70622)))))))))) (q (w 0x8f410b80530629 0x994329860d0c06 0xc4412089030caa 0xc5649b888d022a) (w 0x1b741848caf121d 0x1b5408a83150d76 0x9044818937111a 0x62b)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1182075622925584638699550909830532008532656132),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,62871669684270893469147278),(53,1044945627757289607),(66,17613853160286055607486426072746197009),(70,8633913991144248819845),(77,11274756136),(78,1040455773166575782),(80,67),(94,8191295708470671753364),(105,10404368998033204142103),(111,15772147889),(115,83016886403110),(130,968373436358566035),(132,7859128219301800099880),(139,9003038028203050729629),(142,959376134184804486),(157,74961333834901890245099640),(158,74357461301979076927676551),(167,36874525164759746403885085),(168,15099961385),(170,60480052568105),(176,9224371956933029240979),(180,120960709206197),(189,3837283095438514528273),(209,1040457422433992870),(210,17114677429),(211,1108007568553951367),(225,73752740119739232385466501),(226,66498779337645890406162580),(227,127008023060627),(228,127004935766152),(238,15089670863666976956420),(239,10773348923201055662084),(240,10773348927599370608644),(263,10847144907794660253702),(275,8523726910),(288,15772033127),(299,10066501641),(301,1806001728584532012),(332,30789681405967),(347,128655008456849),(351,3910970979345934680080),(353,127005338443912),(356,936844940431990924),(359,128655344148625),(386,103366241058964),(391,1013430327111630998),(392,15772213425),(393,109411474505863),(394,15772328113),(401,103365905211486),(410,486417350145703964),(418,1441855),(419,1148545462221480112),(431,128655545450653),(432,1053946228801650845),(436,679996),(441,572024229194063903),(455,463904850238152745),(462,80273342496835),(466,216060880781411),(467,108311694327940),(468,109411205955716),(469,116008275722372),(470,124804368744580),(478,6778691661),(480,25390246441303524251942918),(481,11953940561512800755716),(482,11953940565911115702276),(485,8560226111637156855941),(492,954875284611965060),(493,1026932878649892996),(494,1026937276964839556),(503,12027664488512367419398),(504,12027736546106405347334),(505,12027736550504854511622),(513,122060220784775),(515,963883583378350214),(516,1035941177416278150),(517,1035945575865442438),(522,1031445275377049801),(523,1540159),(541,4464580466589988864036),(544,15053020595190753755202),(546,112709740839044),(549,113809252466820),(552,120406322233476),(554,224307217989731),(576,38387453479846891496267846),(579,968384434159108228),(580,1108007568822427798),(590,131401304367238),(591,1040449725315408017),(621,14757823148216879308818),(628,981902380739747986),(633,69825498177565),(639,120960574849172),(642,1022438075987951764),(643,66524614664214),(652,69218862368651436592898098),(655,122060220711062),(658,1013428127551529110),(661,579423041885830131666939723924),(671,1098998719897100436),(682,123160135106716),(685,1747456585514975276),(739,222108194734179),(741,15436906723),(748,1204384537726240838788763832915610642992709676),(751,3984965149812410720297),(752,604185166959516967586600624276),(755,1062977070777794724),(758,1416241616446957777359287366143593590917480452),(767,1076488417469587590),(768,1121527164670107874),(771,1071984270166769830),(773,125906229469331),(815,1639370194458083372),(819,130307430383788),(823,1648378493358686254),(824,1648386740299874350),(832,1144045712428351662),(837,516157),(838,118207433212039),(864,1130537659036631188),(882,123159597981865),(886,2040040),(887,12950091770787864870978),(896,139654822838458),(911,69826371133471),(912,139654620708924),(919,140203706269886),(920,7896021713497137275014),(922,1751936540138848260),(923,140204578291884),(924,1769950938648330244),(925,8302039248048467902494),(926,1787965337157812228),(927,1751958533056086060),(928,1823994134176776196),(929,3318039),(930,1842008532686258180),(931,57181383336013),(933,15089760920264280948740),(934,3350797),(936,3252501),(939,1143996227424780340),(940,3350807),(942,3318043),(943,3350811),(946,3318049),(948,3219749),(949,3252517),(951,3350821),(953,3252519),(954,3285287),(956,3350823),(957,1769972931565568044),(958,14352044320389790793794),(959,15705014431),(960,14499618272979467206722),(961,1819512527466643500),(962,1842030525603495980),(963,9076838537839242789065),(964,14314948152665208881180),(967,3187007),(972,3350847),(973,129202415255684),(975,3219781),(976,3252549),(977,3318085),(979,3187015),(981,3252551),(982,3285319),(983,3318087),(985,14942340130748496445506),(986,14647120165776485146642),(987,14610298737421724516418),(988,218259904036963),(989,125359158239381),(991,3318097),(992,1031441426750709908),(993,3318111),(996,1556541),(997,80273342496875),(999,756685010740740136),(1000,1026900988382969956),(1001,900800198816596040),(1002,954843394345042004),(1007,1652857348336697348),(1008,1143994578694602878),(1009,1819515279198765102),(1011,963850593599782998),(1012,1035908187637710950),(1013,1008886589873487968),(1018,70126147096801536703266948),(1019,657604719426961424),(1020,900819436108496912),(1031,1044958822098567304),(1032,31435797858561011640344617),(1043,125906632220841),(1046,125908377215123),(1047,711649014467035166),(1058,9076870067985174806567),(1059,1441853),(1060,15101296847),(1061,810728206269186100),(1062,15101313169),(1063,15101296845),(1064,1121517267924459668),(1065,69825498636320),(1066,1121518367436087446),(1067,572011034853392434),(1068,99515802632276),(1069,544992186539229222),(1070,544996034964398118),(1071,140200350310545),(1074,127008694149255),(1086,1026930674324283433),(1098,17613609731753707957505723451719188486),(1100,711654512695975969),(1102,1117012568181407864),(1104,1071984270032773325),(1106,9408893443614701092999),(1108,544983387828822047),(1109,13490266278),(1111,572023678968438815),(1112,66524480446484),(1114,468430992873914404),(1116,1148555360644874430),(1161,463922444504809545),(1162,463924093772251215),(1163,55531042054164),(1164,846776247090651269),(1165,8523595838),(1166,8523595807),(1167,51682885672982),(1168,779213455781740692),(1169,7248453700),(1170,140203437580460),(1171,69825297276990),(1172,108313439240333),(1173,134152566751389),(1174,1148536116574019782),(1175,3837386676579871277078),(1176,463922444504735766),(1177,8523620383),(1178,136904768676053),(1179,15772033077),(1180,140203706269907),(1181,67624126316566),(1182,572008833883766806),(1183,120958427046042),(1184,51682885394454),(1185,391847256200224799),(1186,5839167508),(1187,1148539965200285846),(1188,140202162667679),(1189,13490110599),(1190,1040444),(1191,2040039),(1192,13490266262),(1194,69824827531295),(1195,135802303979668),(1196,9002970490153102114949),(1197,959382182841196677),(1198,128655679651999),(1199,495453140528439366),(1200,120960574963893),(1201,51682885673030),(1202,136905573253192),(1203,1148505326489878670),(1204,54407196473381263413510174),(1205,468429892154327076),(1206,73753182891143743537709225),(1207,66524010545172),(1208,74357498236005668642955430),(1209,1040449725517078678),(1210,1108009217821393055),(1211,572017632124526614),(1212,846776247359185044),(1213,9003024534998502449353),(1214,999917328266420359),(1215,8412724170455587283040),(1216,2040009),(1217,81919253839900),(1218,14462634679850460397574),(1219,128655344148649),(1220,954868135906754644),(1221,990909029768831124),(1222,1540265),(1223,15101296841),(1224,136905774579798),(1225,756686656652083240),(1226,900801844728102964),(1227,1116974629257904180),(1228,262470492037476332793191841836),(1229,140203773083820),(1230,16712106199),(1231,1098988268294946888),(1232,1103491867922202676),(1233,17114202271),(1234,1108020212937572502),(1235,1026937826452086931),(1236,1148541610709139598),(1237,959359089606967336),(1238,1044947826982305928),(1239,1053947328648847525),(1240,1116972980930379896),(1241,117110136520868),(1242,959379434061930643),(1243,127554691563656),(1244,990909029500035205),(1245,47834460618772),(1246,1013428126947205270),(1247,69825498669118),(1248,46733808001044),(1249,17114800372),(1250,140202833739935),(1251,1144019321397502110),(1252,1040442026653720711),(1253,1053966021823094981),(1254,1044934630963486856),(1255,1556649),(1256,1148553161353183422),(1257,1031423832416747653),(1258,12147990664),(1259,118207634505758),(1260,83021986971678),(1261,1071984266475577509),(1262,127554691580040),(1263,110512261349512),(1264,74357940935342691024781490),(1265,959379434061930644),(1266,110510986133649),(1267,1212425),(1268,13490110609),(1269,9371954918370355814558),(1270,116561924391109),(1271,12617900199),(1272,990909028157669508),(1273,9126993941),(1274,10537205893),(1275,8560320698775009566884),(1276,252230719546621981),(1277,140203236368585),(1278,274854729019115366590001463342),(1279,262468981064678267941168398340),(1280,3911173669917139836969),(1281,32989107363876),(1282,2150183033198643116711202311913476),(1283,114358941221000),(1284,8634089656273023074441),(1285,1098977826827305021),(1286,34088618991654),(1287,3837386693623106936873),(1288,31435797804513967284232230),(1289,10404224882845128286229),(1290,1040492),(1291,46734747541533),(1292,3726683702386955296809),(1293,12752126013),(1294,8781695134059420057773),(1295,130857454665901),(1296,8781704148957202612428),(1297,14966071328),(1298,128654672912541),(1299,55531042127945),(1300,136905708339381),(1301,1941626),(1302,9187541525778134745284),(1303,382836758209134612),(1304,8781704148957202350252),(1305,8191210155471250104470),(1306,1548410),(1307,8412616116498780954676),(1308,70126110207819738898407560),(1309,8187912261),(1310,15839396015),(1311,8634116660276118233255),(1312,1026930671908069381),(1313,1783483730447679532),(1314,3837386668882820194342),(1315,7248453652),(1316,128655545508014),(1317,5704810556),(1318,9408830389920510238877),(1319,9187577555123835412648),(1320,69825297104947),(1321,963857190199500886),(1322,579423947990079194407487381654),(1323,572010484829167686),(1324,30789882658838),(1325,130855843790957),(1326,391851654246613014),(1327,8560320698775009263749),(1328,47833453846550),(1329,8117414156583860076691),(1330,491571),(1331,32989107363860),(1332,9371909852130196578344),(1333,9933226007),(1334,114360551874702),(1335,8117553784115361456276),(1336,7010478906672111837326),(1337,1228821),(1338,1114135),(1339,382836758209249309),(1340,999886538451083406),(1341,53332622434333),(1342,1108007568553975958),(1343,9076897086833086128283),(1344,10067542025),(1345,77077655121621228402901164),(1346,2555846082063747991168796903096350),(1347,13490266260),(1348,9408965512754617917655),(1349,67626274054214),(1350,53332622417937),(1351,1071984268556165296),(1352,1098996520874180756),(1353,47834460495901),(1354,123709488234655),(1355,130857454641328),(1356,1026918033095172228),(1357,15101313231),(1358,67076987658269),(1359,4058752127208035762198),(1360,128655612616849),(1361,140203437555857),(1362,15101255887),(1363,495453140528439334),(1364,1013420430366113928),(1365,16712122581),(1366,77077544414117043620905126),(1367,16711868597),(1368,9076811512392852299974),(1369,1108009218089869510),(1370,3837377677628094578708),(1371,1148546560659202196),(1372,1148555360443572383),(1373,129207045783684),(1374,9003038032051945513128),(1375,314470321470415540720478142508),(1376,31435871762645741338148902),(1377,11208409223),(1378,134152566751365),(1379,8523538463),(1380,8560329696077853819015),(1381,1148541614467727510),(1382,12147892357),(1383,123709018448029),(1384,3800484189480675614761),(1385,15101173917),(1386,123709756727453),(1387,123709823754441),(1388,463918595878494230),(1389,53332152680479),(1390,51682885672991),(1391,136904970149960),(1392,13490167941),(1393,1026919677798326313),(1394,8523259933),(1395,1228933),(1396,136905708339429),(1397,12752117927),(1398,3837386685926659637270),(1399,53331481591825),(1400,75564874335441879278280861),(1401,103366240837765),(1402,8117414171977157157012),(1403,1035937873579024425),(1404,1482925),(1405,95668787273879),(1406,463926291520102436),(1407,136355212894249),(1408,9076843046387410083975),(1409,7010550965365929853073),(1410,117112082825397),(1411,117658348609669),(1412,9371792768440791842974),(1413,9408911461310067622054),(1414,124807187701924),(1415,950370032092782724),(1416,9999933525),(1417,463926292795432998),(1418,140204511650014),(1419,124806717800596),(1420,118211795779765),(1421,1148555360443285679),(1422,756691607340458024),(1423,1148553160883519665),(1424,959377233696587923),(1425,936859236700594312),(1426,128654673019039),(1427,1148555909729329329),(1428,15101296735),(1429,123709823115326),(1430,103915929854108),(1431,9076870068535266418886),(1432,9150539889657476718621),(1433,9002970490149545255045),(1434,1098995421160833157),(1435,16577634437),(1436,136351521906729),(1437,1148553159809417388),(1438,1148555360443547711),(1439,77078097852481245260644511),(1440,125355601207437),(1441,1013420430365892744),(1442,17282012711237326575327518455906025508),(1443,8486403092793753395252),(1444,1148547662855143593),(1445,119989355976491107170304004),(1446,9371972920119111884869),(1447,9371972920119112179817),(1448,8412616104406569263134),(1449,8412670170691841892436),(1450,140202833838287),(1451,959382732328190084),(1452,1035953266741813289),(1453,8412616116501197168692),(1454,17114202287),(1455,860283745827127432),(1456,2150187984958800258232302042628102),(1457,59380608049188),(1458,743151119899574340),(1459,6936790980428728803396),(1460,16711868629),(1461,2150190453584585897409895756611588),(1462,12617908287),(1463,954849990944653375),(1464,53332421115935),(1465,77078245219249011094184093),(1466,463922444504834121),(1467,7932901679850289528979),(1468,74357719596934553157574822),(1469,59929088598036),(1470,34088618737683),(1471,4464607518428148342854),(1472,69825498669088),(1473,77078171589914098054824056),(1474,45633893761046),(1475,468430992672604201),(1476,1148536116574019785),(1477,9150589481488032718968),(1478,69822746861615),(1479,69825498636350),(1480,252229069675085831),(1481,1144034165945630846),(1482,7674750854955969683591),(1483,140200350449823),(1484,544991083806138388),(1485,7932996253789706584092),(1486,876604),(1487,38085074311364760144543774),(1488,8634058124478226407589),(1489,107),(1490,968387732626989206),(1491,491579),(1492,483357),(1493,9408965508355497582782),(1494,74961555258889419034435704),(1495,69827176046639),(1496,71637415128354257066598598),(1497,9371972920119111884882),(1498,1040453574143418569),(1499,58830852235300),(1500,30789614297110),(1501,252229070212161574),(1502,9076798001593970114583),(1503,401453),(1504,468430992672219143),(1505,468430992873758767),(1506,486445941273698340),(1507,3837377684772437008389),(1508,105007118958630),(1509,11732696752056516853790),(1510,1148545463832150192),(1511,486445941273698372),(1512,1513259508011958288),(1513,8523702366),(1514,140203236507838),(1515,9076870067985376272585),(1516,1148544913740849353),(1517,8560194582591139094664),(1518,572024229395554336),(1519,3837359659931050491912),(1520,549493036447842323),(1521,31434137529985090864611333),(1522,1026940575633997924),(1523,1040449725718405270),(1524,69825498431519),(1525,9408879931166014644392),(1526,846773495492722782),(1527,139649856028688),(1528,1022374296796299300),(1529,73752740119739232385466516),(1530,70730204196258027646017668),(1531,5704917069),(1532,1148553159809400991),(1533,269902968788186869195566759980),(1534,269902968788186869195566759997),(1535,33551602663459632861003820),(1536,9408947490108965724326),(1537,981902380337037398),(1538,77078171553884201188122744),(1539,9076798001594171441302),(1540,6107603012),(1541,1148553160614985900),(1542,3837377671030823256069),(1543,3837386668882283233288),(1544,9408947493956988100806),(1545,56631627472937),(1546,1148544912331448496),(1547,1035937876733272169),(1548,122060220317767),(1549,1040449725382860936),(1550,1117012568382709880),(1551,73752887671172173986431108),(1552,463926290714894377),(1553,572014883815202898),(1554,887266306096152584),(1555,15053092659383337893938),(1556,4949487368146208599243965603578004),(1557,122408425186410819356295234),(1558,119688342092277903713206338),(1559,8228216247351033626654),(1560,8228216240753963761694),(1561,15704998065),(1562,463926292795433001),(1563,9076798001593969074199),(1564,12684271684),(1565,815208713937395780),(1566,954862632442249232),(1567,1540241),(1569,73752592523266994566766726),(1570,968391031363379333),(1571,884827),(1572,8080520668436440973452),(1573,70126110207819738898301060),(1574,74357498236005667501834374),(1575,1044949476249747589),(1576,70126110207823587592184006),(1577,7674750867053080666247),(1578,1040453574142902404),(1579,8523726942),(1580,140204444647625),(1581,468429893161033801),(1582,1071986467646464175),(1583,12027664488512367419431),(1584,32946918275626545650696196),(1585,269901154846019095143719149629),(1586,574473697957081921931403395206),(1587,463901551300362247),(1588,468430992672694351),(1589,1765480330611507246),(1590,436893149621911583),(1591,117111478722729),(1592,140202431144134),(1593,9408947490108965724358),(1594,17114800359),(1595,1076486768202145926),(1596,9224444022774209953981),(1597,981886983952621719),(1598,9187293792605397385245),(1599,756684461185761320),(1600,123709957988553),(1601,123708951306399),(1602,67102983763327300746215558),(1603,1121513419298078868),(1604,609136020496080754009288392838),(1605,17114800357),(1606,6198763614035793461288),(1608,13490364549),(1609,10067042389),(1610,454910297112125460),(1611,122601385640006),(1612,1212551),(1613,50780751195580227617062952),(1614,13490184327),(1615,3837377677628094857224),(1616,140203437908145),(1617,10671497351),(1618,4686022485559650984009),(1619,14429520007),(1620,1035941177416278153),(1621,609136020865038158979241525385),(1622,436896998315253782),(1623,1548415),(1624,1044961021591658672),(1625,3726494533608875917317),(1626,14429888659),(1627,756686111057674280),(1628,14429708436),(1629,247610980104290664207699984388),(1630,8412674663849934520452),(1631,73752887527039391577047172),(1632,53332622434321),(1633,69825297104955),(1634,53332153073695),(1635,959370086871089300),(1636,12752126074),(1637,9003056068993060610221),(1638,6198817630840156389405),(1639,756691059061342248),(1640,9003074085041173471396),(1641,16712122597),(1642,86321730297989),(1643,1108003720128938134),(1644,130857722839121),(1645,1148546562739396765),(1646,55531176370249),(1647,1053946779027325073),(1648,1062977070509400240),(1649,15101313225),(1650,52232909922324),(1651,1031442526463664276),(1652,1053945679045681300),(1653,423386197487042582),(1654,136905574121687),(1655,11342684293),(1656,9002898420463094104198),(1657,1148544913002610895),(1658,1121499673456427156),(1659,140202632265903),(1660,1148539962515513494),(1661,67103500524395383366008980),(1662,609136020754357694537387278470),(1663,53332152672285),(1664,67076786634805),(1665,74357719601440902302261449),(1666,9408884439714182586569),(1667,463901551300517910),(1668,1031427680908943508),(1669,140202162692255),(1670,51682885648403),(1671,1053945678710276255),(1672,981901280825409620),(1673,129204764188759),(1674,1148548761964372158),(1675,140202833731774),(1676,33539064528934),(1677,140201625632927),(1678,9076766473646993891463),(1679,2040037),(1680,1031423831812767891),(1681,954849442665644116),(1682,3837359656632179630088),(1683,1031445275242733749),(1684,1040449725517054102),(1685,4058752127208774099017),(1686,1067452079008948356),(1687,8449568162991530213436),(1688,17114144927),(1689,1212439),(1690,110512261218452),(1691,1108003719927685270),(1692,4058752127208975425609),(1693,6644473876),(1694,92918800089233),(1695,252230719546564628),(1696,11342626951),(1697,1098995421161300116),(1698,11342610565),(1700,8560329692229227577479),(1701,138003609215111),(1702,123709353959581),(1703,66524010487828),(1704,47834460635158),(1705,118209647952019),(1706,114362699776169),(1707,1144032512986611838),(1708,127555094257828),(1709,9408911461862038323398),(1710,12617851025),(1711,9408852908469007302810),(1712,8781695141207319584934),(1713,2039977),(1714,16712122549),(1715,1108007568822427783),(1716,9371702663459204046949),(1717,83017289105458),(1718,7674768869354344947848),(1719,923334691171475592),(1720,954862087519248519),(1721,2597141),(1722,1031442526463713481),(1723,9150634525732254580777),(1724,680116120023908415),(1725,7933032307332180639879),(1726,1148545463832068262),(1727,314468809833471633322033012780),(1728,81921736933429),(1729,15089819494550180372486),(1730,549711270947250233615007760526),(1731,423386197889843222),(1732,84023517582451372263194642),(1733,87421107634311),(1734,1098995421161226387),(1735,135803981824147),(1736,8187715613),(1737,8187715629),(1738,436900846270406673),(1739,436900845800644625),(1740,1116979029250982008),(1741,30789882757165),(1742,391858251316477959),(1743,12027736547755672788998),(1744,1765472083670319150),(1745,109407715909654),(1746,2555846082366163931527589801771038),(1747,9408839397120100843670),(1748,2028451434957629088536018175442948),(1749,47832514215955),(1750,140200484135007),(1751,3006791),(1752,1148544913942175945),(1753,4021858626415561875526),(1754,1067469673342738564),(1755,9261373532570748764310),(1756,67075914219597),(1757,69826371133527),(1758,19949194611137382822494212),(1759,3837314627233714348040),(1760,815218059786231881),(1761,10773348927599706152964),(1762,981897982155816976),(1763,53331682893841),(1764,53331213131793),(1765,26296571781038489540403204),(1766,92919873962120),(1767,1144031963700273247),(1768,1144050652847808543),(1769,9408852905719624155286),(1770,1008893737839919200),(1771,959376683940782227),(1772,123709957972125),(1773,128104447385748),(1774,122060220211335),(1775,1040455223679312073),(1776,572004985190268959),(1777,69826371084375),(1778,15053002574194771812358),(1779,2576128491667288936085707345477676),(1780,9371954918371362455710),(1781,262463237744553761983627837444),(1782,8412679160296561352741),(1783,2150158272886700134584118252052486),(1784,628944875140655635248625090734),(1785,1071984268623061157),(1786,1193490186344906756),(1787,16616688734915021052845882554951286790),(1788,1008926177124515936),(1789,262470492037476332790507159556),(1790,3837359664329499680836),(1791,128654673035421),(1792,4058752127205955125270),(1793,572013781283414063),(1794,3726494533608876089364),(1795,1067474069576982676),(1796,589330189420618157237992784041),(1797,122060220301447),(1798,67103316016415098771914884),(1799,1144013265425596436),(1800,572004986935435337),(1801,2028486098790218399601680219283477),(1802,8560329705974398263431),(1803,2150175604047065630942030943387654),(1804,119687567288493311217205314),(1805,382838957433856029),(1806,1148547112495669374),(1807,67103426737415239834312830),(1808,17614096571487847391846150224063021060),(1809,120960574890117),(1810,1022421581635739802),(1811,46733808017437),(1812,9076870068535266394151),(1813,2576168108165991834075945559752735),(1814,14966317118),(1815,544969643329396745),(1816,86321730224261),(1817,963883583378350217),(1818,1148555359906750654),(1820,9076870067985376362662),(1821,136904970150065),(1822,73753182900152593737392292),(1823,14295728309),(1824,31434764786843090300469265),(1825,13355778183),(1826,1204360),(1827,73753145812983268827512964),(1828,9187527981989809660036),(1829,4464580496827028414472),(1830,56629010014249),(1832,1058463020420743300),(1833,571987941552021526),(1834,4685936896272922566678),(1835,68916630976875698041798824),(1836,14905446626656480772140),(1837,31435871794153894957154345),(1838,14295302277),(1839,252563344724350999821138575364),(1840,71032841466018307771900068),(1843,129204764188806),(1845,10671521939),(1846,8302034752147570655388),(1847,15100870713),(1848,14295416979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23946578b110611 0x1aec36e86e1121e 0xedc47d49538d56 0x25cc4638e611883) (w 0x13bc47284f5099e 0x99410b80531a26 0x38ec57f822f0396 0x8f443a82b90c1e)) (q (w 0x254c30681ff0c06 0x904481831511ae 0x3ac18886550ca6 0x195c63c8937111a) (w 0x904481865301be 0x85c029804d0286 0x254c3068603047a 0x9943298937111a))) (q (q (w 0xc4412089030caa 0x2b0a026c31511ae 0x40c0a440df80a6 0x294418d423d8266) (w 0xc460898e508483 0x176a18ac5a10e65 0x50a49bc27304ee 0x1b7c5444953826e)) (q (w 0x396a528c6530cae 0x1d143d84a898c2a 0xf945604ac387de 0x31e66fa80669583) (w 0x2bb61f6812d15d9 0x147a647c0ff0f35 0x1aec1834d47826e 0x32a40a24df58d56)))) (q (q (q (w 0x15c68e4e378a46 0x38ee3c287e49a3b 0x1bcc3834e4f8ce2 0x194c02686929ca3) (w 0x1a455d4e5b8ca2 0x2aee65a8acd0f36 0x21d2731c3651041 0x2b7c32083b7141e)) (q (w 0x253c4818e5b0c1e 0x1b3c366888d11ae 0x81c5604e658dd2 0xf945c388749cd3) (w 0x396c3078adf0c82 0x1b6c48188e50b8a 0x23ea56fce650db2 0x2b7e72d8adf0c66))) (q (q (w 0x1e0c1b68c2b0e39 0x39961a5834f0722 0x51a739c5670b5d 0x2b9c62a4e75821e) (w 0x7541784e77826e 0x39ee02884089cf3 0x1c6273ec2df05e1 0x302273fc56b0cd6)) (q (w 0x1cfc3eb4e81876e 0x3a165b585fa9d07 0x3a1e0eb83bf0bb9 0x82610483ed10b5) (w 0x3a2652182050e79 0xd3c3834e8b863e 0x1dec3b84e8d8dee 0x13446dc4771841e))))) (q (q (q (q (w 0xd1602683449d1f 0xc12748cd13028d 0x19744cc4e938696 0xd2c463870718b6) (w 0x23ec34b839b098e 0x1a94171829b13a6 0xc74190879b05b6 0x3a440908131026a)) (q (w 0x1c6c24185711a26 0x2b1c41f83451236 0x22b432886470ca6 0x20fa1a2c6f3009a) (w 0x3a562ae858f123a 0x52c5738ddd0f35 0x4dc1c683989d2f 0x239465a8e951d2e))) (q (q (w 0x1341338265068a 0xb427f43458e1e 0x3a6e35889749d33 0x53409880750f35) (w 0x1a46c54e9d9932 0x56401989290f36 0x43c27f818d0322 0x379a74fc2610a9a)) (q (w 0x246c506871b0536 0x235c747839106da 0xd3c1ab88211d3e 0x20fc4a6834b06aa) (w 0x1344568647158e 0x3a7e1a2888d0de6 0x4dc18e8379107d 0x10842f34ea18242)))) (q (q (q (w 0x3fc74b4ea3884a 0x1c241ab8821028e 0x3a7c4728e951d42 0xd1444686f305ba) (w 0x1b4733434591e2 0x1e6a74ac1470296 0x3a747484e979a8a 0x344e6898ac7107e)) (q (w 0x32d409c8e671d2d 0x344c4728e919d2a 0xc9c4464d139cde 0x2b7c48583451a26) (w 0x1c942dd434591e2 0xbec27485590d92 0x195c08081150602 0xbee32a84530892))) (q (q (w 0xc061b6893b0e11 0x1341cd834b0732 0x1c9626884ec89d3 0x375c47d8cdd11ad) (w 0x39bc543860b118e 0x32640a3813f09d2 0x20fc1b2812b05f6 0x1344d183990736)) (q (w 0x14241a2890f11e2 0xe1c4a1883e85f7 0x132c34b44e986da 0x242c19384e89a27) (w 0x22341cc84e995be 0xd14487804d05f6 0xbec52888e485f7 0xbee4788345121e)))))) (q (q (q (q (q (w 0xbec1a2c60f1cb5 0x246c6578b6c85f7 0x243c2b3804d11e3 0x1a742fc4a5185f6) (w 0x3a5e03a8e309cb7 0x7fc18c8da31559 0x2ab632a826704c2 0x944123862f0431)) (q (w 0x81c55689029b47 0x4ac6758941063a 0x20fa556c2fb0ad2 0x13457f8aad1346) (w 0x268a556cadf14a2 0x4ac6564e9d809a 0x235c74e883f195b 0x223455688750dca))) (q (q (w 0x2ab652882fb0b56 0x1c2274ec12d0e79 0x16943974e9f973e 0x114c22786531346) (w 0x13a417d85ab009a 0x13a65568a510a12 0x17e2528c20d15d9 0x522556c297053e)) (q (w 0x195c18a4ea58226 0x243aa43158ca6 0xb41ec4ea79b12 0x6fc73183909d53) (w 0x16d2731c2fb009a 0x19443298e6319b2 0x200a66cc2fb009a 0x239466cccd91576)))) (q (q (q (w 0x29c44104e6389d2 0x6fc056879b107e 0x200c0378077037a 0x113c13289e5028a) (w 0xddc3bd4a7185f6 0x704487876306e2 0xdb43238193062a 0xdd40cc8e8a862b)) (q (w 0x3c418a883f06de 0xb74456864701ee 0xf7c02d8c24862b 0x1b4429181450bd6) (w 0x194418a88d709ba 0x3ac53888c70caa 0xc5627488e506da 0xddc15f82571c95))) (q (q (w 0x1b84487890306e2 0x21d432383150dbe 0x23944468adf1216 0x12b42d7425789d2) (w 0xbec53888c704ae 0x1a5a12bc0eb06da 0x128402686510ca6 0x398c17d82570b6a)) (q (w 0x146c306425786da 0x81c36f87331206 0x2bec750831f121e 0x99432986570242) (w 0x23ea132c8750caa 0x74c0ea81cd04ae 0x22c413282f10396 0x242c731888d05ba))))) (q (q (q (q (w 0x13a4472836d15be 0x2b7c43a8aff10ea 0x23941b68cd884af 0x1d4123426589d2) (w 0x4cc18f879b03fe 0x29cc02681210272 0xb7445882f10396 0x223412b84e911ca)) (q (w 0xc9c56f890b04ca 0x2b7c4858265111a 0x434546882084af 0xbec55d8803028e) (w 0xc5631288fa84cb 0x18141ef8419076e 0x81c48186e10c1a 0x239432a865303fe))) (q (q (w 0x994472465189d2 0x19743c1426589d2 0x274c3a0870711f6 0xb9410082050032) (w 0x399c3cd82db05c6 0x4cc18e893b0642 0x191c13281210272 0x95c27488e5115a)) (q (w 0x99643a8adf15fe 0x12b43058c410839 0x1ec03688030f36 0x1cce17d805b00ea) (w 0x13a44728e9104c9 0x1b8418a860484cb 0xbc40ff890303aa 0x194c16e8a0d071e)))) (q (q (q (w 0xcac27488e50caa 0x21d412b8adf1216 0x200a18ac265111a 0x1d4c03d8d891b2e) (w 0x34d439c8247118e 0x10c06581cb0042 0xc7417880eb03fe 0xc9c16e88b1141a)) (q (w 0x13a417d804d115a 0x242c132888d04ae 0x141a18ac31515be 0x223412b83150242) (w 0x95e56f890b04ca 0x81c48186e116f1 0x99632a865303fe 0x95c1a5804d0735))) (q (q (w 0xc565b68a0c84af 0x200e1888d350811 0x240a538cb6d0639 0xf7c1fd86a50bf6) (w 0x2394132851f0636 0x99612b855d09d2 0x20fc36f856f121d 0x139417481050d92)) (q (w 0x239417d86550cae 0x25aa082c25709d2 0x19441184655876e 0x25ae0858c8e9207) (w 0x1b1c3cd804f0a4d 0x1b4c18481050d76 0x50c1828af303f2 0x23941308365021a))))))) (q (q (q (q (q (q (w 0x41612b855d09d2 0x239432986571755 0x98612b855d09d2 0x9844878caf0721) (w 0x399c7234261809a 0x1ce40dd89848ca7 0x13541dc8e17063a 0x191c27784f50d4e)) (q (w 0x191e17d84e9115a 0x3ac0a1805b1205 0x7cc329803b0c8e 0x23ec3698e610396) (w 0x99446384eb1b82 0x208457f826106da 0x243a323cadf1216 0x4143238caf1c3a))) (q (q (w 0x95c2ae84e911ca 0x38bc328410590ea 0xdb41328a0d118e 0x98456f890b0656) (w 0x416082888d10ea 0x140c0a284210811 0x1b84355844f1c16 0x235c26e851f0a42)) (q (w 0x13a4472855d020a 0x1440d8426184ae 0x40c188816d00a3 0x15bc41f8261021e) (w 0x137428f8947121e 0x114c133810511ae 0x157427488e505f6 0x1ccc0a1410584ae)))) (q (q (q (w 0x4144a888c7021a 0xdb40ff8a0c82db 0x72c1c8824704c3 0xb74179896f0696) (w 0x3ac4b5806d064e 0x51c56f890b009a 0x136082816d111a 0x14820b6ce950209)) (q (w 0x353c48542658d56 0x5b444680f715be 0x200a026c04d1042 0x14843708d41089e) (w 0x13446b84dd0a3e 0x157427488e5020a 0x157470f404d84ae 0x113c09c81330f36))) (q (q (w 0x20fc2b784530892 0x13409b82fb04ae 0x1cf2026c4e911ca 0xd14026410581f2) (w 0x5b60e5896e809b 0x8ca12bc32714b1 0x99e1f88041008e 0x1e9422083c31811)) (q (w 0xc4623f8c5685f7 0x14421a2c5770a22 0x1bd438444499b3e 0x110474083f0889f) (w 0x11c11844538f62 0x191e3c8837c89d3 0x19461188dc30465 0x194e5fc83671675))))) (q (q (q (q (w 0x15dc3798e8f0881 0x131c21546578ae2 0x1e6e3d785c68e67 0x1ec61dc83e11bf5) (w 0x200e11a82b90735 0x8d2410c01b17c5 0x1aa241fc01b0042 0x35f243ac64f0c9a)) (q (w 0x34cc48f488d8c5a 0x231e4a280eb115b 0xdca46bc2bb1485 0x1be422043738df6) (w 0x131c31a842a91cb 0x240e05c8c7891f7 0x17b2485c3711985 0x17b60ea82dd039a))) (q (q (w 0x290a487c1211925 0x254648d835506ee 0x25ae37d832f0e39 0x189433985c91ab5) (w 0xf943d985c6930b 0xaf446b4a7387c2 0xa4463c823091af 0x28439e8a4311ae)) (q (w 0x2b7e1a78e7c9577 0x2bfe37b83510e15 0x240e05089030465 0x25ba5bcc201045d) (w 0x1c325d5c0f903a6 0xa4c5214be388ba 0xc6c19c86a897f3 0x309635087048673)))) (q (q (q (w 0xf9c3d84c418636 0x4a46c147b18762 0xec43d884410a2a 0x15e42b980f109a2) (w 0x13a602084e88253 0x1454021803d0461 0x16c11944e989d2 0x7341a982f8991f)) (q (w 0xc7c1038e5e9927 0x4ac2bc81290a2a 0x330e07882dd09a2 0xe3c2fe829f0ce1) (w 0x1aa470985c7040e 0x10f421c852d05f6 0x1f9426882dd10ea 0x81c38a8c268b8f))) (q (q (w 0x38e238ac31f063a 0x309e36e85c90ce6 0x17f266cc65f0e19 0x1d042e34d41840e) (w 0x360c32b8bab01e2 0xb7443a8d9d128a 0x1e0a2e3c32b09a2 0xbbc1a788d716f2)) (q (w 0x16dc6cd870d0382 0x11042c0845908ba 0x1f3416e832b0142 0xbc40e68cd896f3) (w 0x336621b82dd0656 0x8045068293045d 0x336417783550f06 0x350422a86a90dee)))))) (q (q (q (q (q (w 0x171c5bc847d0906 0x195c3b084ed1986 0x1cd43a0873d0fb6 0x2844a280f11b06) (w 0x21d45d58a17118e 0xcac26882dd1b3a 0x28441498a0c8b8f 0xd543a087830402)) (q (w 0x25bc17880f1069e 0x21d46ce85c703aa 0x134419582dd1756 0x9d411a45c78142) (w 0xf0c3d1876c96f3 0xf4021841b0ca2 0x423e84790a2a 0x194402185148f47))) (q (q (w 0x28143b683e700be 0x600087a30f66 0x2df2661c6250bc5 0x741184b7d824a) (w 0x33666d58745004a 0x221c4488c271111 0x8c3d88e5e9afb 0x13455b83949b3f)) (q (w 0x385e02086509c27 0x385c28a4e1d840a 0x1da439c812d040a 0x1e9c10383f09c2f) (w 0x1dbc3ce8e1d19b2 0x10e421f82fb0786 0x1a945e4872e85f7 0x81c6a085fb0cd2)))) (q (q (q (w 0x1e9e5408dbe887f 0x24925e4c5c91985 0x1341344925809a 0x272e02689ca84d3) (w 0x28924aec04d12b9 0x1345184a25809a 0xd8602683609463 0xd7a524c04d1491)) (q (w 0x13452a435f809a 0x28860268a2094ab 0x26ba3bfc04d0efd 0x13459249af809a) (w 0x2cfe0268b3e964b 0x3a550c04d1541 0x134551400f809a 0xb3e02682ce9547))) (q (q (w 0x52009c04d0025 0x1344524015809a 0x2c7e0268b1e914b 0x302a614c04d1851) (w 0x13455b4c0b809a 0x28260268a08956f 0x30ca15bc04d056d 0x1340d24c33809a)) (q (w 0x32860268ca0834b 0x337a5fac04d17e9 0x1346744cc3809a 0x336e0268cda99bf) (w 0x14aa4c3c04d130d 0x134687452b809a 0x2e860268ba099d3 0x37fa541c04d1505))))) (q (q (q (q (w 0x1347044d0f809a 0x236026808c9b7f 0xafa026c04d147d 0x1dac5dc88d704da) (w 0x13a470e826705c6 0x1ea46cf87b11b3a 0x235e01184d11c2e 0xce251fc2e30d51)) (q (w 0x2f2c354433985c6 0x1d1410080cf16fa 0x2ee63cc802319b2 0x110470c87b90002) (w 0x157c2b385650ad2 0x2ee46f285149797 0x1a740bb8d9d1b96 0x3a3c38685b70d42))) (q (q (w 0x134422c83b108ba 0x15942b480a10b8e 0x2f2c01188c70ace 0x2842e388c709a2) (w 0x134427683291746 0x10c01e86509797 0x13a46e182670a2a 0x14541f382fa84cf)) (q (w 0x231c268812d0002 0x619480a10b8e 0x1c1422782770cbd 0x1f6c22088c70a5a) (w 0xbee05080010e8a 0x145465d81210f4d 0x3bc17d847d0f46 0x231c05085c709a2)))) (q (q (q (w 0xbee011832901d6 0x1e641be832f0e11 0x369429686a908aa 0x285413b8d7e8f47) (w 0x8043d18571129a 0x36f40678dab16fa 0x372c28a847d0002 0x171c46384d105f6)) (q (w 0x8c1948bcb0142 0x99c5dc40019746 0x1f343b483a50f5a 0x8c2c087c50f8e) (w 0x10e41d8845d142a 0x231c2688001086e 0xca45e580a10b8e 0xe641548a488003))) (q (q (w 0x99e39780cf9c26 0x99c41283650729 0xb6c3698a0a84cf 0x222c43a88f90e16) (w 0x99a154c6490c9e 0x235c0778b7d06da 0x15e42bd855d0142 0x3ac46382a90ae6)) (q (w 0xca4000812b0a2a 0x35f2133c5c709a2 0x235c1338dab03fe 0x15e42b985150552) (w 0x1344000812b0af6 0x3ac05085c7118e 0x1bdc51f40018652 0x134400084ec84cf)))))))) (q (q (q (q (q (q (q (w 0x72c15c822e8003 0x1d9c4f386508553 0x36ac4108aed0e6a 0x3ac0008329040e) (w 0x212a000c0a10b8e 0x44a242fb801e 0xe96369892a8003 0x28da2c0c6731ab5)) (q (w 0x1cfc3c447a399c6 0x173c197870a8f13 0x15c43cc8bb906fa 0x2d8422985730a5a) (w 0x36ac5be8201040e 0x1d1c19480a1000a 0x42768a2709de 0x114e463847d09a2))) (q (q (w 0xc840e88bf90465 0x814274804105c6 0x3ec6de87511b3a 0xefc6e5851508a6) (w 0x171c26884ef09da 0x114e00083290142 0x2aec52182010875 0x173c32e82670a5b)) (q (w 0x1e66050873d0652 0x28439e83290a59 0x1a741ac870a8a5b 0x1e6457f85db0a5a) (w 0x1eda274c32909d2 0x1cf43a385d7188e 0x3bc07a84e90142 0x114c51384ed09de)))) (q (q (q (w 0x3102296c00109a2 0x5dc0bc89030526 0x14b423c84850e1a 0x28439e8a430402) (w 0x99c0e88329118e 0x3d427485d70ba2 0x13b451384ef01de 0x1216000845309a2)) (q (w 0x175c2428c251b39 0x13b407780f509d2 0x134422984ef144e 0x3a4a229c0010652) (w 0x72c277870b01d6 0x1924327888b176e 0x42e384d108a6 0x5400987e88003))) (q (q (w 0xd944c64453801e 0x3dc66d880a890b 0x3672274c82910c2 0x20c2296c2dd064e) (w 0xb544d18a87144e 0x426884e901d6 0x20aa274c1a50aba 0x13a44a245c79a62)) (q (w 0x17462968d8289d3 0x1c2e16a8af91649 0x2a1c3ccca271195 0x443c84d101d6) (w 0x13a627487a7928a 0xe6c3e2c3631249 0x24941ca47c78732 0xb041658a490f9b))))) (q (q (q (q (w 0x174422047c78f8e 0x1344430874709de 0x249243ac0a10002 0x235e1cc839b06ce) (w 0x3dc40c890385aa 0x13b24f3c885128a 0x204a3d1c4d10f46 0x343c3d180f7144e)) (q (w 0xe1416a85cd09a2 0x2a1c4f382d50732 0x15a42ae894501d6 0x15e42b981a510ea) (w 0x203a274c7a709d2 0xd7a2b9c0810c86 0x4c17d45798cf6 0x17923d3c0150f47))) (q (q (w 0x279e0f388758cc6 0x2e5c34286870bc5 0x1aac35b867b06be 0x282e1c386530e5e) (w 0x4a44368ce310cd 0x157450588290ad2 0x3dc40583af0142 0x13bc27681a510c2)) (q (w 0x4268887910de 0x1b410c412989d2 0x282e12882491692 0x18dc49281e70cc6) (w 0x28fe1c282d5110e 0x79c33186371415 0xb541af89251036 0xe6451f80f7070a)))) (q (q (q (w 0x4a40d282d50736 0x198c2f34a0b89d2 0x292251fc63703ce 0x210a55dc1eb1ab2) (w 0x209451283271286 0xdb455d889101ee 0xb5431b83990736 0xf420d4aed91fe)) (q (w 0x13a45058aec95ff 0x942094c9450252 0xe42274c3d900ea 0x1f3a505c95d130e) (w 0xe4a576c00f002a 0x14b439e4bb9924a 0xe2c67b4bcb9c32 0x2a46c281b68717))) (q (q (w 0x13442e840a9826a 0x2fe63c284548ba3 0x14525a1c0811685 0x218266cc12d07ce) (w 0x42c3f54cdb9206 0x2f0c4cc4d3181fe 0x330e1af8cc29787 0x2bc26c2c34b0efd)) (q (w 0x12543944d9f8d66 0x4a609488c69b4b 0x3c00a8013002d 0x14ae0ac852a918f) (w 0x20e26e1c6f50a5d 0x13b26e5c831144e 0x4c57647b18f62 0x37962b388ac95db)))))) (q (q (q (q (q (w 0x247c098857b1051 0x324464c81210f9e 0x443080eb028e 0xa5c1074dff928a) (w 0x385e6d58b7d1c13 0x15c428a8ad90f62 0x195c3bc84d119b2 0x404d88630252)) (q (w 0x16c1dc84188f63 0x143c06581430e8a 0x218c32b87b10242 0x40948cd901d6) (w 0x219c3798ca509a2 0x37fc27781290002 0x282a3d8c12909a2 0x37fe0c68a0b82b6))) (q (q (w 0x25a70ec0d91095 0x6241c8847105a6 0x282e505895d1bfe 0x3424543870b1b95) (w 0x4a42bd8caf09a2 0x9426e5c94501d6 0x7ac413863d130e 0x372e6e587b09bff)) (q (w 0x14aa6c5c06d1b15 0x289c539452b8262 0x643a282e50d52 0x48409885151096) (w 0x134466c8d8b0142 0x1cf41dc84ec94e7 0x50c03a884b0192 0x2842688cd914e6)))) (q (q (q (w 0x195c74787b71b16 0x15dc2b880a10de6 0x2a1c43f857b1056 0x1ec66e581290f62) (w 0x1ec2539c9871649 0x91a3d8c8ad1622 0x1ec2108c21100da 0xee471047b19622)) (q (w 0x215e22a8856915b 0x372e2c485930f4d 0x289270fc27505e1 0x3e46f54e2185aa) (w 0x1dcc3db4e2f81e2 0x22b43a288569c73 0x254242bc3b9076e 0x254648d894d06e2))) (q (q (w 0x134427785d10cad 0x195e3d881290142 0x13bc07c873d12a1 0x14b432b891f024a) (w 0x1ec409480a109a2 0x195e61983968253 0x21cc563870b1079 0x4a444580010252)) (q (w 0x43e388728f63 0x4a43d8890d1116 0x13443278d008003 0x609480010c9a) (w 0x4a614f82770f11 0x1ec609881351361 0x282a4a8c567123d 0x24661b2891912f2))))) (q (q (q (q (w 0x4563870b1081 0x25e633b86048e17 0x282e134873716e5 0x16442c3854f1139) (w 0x1c2c0d2891096e7 0x164c44e470b8002 0x398603689b09c8f 0x1cba731c59b1139)) (q (w 0x116c2094e678b36 0x3a2e31b82509cfb 0x1c2a748c95d0729 0x1574489470b9ac6) (w 0x3a5603687e09d27 0x102a750c63b0dd9 0x11c72f4eab9c86 0x179401b8db49d5b))) (q (q (w 0x4c442540378bd2 0x3abe6b1888e9b6b 0xe6a385c70b0002 0x3ace5928eb18502) (w 0x3ad62a3854f0029 0x212a75bc3871171 0x14275ccae11c8a 0xa6c38d405180aa)) (q (w 0x3af60ae889c9d77 0x15cc5a184c71395 0x19841e485e68ae7 0x161c2c8889c9687) (w 0x168e2d18e629d7f 0x398e6848b0d006d 0x1e8e2a38eb50f45 0x3ad6134804d12f1)))) (q (q (q (w 0x10c421a848b0815 0x7b41e885e69d83 0x1adc2f44ec38c7a 0x4c43f04ec58d56) (w 0x11f47564ec7826a 0x134428a891f063e 0x3b2615182189d5b 0x2e7a5b6c34b16d9)) (q (w 0x3b3618f8ecb852e 0x28ca741ce830cbd 0x11242d743898712 0x28ce4aa88408893) (w 0x62a767c4bd0d35 0x18ec5744ed182ba 0x2ba63b98e188c77 0x3b4e1f683eb1bf5))) (q (q (w 0x6ca6f5c20d1bd5 0x101c3064ebd9d7a 0x3b5e09588409dab 0x209276ccadd1081) (w 0xb747024edb81ee 0x17b276fc3251dbb 0xae464745ed83a6 0x129c20e4c8f8286)) (q (w 0x3b8e256817a9dc3 0x3b96315863311ed 0x3b9e2e281d50bb5 0x2c6a774c687163d) (w 0x260443f4eeb924a 0x18e631c86ec9ddb 0x22b2777ccdd110d 0x19d430348ad873e))))))) (q (q (q (q (q (q (w 0x3bce09685129de3 0x1a4a718c0771c61 0xcac04d4ef58cd2 0x35a66b488fe9def) (w 0x218233fc67f0c09 0xe6277cc8870c3e 0x373c56e4efb8566 0x5b277ec5091086)) (q (w 0x21c042416d81ee 0x19411940858302 0x3bfe4ae8656810f 0x5400780130fa5) (w 0x398e0f58e629e03 0x19fa778c3f71de1 0x19fe36e8269009a 0x3c0e33986751725))) (q (q (w 0x3c16315862d1191 0x2f12681c6751a05 0xb7c7424bc58c2a 0x3342742c6a505c2) (w 0xa2c0c44cd18c4a 0x3c1e25285b48517 0x17a2784c1cd05e1 0x1dc1e88145006a)) (q (w 0x17e02f82329e17 0x2ac05382b51da9 0x2ae0878d22814f 0x2f5a15ac5971b4d) (w 0x18d45a14bd78dc2 0x348e3168ef09687 0x340a507c615141d 0xe8c4ff4d038c5a)))) (q (q (q (w 0x369e0508dbc93ff 0x293a65dc39f1975 0x18647254a4f8d9a 0x31e60508c789b7b) (w 0x397a544c3251511 0xd845054e4b8742 0x282e36a8c4286c3 0x10ea621c3251841)) (q (w 0xe7c502443b8c3e 0x397e2c78e76940b 0x2a25b0c3a116c1 0xe8476940a98022) (w 0x398e3698e629cef 0x3292053c2ad014d 0x82c5224ca58de6 0x194e1c38652948b))) (q (q (w 0x3b9a002c0051c2d 0xc942f64e178c2a 0x36a64ff8da88bdb 0x3ab21cfc39f10ad) (w 0x184c69c48578142 0x3ab61ab8e1a9a73 0x14aa054c44d0151 0xf642f3452b81fe)) (q (w 0x3b561b68e4c9da7 0x19ba723c5891c8d 0x12c40074daf9b5e 0x5740d944b18976) (w 0x5343dd842c9dcf 0x3bc61558c268f77 0x161c452801505f5 0x24a40c842fb8b22))))) (q (q (q (q (w 0x3c3643e88669253 0x2d64437861110e1 0x3c3430e886e9e1f 0x18644834f0d90fa) (w 0x287433f4f1190f2 0x1844483467f930e 0x1844444498791fe 0x25fc4764a1d910e)) (q (w 0x17c62f8851092ff 0x3c4e30e86111185 0x3c4c460861711ed 0xb0c7198dbe9e2b) (w 0x36d2131c2630cee 0xd427f42c3826a 0x36d616383968cef 0x27da719c2cf0185))) (q (q (w 0x9a278bc5c90c4e 0x172471e4f19854a 0x17240f68a5e9c7b 0x135c37c852e9e37) (w 0xd4c3c146f98ae2 0xb7c1794f1d869a 0x3c86083884a9e3f 0x145a531c10714c5)) (q (w 0x3c8e096831f008e 0xf4c0098015074d 0xe8c28843d387ae 0x73400343a18742) (w 0x1e05082dd03aa 0x3f2792c4d70a25 0x3c9e05087350e9e 0x13646864f298036)))) (q (q (q (w 0xddc1008a0c9a1b 0x40c08987ea9e57 0x3cbe04f80c09e5b 0x4a730c0751cc1) (w 0x1e12798c461091e 0x2df46868715052e 0x17b426c81251b56 0x22c413982dd1732)) (q (w 0x4b45c8471592de 0x1c5616e87151723 0x3c7407680f30e81 0x3cce16e8e789e3b) (w 0x395e35c86bb1cad 0x32ca527ca4f0dd9 0xb841e04f3581e6 0x81c67543c185f2))) (q (q (w 0x1dc61ba87709e6f 0xe6279bc12b1e6d 0xf944334f399866 0x3cee09585171e6e) (w 0x250a79ec12b0a2d 0x257479c4f3f86f2 0x3d0633481549e73 0xe326c3c3291b0d)) (q (w 0x26a7a1c25d04be 0x3cfc41c4f45864a 0x3d262c38b149e8f 0x18840eb83bb0bb9) (w 0x346e1c38d1a9e97 0x16fa7a6c9431065 0x1e0a7a7c4b50b26 0x129c2db4f5186e2)))))) (q (q (q (q (q (w 0x399e3348e669ea7 0x9a6d7cdaf07e1 0x9a7aac0c3050e 0x34347934027814a) (w 0x3d5e03e842c814b 0x20427acc3cd09f9 0xf060ea8e790782 0x19ba408cbd31219)) (q (w 0x249c5e9c719053e 0x1145b049278d3e 0x20727adc5110a26 0x43c27f4f5d821e) (w 0x3d8639a879c9ebf 0x3d8e41281bb1085 0x1f827b2c0211e4d 0x18f421a4f678206))) (q (q (w 0x3a727b4c3cd0102 0x34e44804e9d824a 0xa6c6354f6b8c96 0x3dac69c8b130f02) (w 0x104c00e83c49627 0x1ebc3bb4c6b8836 0x3dae04f87e08eef 0x232a7b6c61d1035)) (q (w 0x21fa7b7c9070c2e 0x140a7b8c8890c2e 0x44c3fa4f738842 0x293626f8a4c9eeb) (w 0x3a525c2cb8515b1 0x12f40074e958206 0xc642fe4f778966 0x32c7934a9f953e)))) (q (q (q (w 0x381478e8e789ef3 0x12b40df85b49ef7 0x3dfe29b85529efb 0x2eda7c0c58d0a39) (w 0x18225dbc8f903aa 0x3a927c1c3fb0c62 0x137428e4ea580ee 0x192c30c85f89f0b)) (q (w 0x18642fb4f878c9a 0x19d633a8b2e9f13 0xe9a597c6b10a39 0x192c5bf4f8b989e) (w 0x1a046f94b7f8c9a 0x37ce12e8443097a 0x13f2744c2011d11 0x2227bac4ff1eea))) (q (q (w 0x117432f4f8d88be 0x148c2cf84089f1f 0x1ab46cf4f918a42 0x180c02b82169b3f) (w 0x1aec5784f938c0a 0xd746194f958d6a 0x2be43bf8b251f2f 0x3e6e1dc84f09f33)) (q (w 0x1022575c2ab15d5 0xfd428e4f9d834e 0x2f3e1db8bce9f3f 0x3e7a24ac4950d2d) (w 0xbc04b4f9f8b16 0x3202017c18f031a 0x187c46f418d8b16 0x1472640c86b11ce))))) (q (q (q (q (w 0x3dc76f4fa18d86 0x1f3c42580170fa2 0x10227d1c1330272 0x1e9a7d2c48b0026) (w 0x1aac5974fa78982 0x3e0636f8f80965f 0x147c29185390b4d 0x29362a48a4c8a73)) (q (w 0x3ea61e6863d0bcd 0x3eae33e84011ab5 0x3eb6441870b1305 0x3ebe3f9807d10fd) (w 0x3ec64c28057184d 0x3ece1e9854b09f9 0x350a784c3551e11 0x14727dac6b30d8e))) (q (q (w 0x6427dbc3a90756 0xd7c1ca4fb986be 0x135c2b889129f77 0x110c2308df09f7b) (w 0x16742cb87a69be3 0x3e2a5f5cbeb1f7f 0x1b840e3842b1a3a 0x34b45164f8b87f6)) (q (w 0x34b631986cb0bd2 0x1eae1f787ab1485 0x27fc3d483390ef5 0x9c4117433987de) (w 0x1dea1f7c1d1178a 0x2f043ee831f05c6 0xce600083390ce2 0xc6c02080d51585)))) (q (q (q (w 0x29145568dbd0642 0x35619c82070652 0x15fa19cc3d307b5 0xc64498457f8dde) (w 0x1bcc37a8b128ddf 0x175c3864ac38bde 0x31a41f184129627 0x3c407c8ea6978b)) (q (w 0x3c40824c6985ba 0x8341f485fc820b 0x3c426a84ee9d4f 0x3f0e30b841a9f83) (w 0x147c64284970361 0x29661038a589f8b 0x3f1e2d7819d0b6d 0x2b5a7e4c48b0811))) (q (q (w 0xda42774ad78a96 0x3f362c68ce29f97 0xe627e7c56d0b5d 0x35e418e4fd185b2) (w 0x3f562c685be9fa7 0x17da7afc5511ebd 0x13fa2fbc5f918be 0x118c2dd4c5f8a9a)) (q (w 0x3f662a285ba9faf 0x24744174fdb8b0a 0x3f7e2ae858f1fbb 0x149a4dec1371379) (w 0x14246bc4fe18b42 0xe544d7839a9af3 0x3f962ae8fb69fc7 0x1cbc1cc8b270729))))))))) (q (q (q (q (q (q (q (q (w 0xf8471c820e964f 0x2a62c980a8841f 0x69a71cc58b034d 0x19fc6ad4fe78b0a) (w 0x18bc35e86fd0dfe 0x1c1a33fcb150ce6 0xaf61ac82bd16f2 0x140a513c69f144d)) (q (w 0x289c3824b798226 0x40408887e6944f 0x331e08a8cc69ab7 0x3fa603980690fcd) (w 0x3fae03680750fcd 0x2e4a532ca6505ed 0x2f2a261c4b70986 0x22dc48685b708b6))) (q (q (w 0x3cc38687090d3e 0xbb41ab8e0f01da 0x22dc4868bca9fdb 0xfb41f28c789797) (w 0x3c445b585fb0466 0x241c45b890d10f2 0xfb403d8e8a87db 0x23fc5f786d119a2)) (q (w 0x1a745d48bcb0cb6 0x9d40e587090d3e 0x3cc38686591406 0xbb41ab8e0f01da) (w 0xfb67f681bf100e 0x232c7b78bc115b1 0x22dc2e68fa91bee 0x2f0a5e5c9070436)))) (q (q (q (w 0x2f2c47f89870cb6 0x22dc4868907122a 0x1a8475688db1752 0x1c2437a869f0d3a) (w 0x196450182750396 0xd5c70780ed0e1a 0x19646684bc385da 0x34bc4654e8b8da2)) (q (w 0x3c445b585fb07ca 0x75447f8e8b120e 0x1a7445b890d10f2 0x1c3413a81cb0e12) (w 0x39dc1f6851096d7 0x2f2c5e188ff0cb6 0x1a74350890d120e 0x72c38486f50d3e))) (q (q (w 0x2dac386865904ea 0x383c07580f301da 0x3ab446d8a0305da 0x11221f6c3571752) (w 0x1edc70c87a91bfa 0x196c6ce873d0e72 0x22dc48685d50bae 0x1b4471e44498bde)) (q (w 0x2dac1f6844911fe 0x196407580f301da 0x1a8434f86f50396 0x236c501870d1c1e) (w 0x3ab41ab8ba90e12 0x2ba468643ed85da 0x19542764449800a 0x350c63783da8bab))))) (q (q (q (q (w 0x1b3437586b9160a 0x293c0f581e91bb6 0x195644888db0eae 0x140a375c4010ce9) (w 0x195448845e18bc2 0x19de01c86768cab 0x44c0fa827b1d61 0x1bb431c86b90bc2)) (q (w 0x178617686cd1556 0x7ea31cc02b0299 0x18e22f0c2ed0bc2 0x17862f088b78226) (w 0x51405f81031ed5 0x2ba62cc8488817f 0x51a2f0c5e11221 0x22dc763814b1d2a))) (q (q (w 0x97c1408b08916f 0x358c4884b0984ba 0x137464345e18bc2 0x236c2f0865496d7) (w 0x19560e58a028bc3 0x16fc2a2854b1f49 0x25bc3ab4bc38b76 0x17840e58bcb81d6)) (q (w 0x383e6ab81469a5f 0x34bc26e85030072 0xf4a71ec8db0da2 0x315429185310926) (w 0x3a249c6e109ba 0x62273bc5510a92 0xd5c412854918f6 0x7dc12f82811406)))) (q (q (q (w 0xe401a8b191122 0x72c09b8d570cee 0x100455841f79682 0xca40fb4ab18dc2) (w 0x2bf448341f790f2 0x2c6460f83af12e6 0x7ec17686d50eae 0x21e447f84dd0396)) (q (w 0x236c2f08e3d03ee 0xd4015814498f7 0x178471e81f718f6 0x14945d041f791b6) (w 0x16142a28cfa9743 0x6440b54c7b89ba 0xa0c18987e101d2 0x7f42c7825f0502))) (q (q (w 0x1b5427c85230a42 0x137401c86ab0d66 0x2e8460f431398f6 0x137463d83131a86) (w 0x1ec05f43138072 0x6444128a8d100e 0x15742d3827b0502 0x111c236852103fa)) (q (w 0x1aac36a84f90886 0x23d469a8c1f07b6 0x355c01c84dd0626 0x10147b340bf8072) (w 0xc4e26e86e10a46 0xebc0e588b5120d 0xc4c4c38e3d11fe 0x38f40fb80bf0072)))))) (q (q (q (q (q (w 0xe46ab88db0bc2 0x14c406c85048073 0x8e45c987e11f06 0x12cc25e802b0096) (w 0xfec5da842b0862 0x2d3c4c386e117ce 0x376c34a40bf8c1e 0x393a11cc48d0932)) (q (w 0x17142fd895f0536 0x24341ef8401120e 0x8e4597431388ea 0x152416a8b930626) (w 0xd5c1a788250aa2 0x224432c865d1406 0x13fc28186d516c6 0x2fc26e81cb1a5e))) (q (q (w 0x38f447f81f70072 0x213a05fc8db0bc2 0x2c6444841f78a96 0x236c01c80bf064e) (w 0x14dc0b740398bc2 0x8e61a78e88817f 0x2f22189c7df0ce1 0x3c4431188cb079a)) (q (w 0x21e46b4821b0da2 0x16cc23c84ae89f3 0xbe43ab44af8b6e 0x3512282c1cb01d6) (w 0x269c09f4035806a 0x31bc0f581471932 0x22dc19388910eae 0x19c601c85e111b6)))) (q (q (q (w 0x153441283571405 0x2c240fe86d10a02 0x4fc2708dd71122 0x5345438c99047e) (w 0x51c01a88b70396 0xe446d81cb1796 0x201a3efc6710bc2 0x1ec4218dcf1b2e)) (q (w 0x39d4677814d1d8e 0x22de0878a871196 0x20924afcecd0639 0x1b9444883ed116e) (w 0x19c43ef88f511d2 0x19c62f088db0072 0x16cc1a781bd057d 0x8d411882911406))) (q (q (w 0x7d4135828509f2 0x21e40e5890d05da 0x29ec41244f99086 0xcac1f688248fbf) (w 0xe44748757021e 0x19c443c85e111b6 0x34345c88f28916f 0x373c4b782dd09f2)) (q (w 0x19c443c81cb1d8e 0x236c01c88e907da 0xfb645b86390bc2 0x24ac1c882e71865) (w 0xc741b687df06ca 0x3b1c4218dcf1282 0xfb444886d50c72 0x48401c88e911b6))))) (q (q (q (q (w 0xca447a88b7028e 0xe62f0867110f2 0x2e4c26182c5004d 0x20b42a585450106) (w 0xac3f089f103f2 0x32641408a4906ca 0x22443ab8e3f029a 0x9e01c88db0ce2)) (q (w 0x51c1c88ec70719 0x97412f827b0502 0x195213dc2ed03ea 0x153441282c586ae) (w 0x9ee737827b0cee 0x43c41283570a09 0xe4737802704f6 0xf12013c8db0ce2))) (q (q (w 0x1614244403988b2 0xfb616a824884f7 0x2092261c3cf16f1 0x43c62f44f9821e) (w 0x178655d8e628a0b 0x2d5a31cc58f1c19 0x32640a68501005a 0x16da32ac54d0a0a)) (q (w 0x30ac3c1467197ee 0x22de3328ece8fbf 0x27c633086370d35 0x1c22584c1330a45) (w 0x135c37a852f02ea 0x2d5e70c87b70b66 0xf9e1f3812d0a2d 0x2225bcc34b10bd)))) (q (q (q (w 0x2de40be870d04f2 0x22443af874d02ae 0x159c2d684411056 0x1cf41f3855f0ad2) (w 0x2d5c5d48dc90fe6 0x22643d888b0946 0x7c3af815702fd 0x37f42ee84410042)) (q (w 0x2c54444401f8776 0x16bc2ae85651586 0x2220abc6f110f6 0x7e445887b003e) (w 0x2260c080cd02f9 0x3e3404485ad1a19 0x33fc00f40898006 0x128c220874d0112))) (q (q (w 0x1bd432d865d02ae 0x2ea4384870d0d3a 0x2d6c4a68dc91122 0x1034443888b10f6) (w 0x2262ae8e0c803f 0x3365fa83f5001d 0x14c424684630f4d 0x5f612e81fc82af)) (q (w 0x1e9a0bfc6b91555 0x16ec25a81818a8a 0x9e60fb8dcb0b7e 0xf9e36d8e9b1339) (w 0x221c3a6ccdd1105 0x9e44408d1f07ce 0x3bb21f3c4c710fe 0x2b0e4418d1f1dde))))))) (q (q (q (q (q (q (w 0x9e444083e7152a 0x17fc597888284f3 0x1ab4440872919ba 0x221c36b89c31556) (w 0x21fc376800b1a3e 0x16343a6888087cf 0x221c36b83e71556 0x39521f3c87f1a3e)) (q (w 0x9e44158ae70242 0x22246b18e6f10c2 0xf9e1f38891129e 0xf9a2ffc33d0719) (w 0x1e9a1f3c6ed0c7e 0x1d362c58585109e 0x2d5e31f8cdd10fd 0x213c2a58ac31101))) (q (q (w 0x161c2c685910f4e 0x2d5c440484f9122 0x5441038de09587 0x2d5c6b1886096af) (w 0x1cec37486d91112 0x221c56186cd0a96 0x2b0e376884f1a3e 0x18fc7d18cab0295)) (q (w 0xf9c36d8d630c56 0x1ac4376854b1102 0x1e9c2a78d1f0dd2 0x220c36d85310b16) (w 0x2d5c444463f9586 0x1e9c2c28883129e 0x213c2e088490982 0x9e44158d6310c2)))) (q (q (q (w 0x4cc425463f8c7e 0x1ac429081a7109f 0x18fc1f386db133a 0x270c5ab889087cf) (w 0x220c66e88810d9a 0x3bb44a7888907ce 0x358c4308d1f110e 0x213a13cc2791056)) (q (w 0xacc13443e78272 0x213e25a8fa68c7f 0x16ea561c54f0f4d 0x1e8e5528dd90f46) (w 0x2b0a3a6c74d0b75 0x2a943d1874d0b0a 0x1fcc0328fc29587 0x131c265887f168e))) (q (q (w 0x16fa5abc8890942 0x1a443348c570aba 0x2e8632c8a1496f3 0x223c4308b5716f2) (w 0x15145954b5784f2 0xa2431f4b2b909e 0x18fe19e869b0d32 0x3dc43858b2b1101)) (q (w 0xe6c1b6863f098e 0x9e444782d50732 0x7dc0c04b2b96ae 0x5ea0c0c74d154a) (w 0x132c3eb87f31f1e 0x19b4348873f0942 0x1d3632c888b0cd2 0x89a5abc0651b79))))) (q (q (q (q (w 0x218430c874d082e 0x1a4416386808e9b 0x21fc2638ce116f3 0xd2c1ac86590e9a) (w 0x203438487051752 0x1c3c3798aa51586 0x222459588830b9a 0x21fa3a6c279111e)) (q (w 0x1a4c6718659179e 0x89c48d86690aba 0x2b0e30c839706da 0x32bc56181811101) (w 0x1d345958883110e 0x9e4447888910c2 0x19402087aa9587 0x36f41f7885b0cda))) (q (q (w 0xcb410381551826 0xae416c8c330fe6 0x39bc595888b1586 0x221c44488610c32) (w 0x1d3613c888f0e9a 0x2ba3d5cc390735 0x30c06386790092 0xe1414482870d2e)) (q (w 0x268c1cd8399124a 0x12b4024c7f305b2 0x2b0e13c88850942 0x343c40681bb0b61) (w 0x1ca4395855d070a 0x25244158ee91e82 0x267437686ad0d62 0x2aac4408cdd1106)))) (q (q (q (w 0x31d444388891586 0x218413c88851916 0x36ec44149498dae 0x1eaa561c6cb133a) (w 0x22043768a370d0e 0x2b0c6dd888316d2 0x2524448840d0cd2 0x3e42343c279110a)) (q (w 0x4dc0a58523009e 0x2b0e499882a8f57 0x22444ce86b10f56 0x9e444286db1292) (w 0x1abc3004279881a 0x9e4300c62b0dce 0x180213cc6870db6 0x30d444346018db2))) (q (q (w 0x180444486ed0c66 0x9e4441868710c2 0x20aa13cc88f1d5e 0x260c08981bb0586) (w 0x9e477646019102 0xb8c7444279911e 0x1a1e2d086528c57 0x1b9e3768ee911ad)) (q (w 0x1eae1b883770f11 0x20324a4cb790d35 0x196477a4b2b8376 0x1dfc163835e96f3) (w 0x15043804bcb944a 0x22122a0ca7f0d92 0x1c062ae856719c6 0x4b423f83771b5d)))))) (q (q (q (q (q (w 0x247c2888c571236 0x1c0643f84d10e02 0x1e9c1c286fd0e55 0x341460a8673042e) (w 0x35f436e8ca11f62 0x22242e487011122 0x3be4311861910fe 0x9e4000860f0c3e)) (q (w 0x30545f547018436 0x17147c44a7f9942 0x19845d8888707be 0x13ac54b869b0cd2) (w 0x220c53f888904f2 0x2fae25e821b0e02 0x3525facfd51109 0x3a1c0aa85fb1826))) (q (q (w 0x18d444385c507de 0x222c43d845717d6 0x81c20686e31672 0x224453f88890c32) (w 0x9e410d87011106 0x19a41ef8c1081ab 0x81c36f815510b6 0x31c41ef8d4097d7)) (q (w 0xd1c34987a70cd2 0x2fac44386350cc6 0x86c53f88890c32 0x1b7c7df8c0b04f2) (w 0x302a5f5c7011106 0x1b7c7df8beb05a2 0x221a5f5c7011106 0x19a40e5885d1686)))) (q (q (q (w 0x35415c8b1f045e 0x2224103861917d6 0x224436f821b14fe 0x1b8c59c87011106) (w 0x2d5c3f940d584f2 0xae465082d91112 0x13045fa4a7f84f2 0x1a1c4154b1f910a)) (q (w 0x37242db880d037a 0x1b7c25084c50fe6 0x32c6724b579122 0x1df439a83370a5e) (w 0x1d9c522826d0e7e 0x103c3288dbd0462 0x188c445887b0772 0x1cf2136c3e3040e))) (q (q (w 0x13c43db88210196 0xf8c18d826d1812 0x3a9c352869d0d46 0x81c2fc8e010bfa) (w 0x1a5c33486731112 0x222c43d88870cc2 0x122136c4570c46 0x2d5c13683b71dc6)) (q (w 0x29fc3808883163e 0x9e43718b390c46 0x12644880d510fe 0x19140aa8b79179d) (w 0x173443f821b1112 0x12e452d8a2684db 0x19cc58a86fd0f4e 0xedc77187f304da))))) (q (q (q (q (w 0xcde43f86230dc6 0x103e33986250d25 0x1bf47d28bbd0641 0x1ca449c869706da) (w 0xad2328c6df0e5e 0x17f43d3812107be 0x194433486791c02 0x198c2078889040e)) (q (w 0xad67df887f0c46 0x22145fa86fd109d 0x221c1368337162a 0x1247df8c0b056a) (w 0x35443f862314fe 0x1b7c13c86e31672 0x12638088831122 0x24a206ac4bd1961))) (q (q (w 0xd7c282854d021e 0xad625285ae84db 0x1e9a19bc2eb01d1 0x1b22207c6d11f66) (w 0x36406e85210a76 0x124c07186c881b3 0x36428085030a6a 0x172437086d109ba)) (q (w 0x37637086ea81b3 0x38e1e986611791 0x212c06c80dd0f4e 0x17244308e151e36) (w 0x183c43f8f710c46 0x55c21544938da2 0x147a29dcbb507f6 0x55c03c80711c3a)))) (q (q (q (w 0x1142038c42b0862 0x12f43d3882d0226 0x105403883fd1aea 0x21847b483cd19ce) (w 0x105429d88890c32 0x1c63078493079a 0xf9a249c0811835 0x124c0ab853b9c46)) (q (w 0x287477c8bb512e6 0x1c626e807116b6 0x2f2206cc00d01b1 0x251a249c6d11742) (w 0x359c20446519f7e 0x39c442546eb98e2 0x24a636883da8efb 0x13fc28084610852))) (q (q (w 0x13246e387f2944f 0xbac1344b1f8942 0x212c51f80ff01d2 0x27c4308e9707b2) (w 0x21fc2668b5b0c46 0x14dc0d981b10562 0x39cc441813702ae 0x221425089331056)) (q (w 0x118c2a9844d0a66 0x13247e242eb8aaa 0x20ac09b82eb12fa 0x128473989331106) (w 0x154c29b888502ae 0x1a0c39442eb88c6 0x287430c88611d86 0x31c41f383fb1112)))))))) (q (q (q (q (q (q (q (w 0x3dc250ec6df0a42 0x14cc0ab8a1d162a 0x224423185530a6a 0x3ec42034a1d85d6) (w 0x3dc45ad8407930a 0x220c3808cda96af 0x15541758891143a 0x28fc1b542eb9102)) (q (w 0xe6c4f68399067a 0x151c380c86105aa 0x21fc5ad8623109e 0xbac26382eb08c6) (w 0x27b62a2884e85d7 0xdfc0da4a1d85d6 0x24cc425882b02b2 0x181c6df8891042a))) (q (q (w 0x123c2458491130a 0x118c0ab87a70aae 0x1b444f38a1d110a 0x188c4308f1b0b92) (w 0x2d6c7b882eb10fe 0x39cc44841b58c1e 0x12840da844d16ae 0x1c44418a1d110a)) (q (w 0x2c7c44241b585d6 0x152440681b5143a 0x12cc3d342eb85d6 0x6d623181b505d6) (w 0x1a9c26a8e89063d 0x1943808a3685d7 0x14741ef841b0826 0x220400088830dc2)))) (q (q (q (w 0x1fcc2a285470a66 0x131c265884f10fe 0x6d423181570942 0x279e58a88908c0f) (w 0x122409b882b1266 0x3fc0858450943b 0x6c420280bb0312 0x15bc41581370a4e)) (q (w 0x1b844a6834b0b5e 0x55c44285330a6e 0x154c22684cd0942 0x279c303855508c6) (w 0x118c30385530a6a 0x154c299878702ae 0x1b84303846302ae 0x1b8429a8a1c8177))) (q (q (w 0x1e9c2458f848f0f 0x221423181570f0e 0x2ee05d86e10c0e 0x155a3c3c5351629) (w 0x224436e87870ca6 0x331441585af0ace 0x55c25080bb1106 0x2ee303888508c6)) (q (w 0x2182303ce5d07cd 0x216c0ff82071156 0x285432c85e3110e 0x122444886ab0d6e) (w 0x6f42db47878ca2 0x131c3f9888513cf 0x4dc41584a10992 0x108c2998787143b))))) (q (q (q (q (w 0x55c1ef80cd083e 0x107e05d888908c6 0x55c20f8a1d0a3d 0x15404f81b0883f) (w 0x20ac09b851f1f92 0x107c05d815700ab 0x235c44841b18a6e 0x12e43d381b10ade)) (q (w 0x1520d8c2d908c6 0x2ec0ab880d0376 0x1e9c29b81b1083e 0x16dc2d784630972) (w 0x351c41540558942 0x13340de848b0363 0x16ac2db80550fe6 0x107c23181570942))) (q (q (w 0x3f246b880bc80ab 0x382a211c9bd026e 0x1c0444345339ae2 0x2afc1d8874702f6) (w 0x25341bc871b06b2 0x3f2463888910de6 0x21ec211882b0a66 0x107c43f84630942)) (q (w 0x14dc29484cb0fe6 0x2ea40c08881109e 0x22140ab87a3101a 0x2ec44481b500aa) (w 0x2ee49c892c80ab 0xe1c39786890731 0x27b44428cc51056 0x444081570942)))) (q (q (q (w 0x55e0da80551106 0x224473989ed1109 0x220c000888102ae 0x15625081b500aa) (w 0x55e247848b0175 0x9e20bdc6631791 0x15bc0d8418180aa 0x2d9412841b18aba)) (q (w 0x6d644388890b8a 0x107e59c82070481 0x107c43082d50369 0x1e9c2cc882b06f2) (w 0xf1c214842700e2 0x13f4448888f075e 0x123435586df0db6 0x147c29188890aba))) (q (q (w 0x60420a853b12e6 0x20459181b589ba 0x108e5e08c66882b 0x1e9a213c3e712e5) (w 0x2812214c5990b3e 0x4dc0a5448f8046 0x14ce066851e8997 0x147a344c077161d)) (q (w 0x16ca380c1370852 0x40c42547879656 0x213e22189ea8f47 0x105620f841510c1) (w 0x7841dc802109e1 0x27ae1d884ec925b 0x1c7206ec62501b9 0x1041f9471d97a6)))))) (q (q (q (q (q (w 0x16ba1f9c413083a 0x315a4f6c56b0946 0x253419787050252 0x3eb2094c6f31236) (w 0x28760a5814d07ce 0x28744eec60f13b9 0x287606f806d0016 0x277606f806d13b9)) (q (w 0x9e44418847003d 0x1fcc169824f0c6e 0x287406f806d1b92 0x180456d882a803f) (w 0x21fc543814b0586 0x2c441870b003e 0x16ea00fc9dd00da 0x2292300c5bf0302))) (q (q (w 0x2b1c448860103ee 0x22040a582c31056 0x220c00f870b110a 0x1b400589dd194e) (w 0x1c2e36f8c0a803f 0x34a2452c8ad09d9 0xb6468949dd880a 0x3a429e80cc943b)) (q (w 0xf1c29d8b0914fa 0x140435986ab09fe 0xde420a4adb89ba 0xf1c44884291056) (w 0x10b436f86db0aba 0x6d444485230a3e 0xff403784270272 0x6d643f84dd0016)))) (q (q (q (w 0x388c1e780551aa9 0x107c430823d1096 0x10565da88890dc6 0x1542a280cd0859) (w 0x33202ace23079e 0xf9c081851f18f6 0x99202ac0551096 0x1542a5897b0a76)) (q (w 0x137420a856f110a 0x221202ac3791c5a 0x147c2b784250e9a 0x1dc43083e7083e) (w 0x2ed444480550102 0x1561bc86e31c5a 0x3a62132c1131665 0x3a6220ac3e70282))) (q (q (w 0x10543be841f8226 0x162c2c287a70a96 0x19143a644158c02 0x2774187858b081e) (w 0x4e4036804f1bba 0x103e37184dd082a 0x224420ac58d0c01 0x12b44f3440f881e)) (q (w 0x20ac3f9887f084f 0xf9c09b807300ee 0x15742a887868a77 0x24cc44889470ca2) (w 0x3634425464589ba 0x1aac20c8265075e 0x1c046ee852107be 0x10a602d84dd0852))))) (q (q (q (q (w 0x3a40b181a91c65 0x383442581031f6a 0x37243f9806900e6 0x110c2a88471101a) (w 0x1c426e840d0852 0x58e29d882b0302 0x2c2438086ab1a85 0x221c2e285fb07be)) (q (w 0x22244168103040e 0x1dc4b988611096 0x58c43f81b50102 0x1c429d84dd1056) (w 0x40c56d853b0c8a 0x21fc0da80771096 0x1fcc2ae8d96836b 0x10a60da80691bba))) (q (q (w 0x6f4290855d0b69 0x9943f986ab095a 0x6d4214877d00e6 0x154448442989ba) (w 0x22142078acb00de 0x140a02ac4dd0852 0x1aac7e2884b01b6 0x1bc03e80770842)) (q (w 0x103c4de89750b1e 0x36e02a882b09ba 0xebc29183df0831 0x137428084ff0d56) (w 0x1fcc0d88f7c8853 0x40c4258ca3009e 0x58c20f84291306 0x25a406d8885036a)))) (q (q (q (w 0x142403880551056 0xce202ac05b09d6 0x2dac6a185310842 0x13c425810310a2) (w 0x215413285231a6e 0x15444786cd0db6 0x103c447405589ba 0x1dc016888516d6)) (q (w 0x1541f381410a76 0x2662038c60700ab 0x1540a540db8ac6 0x260c0a2405580e2) (w 0x58e370852080e3 0x3b420d8c1191e41 0x128c63641b58a92 0x103e15880ae8673))) (q (q (w 0xce019846d07b1 0x10a643f810d1025 0x9f619e827d1e31 0x34dc29184251951) (w 0x1abc3558c00884b 0x25ac14f8e3a88db 0x15c46f1891b0e3a 0x139c4f0453b8de6)) (q (w 0x181e3698cca89cf 0x23344418a77102d 0x22ec53b88128c8b 0x1c0653b880a8ca3) (w 0x112a3a6c4d31b85 0x2bb23bec1030226 0x5ea3c3c5450a96 0x10c20bdc6d1079a))))))) (q (q (q (q (q (w 0x21461d483a70c5a 0xf1c42ac4bd0869 0x10401f8a5c928f 0xfc43bb8e08807f) (w 0x187449b87068083 0x1dde34f865d0d46 0x25a618e8e09063d 0x1d0450a83b51cf9)) (q (w 0xed63368abf0f06 0xb8c13385f50635 0x2e142b883b50a1a 0x284325891b16fa) (w 0xed24f0ca5107ca 0x1c5c686891309ae 0xf9452889e106e2 0x104a4f0c0a10c96))) (q (q (w 0x1ecc23d865f0776 0x10dc5ff43bb8c96 0x1e143ed87830776 0x1e0c3a08a150c96) (w 0x14341da891b06ee 0x1364050864b025a 0x285422d8db2876b 0x11ec57f873c8a1b)) (q (w 0x135c26c89990776 0x1f6c62b85170a22 0x1e0c3c28a431bce 0x279e14f8c568777) (w 0x46c0d84a5d9236 0x23612f808c8237 0x19d20d8c6d11eb1 0x138c7f346758c4a)))) (q (q (q (w 0x35631a80d49597 0x3caa0abc59d02ad 0x187464f4adb864a 0x18fe13e863e95ff) (w 0x10205dc59d0175 0x192c5ff4041808e 0x2c3e30c8d409613 0xfba591c46b1be1)) (q (w 0xc9479943ef8c2a 0x17561db85d49657 0x98a1d0c3a11695 0x1b447ba426384ba) (w 0x2d2e69b8e369667 0x2125abc0f91f35 0xc9400340858372 0x2d960508c68800f))) (q (q (w 0x2ba175c3a305d5 0x2be06380c1054e 0x2d6a060c5731cdd 0x12d41318a49064e) (w 0xb541cc839b0c7e 0x39bc30780c11e2a 0x79c2748a3e8183 0x98c1938f70854f)) (q (w 0x12d426082a704d2 0xe641cd863f067a 0x304737860f05aa 0x304737860f0bc2) (w 0x13ac2848e6f0ae6 0x1341f640c18002 0x172430381eb104e 0xe8e1d788fa84c7))))) (q (w 0x13b42778ba3091d 0x311c6318c0887db 0x10e62688439089e 0x4c00783a91309) (w 0x247cb93002a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,10847144930335722373139),(3,2150150837085292667578302660231172),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(15,98967389003828),(19,139649050722388),(23,66498447197157976588894352),(25,116561655931021),(26,11342749829),(27,604184865318429938479321612437),(28,11953940565911451246596),(31,391843955383279623),(32,30830486416546752706707495),(36,810717207863918633),(38,1040433780048076967),(40,999908529354784903),(42,118211795648564),(47,31434764786843090300485639),(53,1044945627757289607),(56,675614716533833756),(66,2150128556582695424374146664136721),(67,31434764786843090300485649),(68,64987363763647084315574367),(70,95117487751301),(77,11274756136),(78,1040455773166575782),(80,67),(82,28412966872730374338822148),(83,609136323133382041685091147919),(84,1013423726283423879),(85,86321663098964),(87,62871743390167550533894278),(93,1148548761293283526),(94,8191295708470671753364),(95,995397782834733202),(96,1013376442451009593),(102,981902929958609095),(103,1148549309371162772),(105,10404368998033204142103),(106,125907840344240),(108,8523427206779434082451),(109,17614238573113873849913672600012554271),(110,127008962699471),(111,1368199),(113,73752998423698609201070285),(115,83016886403110),(130,14647097636781151133702),(132,7859128219301800099880),(139,9003038028203050729629),(141,959353042293014580),(142,959376134184804486),(148,572015433100984348),(157,74961333834901890245099640),(158,74357461301979076927676551),(167,36874525164759746403885085),(168,15099961385),(170,60480052568105),(171,140202162659535),(176,9224371956933029240979),(177,1040453574143393942),(180,120960709206197),(182,743160464674299933),(189,1040457422299799725),(190,1026919682832375940),(191,16711852243),(192,121510062096436),(198,123709488226505),(209,1040457422433992870),(210,2089141),(211,1108007568553951367),(216,1031445275242807497),(218,8080633258427125235852),(225,73752740119739232385466501),(226,66498779337645890406162580),(227,127008023060627),(228,127004935766152),(238,15089670863666976956420),(239,10773348923201055662084),(240,10773348927599370608644),(251,15101239501),(260,4464575992130506661895),(263,1182078345683406479799258878105598260983160838),(264,792729753027379335),(275,8523726910),(284,2150098844510337037310529657520132),(286,118211795378312),(288,572008833883766822),(299,66524010561558),(301,1806001728584532012),(304,105014568091701),(305,1044962122512375977),(306,1098995421160743045),(307,6577340475),(308,12483674284),(310,8301994195558983770256),(316,12080578612),(317,1108009218089869462),(318,12819341489),(325,8744603462786566275220),(332,30789681405967),(339,574473397053927716613254389929),(340,6530890553210060480550),(346,53332622827537),(347,12148007057),(350,302088803723180788214564790280),(351,3910970979345934680080),(353,810735354235617332),(354,90713467822109),(356,936844940431990924),(359,12483698833),(373,2150145892881106411127018310778884),(381,9408852910117267865652),(384,105007387443222),(386,103366241058964),(391,1013430327111630998),(392,69825297244231),(393,311994440469399473598249353220),(394,846773490727428134),(401,103365905211486),(410,486417350145703964),(411,7748474768760792842387),(412,436892599463444511),(418,69824827506767),(419,1148545462221480112),(431,12685000861),(432,9408654724793481027741),(436,679996),(441,69825297080351),(452,9408839379524156366998),(453,140202632143007),(455,463904850238152745),(462,80273342496835),(463,172881056735797143739716496884345524600838),(464,14647138180724011745284),(465,1031448023216472133),(466,125906229543069),(467,108311694327940),(468,109411205955716),(469,116008275722372),(470,124804368744580),(474,172881887543871709431174998373975550427159),(477,1416245700833052628831042351110314079472173100),(478,6778691661),(480,17282012676570774013580267975096999942),(481,11953940561512800755716),(482,11953940565911115702276),(485,8560226111637156855941),(489,1031444175731146949),(492,954875284611965060),(493,1026932878649892996),(494,1026937276964839556),(499,968372886065676340),(502,30226466287150050625290312),(503,3800484173535877865510),(504,12027736546106405347334),(505,807168341448901064183173947460),(513,122060220784775),(515,9408879935014238273736),(516,1035941177416278150),(517,1035945575865442438),(519,927846537203146886),(522,1148541614467481652),(523,1540159),(527,120960574365829),(529,3837386691973034164231),(530,74357535124984168784773257),(531,53331213148177),(532,900801843922632732),(540,450409996355280968),(541,4464566955791106752548),(543,77077211823232327721877545),(544,15053020595190753755202),(546,112709740839044),(548,2150187987074752483947930328563731),(549,113809252466820),(551,745532),(552,120406322233476),(553,1035947774888738918),(554,224307217989731),(566,1148552610657673382),(576,38387453479846891496267846),(578,12148088989),(579,968384434159108228),(580,1108007568822427798),(583,8523427206229074215038),(585,1040457422299758719),(586,1062963875161890992),(590,131401304367238),(591,1040449725315408017),(599,12396648908482947579920),(600,1013429776953188485),(609,1098995421161267333),(613,14429708424),(621,14757823148216879308818),(627,74357940935342691024519315),(628,574468258824028433212132106404),(633,69825498177565),(636,1144031413340717084),(639,120960574849172),(642,123709353918621),(643,66524614664214),(646,572014332448677958),(652,69218862368651436592898098),(655,122060220711062),(658,1013428127551529110),(661,999920074226901139),(662,544983389170999303),(665,8191336271656999526550),(668,628947897159989211547749826710),(669,314468810276252043934337310764),(671,1098998719897100436),(672,76775866442615785679896731),(682,123160135106716),(685,1747456585514975276),(697,15101141161),(700,140203773108381),(703,2150173131189928875084353894891550),(704,1148545463832297670),(721,9408956492908697215096),(739,1148516872367800350),(741,15436906723),(744,123617129559521572080230421),(746,468429892288585764),(748,1204384537726240838788763832915610642992709676),(751,3984965149812410720297),(755,1062977070777794724),(758,2576128482901506729126833940480006),(760,4095650118955552137298),(763,807170154911494033511581073480),(767,1144019321397559454),(768,123709957767220),(773,125906229469331),(789,262463237486290336104581316612),(796,557138005042184775737797558404),(797,136905708314793),(802,64685353579603614302142514),(803,14462814841979846115358),(808,64080447839805958127001650),(809,1148553159809163421),(810,1099002018432000148),(811,12752224442),(815,1639370194458083372),(819,130307430383788),(823,1648378493358686254),(824,53332018831392),(826,1108012517295775942),(827,120960574595205),(831,140203236507817),(832,1144045712428351662),(835,1148553159339401373),(836,116011966808201),(837,516157),(838,118207433212039),(864,1130537659036631188),(882,123159597981865),(883,140204444663965),(885,631423777459952433327421112520),(886,2040040),(887,3800452665382795730983),(892,69825095983130),(896,50780640190802180927012904),(901,140202632470700),(906,21103948867117166234777928460451258388),(910,13503588686185123004494),(911,69826371133471),(912,139654620708924),(914,5839167556),(919,140203706269886),(920,7896021713497137275014),(921,1044958822098583748),(922,1751936540138848260),(923,140204578291884),(924,1769950938648330244),(925,8302039248048467902494),(926,1787965337157812228),(927,1751958533056086060),(928,1823994134176776196),(929,3318039),(930,1842008532686258180),(931,57181383336013),(933,15089760920264280948740),(934,51683154108442),(936,3252501),(939,1143996227424780340),(940,3350807),(942,3318043),(943,3350811),(946,3318049),(948,3219749),(949,3252517),(951,3350821),(952,2150187976797812961937824321626118),(953,3252519),(954,3285287),(955,544991085819666477),(956,3350823),(957,1769972931565568044),(958,117111881113734),(959,1540255),(960,14499618272979467206722),(961,1819512527466643500),(962,1842030525603495980),(963,8302030245798761267240),(964,32038784983802034472189980),(967,3187007),(972,9371846778645937561682),(973,179776997064803),(975,3219781),(976,3252549),(977,7859123705255805616180),(979,981897982156111924),(981,38387305766268417840873500),(982,3285319),(983,3318087),(984,1116980128896811128),(985,14942340130748496445506),(986,14647120165776485146642),(987,14610298737421724516418),(988,218259904036963),(989,8412710707491904209032),(991,3318097),(992,1031441426750709908),(993,3318111),(994,140200551882933),(995,17114243241),(996,1556541),(997,80273342496875),(998,17114300588),(999,756685010740740136),(1000,1026900988382969956),(1001,900800198816596040),(1002,954843394345042004),(1007,2576128492272046993798201285656620),(1008,1143994578694602878),(1009,1819515279198765102),(1011,963850593599782998),(1012,1035908187637710950),(1013,1008886589873487968),(1018,70126147096801536703266948),(1019,657604719426961424),(1020,900819436108496912),(1025,6936444176865115275272),(1031,1044958822098567304),(1032,17046528094),(1040,3837174991453258162181),(1046,125908377215123),(1047,711649014467035166),(1055,3837174995301750185989),(1058,9076870067985174806567),(1059,1441853),(1060,15101296847),(1061,810728206269186100),(1062,15101313169),(1063,1144037465621373086),(1064,8523301065852391047300),(1065,69825498636320),(1066,1044947826982289544),(1067,2069021206831636289597004616712196),(1068,99515802632276),(1069,544992186539229222),(1070,544996034964398118),(1071,140200350310545),(1074,127008694149255),(1082,9003056068993060544676),(1086,1026930674324283433),(1094,1148544912062988454),(1098,17613609731753707957505723451719188486),(1100,711654512695975969),(1102,1117012568181407864),(1104,1071984270032773325),(1106,262470492295757778020965957638),(1108,544983387828822047),(1109,13490266278),(1110,262470492295739760873408970758),(1111,572023678968438815),(1112,66524480446484),(1114,468430992873914404),(1115,1044947826982125741),(1116,1148555360644874430),(1123,981897982155915292),(1131,17114202269),(1138,123315119627687931564097602),(1144,11812200542),(1153,17114144925),(1157,8523595835),(1159,5839167511),(1161,463922444504809545),(1162,463924093772251215),(1163,55531042054164),(1164,815244451958202516),(1165,8523595838),(1166,8523595807),(1167,51682885672982),(1168,779213455781740692),(1169,7248453700),(1170,17114325164),(1171,13503588675189469765710),(1172,9039863975001919627396),(1173,134152566751389),(1174,722987209224468274106188791845),(1175,3837386676579871277078),(1176,463922444504735766),(1177,8523620383),(1178,136904768676053),(1179,468429893160902701),(1180,140203706269907),(1181,67624126316566),(1182,572008833883766806),(1183,120958427046042),(1184,51682885394454),(1185,391847256200224799),(1186,5839167508),(1187,1044952225297277064),(1188,9372008966515297222862),(1189,13490110599),(1190,1040444),(1191,2040039),(1192,572010484829167638),(1193,118208171507848),(1194,69824827531295),(1195,135802303979668),(1196,9002970490153102114949),(1197,959382182841196677),(1198,12819202207),(1199,311992928684890623010150793238),(1200,120960574963893),(1201,51682885673030),(1202,136905573253192),(1203,1148505326489878670),(1204,88859811129695350697410566),(1205,69825297096763),(1206,73753182891143743537709225),(1207,66524010545172),(1208,74357498236005668642955430),(1209,1040449725517078678),(1210,1108009217821393055),(1211,572017632124526614),(1212,9076843046387410395302),(1213,9003024534998502449353),(1214,999917328266420359),(1215,8486529217774857560160),(1216,2040009),(1217,81919253839900),(1218,140203236565190),(1219,9371981942711529709673),(1220,954868135906754644),(1221,990909029768831124),(1222,1540265),(1223,15101296841),(1224,136905774579798),(1225,756686656652083240),(1226,900801844728102964),(1227,1116974629257904180),(1228,262470492037476332793191841836),(1229,140203773083820),(1230,16712106199),(1231,1098988268294946888),(1232,1103491867922202676),(1233,17114202271),(1234,1108020212937572502),(1235,1026937826452086931),(1236,1148541610709139598),(1237,959359089606967336),(1238,1044947826982305928),(1239,105015844151461),(1240,1116972980930379896),(1241,117110136520868),(1242,959379434061930643),(1243,127554691563656),(1244,990909029500035205),(1245,47834460618772),(1246,123709488152735),(1247,69825498669118),(1248,46733808001044),(1249,17114800372),(1250,140202833739935),(1251,1144019321397502110),(1252,1040442026653720711),(1253,123709018398917),(1254,1044934630963486856),(1255,1556649),(1256,1148553161353183422),(1257,1031423832416747653),(1258,12147990664),(1259,118207634505758),(1260,83021986971678),(1261,1071984266475577509),(1262,1040449725516660871),(1263,110512261349512),(1264,314470321507367581710836760620),(1265,959379434061930644),(1266,110510986133649),(1267,69825297113135),(1268,13490110609),(1269,46734747738185),(1270,69825498570825),(1271,12617900199),(1272,1031438677635891369),(1273,9126993941),(1274,10537205893),(1275,8560320698775009566884),(1276,252230719546621981),(1277,140203236368585),(1278,274854729019115366590001463342),(1279,32039670540121858879045636),(1280,3911173669917139836969),(1281,32989107363876),(1282,262473514794756239832910438404),(1283,114358941221000),(1284,1013429776952918153),(1285,8117526774614909689990),(1286,34088618991654),(1287,463926291520200745),(1288,31435797804513967284232230),(1289,10404224882845128286229),(1290,1040492),(1291,46734747541533),(1292,3726683702386955296809),(1293,12752126013),(1294,130857723240593),(1295,130857454665901),(1296,1071984269965525196),(1297,14966071328),(1298,11812462749),(1299,66498779337650835523969156),(1300,136905708339381),(1301,1941626),(1302,9187541525778134745284),(1303,382836758209134612),(1304,1071984269965263020),(1305,9150296699128104280149),(1306,1548410),(1307,8412616116498780954676),(1308,70126110207819738898407560),(1309,8187912261),(1310,15839396015),(1311,125907236135081),(1312,1026930671908069381),(1313,1783483730447679532),(1314,468430989853859887),(1315,7248453652),(1316,12685058222),(1317,5704810556),(1318,1148538315798208669),(1319,136903493329064),(1320,57181517570055),(1321,963857190199500886),(1322,68009604521225754697244822),(1323,572010484829167686),(1324,463901551501844502),(1325,130855843790957),(1326,8523595823),(1327,8560320698775009263749),(1328,47833453846550),(1329,8117526762517597233299),(1330,32988905898004),(1331,32989107363860),(1332,9371909852130196578344),(1333,9933226007),(1334,114360551874702),(1335,8117553784115361456276),(1336,846773490727403542),(1337,102266125492383),(1338,1114135),(1339,382836758209249309),(1340,999886538451083406),(1341,53332622434333),(1342,1108007568553975958),(1343,9408650222836476444713),(1344,10067542025),(1345,9408884439714316550316),(1346,2555846082063747991168796903096350),(1347,13490266260),(1348,463926290513526825),(1349,67626274054214),(1350,53332622417937),(1351,1071984268556165296),(1352,1098996520874180756),(1353,47834460495901),(1354,123709488234655),(1355,130857454641328),(1356,1026918033095172228),(1357,15101313231),(1358,67076987658269),(1359,4058752127208035762239),(1360,12752167057),(1361,17114300561),(1362,15101255887),(1363,495453140528439334),(1364,1013420430366113928),(1365,16712122581),(1366,468430992672546863),(1367,16711868597),(1368,1040455223410835663),(1369,1108009218089869510),(1370,3837377677628094578708),(1371,140200551817364),(1372,1148555360443572383),(1373,1044961020316393641),(1374,9003038032051945513128),(1375,314470321470415540720478142508),(1376,3837386689776091471910),(1377,810734802868903988),(1378,134152566751365),(1379,8523538463),(1380,8560329696077853819015),(1381,1108009218089869447),(1382,12147892357),(1383,123709018448029),(1384,3800484189480675614761),(1385,15101173917),(1386,123709756727453),(1387,123709353992393),(1388,463918595878494230),(1389,69822545518633),(1390,51682885672991),(1391,32439351549988),(1392,13490167941),(1393,1026919677798326313),(1394,8523259933),(1395,1228933),(1396,1108005919286091926),(1397,1433767),(1398,981897982156013608),(1399,53331481591825),(1400,75564874335441879278280861),(1401,103366240837765),(1402,8117414171977157157012),(1403,1035937873579024425),(1404,1482925),(1405,95668787273879),(1406,463926291520102436),(1407,4464566976134219612168),(1408,9076843046387410083975),(1409,7010550965365929853073),(1410,117112082825397),(1411,117658348609669),(1412,4095636594410358423596),(1413,9408911461310067622054),(1414,124807187701924),(1415,544996034964144169),(1416,9999933525),(1417,55529968205861),(1418,140204511650014),(1419,124806717800596),(1420,118211795779765),(1421,1148555360443285679),(1422,756691607340458024),(1423,7711644345298250530845),(1424,959377233696587923),(1425,76775349870719781284741294),(1426,11812569247),(1427,140204578685118),(1428,15101296735),(1429,55529364168745),(1430,103915929854108),(1431,134705074331846),(1432,9150539889657476718621),(1433,70126147137343280272277672),(1434,1098995421160833157),(1435,16577634437),(1436,136351521906729),(1437,1148553159809417388),(1438,1148555360443547711),(1439,9408947485157673500831),(1440,125355601207437),(1441,125907840344228),(1442,17282012711237326575327518455906025508),(1443,8486403092793753395252),(1444,1148547662855143593),(1445,74357424376962982666748052),(1446,9371972920119111884869),(1447,9371972920119112179817),(1448,8412616104406569263134),(1449,8412670170691841892436),(1450,140202833838287),(1451,382851053202612229),(1452,1035953266741813289),(1453,8412616116501197168692),(1454,17114202287),(1455,860283745827127432),(1456,262474119257666047147497807878),(1457,59380608049188),(1458,212951378718400714010800594950),(1459,6936790980428728803396),(1460,16711868629),(1462,11811676221),(1463,954849990944653375),(1464,53332421115935),(1465,77078171598925696362324088),(1466,463922444504834121),(1467,7932901679850289528979),(1469,59929088598036),(1470,47832917016595),(1471,544994385696727110),(1472,69825498669088),(1473,77078171589914098054824056),(1475,468430992672604201),(1476,1148536116574019785),(1477,9150589481488032718968),(1478,69822746861615),(1479,69825498636350),(1480,391843957262589959),(1481,1144034165945630846),(1482,7674750854955969683591),(1483,140200350449823),(1484,544991083806138388),(1485,7932996253789706584092),(1486,876604),(1487,38085074311364760144543774),(1488,1941631),(1489,107),(1490,968387732626989206),(1491,491579),(1492,483357),(1493,544982287713116165),(1494,74961555258889419034435704),(1495,69827176046639),(1496,71637415128354257066598598),(1497,9371972920119111884882),(1498,1040453574143418569),(1499,1026879545892315177),(1500,140200350449836),(1501,252229070212161574),(1503,401453),(1505,8486515705882638614727),(1506,3837386691974577856580),(1507,3837377684772437008389),(1508,1099008066954502340),(1509,1302685),(1510,1148545463832150192),(1512,1513259508011958288),(1514,140203236507838),(1515,1071983720276877513),(1516,1148544913740849353),(1517,8560194582591139094664),(1518,572024229395554336),(1519,3837359659931050491912),(1520,549493036447842323),(1521,5167947836),(1522,1026940575633997924),(1523,1040449725718405270),(1524,69825498431519),(1526,846773495492722782),(1527,139649856028688),(1528,1022374296796299300),(1529,73752740119739232385466516),(1531,5704917069),(1532,32040297805993102333558828),(1533,269902968788186869195566759980),(1534,269902968788186869195566759997),(1536,9408947490108965724326),(1537,981902380337037398),(1538,77078171553884201188122744),(1539,9076798001594171441302),(1540,6107603012),(1541,140204243140780),(1542,3837377671030823256069),(1543,3837386668882283233288),(1545,56631627472937),(1547,1035937876733272169),(1548,122060220317767),(1549,1040449725382860936),(1550,1117012568382709880),(1551,73752887671172173986431108),(1552,463926290714894377),(1553,572014883815202898),(1554,884787),(1555,140203236565158),(1556,604183655986723406334272274580),(1557,122408425186410819356295234),(1558,119688342092277903713206338),(1559,8228216247351033626654),(1560,8228216240753963761694),(1561,1523889),(1562,463926292795433001),(1563,9076798001593969074199),(1564,12684271684),(1565,815208713937395780),(1566,954862632442249232),(1567,1540241),(1568,59377789108262),(1569,56631627259945),(1570,968391031363379333),(1571,884827),(1572,8080520668436440973452),(1573,70126110207819738898301060),(1574,74357498236005667501834374),(1575,1044949476249747589),(1576,70126110207823587592184006),(1577,7674750867053080666247),(1578,1040453574142902404),(1579,8523726942),(1580,140204444647625),(1581,468429893161033801),(1582,1071986467646464175),(1584,32946918275626545650696196),(1586,574473697957081921931403395206),(1589,802216581217963559589350285382),(1591,117111478722729),(1592,140202431144134),(1593,9408947490108965724358),(1595,1076486768202145926),(1596,2656412220204165152772),(1598,9187293792605397385245),(1599,756684461185761320),(1600,9150611998933997396054),(1601,123708951306399),(1602,67102983763327300746215558),(1603,1121513419298078868),(1604,609136020496080754009288392838),(1605,17114800357),(1606,6198763614035793461288),(1607,53500502207759377060143142),(1608,13490364549),(1609,2066274051777483743252),(1610,454910297112125460),(1611,122601385640006),(1612,1212551),(1613,50780751195580227617062952),(1614,13490184327),(1616,17114652849),(1617,10671497351),(1618,572008835561726025),(1619,14429520007),(1622,53332153114655),(1623,1548415),(1625,3726494533608875917317),(1626,14429888659),(1627,756686111057674280),(1628,14429708436),(1629,30225949719762040749342724),(1630,8412674663849934520452),(1631,73752887527039391577047172),(1632,53332622434321),(1633,855786195460006033),(1635,117110606307506),(1636,12752126074),(1638,6198817630840156389405),(1639,756691059061342248),(1640,1099008066954502308),(1641,16712122597),(1642,86321730297989),(1643,1108003720128938134),(1644,47834259333127),(1646,55531176370249),(1647,103366240985236),(1649,15101313225),(1650,52232909922324),(1651,1031442526463664276),(1652,103365905580191),(1653,423386197487042582),(1654,136905574121687),(1656,9002898420463094104198),(1657,1148544913002610895),(1658,1121499673456427156),(1659,140202632265903),(1660,1148539962515513494),(1662,609136020754357694537387278470),(1663,53332152672285),(1664,67076786634805),(1665,1108012517094449353),(1666,9408884439714182586569),(1667,463901551300517910),(1668,1031427680908943508),(1669,140202162692255),(1670,6308945939),(1672,981901280825409620),(1674,1148548761964372158),(1675,140202833731774),(1676,33539064528934),(1677,17114456223),(1678,1108003719927357575),(1679,2040037),(1680,1031423831812767891),(1681,127007486189734),(1682,3837359656632179630088),(1683,1031445275242733749),(1685,4058752127208774099017),(1686,75264081897717705106325636),(1688,1008892638194090080),(1689,1212439),(1690,110512261218452),(1691,1108003719927685270),(1692,495452590638293065),(1693,6644473876),(1694,92918800089233),(1695,252230719546564628),(1696,495453140528185385),(1697,1098995421161300116),(1698,11342610565),(1699,122060220711071),(1700,8560329692229227577479),(1701,138003609215111),(1702,123709353959581),(1703,66524010487828),(1704,47834460635158),(1705,118209647952019),(1707,1144032512986611838),(1708,127555094257828),(1709,963869836059918422),(1710,12617851025),(1711,9408852908469007302810),(1712,8781695141207319584934),(1713,2039977),(1714,16712122549),(1715,1108007568822427783),(1716,9371972902526926135401),(1717,83017289105458),(1718,7674768869354344947848),(1719,923334691171475592),(1720,954862087519248519),(1721,2597141),(1723,9150634525732254580777),(1724,968356941871964223),(1725,7933032307332180639879),(1727,314468809833471633322033012780),(1728,81921736933429),(1729,15089819494550180372486),(1730,1302589),(1731,4464535452035601211414),(1732,84023517582451372263194642),(1733,92919404068999),(1735,135803981824147),(1736,8187715613),(1737,8187715629),(1738,436900846270406673),(1739,436900845800644625),(1740,1116979029250982008),(1741,30789882757165),(1742,391858251316477959),(1743,9039760383413524357277),(1744,1765472083670319150),(1745,6494037633200664150150),(1746,9408965512753544028359),(1747,1918587496001439842308),(1748,17614299395583884019244364937715302404),(1749,47832514215955),(1750,140200484135007),(1752,1148544913942175945),(1754,12752224431),(1755,9261373532570748764310),(1756,67075914219597),(1757,69826371133527),(1758,544992182982221832),(1760,815218059786231881),(1761,51683154083866),(1762,981897982155816976),(1764,53331213131793),(1766,92919873962120),(1767,1144031963700273247),(1768,1144050652847808543),(1769,9408852905719624155286),(1770,1008893737839919200),(1771,959376683940782227),(1772,123709957972125),(1773,128104447385748),(1774,122060220211335),(1775,1040455223679312073),(1776,572004985190268959),(1778,666602570349469781),(1779,2576128491667288936085707345477676),(1780,9371954918371362455710),(1781,2150190453584585906418744278794244),(1782,8412679160296561352741),(1783,2150158272886700134584118252052486),(1785,76775349870719781553152165),(1786,135802303979684),(1787,16616688734915021052845882554951286790),(1788,1008926177124515936),(1789,262470492037476332790507159556),(1791,1031434827734524040),(1793,572013781283414063),(1794,3726494533608876089364),(1795,1067474069576982676),(1799,1144032512785285246),(1800,572004986935435337),(1801,140200350490772),(1803,486445391383273513),(1804,119687567288493311217205314),(1805,382838957433856029),(1807,4021660454836207239213),(1808,11342700701),(1809,120960574890117),(1810,1022421581635739802),(1811,46733808017437),(1812,9076870068535266394151),(1813,2576168108165991834075945559752735),(1814,14966317118),(1815,2150145887743171664255145149112326),(1816,110511455912069),(1818,1148555359906750654),(1820,9076811512392852299911),(1823,14295728309),(1824,31434764786843090300469265),(1825,13355778183),(1826,1204360),(1827,9150598493085333971064),(1828,9187527981989809660036),(1829,30830486416546749686530052),(1830,56629010014249),(1832,8523710524),(1833,571987941552021526),(1835,9113718510239037694120),(1836,14905446626656480772140),(1837,554003234286264358),(1838,14295302277),(1839,127008694263967),(1840,1116985626119446648),(1841,70126147101307335890870441),(1842,239579890281490208070785691933965449281580),(1843,1148538314254704751),(1844,3837386689776091471913),(1845,10671521939),(1846,8302034752147570655388),(1847,15100870713),(1848,14295416979),(1849,69825498636368),(1850,14295474326),(1851,995412629462950021),(1852,3726512549656854413353),(1853,1035941177416278159),(1855,572024229798355023),(1856,55531444805705),(1857,32947139744644019507281964),(1858,17614380569785721819540063253036343300),(1859,3837377684775725506565),(1860,262463237744544753136515039236),(1862,7248240693),(1863,67076048461901),(1864,12617875615),(1865,1004359347591594057),(1870,1787976885251268612),(1871,38085664800831002338754590),(1872,16711983273),(1873,8707894637619850805385),(1874,117111478468741),(1876,954875284611965065),(1877,1035945575865442440),(1878,46733002711069),(1880,11812577445),(1881,11812511903),(1882,74357498236005666696560809),(1883,1148555360644874399),(1884,7416401851884957122612),(1885,572024227046481959),(1886,5030587289350263811487800436637816),(1887,9408956494009484279928),(1888,70126184003803232857030790),(1890,1112516666678870180),(1892,126455716831366),(1893,38085074311364760010285086),(1897,584377824689800799288105926788),(1898,105010273099817),(1899,1116979577060253719),(1900,9150296695278068752469),(1901,9371648620261259255829),(1902,454894352247103508),(1903,55528894308372),(1904,3837359658831538847752),(1905,3837359656632179826705),(1906,136904834859108),(1907,8191340761509711290518),(1908,140204243230897),(1909,1148555360443162796),(1912,1148544913941979311),(1913,51682885648391),(1915,92367097372725),(1916,8412526037911579992116),(1917,16040460463),(1918,9371657627461319581781),(1919,103366576668831),(1920,981897982156275784),(1921,1076487319165960318),(1922,128108607766600),(1923,436900846203306001),(1924,252230719546695721),(1925,73753035317191153860919429),(1926,1026930677478531177),(1927,1035953269896061033),(1929,1035937873579024485),(1930,1035953272043544681),(1931,1040457422299799716),(1934,262463237855265752723526688774),(1935,270248416993779732),(1937,423386197487140871),(1938,51683154124822),(1939,3099179116718851145732),(1942,1008923424519667808),(1943,7674561686727914750087),(1944,1076480171736342663),(1945,454896551471783977),(1946,3726494533608875991045),(1947,3800452665381654700063),(1948,12483657887),(1949,60452489550662669649248287),(1950,51682885550111),(1951,572004985190391839),(1953,139650795937950),(1954,11274756149),(1955,68914601461173289272934453),(1956,1148555359436939483),(1957,454917443333464069),(1958,64078898002561989708546101),(1959,15101190303),(1960,14905541226988338266156),(1961,53331481927712),(1962,62871669742819887648219278),(1963,936859236700815505),(1965,2150187986168168849249794175631432),(1966,1035945022283628572),(1967,117111747281053),(1968,1463706163987136516),(1969,9371657643955940237345),(1970,3099219652963989602310),(1974,8412417925680925843484),(1975,9371981927318366920809),(1976,8486403092796035375156),(1977,73752334255334215948337289),(1979,119860794826885),(1980,3099179117818564100100),(1981,17614319630945116237413140402324873222),(1983,1008927826794610843),(1984,1148541614467727558),(1986,1108007568553976006),(1987,544994385696464934),(1989,70126220901799928511668391),(1991,1639370194458026028),(1993,74357719601440902301991080),(1994,9113547359708362563741),(1995,12685058225),(1996,1482911),(1998,609136020754357694537387278535),(1999,9076811512392852299977),(2000,1108010317802823878),(2005,9408884439714182652111),(2007,810723254305456144),(2008,140203236565127),(2011,9076798001589674623108),(2012,990887586070429836),(2013,12752109725),(2014,572013783632502857),(2016,5704687635),(2019,53331683172383),(2020,1035942826683719814),(2021,5704744980),(2022,140202833797321),(2023,53331683303455),(2024,1556625),(2025,45641820202892146101338134),(2026,140202833797328),(2027,123709958004941),(2028,123709958086869),(2029,123709756727509),(2030,5829828726513952874590),(2031,68010305569533958764396671),(2032,77078097766906256881344662),(2033,12617990309),(2034,9076766438458326548575),(2036,963850594338021462),(2037,963863238788849750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x263a2f0c6fd1e91 0x315a303cce30a62 0xf7c1d145f18be2 0x338c2ae851109da) (w 0x15cc78743a389a2 0x302231fc3a30002 0x462384390ba6 0x23ee61183ec904f)) (q (w 0x2dae37983451d1e 0x2de62688001104e 0x325c2dc4b85881a 0x1a445d8846f07be) (w 0x2e146b486731442 0x183c26884eb0ae6 0x18fc1d184c70002 0x15ce6508bcc8747))) (q (q (w 0x1af439b82a30c09 0x18745f242a38dba 0x12d42608f01091e 0x183c33985e1143e) (w 0x1304274448f8e1e 0x198c51f81e70d36 0x123c60b8f15059a 0xb544f842cd8c1e)) (q (w 0x13a6229848f8982 0x430b848f1e01 0x305c78a84e90746 0x28c2274c3a30002) (w 0x13a433984071942 0x183c28485910b0e 0x13ac00083a3059a 0x3c34778873689d3)))) (q (q (q (w 0x19cc33f8b150e5e 0x114c30b8f008b73 0x13a4492872e8c7f 0x41d184eb059a) (w 0x204c30b881c8cff 0x13ac16689248d23 0x16f25c2c0010746 0x3dc34845bd8a6e)) (q (w 0x16f46af854712de 0x3dc41ec85e30d06 0x183c0e581eb03da 0x19e431f8f15182e) (w 0x1adc35585b90cfe 0xb345c28b3b0d72 0x41d184e909d6 0x1a140058c648b7b))) (q (q (w 0x3b142f283d9005a 0x2cec35586b70b7a 0x3c5460b860f170a 0x13ac16684e90b72) (w 0x19fc33d83a30002 0x16f42478f148b7b 0xb3427485b9182e 0xb361d1800109d6)) (q (w 0x1744002839f1375 0x384405082dd0ef2 0x3e64430439f89a2 0x3a3c41388fa891f) (w 0x2de45a744e98de6 0x16e61d182cd0002 0x1f6c50a8d930cbd 0x156a2dec6f31b06))))) (q (q (q (q (w 0x2854384873504ee 0x156e37980f501de 0x2d6c2ad84851035 0x1bcc7478f0d0b7a) (w 0x228c1d182cd169e 0x121600085b90c3a 0x1f9422085710e39 0x336424289448ae3)) (q (w 0x3362242c4d10b72 0x3a3c1f645b989a2 0x10e437983450ba3 0xb3426885b91196) (w 0x16e624285cd0746 0x250c4128e211085 0xe64448836d1d5a 0x183c43c826305aa))) (q (q (w 0x188c06082cd090a 0x3884415463f8002 0x25142ad85bd101a 0x2842e6860f04c6) (w 0x456386f31d1e 0x98e31f84850b72 0x20a44a285bd091d 0x1bcc7478ac704c6)) (q (w 0x16e42e686230c7e 0x98e00084850142 0x98c465843916d5 0xe8c16684d10002) (w 0x15c2131c4850b9a 0x362c3f4448591ca 0x3ac7b880190c16 0x20ec4a2839f0e8a)))) (q (q (q (w 0x305c5638cd9000a 0x12143bc8f1515ee 0x24043798e8f114e 0x98c7b784d1068a) (w 0xe8c16680010c2e 0x10e447d40c18182 0x1bcc74783450182 0xb341318f6f1e26)) (q (w 0x30600084d10746 0x8bc138826f1ca1 0x9d450141cf839e 0x28a2131c3551ca2) (w 0x2eec117426f8c82 0xe7e0888d44859b 0x2afc14f847b1611 0x10e648d8c570b5e))) (q (q (w 0x1faa247cef71d59 0xc722adc1330272 0x25c22b8c331065e 0x16e637085c90c4e) (w 0x23022dec1110609 0x1dfc68f834b1e66 0x21fa31fc8671cde 0x20c231fc63f1f32)) (q (w 0x267c103863f1bc2 0x1b8c6b18e6f10ce 0x230c36789c31196 0x21fc36786e90db2) (w 0x1b7c2c681a68c7f 0x1a163198cec8cff 0x2a5236cc5f310ad 0x18e23bcc58f1fae)))))) (q (q (q (q (q (w 0x26f4573814b009e 0x11f41884639826e 0x11ec23c8c568623 0x98e193826290af) (w 0x17f614b829f0bf9 0xe620d80390831 0xbca451c59b1dcd 0x1a2e16e831d0d16)) (q (w 0x2cba2c4c5891fb1 0x272c40748a79f3a 0x1864103892e901f 0x1044f5844891cb) (w 0x36ac5be8d510be6 0x10600084d1024a 0x112637e859b0e59 0x2b1247dc62d0815))) (q (q (w 0xfa4b8c2650d8e 0x3c744b7403f807a 0x25824ddc3271406 0x25c24e5c4df0a8a) (w 0x1ab436049718daa 0x134c26a88ac8d83 0x252a456c4f509de 0xde449e494b8272)) (q (w 0xb747a28e04927b 0x3a1c4ff4a2981ee 0x2b1631086a318b6 0x36223ddc6350f75) (w 0x13542208d7f0eb2 0x31623acc6a709a6 0x220443f888f0d9a 0x271626389c49677)))) (q (q (q (w 0x60421a88fb0859 0xb0c1e780771c46 0x221a47dc055026a 0x10b431a83df10b6) (w 0x399c0aa485b886a 0xf341e388870026 0x15ca5b5c20710b6 0x2dac44485738c5a)) (q (w 0x212c58f83871a36 0x1c40a281130206 0x22140c985c710c2 0x220468d88fb138a) (w 0x23ee0c08a2680e3 0x7fc2368f731119 0x16c6de82331112 0x75c189446d8652))) (q (q (w 0x8c410481551826 0x2f32104c329040e 0xaec10488890c5a 0x154441887b0572) (w 0x3be447d846d0e1e 0x1384081882d110e 0x3ebc430884b0192 0x16c040807700de)) (q (w 0x8264408b3b10fe 0x394215dc10f0299 0x4a2189c65d126e 0x1be42d9894d02ea) (w 0x159c52e446d8ace 0x3ebc4a58eb891f7 0x271643f81bb101a 0xbee0fb82fb0c01))))) (q (q (q (q (w 0x222213cc6e304f1 0x297633486731a72 0x8c258fc3e117bd 0x3d2c0eb85c3108a) (w 0x298418e48458c42 0x2cee1ea84fe94c3 0x1a125b5c6ad0e51 0x1ac445346858d96)) (q (w 0x2de62b68998914f 0x33442584bd0795 0x1224272868907fa 0x154a1e5c5210a3e) (w 0x27da425c443089a 0x1fd636187f50056 0x311a4fbc55f0b65 0x2df63ed84410cbe))) (q (q (w 0x22825c2c6d119a1 0x3032450cc570cd2 0xf7c4224bb180c6 0x122422cbb100c6) (w 0x128c2da40498e1e 0x221c1d78a3e9763 0xf2a5ddc91709ea 0x116c38243cb8c86)) (q (w 0x3a943d14bbd8b5e 0x13245ca47a39a6a 0x36143844b9585b2 0x2244499882b0de6) (w 0x218444288810092 0xc7c61b85fa8093 0x17ee35384cf0d46 0x2f0635384d51b11)))) (q (q (q (w 0x2f3e00e80250469 0xfc0318d0d1ec1 0xf8458f856518d6 0x2d1c3348b0e807f) (w 0xe1c203872f1112 0x15742b4882b1a36 0x2c7e4418279111e 0x2d1e1ef8985168d)) (q (w 0x20ac4448d1b080d 0x145c351812b170e 0x103458f8b470a22 0x154441889110c2) (w 0x60433b4b1f910e 0x3c5c6508bcd03ea 0x1c20bdc63502f6 0x2394095882b0412))) (q (q (w 0x21fc13c8b39111e 0x6043fa84fc80e3 0xf34368842b0862 0x5ec444807107be) (w 0x21fc27588610c6a 0x220c4488887163e 0x7fc446407180aa 0x3cdc67583df1112)) (q (w 0x2ce409585690a2e 0x11243d3418184f2 0xe1c68d86dd13f6 0xf1c104885a8cef) (w 0x1cbc2cd87a7097a 0x222410381550cd2 0x20ac68d83870cee 0x9e4447840d0302))))))) (q (q (q (q (q (q (w 0x60602a888309d6 0x38d43788a35172d 0x218443f8a7f070e 0xdbc3bb8e888413) (w 0x361c67585131a1a 0x824415812b0ad2 0x30d444486dd108a 0x1c40c0887f14ba)) (q (w 0x21ec44580551106 0x2ce4442888f0092 0x1c6448827910c2 0x35fc4fe820707dd) (w 0x60423d8e728303 0x36ec47d887b1116 0x220c2b38bbd1236 0x9e43798b3900aa))) (q (q (w 0x39fc24988888303 0x73c3a242098de6 0x27f4220820714a2 0x23ec43d82091afe) (w 0x2ef448d8d0d1b76 0x221c1e686f30ace 0x154441846d0302 0x218444582791672)) (q (w 0xed4189803e8303 0xf8425186a30a2e 0x21fc73489fd1c22 0x11b44858bbd0302) (w 0x220c2b388fb1b76 0x222c03880550de6 0x218459c888510f6 0xfe02484eb04f2)))) (q (q (q (w 0x1864444817b1121 0x3be4430862310fe 0x12413c888f007e 0x222443f83cd0926) (w 0xfc30c86231df2 0x9e444788610092 0x2b0c01a82c2807f 0x272404087a304a2)) (q (w 0xfc321888505aa 0xf3c1e6817c806b 0x22ac1288ec10432 0x20432182d5003e) (w 0xd602a803f006a 0xfc43548c230f35 0xd1448d812d062e 0x159c52b85f10a26))) (q (q (w 0x223c206800109a2 0xd444086f304f2 0x6f44e24035910a 0x132c415856f0b66) (w 0x2214206803f0102 0xfa01ac0351106 0x28fc51b4049939e 0x1fcc256841d075e)) (q (w 0x3ac0a18d3d00b6 0x20ac09b895d1776 0x221401f80491266 0x154440803510fe) (w 0xa9c23089f08093 0x2b0a038c2d5147e 0xd4442807112ba 0x1543798cc9007e))))) (q (q (q (q (w 0x2d6c01f82d50c1e 0x9e444780350092 0x1c63778ac08093 0x22140248e731105) (w 0x36ec03889fd0946 0x246c2368377177a 0x159c43f887b1116 0xd402488830de6)) (q (w 0x28ac34a4035910a 0x12843798dbb0cd2 0x124441860f05aa 0x39cc01a803f110a) (w 0xd644280491106 0x2032024c9031019 0xfc48185c719fe 0x5ee44280351122))) (q (q (w 0xfc2d981bb0091 0x171c44280351122 0x12601a8891007e 0x122428f84970f4d) (w 0x22440bd88830dbe 0x5f6024855d006a 0x22440be80950e15 0x220c024855d006a)) (q (w 0xb5c0638a6d02f6 0xfa04ac03f00f6 0x5ec44186df0796 0x1242ae80351122) (w 0xb543178bcc82fb 0x73e25685b68303 0x21fc44280950fe6 0x12842db409582fa)))) (q (q (q (w 0x256442809502fb 0xf9c03a81e51b45 0xb54385825d012a 0xd4448803f003e) (w 0x1242ae817b1106 0x20340dd85c6803f 0x224401f88851206 0xbec00fc01f006a)) (q (w 0x30420a8882806b 0x9e444780351102 0x2b1c39d4035803e 0x180402a81f71106) (w 0xfe00f80351122 0x220c2c7891d1055 0x157401f88810182 0x224413c888f0c02))) (q (q (w 0x13fa00fc01f006a 0x125c73d403588c2 0x20d46e78a7a807f 0x1ff415b88348093) (w 0x205c2d981bf0376 0x119c04c405591ba 0x9f41588b5f018a 0x43461f8a4906c6)) (q (w 0x2a840808fe90222 0xe547cb8398812b 0x22b467188bc8133 0x20d448e857d0aba) (w 0x233407588e31f32 0x4443f3803b022a 0x3bec518417b8202 0xb5455d8a308413)))))) (q (q (q (q (q (w 0x269c7f5427986c6 0x37044668115029a 0x22f413c863711be 0xe6457582b31156) (w 0x26345248d6311ce 0x804166427985aa 0xb0e2c88a9a854f 0x353a166c1a5003d)) (q (w 0xaa406a42d781ee 0x18947c942a99686 0xbee36e86730b92 0x1514189c5870b75) (w 0xf2e524801e876b 0x300a1f3c4c70ae5 0x4a1f7c5870b22 0xcea20acacb1c72))) (q (q (w 0xb8e37d82e306e2 0xd7a19dc54914dd 0x2fea0c2c1851606 0x119e48d871b0906) (w 0x2e0a249c38306bd 0x152c59d44978b3a 0x15ce09c89dc897b 0x3d6a2e3c2e50c55)) (q (w 0x232a300c567068a 0x211c799462b9302 0x308431f46778572 0x3d1433b463f82a2) (w 0x1bbe43386779512 0x1fe439dc1bf10a5 0x204c4cf88bf158e 0x268437486bb1256)))) (q (q (q (w 0x1b8c31f86ef003e 0x1904433894f1186 0x18fe37686331182 0x235c45d8a291025) (w 0x1b5c77486cd1342 0x230431f862b12ca 0x1bb4320863310ce 0x196c732462b8dc6)) (q (w 0x3ccc70182b904e2 0xc943798a891c2e 0x18ae4c0862a84e3 0x3ada31fcf8f09e9) (w 0x1a1446846418b42 0x12ac32f4685919a 0x1cfc3ed87610382 0xa9c5cf46e98f0a))) (q (q (w 0x197418f812b1cf2 0x81c30a8e17071e 0x862377c2dd03aa 0x2afc58447778556) (w 0x246c5de8d7e8f37 0xa823d1c6f304c6 0xa64336820b148a 0x58424347a786ee)) (q (w 0x2e9a0b0c6fd0b2e 0x117463047f3869e 0x280c38685d70feb 0x1a7c07c84ed1b36) (w 0xb74193870914ce 0x942eb8c608ff3 0x20364b78a4709ea 0x141c18f82971bd5))))) (q (q (q (q (w 0x1222415c2dd064e 0x262a42dc6df0b2e 0x33c454848618a96 0x19c4257487b8daa) (w 0x249439b834890ff 0x4cc69a434984d2 0x216c5f947378202 0x6cc24d81ae9103)) (q (w 0xb861708be08937 0x313a441c46f0ccd 0x22da442c62d07f6 0x14c42e0488785a2) (w 0x30446d48898b7e 0x30440a488b91d2 0x304688488f902e 0x30446948919806))) (q (q (w 0xc4458448b791c2 0x28ec2698bfa91cb 0x9dc0ea84ef09ea 0x1bcc5238709145e) (w 0x262e1ab8fca92cb 0x2ef421c81970e99 0x15bc48d896b0b66 0x267e50a82770de6)) (q (w 0xd54728827505f1 0x30cc1af8af49343 0x2ef421c49c5858e 0x25341ac835108da) (w 0x7bc2de44398de6 0x16f616c88f083df 0xa2a4e4c0290895 0xa2e49085e50512)))) (q (q (q (w 0x2ea490c1d516c5 0x7a05dc67d0802 0x2cd460f49f1955e 0x286435184f09457) (w 0x2fe05f818889e3 0x7541ab80f705f1 0x203e263880e9433 0x13c24edc9db1461)) (q (w 0x3dfc0c444f1876e 0x28de14486669463 0x2cea51fc55f1e49 0x3f252ec00f1cee) (w 0x10c5b24005800a 0x29b616e831d0636 0x22b253fcd65003d 0x28468084551b06))) (q (q (w 0xc742e383209577 0x19f468a4ac18142 0x176649b85d88cfb 0x2841538b911ef5) (w 0x7a49bc1d505ba 0xd5411c487b90f6 0x2b0e17882398142 0x2a82575c1371749)) (q (w 0x17523e2caa30f8a 0x8e2551c1d50c42 0x2b2257ac0f101f2 0x33d400f4ac99602) (w 0x219c1db88689607 0x12c62588c4e963f 0xffe1ff8b010861 0x2ac259ac00f0755)))))))) (q (q (q (q (q (q (q (w 0x12a42204b39899e 0x2c2e1ef8b0a8953 0xc7a59ac0131669 0x1c1a561c2dd1586) (w 0x229a383c3551c3e 0x2cee3568b2f1b4a 0x1b6c5594b478b1a 0x1b9e36b86e69567)) (q (w 0x21e479f8bcb1051 0x45a5adc09b0dce 0x1b3c6b286bb074a 0x7a08bcb5b003e) (w 0x45c6b2880b142e 0xf3c760411789a2 0x2d7e2c28aec96b7 0x202a5b2c365003d))) (q (q (w 0x1b5c77488d71c4e 0x21a41db86cf003e 0x18ac365886f0d9a 0x45c4344b838dda) (w 0x45e36b886b1556 0x45e08b8b831339 0x16cc0df8fd10fe1 0x21e4534891b06da)) (q (w 0x7a5c1cb69022e 0x2e0c4348ead18fa 0x2e0e405886d0136 0x45c43c8bcb1639) (w 0x2bb258ec86d1706 0x20a42c481f71e9e 0x293c4a1801e9707 0x45c43c83790136)))) (q (q (q (w 0x2c745c18b6910d6 0x21c42bd8b74949f 0x153c3804b75929e 0xb7457684c10b82) (w 0x2a9400f88a70b0a 0x21ac36d8aaf133a 0x21e4206809b16ea 0x21a458e894f022e)) (q (w 0x299a08bc62b149e 0x3dc3bf834b0136 0x3e6400f8bcb1016 0x293c43481171052) (w 0x163c55288a6822f 0x1c064a786db133a 0x32da028c0510815 0x102e4ea810d15e6))) (q (q (w 0x1f3a527ce3f003d 0x53464c813304ca 0x2abe26e810f1cea 0x21e42ae85a11999) (w 0x2dd61b68506963b 0x7c5d2c6ad0e5a 0x69c4d58b191522 0x137436f85210242)) (q (w 0x1cb45ba801e9777 0x1cb25e9c6ad0daa 0x2fcc28085350602 0x16ac04d83571356) (w 0x4845e981a702e2 0xc0636f84dd0a42 0x1cb4492836319e1 0x4245f985010a6a))))) (q (q (q (q (w 0x2eec5e98301003e 0x45c43b81710b56 0x1b7c2908121034e 0x42643c8b1d09ba) (w 0x1cf46fb865b0f6d 0x1bd407680f31b3a 0x1c24458870d0d3e 0xc0616e83571b36)) (q (w 0xc04384869f1229 0x3c3c45a453586ae 0xd240e581f110de 0x14d400f8a49061a) (w 0x2fcc281853f075e 0x1cb443886b90d76 0x21cc4318b1519ee 0x21dc04d81710b56))) (q (q (w 0x2fca186c0eb022e 0x3ac18686bf0dfa 0x20a41c381710b56 0x353c166430d99fe) (w 0xc3608b8877061a 0xe1c18686ab13a1 0x2a2a186ccff1052 0xd5c180870908ee)) (q (w 0x15742d782cd0693 0x218c084886b061a 0x45c43b88730136 0x123c166410990f2) (w 0x27fa186c11710ee 0xc34434448f8846 0x235a084c8790212 0xc36405870b05a2)))) (q (q (q (w 0x219c2518def1159 0xb6404980c700fa 0x65425087f10e9a 0x218c2d985af037a) (w 0x656093845710e6 0x16c4338f0d0831 0x278c1ef83af07a6 0x43c66b84ff028a)) (q (w 0x21dc0ca88690aa2 0x6560908aed022e 0x1caa29ac10f13c5 0x278c35681c50af2) (w 0x154426e810f1a86 0x128c63f453f8dbe 0x1ecc16c8093018e 0x12843c187f10e9a))) (q (q (w 0x16bc6cd81bd032e 0xdd429f88690b66 0x654283836d06de 0x218c0d2801f05ba) (w 0x45c43b88730136 0x65657684570dbe 0x20a229fc2d91ad9 0x16842ce8597032a)) (q (w 0x656405830d0aba 0xc367e3819b0a0d 0x65643c81090329 0x218c4338f3b041d) (w 0x2662107c8730136 0x21c400f83eb0e0e 0x2ef4107888d034a 0xf7c0ff836f06ea)))))) (q (q (q (q (q (w 0x145c675831d0d3e 0x25047918513147e 0x21cc43185690256 0x15c438441a58136) (w 0xfac4b4420f8136 0x1e443ca87810eea 0x1a7c5de820f06fa 0x25042898047052e)) (q (w 0x218c51f851719d6 0x65443581a510e6 0x126a107c09b10f2 0x1bc57687cf02b2) (w 0x43c0a289e31c62 0x36a43088e4a8937 0x16bc0118bf708ee 0x4392894512c6))) (q (q (w 0x4b4451849b10d2 0x103443988630242 0x83c18e45799a1a 0x21dc04d85791282) (w 0x6944148387022e 0x202c43c819510d6 0x331c434420f8212 0x7c1b2831d05b6)) (q (w 0x45c43b809b0a0e 0x17cc5b043659016 0x11c1b280011d1e 0x21cc49d832114c2) (w 0x159408b88770136 0x174c1f643658abe 0xfb62688e8f0e0a 0xfb435086d9063d)))) (q (q (q (w 0x25140208d510046 0x2bb2020c0010e4a 0x1e041f6c4571a36 0xc7c14b837d0f22) (w 0x29341b286a10dee 0x15942af804110d2 0x45c43b840d041e 0x20a4431809b10e6)) (q (w 0x21e40ca886b034a 0x2e5a020c1091016 0xb7400f836105a2 0x2e7c1478297063e) (w 0x1c24382834b04ee 0x26c43983650082 0x202c43c81a51052 0x21ac107840d0212))) (q (q (w 0xfb470c4041832a 0x1c944a280231d3a 0x484451849b10d2 0x21cc431820f0082) (w 0x21ac0d28829070e 0x4244058879032a 0x83e6198b968083 0x1ad435d835f15e2)) (q (w 0xe1c2ae86530716 0x65443581a51052 0xd86084880b10f2 0xd7c386867b14b5) (w 0x1fc442f82d90696 0xd842d784a1095a 0x65443581a51052 0x219c43c81091016))))) (q (q (q (q (w 0x16443c340418082 0x7a084c5bf0b82 0xc4c57641958f8a 0x7dc08484b50f0e) (w 0x21e4020886d0213 0x359c7e48c70834b 0x2a942608aed0bc2 0x21ac2c686df1faa)) (q (w 0x21dc0d288690182 0x21e4020886d022e 0x21ac0608868834b 0x45c43b8fd50212) (w 0x21b40d284c710f2 0x2b1c5c140418082 0x21ac1d188690213 0x69608b88770082))) (q (q (w 0x20a41bc8e2d0b7d 0x1040d284c7152a 0xd864cf894c834b 0xde41b2c91b0081) (w 0x1040d2886d0ade 0xe8e1fa8aea8717 0x171423684d71a01 0x2ef432e8b091332)) (q (w 0x23ec6dd86f3142a 0x1ba21f6c94d12d6 0x23ec4b583ed15ca 0x285413b8e730b66) (w 0x10e409443ed929a 0xe8c4358a6907da 0x21cc431838b1052 0x1040d2886d0e1e)))) (q (q (q (w 0x1d344cc43ed88ea 0x9dc1bd819710ae 0x1c242d985af177a 0xdcc3798a151236) (w 0x18b46b043738ade 0x13bc0ba8a1286f7 0x26643ae84d30e9a 0x16cc4b582770f06)) (q (w 0x1c4c50a8709177a 0xe2c439886306ca 0x19b433581a510da 0xcc455f41758082) (w 0x195a198cdb90d52 0x15844318abf065a 0x1c4438482770696 0x6ca1b2c041142a))) (q (q (w 0x115c576815d1ad6 0x1c5c2ae809b06ca 0x2f434d43658082 0x13d40ae863501d6) (w 0xef451d8aed10de 0x285432c83ed08ae 0x4841c588290082 0xdfc619831d0eb2)) (q (w 0x20a41f6887306ca 0x157433585090716 0x9dc19886a70e2e 0x1c442fa8709142a) (w 0x21b404d81750ac2 0x2f64318041034a 0x2ea43c187431781 0x9dc19880bd1016))))))) (q (q (q (q (q (q (w 0x21cc4318a150e12 0x19b4284809b0716 0x1c5c0d2886d0ac2 0x17d402081750e22) (w 0x327465a87ce817b 0x2834198c01f1922 0xd9604d838b1052 0x1040ba8717017a)) (q (w 0x246c615878c817b 0x13d20bac7ab06b6 0x12847c5437f8bae 0x7fc1b287170b5e) (w 0x1b84301837b0d86 0x2f4438862d07f6 0x1040d2886d0cd2 0x20a45728330817b))) (q (q (w 0xcc640580410716 0x38c44be8c9b0365 0x89c2ae836d026e 0x20a405e833118ae) (w 0x13a205ec0410716 0x452b84d10622 0x21b420680bd10d6 0x10408b8877034a)) (q (w 0x2ef44b58998817b 0x218c4358a6911f6 0x1c2413b870f10e6 0xcc602086f30e0a) (w 0x2bb21b2cd7f1235 0x46c19d86d51a86 0xd441a7880b003e 0x3c3c2e285f7157e)))) (q (q (q (w 0x15745da897d10e2 0x1e042e687a906ca 0x1034439886317f6 0xfb4020811710ee) (w 0x9dc1a5838b1052 0x2f443484dd0a12 0x25f44d58ce68237 0x2ef432d855d10de)) (q (w 0xe2c41483310236 0x1c1438480bd10d2 0x10437981a510da 0x6fc7af880a8237) (w 0xf1c3bd87bd17a2 0x16cc2d7896b053e 0x15844df8aed18ae 0xfb420688730a52))) (q (q (w 0x1c2413b80bd10d2 0x1bcc0d2886d0e0a 0x15ac2d743318082 0xcc408d836590ae) (w 0x46e02081a510da 0xcec0da8367012d 0xfd46bd41a5888e 0xe2e6ef84b08663)) (q (w 0xef660b80dd1e19 0xfb6434800110d5 0x111e3848bfd1429 0x15ac2b086f30a1a) (w 0x126e1e68b3288db 0xc740908e2d0a41 0x25841bc801f05ba 0x2ac44ba87871052))))) (q (q (q (q (w 0x13a626e809b0dc2 0x15742c6891d10f1 0x26f42808829165e 0x26ac55284090f0e) (w 0x38b4453455f89ba 0x21e428083790d56 0x157c552867f0f0e 0x45c43b455f89ba)) (q (w 0x157e2af88288af3 0x43c16e8d3f1015 0x26c2af80eb1326 0x4cc646455f89d6) (w 0x174e0a3814d1932 0x17ce33d8c5d0e55 0x7a2fbc5651761 0x165c375410d821a))) (q (q (w 0xba400f467b889a 0x1ad60498fb885d3 0x56c0c7827d035d 0x3cbc061804b059e) (w 0x46408387cf013e 0x27e04982c90d6a 0x12f2071c6d101c5 0x18a4731427d8226)) (q (w 0x275c1d4851e897b 0x1ad6009800f002a 0x2f9a36cc1571fa9 0x78c00f46e98272) (w 0x1bae495801e83c7 0x7a183c307003d 0xc2400f430b8616 0xd761ae801e8613)))) (q (q (q (w 0x7a1b1c363003d 0xc1400f4115822a 0x47e176811e860b 0x7a080c101003d) (w 0x1b3c00f41118222 0x1b5636a801e8d9f 0x7a369c6d3003d 0x7a400f43038606)) (q (w 0xdae176836a83d3 0x7a17ec2fd003d 0x7ac00f42e785ce 0x7c60f8801e83d7) (w 0x7d20f9c1f3003d 0xbb40fd41f585da 0x7f617681fc83f7 0x7a17fc2ff003d))) (q (q (w 0x273400f470793aa 0x1c4e57c801e8e23 0x7a3bac2ed15c5 0x2c1400f478795e6) (w 0x1ea658c801e8f1b 0x7a3d5c9d3003d 0x2c3400f47bd9542 0x217e58b801e8f8b)) (q (w 0x7a453c2ed1659 0x2d9c00f48b5957a 0x1cc6398801e922b 0x7a495cd21003d) (w 0x2c8400f493b934e 0x256e4ad801e9283 0x7a4b0cc3d003d 0xadc00f496b956e)))))) (q (q (q (q (q (w 0x25f6648801e856f 0x7a4c9cd27003d 0x33c400f499f9a12 0x26ae66f801e934f) (w 0x7a4e6cd53003d 0x26cc00f485990b2 0x24fe49f801e9367 0x7a4e8cc45003d)) (q (w 0x182c00f416982d2 0x274e505801e8c17 0x7a372c6e5003d 0x2b3400f49d5996a) (w 0x282e6e0801e93c7 0x7a509cdd7003d 0x47400f4a49997a 0x295e1768d70823b))) (q (q (w 0x7a52dcc6f003d 0x384c00f4a619bea 0x33e067801e9517 0x7a1d2c3a5003d) (w 0x1f1c00f4aa19bfe 0x255e4ab801e8f8f 0x7a48cc919003d 0x395c00f4ab7998e)) (q (w 0x2b367cc801e957b 0x7a571c2ed1a59 0x9bc00f4af1997e 0x1916176864484df) (w 0x7a4e5c9cb003d 0x1b0400f439f873e 0x25c64b8801e8d83 0x7a0bdc17b003d)))) (q (q (q (w 0x26400f405580aa 0x2bce6ad801e8133 0x7a04ac095003d 0x7bc00f427984f2) (w 0x1cde39b801e83df 0x7a57ccc3b003d 0xbb424d440b8816 0x7e25e801e85db)) (q (w 0x126e1df89c11965 0x12f646c894f11a5 0x24420d5c1ab081d 0x8e2207c8e71466) (w 0x22c44b7812303a6 0x10ca4e0c507141a 0x1eee263898f0f76 0x2382519ca571931))) (q (q (w 0xc9c13c42fb85f6 0xde42834b059cde 0xb5451a839a961b 0x240c4458a358de6) (w 0x2c1413c82dd0c8a 0x338c50588bc962f 0x9dc44d88e317f6 0x1c6c241855d0e12)) (q (w 0x246c2ba8a150de6 0x88c05b4b19919a 0xc6c0cf819b0172 0x36e422f86a7063a) (w 0x2c5c4358b1917ee 0x19a450e87fd1236 0x285432c86f30e36 0x20d205bcb05119a))))) (q (q (q (q (w 0x1c241a580b70efe 0x2bd44b240b78de6 0x246c24180b7141a 0x21ac44d88e30e36) (w 0x23343798709162e 0x1c241a58417160a 0xc4420d40b78de6 0x2bd411840b990ae)) (q (w 0x7c43e6419b92de 0x67e36985c90bd6 0x237c1db83e71179 0x222c46683af033e) (w 0x2a2a0cfc659016e 0x67c27a822381d6 0x346419a820711c2 0x95412c8ba9069e))) (q (q (w 0x2c5c4358b05119a 0x9661a580b71116 0x13d426a80f51d11 0x238c3c4819f09da) (w 0x9641a588cd1136 0x81c470820104ee 0x13ba0cfcb1710d6 0x67c57a89c11782)) (q (w 0x1e0c3a18b05119a 0x238c58b886b0402 0x13ba0cfc25904ee 0x283418d86a70446) (w 0x222c58288cd033e 0x2a2a0cfc34b016e 0x3094075831b15ea 0x2334471819f148e)))) (q (q (q (w 0x222c58b886b160a 0x222a0cfc34b016e 0x96605b8223859a 0x3c2419acba71d11) (w 0x283445880f901e2 0x238c0cf825905ba 0x21ac58288cd1136 0x33c71a419f962e)) (q (w 0x13bc10380eb11c2 0x1a84378869f063e 0x21ac58288cd0e12 0xdb405b888b162e) (w 0xcd418f40cf833e 0x22c407c80f11e12 0x226c47180cf05ba 0x2c5c4358b05119a))) (q (q (w 0x33e0cf836d0f92 0x1e0a19acc8f0731 0x1d54097836f06ea 0x127220bc0090e82) (w 0x1cbc67c83891986 0x49c41a85951352 0x13ba22fc1210076 0x96406780f101ae)) (q (w 0x2eac20b40d7919a 0x1914784845f01ae 0xdb4067831704b2 0x21ac05b888b033e) (w 0x233444d88e3162e 0x33942bf40cf960a 0x67e0e682f881af 0x17b212cc94d11d1))))))))) (q (q (q (q (q (q (q (q (w 0x11842f3431786e2 0xc0222fc6610d36 0xd242d74301864e 0x1c2432783010aca) (w 0xc061ab83270142 0x301a0b5c53702d5 0x16846a343498dbe 0x3a2402f874088c3)) (q (w 0x159626e8b8880bf 0x15fe1fe8c5319ad 0x193e71181030751 0x15fc71181030889) (w 0xf1c430897b0d56 0x4a25dc4dd0976 0xc3e1fe8525061e 0xe9c66b81411551))) (q (q (w 0x12ec26e84150c9e 0xc3a0a0c1031c46 0x1aac27e83a70272 0x137471181030282) (w 0xf3c1d341418976 0x1404355841509fe 0xc3e25d84dd0282 0x161424480e10a85)) (q (w 0x1ab47cf830f002a 0x12ec0a085010d56 0x1bcc71540e189ba 0x5409985248283) (w 0xc3e070854b0a8a 0x13ec2168ddd1391 0x10544ac844a882b 0x100c1fa8b2f09ba)))) (q (q (q (w 0x131c18780e10b16 0x1c241ab87a887eb 0xe9c7c08b930de6 0x4c00788c70752) (w 0x152c2a6830f07ea 0x38626e80e10a8a 0x2e1a187c4c71529 0x312a1fac31b0d4a)) (q (w 0x35fc113440387fa 0x122616c88d6882b 0x6f40dd87fb102a 0x163461788cf0b66) (w 0x12ee46d870b0aba 0x1b7c37e85970e51 0x14966b188d889fb 0x234c10d867713e1))) (q (q (w 0x358c4348685129e 0x3a8c28e454b8a12 0x1aac35d830a8aff 0x13d451d880c8c9f) (w 0x2dec40646778de6 0x6fc5774685948e 0xc6c21184168d37 0x108e35384d5063e)) (q (w 0x6421fac20707e9 0x2fe12f8367017e 0xd9e1028127063d 0x110c22685591091) (w 0x16347eb8fd48ab3 0x198431a85e28d4b 0x1bc34647438792 0x1f3661585b28d1b))))) (q (q (q (q (w 0x9661a582cd04b1 0x293a406cc990fcd 0x5fc643425984b2 0x21263278a7e82ff) (w 0x23847508d0710d5 0x21aa430c2dd129e 0x218446f8edd1ac6 0x21846b18f4490c3)) (q (w 0x53409080eb15e6 0x2bf2430c00b15ce 0x21244668ded076e 0xa44a788e102fe) (w 0x1d4435802d0056 0x347c46f8077117a 0x19ac042417f90c2 0xd2c1e5828f02aa))) (q (q (w 0x3ac04a83070ffa 0x21ac578883503f2 0x205c13c8acd0e26 0x1b3c53f86bb0dd6) (w 0x237c0bf889b11c6 0x3082042c94f11c2 0x2146b1886b1cde 0x239c46f894f11c2)) (q (w 0xdbc1ba8e2e810b 0xe3c1b38edd0cba 0x358c4358e6f1c2e 0xb744668ab9106a) (w 0x270c53f8aab0d5a 0x237c04288e91322 0x253c470889b11c6 0x2164738d1f11ce)))) (q (q (q (w 0x23a204acd6311cd 0xb343bf815594a6 0x5520bfc08511ba 0x237404c838512ba) (w 0x5fc1b183cb010a 0x18cc13888de8133 0x238444d88e30dda 0x21ac04288dd129e)) (q (w 0x270c4748099012a 0x55647388cd0d9a 0x299a0bfc6a30845 0x55407b83571e8a) (w 0xe6a04cc0950132 0x2d9417381559866 0x1ff21c7c6cf0dd6 0x186c15c82d9010e))) (q (q (w 0x24cc4744087840e 0xe3c7a2808711ae 0x23843158bcb106a 0x21ac04288dd129e) (w 0x26440b88e7012a 0x21e1c08154810b 0x1b8c30c82fb1901 0x3604042409590d6)) (q (w 0x26469985068133 0xe14043834b0796 0x2832043c08506da 0x266193829b053e) (w 0x5564748087139d 0x3ac0878d4f102d 0x48419a429b810a 0x22c410380eb04ae)))))) (q (q (q (q (q (w 0x32841a5809511c2 0x21c1cc8395058e 0x23a4042886b0652 0x21e47482cd02aa) (w 0x52a04ac2e90611 0x5560a38af300d2 0x33c46e82b70091 0x12640b870f010a)) (q (w 0x2764194856f1279 0xc144cf81f310d6 0x21c024810d16ca 0x33c46e81550242) (w 0x3f4a024c08504b2 0x7cc40641558242 0x1bac5b282e9060a 0x111a17dc6d3021a))) (q (q (w 0x15842db84ab0de6 0x205c02a81bf0ad6 0xbec46e889b11c6 0x21412c80cf0b9a) (w 0x12604380490ffa 0x1f0202ac70f010d 0x1df40a64259821e 0x20b4344842d07f2)) (q (w 0x10b43138eab079a 0x1a2426e83cd086a 0x18d417642fb905a 0x13dc344814c85db) (w 0xd5c5334335905a 0xbb619a82ec8703 0x10c4232848b1669 0xf34368863d12da)))) (q (q (q (w 0x20b434484df0d86 0x2cd2176c2ed05f6 0xbb44c984630966 0xbb641684df05f6) (w 0xea217dc6271a91 0xcd621a842b00de 0xeb4218808115c5 0x1e3441683a91362)) (q (w 0x1b4417684c3079a 0x390c218438f8c6a 0xf3431a838f00de 0x10c402b88aa871f) (w 0xfe61e6806f0c6a 0x1462db80511131 0x3bdc02883811031 0x14c429b83fd07f2))) (q (q (w 0x1bc00982fb0862 0x12843e080eb04b2 0x132426381b108c6 0x130c31a83350966) (w 0x1e341c7882d0da2 0x155a028c3cd05da 0x118c263805108a2 0x6c42618635066a)) (q (w 0x1b4441682ed04b2 0x137c59a4051879a 0x1d0c6fc41b189c2 0x1caa12cc6bd0dfa) (w 0x159c4bb42ed924a 0x426084804085f7 0x4244368ae50871 0xe3e43188730082))))) (q (q (q (q (w 0x3c341de80e315d9 0x13a42af43bd982e 0xf360c980e10082 0x163c4de86e11785) (w 0x3841e6882912ea 0x42443543cd89ba 0x159c1c74109879a 0xe3e084886d0082)) (q (w 0x1bac5b282e70cad 0x246c1b6838f1016 0x42443680410ace 0x131404f438f8daa) (w 0x1c3c020409f8aa2 0x27f430b8070879b 0xfe62568e7280e3 0x21b443c811b10ce))) (q (q (w 0x4840c244238212 0x2bb428b833b036a 0x219c087847507c2 0xccc58441b58236) (w 0x1be44898d930e12 0x27c0da807109ae 0x36ec1c7886310e6 0xdb43798bbd11f6)) (q (w 0x219c084886d1236 0x142453488790236 0x108c3f8810910da 0x102038c80b079a) (w 0x21b403888291266 0x2b9402040718212 0x26fa038c38f00e2 0x2fec39f8c2b13ce)))) (q (q (q (w 0x197c4f687d70fb2 0x10641d78a90813f 0x5141ef86ab00b6 0x20a409b8aeb1a6e) (w 0x152457683bd1266 0x46c43381c50aa2 0x137408787090696 0x202c379807110d6)) (q (w 0x424436804115ca 0x1fc444c81ce836b 0x219c55785d31972 0x42443681150236) (w 0x6d436a807110d6 0x13045af40718af2 0x4262e085bb154a 0x2f42f78c1707da))) (q (q (w 0x45c43b807110d2 0xcbc13b809e836b 0x246c3848a15177a 0xcce43681cf8de6) (w 0x21cc05e8867036a 0x1734038886910c6 0x6d62278998817b 0x21aa05ec0bd0081)) (q (w 0x1c443480c10212 0x2f4438894f10ee 0x173443188730666 0x313205ec04110ce) (w 0x313a199c6e10022 0x3cc4564438f9eee 0xccc1c787cf07fe 0x2f5c37086270b92))))))) (q (q (q (q (q (q (w 0x46c05e433387f6 0x1574271851c817b 0xccc1c7c3fb0dc2 0x39c0db4333817a) (w 0x34644cc89eb0d4e 0x21cc1478383055a 0x1bcc384827710c6 0x21a404d8041142a)) (q (w 0x18147c981ff00e2 0x29bc40540e78b92 0x374075817715da 0x115c33883b109ea) (w 0x39c33482271afe 0x20a4384834b04ee 0x1bcc2b0856b142a 0x218c43980410ade))) (q (q (w 0x219c37080bd0aba 0x39e03888690666 0x39c4368b290179 0x2b2c20440e78c4a) (w 0x89a147c6db1566 0x39c438866d06ee 0xec42538412855b 0x1d0472c8da68667)) (q (w 0x107426a81770036 0xec42538db91ea6 0xfa413b88ad17f6 0x15ac384846d142a) (w 0xe0e37986170ac2 0xab41c1810910d9 0x218c439811710ee 0x2f42e6807110d2)))) (q (q (q (w 0x219a073c0e710e2 0x396a073c0e70236 0x102084cbaf0522 0x159c02040e781ce) (w 0x21ac05e80c110da 0x15e4038886901ce 0x253c226828e817b 0x21c460b8aac81cf)) (q (w 0x17344398bc91d06 0xebc1d884670cb2 0x13bc27a86a309a6 0x1bcc384835906a2) (w 0x218c4398a470082 0x202c75686d30b9a 0x45c43b88670136 0x20a147c07110d2))) (q (q (w 0x174c0a68c9903e6 0x202c756834b060a 0x21ac14780eb0136 0x21a408b88770182) (w 0x253402041f380e2 0xec45641f383e6 0xe94174840a851f 0x21c459c8aba8523)) (q (w 0x22b40828a431c06 0x1734431809b10e6 0x1bcc23a807110d2 0x28340218506855b) (w 0x26f409b8a548087 0x10c1b683791052 0x9dc148834f055a 0x1c244358a150696))))) (q (q (q (q (w 0x10443b86f30182 0x153c2a38aed022e 0x1c4434809b03e6 0x29b20f9c867017a) (w 0x154c27a8ee706da 0x29a422b83b1026e 0x73c04f855d0ace 0xdcc13b834f1052)) (q (w 0x104387894d142a 0x1734431809b10e6 0x2f42aa886910ce 0x27e0f9886d00e2) (w 0x28c2148c6a11b35 0xab62aa803308d2 0xb9c0f88eff1051 0x2d941d2830506e6))) (q (q (w 0x21cc04f810d0082 0x2f42aa886910c6 0x1060f9886d00e2 0x10204fc1051159) (w 0x13442e840418236 0x4cc57087ce817b 0x7ce4a58ccf028e 0x7721a8c0f90935)) (q (w 0x13d4220802105de 0x196c32e85d51812 0x28544a689ed1e1a 0x218c439811710ee) (w 0x219c020886f163e 0xf3443c807110d2 0x360c64a41dd83e6 0x2a945698aec83e7)))) (q (q (q (w 0x107423b8afe877b 0x21b456a83bc879b 0x46c78641dd83ba 0x77408b887707da) (w 0x282a0eec0710082 0x21dc08d88671d5a 0x21bc0ee880b022e 0x26c03888690082)) (q (w 0x232449888e68083 0x22744a7845280e3 0x45e0f483048137 0x1a9c10285751149) (w 0x46e18e8321127a 0x250a0eec4d915b1 0x3aec506432186de 0x15dc24043bd86ee))) (q (q (w 0x2a421f6c8570cd6 0xce406d43ff8052 0x5645bb40db8b66 0xddc1318f508817) (w 0xab615681908847 0x51c0a6897113b1 0x9e4640442b822a 0x10d602480850dc6)) (q (w 0x2d1215ac56b0569 0x6fc21d8b81171a 0x99c35481750b8e 0x10419482b50eb2) (w 0x175c15b82790ffa 0x285441a82770b9e 0x2843798361129a 0x2be41df874711c6)))))) (q (q (q (q (q (w 0x12446f8085086a 0x25341a58a4e82eb 0x5d60438175119a 0x4fc5248a5b1425) (w 0x32644b881930e62 0x2dc0a6842b028e 0x21c0ba88dd02f6 0x335a024c0850092)) (q (w 0x3841d3855b07fa 0x14455e894112b6 0x2de26e87a914b6 0x137408a86d51455) (w 0x273205bc049016e 0xe9c5b2835d02d6 0x1ea40b486d5134e 0x32620b4c1151972))) (q (q (w 0xf5c05b416b822a 0x1243d4816b02d2 0x5d61288040816f 0x23d20bdc1110299) (w 0xd8c1e5894d1dd6 0x1e1c360864f0696 0x5ee088817b0056 0x9e62c6896b0e59)) (q (w 0xb6c35387ab1765 0x13b41e68ac4877f 0x24343118b4d11fe 0x10ac36985ea8857) (w 0x1c3432c83bf06ce 0xefe42f894d1086 0xb6c54e87ab11f9 0x242400c831d1582)))) (q (q (q (w 0x210441186f306f2 0x39bc4f883bf1222 0xd2c016805b0082 0x193c13c878716ca) (w 0x232a215c02b0d82 0x1e1c1a5842b129a 0xac360864f04f2 0x188c15e8ac08857)) (q (w 0x22ec40a86f306f2 0x23543fd883311b2 0x2d9413c842b11b6 0xac3c386c10c9e) (w 0x53465c812100b6 0x39bc4f18041028e 0x5ec4f88d4512fa 0x2dc02480190222))) (q (q (w 0x213451a808282f7 0x46a13cc91b0aba 0x4844eb84ef09aa 0x5340a5848301d6) (w 0xdb413c891b0e36 0x1047378caf072a 0x10343e586f3146a 0x3f7208dc9d50faa)) (q (w 0x1f4c671830f0aba 0x275416687e10236 0xaf65b283048237 0x1fac08089ab1399) (w 0x12405b817b0236 0x253416688f48857 0x46c21584358696 0x46e05b804902f6))))) (q (q (q (q (w 0x5ee30b832907e9 0x23b4020801f11d5 0x7e30b86230c3a 0xc221faca0b11d5) (w 0xc1a215c6af0d8a 0x8d435886c70396 0x1b402089dd0652 0xfd221dc13900b6)) (q (w 0x10d41ca43f58da6 0x111e16a8040886b 0xfd418480eb1159 0xf8c18d82db11de) (w 0x104194820702f6 0x252c45f803b131a 0xf8e4f888f306da 0x4e40a1805b1005))) (q (q (w 0x1b2426784ee88a7 0x17240f882690686 0xc0c17e8ab511d6 0x1b840e5845301d6) (w 0xda17ec94b117e 0xde3e286d30c4a 0xdc47583b71229 0x23b419482fd060a)) (q (w 0x252c45f801f07c6 0x233c21a89f111e6 0x1b410a81c8806f 0xf8c47680370082) (w 0x148a01bc8cf086a 0x1b84202860d0d86 0xca460741c98272 0xbf602d806d0082)))) (q (q (q (w 0x23ac181c1eb0081 0x3ac1ef8ab502f6 0x72c17e814300b2 0xc6c16d830680b3) (w 0x104194820707ea 0x72447680590422 0x27bc15982b1054a 0x10d41b68139006e)) (q (w 0x23cc4a588bf003e 0x2dc08d88cf13e2 0x253447a401f8092 0xd2c1b18925006f) (w 0x209200fc435003e 0x28f202cc809123a 0xf2c50485c108de 0x5ee163839a816f))) (q (q (w 0x18844a481a311f9 0x72c11a41c98c1e 0x2692108c6d3060e 0x8440fc88b514c2) (w 0xae423782e70392 0x1c4c1cd85c104d2 0x2c4648a0902f6 0x13c02d80df13e2)) (q (w 0x4c05b8e6f0082 0x37742c2858d0b16 0x252c09c814b00da 0x36f421d890682f7) (w 0x1b4020805b1236 0x21f40d18af68393 0xe6c1b682b90392 0x10402780df072a)))))))) (q (q (q (q (q (q (w 0x16342c58013016e 0x1b46ee855d0b0a 0x5ec4a581390296 0x7e024811b003e) (w 0x16bc47880b3100d 0x2de15c80690b66 0x2cc3f08073100d 0xae42d985af11e2)) (q (w 0x20cc49988da8167 0x46e4b8816881bf 0x2ce4ea80b70165 0x24cc23689d71831) (w 0x1f843ea87cb1416 0x2de2ae80a10fa6 0x253446d83bf1195 0x1e1c0168cb90696))) (q (q (w 0x46c05b81110056 0x2754059855d1bba 0x2092059c32900b6 0x2de46588071b92) (w 0x1cc1a58b65129a 0x2cc020411b8f0e 0x24cc3f740b3859a 0x27543f0417b900e)) (q (w 0x275441741a39266 0xad43ac41a38346 0x5c5df84ef0d36 0x21643f087cb0fee) (w 0x32e44ea80eb021a 0x1f416681a30326 0x284059807700de 0x7c02083290092)))) (q (q (q (w 0xeb404e87e88167 0x24cc417409d93aa 0x1bc04e41a38fc2 0x3f2c468409d80ee) (w 0x9d4744883f03ae 0x2e74384870d0dee 0xc14185834b0da6 0x32408082e902d2)) (q (w 0x72c19480a1001a 0x68e16681a2801b 0x9d423c845b0369 0x1c342d985b70dee) (w 0x2d945ce88990e12 0x2843c380730696 0x72400681a28393 0xca411a82330402))) (q (q (w 0x37720d1c04100b6 0xaf20e4c5b30aba 0x22640e441d7821a 0x72c0eb81a300d2) (w 0x16c0208329046a 0x46e166811a8347 0x215c09483591611 0x16bc62b890b129a)) (q (w 0x147c230855d016e 0x75c041804f1746 0x1f82094c11b026e 0x1b4c6138cd11742) (w 0x1fa43ea8a0b0fa2 0x1a400681690fa6 0x2740d1811b0252 0x36f40e581ff0402))))) (q (q (q (q (w 0x12405982350466 0x104194805b003e 0xb40b483d8801b 0x2c0466885e90cc2) (w 0x2bdc36985c90dc2 0x313204ec60f10fa 0x1b840e383fb075a 0x404174830a8167)) (q (w 0x2cc78787e90da6 0x183c04e807700de 0x1fa204ec0410c32 0x183c03780b313aa) (w 0x27401580410c32 0x13942a089cc8167 0x2c043e982cd05d2 0x2bdc36985c90dc2))) (q (q (w 0x27401580b310fa 0x124006860f0c46 0x288c28f400d8082 0x2ce1b181ee813b) (w 0xe9c0dd817d0859 0x25f44eb80170752 0x4cc00f800d0e0e 0x27208dc0490272)) (q (w 0x22640888101090e 0x132c08d89e90292 0x3400f80490e0e 0x30bc2de87fa813b) (w 0x15742d981bb037e 0x7c08a80491306 0x30c442b87588237 0x4a605084290376)))) (q (q (q (w 0x5f648b84a317f5 0x9dc27784d30252 0xca4523864908b6 0x15742d785b30142) (w 0x5f2094c0eb1f96 0x46a0bec5af08b6 0x27402080490252 0xd84417411b803e)) (q (w 0xd841b287588253 0x2e1c46141a38142 0x1b7c29383df080a 0x15c417541c99196) (w 0x242b68755025e 0x7241dc817d115a 0x1924050803b0272 0x134c35184cf09ea))) (q (q (w 0x2613b84ef09aa 0x68c00482cd0fc1 0x13d422e86490092 0x13bc34f870904ee) (w 0x2600f8329148e 0x21f457b86d31791 0x196427a83af0012 0x40408880eb148e)) (q (w 0x1d5c27989608013 0x260c45d8dc9059a 0x7c08d8009022a 0x232a004c09d0082) (w 0x53204ec83106c2 0x20e2004c00d0012 0x3647f881b09e6 0x46e41884f31025)))))) (q (q (q (q (w 0x21ea097c55d0b5d 0x312a0bec11502d6 0x26dc55081e9090e 0x72639b80810c86) (w 0xda447f879911b5 0xd2c31b81ef929a 0x4440f48117136e 0x2afa088c5ab0dca)) (q (w 0xec42fc8ba906b2 0x206c47f88f709a6 0x282c27784f51a76 0x19b43ef88f0822f) (w 0x2ea41ac885d0cb6 0x205446888d3142a 0x2e8c050811711b6 0xec52089fe822f))) (q (q (w 0x13d437987471cfe 0x230446187d309de 0x40408b89951196 0x7bc1a5830501d6) (w 0x18bc31b81ff1746 0x44416a89b7048e 0x1b9416680490392 0x45e00f85ab0012)) (q (w 0x3208dc11b1195 0x33a408d80df1416 0x7ac006c1ef0696 0x72416a811703c6) (w 0xb3402485ab0dca 0x204a06fc01f0012 0x33a45a884f31eda 0x3c545a7804d06ba)))) (q (q (q (w 0x1c44128824f03d6 0xb5416680df0c1e 0x2437280490392 0x1f52026c01f0b56) (w 0x4e43e987d11416 0x2d944cf81430266 0xb34088804d021a 0x7c2d586e50392)) (q (w 0x32026c0490012 0x72416a830503c6 0x40449585ab0dca 0x37c1b1800c81bf) (w 0x1b940e482d5001b 0x40406fc92b0b56 0x1f8409487d48223 0x199c2398190822f))) (q (w 0x16dc25086951106 0x78c12182690566 0x2d940eb815f0722 0x4044e6892b0222) (w 0x1b9416a80a1022e 0x24026807500da 0x7c2d582cd0092 0x223)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(2,48854727042712331440351341125077999620),(3,2150150837085292667578302660231172),(4,92367097610292),(6,2832505013459323787638517742605304167435870260),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(15,6443155508),(19,139649050722388),(23,66498447197157976588894352),(25,116561655931021),(26,990909030037299348),(27,139653009899580),(28,802216581217963555740656402436),(31,126457260597391),(32,1376296),(33,544969643530821639),(36,14362001460),(38,74774911565876),(40,15369674953),(42,17114513494),(44,1144001177240453148),(47,4516045199707470388600081017041425846979674116),(53,1044945627757289607),(56,74961296923356459604623382),(66,14362280022),(67,14362329174),(68,64987363763647084315574367),(70,95117487751301),(74,1098981673104728116),(76,66527902998575),(77,981897982155620454),(78,76774168954780509557817410),(79,982956430863109539381197053958),(80,67),(82,28412966872730374338822148),(83,609136323133382041685091147919),(84,1013423726283423879),(85,86321663098964),(87,62871743390167550533894278),(89,11610923060),(91,9371846795141497995361),(92,572014332582895624),(93,140203236450511),(94,36875927252432732662906952),(95,6383285104566225485964),(96,123703179010133),(102,981902929958609095),(103,1013427578130604118),(105,10404368998033204142103),(106,125907840344240),(107,17614218290706688381977924330357768212),(108,8523427206779434082451),(109,17614238526070640830823786998963372063),(110,127008962699471),(111,5152264404627288930683455537946676),(112,123709488275657),(113,8523427206229543993549),(115,1121520016971981000),(128,10000425012),(130,14647097636781151133702),(132,4685968447862754123823),(134,10537312308),(136,711635267349807136),(138,14295408692),(139,628937618855241481508967161922),(142,959376132037197876),(143,7822122130718134927413),(151,14966071376),(157,74961333834901890245099640),(158,74357461301979076927676551),(160,314467902622544037393637670943),(167,36874525164759746403885085),(168,15099961385),(170,5571511255235857678386),(171,140202162659535),(176,631415919036265033522105000068),(177,1040453574143393942),(180,968391026866683956),(181,14295294004),(182,743160464674299933),(186,1044931881580167208),(189,1144001176435171344),(190,118211795714100),(191,144297005627724252970433845712173331169284),(192,140203236393129),(194,57430950017113410491261069),(198,123709488226505),(202,17113948212),(205,20106723629182059750515935955864813576),(207,2213861519564357312532),(209,2576128492271714992946618216939564),(210,66196547653035009932132484),(211,1108007568553951367),(213,927846536733384838),(216,117112150016204),(218,262466865186185473316020928556),(225,73752740119739232385466501),(226,66498779337645890406162580),(227,127008023060627),(228,968390481607467060),(231,38387305932921398081691714),(235,11007139892),(238,463918595274096659),(239,10773348923201055662084),(240,10773348927599370608644),(241,95119098552372),(245,125905424130100),(248,125905692565556),(249,1012665480648702162090817134598),(250,774711505958502453),(251,15101239501),(253,1026913085091250229),(254,1026915284114505781),(260,1044960469688115372),(263,140200350531743),(273,8301998720046244765748),(275,8523726910),(284,32038784961277988551409668),(286,118211795378312),(288,572008833883766822),(299,66524010561558),(300,631425289133767313623323582560),(301,1806001728584532012),(304,105014568091701),(305,69827108970541),(306,1098995421160743045),(307,6577340475),(308,12483674284),(310,8301994195558983770256),(311,136905707823156),(312,314468810313190573574782885929),(316,68009456668019199986098238),(317,1108009218089869462),(318,123709353992325),(325,604184865318429917035959107732),(327,4981098328196559478804),(328,67623723638829),(332,30789681405967),(333,963887428245569589),(337,77078282337941882249027756),(339,3837174996401664630820),(340,69218567243288444632637478),(342,554661218047874880476110028940),(347,10671497268),(349,14295474312),(351,3910970979345934680080),(353,17114603727),(354,90713467822109),(356,936844940431990924),(358,2089012),(359,12483698833),(363,66526158168093),(368,549493036447866899),(369,69823015378970),(371,12550823988),(372,12013690932),(373,2150145892881106411127018310778884),(374,1148555360443678892),(381,572017632325853206),(383,134702859329588),(384,4464548962833879334941),(385,125905154768936),(386,103365100077108),(388,1098981675118002228),(389,1098976176620339252),(390,36573585139578780810223647),(391,123709488177311),(392,8523472967),(393,140202833838299),(394,846773490727428134),(395,2576128482901691196567571035996166),(400,391845606932783135),(401,103365905211486),(408,968387732828618887),(409,3837359663229853835334),(410,8560226109437798137988),(411,7748474768760792842387),(412,436892599463444511),(413,8080633274370178130068),(418,69824827506767),(419,1148545462221480112),(420,9408839394920943370390),(424,454910295367131141),(430,12685107252),(431,12685000861),(432,572010484694794271),(433,12684992564),(435,252229069675159559),(436,679996),(437,851282595698409525),(441,4685950429614746124319),(445,1071983719337238694),(447,490947890425143316),(448,30789882585108),(449,172883549119463450153866410536890612072494),(452,9408839379524156366998),(453,70126220946838673094656133),(455,1040451924875878495),(462,80273342496835),(463,11342487604),(464,14647138180724011745284),(465,118211393167519),(466,125906028044340),(467,108311694327940),(468,109411205955716),(469,116008275722372),(470,124804368744580),(474,140202833830101),(477,1416245700833052628831042351110314079472173100),(478,572024226643877935),(480,17282012676570774013580267975096999942),(481,11953940561512800755716),(482,11953940565911115702276),(485,12685000756),(486,299612925304997159177395142664),(489,1031444175731146949),(493,1026932878649892996),(494,1026937276964839556),(499,140203236532425),(502,572013783364001862),(503,9408852910117939150934),(504,12027736546106405347334),(505,807168341448901064183173947460),(508,572010484829069329),(511,9002979499001288663173),(513,574473094933189306742308135044),(515,9408879935014238273736),(516,1035941177416278150),(517,7932901679850490855571),(519,9372062999810388459605),(522,314470019349641102605624557612),(523,2150148363623434661911389267869700),(527,120960574365829),(529,14905541235237561294901),(530,74357535124984168784773257),(531,53331213148177),(533,124807187431476),(540,314468810091798113995318525981),(543,77077211823232327721877545),(544,15053020595190753755202),(546,112709740839044),(547,1450024),(548,1148553159608090783),(549,113809252466820),(551,745532),(552,120406322233476),(554,224307217989731),(559,1044961021390094500),(566,2576128494387851740156075537121346),(578,1010197459362812227416389943362),(579,968384434159108228),(580,17114046609),(583,144297005627753963531376748892962360279044),(585,105016045330589),(586,1062963875161890992),(587,9408956492909435781240),(590,131401304367238),(591,1040449725315408017),(596,1010191111911868859714204352529),(599,12396648908482947579920),(600,8560302679977648242821),(605,968390479660957780),(606,116556286443604),(609,1098995421161267333),(613,14429708424),(621,14757823148216879308818),(627,74357940935342691024519315),(632,3726625148993387438100),(633,69825498177565),(636,1144031413340717084),(638,140203706245335),(639,120960574849172),(642,123709353918621),(643,66524614664214),(646,572014332448677958),(652,69218862368651436592898098),(655,122060220711062),(658,116559574925396),(661,999920074226901139),(662,544983389170999303),(665,8191336271656999526550),(666,117111747322013),(668,628947897159989211547749826710),(669,314468810276252043934337310764),(671,936861432972189832),(677,136903627800660),(684,123709286899868),(685,1008924524165496928),(690,1148536116775346377),(697,127008023134343),(703,4990057139416048119476405591638153),(704,1148545463832297670),(708,123709756711071),(721,9408956492908697215096),(732,1040457422434017446),(741,15436906723),(746,468429892288585764),(748,1204384537726240838788763832915610643194134574),(751,3984965149812410720297),(752,140203236532443),(755,1062977070777794724),(758,2576128482901506729126833940480006),(760,4685945929314257789010),(761,9408965512754483560623),(763,436896997912944672),(765,609133602643964089856338362406),(766,468430990793498671),(767,1144019321397559454),(768,2576128493783278118354723858382920),(771,15101288649),(773,125905423982644),(789,2039880),(796,1013428127484412063),(797,136905708314793),(799,13429720633001222963220),(800,1148555360644817055),(802,64685353471478738324987954),(803,14462814841979846115358),(808,64080447839805958127001650),(809,1148553159809163421),(810,1099002018432000148),(815,1639370194458083372),(823,1648378493358686254),(824,53332018831392),(826,1108012517295775942),(827,38387859267675868310634516),(829,9408947489558740263112),(830,1148544913673674942),(831,1148541614467727495),(832,1144045712428351662),(834,4464494911392013713428),(835,1148553159339401373),(836,116011966808201),(837,30789882527764),(838,118210990080135),(840,8486403079601895841820),(845,53331481567249),(850,140202833797325),(858,8191336271657133768734),(871,16712114228),(873,16443547700),(874,16443416628),(876,140202833797327),(882,123159597883444),(883,17114800285),(884,1040449725718405255),(886,2040040),(887,311992930234619807526755409961),(896,1121520016703422623),(901,140202632470700),(906,21103948867117166234777928460451258388),(910,13503588686185123004494),(911,69826371133471),(912,139654620708924),(914,5839167556),(919,140203706269886),(920,7896012694752540540980),(921,1044958822098583748),(922,1751936540138848260),(924,1769950938648330244),(925,572010484828708881),(926,1787965337157812228),(927,1751958533056086060),(928,1823994134176776196),(929,1099004218328064201),(930,1842008532686258180),(931,57181383336013),(933,15089760920264280948740),(934,51683154108442),(936,3252501),(942,3318043),(943,3350811),(946,3318049),(948,3219749),(949,3252517),(951,3350821),(952,2150187976797812961937824321626118),(953,3252519),(954,1026875694447501353),(955,126456656355462),(956,123709488210079),(957,1769972931565568044),(959,1540255),(960,14499618272979467206722),(961,1819512527466643500),(962,1842030525603495980),(964,32038784983802034472189980),(966,117112082825268),(967,3187007),(973,2576140869556192473976843096408108),(975,3219781),(976,3252549),(977,2576165633193382517393647515222069),(979,4685941425712079978543),(980,118211795779636),(982,3285319),(983,3318087),(984,1116980128896811128),(985,14942340130748496445506),(986,14647120165776485146642),(987,14610298737421724516418),(988,218259904036963),(989,123708548628616),(990,12751872052),(991,3318097),(993,3318111),(995,17114144820),(996,1556541),(997,80273342496875),(998,122408425186410818081144864),(1000,1026900988382969956),(1001,900800198816596040),(1002,954843394345042004),(1008,1143994578694602878),(1009,1819515279198765102),(1011,963850593599782998),(1012,1035908187637710950),(1013,1008886589873487968),(1017,483381),(1018,4021840607618468773892),(1019,657604719426961424),(1020,544982288988340277),(1031,1044958822098591880),(1032,17046528094),(1040,3837174991453258162181),(1043,544985588530061384),(1045,20106723626700437163608025727269748740),(1047,711649014467035166),(1055,3837174995301750185989),(1058,4990062091776314225717740522774533),(1059,1441853),(1060,136900204724276),(1061,123160135106767),(1062,15101313169),(1063,1144037465621373086),(1064,8523301065852391047300),(1065,69825498636320),(1066,1044947826982289544),(1068,81922609545268),(1069,140202431144086),(1074,127008694149255),(1082,9003056068993060544676),(1086,1026930674324283433),(1087,12396648913430749904912),(1088,5172618631378126181433808562339988),(1089,130307430523052),(1090,1040449725382860933),(1091,127557107785901),(1092,15101288656),(1093,9371959417022582866041),(1094,1148544912062988454),(1095,8301998720048258031644),(1096,68010121097625910757654649),(1098,17613609731753707957505723451719188486),(1100,711654512695975969),(1102,1117012568181407864),(1104,8560320698224716275806),(1105,9408825870374541697174),(1107,103915594154037),(1108,544983387828822047),(1110,3911092592480604028934),(1111,572023678968438815),(1112,66524480446484),(1115,8486515701484524347494),(1116,1148555360644874430),(1131,17114202269),(1138,38387490409355038364647468),(1144,11812200542),(1149,69825498636335),(1153,17114144925),(1157,8523595835),(1159,5839167511),(1162,6936444201607079952436),(1163,55531042054164),(1164,761195758737326132),(1165,8523595838),(1166,8523595807),(1167,51682885672982),(1168,486445941139087401),(1169,7248453700),(1170,17114325164),(1171,13503588675189469765710),(1172,9039863975001919627396),(1173,1031417233333706804),(1174,722987209224468274106188791845),(1175,3837386676579871277078),(1176,463922444504735766),(1177,8523620383),(1178,136904768676053),(1179,262474724126444745483950039069),(1180,140203706269907),(1181,1026937826451808308),(1183,120956816408628),(1184,959377232824000564),(1185,391847256200224799),(1186,5839167508),(1187,1044952225297277064),(1188,9372008966515297222862),(1189,14430052487),(1190,1040444),(1191,2040039),(1192,572010484829167638),(1193,118208171507848),(1194,69824827531295),(1195,135802303709236),(1198,12819202207),(1199,311992928684890623010150793238),(1201,51682885673030),(1203,1148505326489878670),(1204,88859811129695350697410566),(1207,66524010545172),(1208,117107183362100),(1209,1040449725517078678),(1210,1108009217821393055),(1212,9076843046387410395302),(1214,13489971252),(1215,8486529217774857560160),(1216,2040009),(1217,81919253839900),(1218,140203236565190),(1219,9371981942711529709673),(1220,954868135906754644),(1221,46732801187860),(1223,15101296841),(1224,136905774579798),(1226,900801844728102964),(1227,1116974629257904180),(1228,262470492037476332793191841836),(1229,140203773083820),(1230,16712106199),(1232,571987942558769172),(1233,17114202271),(1237,103364496097332),(1238,1044947826982305928),(1239,105015844151461),(1240,1116972980930379896),(1241,117109935079476),(1242,959379434061930643),(1244,990909029500035205),(1245,299613528476490747999812820998),(1246,123709488152735),(1249,17114800372),(1250,990889235472162964),(1251,1144019321397502110),(1253,123709756710964),(1254,118207835955252),(1256,968391031362986036),(1257,8117526774614909304884),(1258,14429610036),(1259,118207634505758),(1260,83021986971678),(1261,1071984269965263013),(1262,1040449725516660871),(1263,110512261349512),(1264,314470321507367581710836760620),(1265,9731874868),(1266,110510986133649),(1270,69825498570825),(1272,16711868468),(1273,9126993941),(1274,10537205893),(1275,53332421566496),(1276,252230719546621981),(1277,140203236368585),(1278,274854729019115366590001463342),(1279,32039670540121858879045636),(1280,3911173669917139836969),(1281,32989107363876),(1282,262473514794756239832910438404),(1283,114358941221000),(1286,34088618991654),(1287,463926291520200745),(1288,31435797804513967284232230),(1290,1040492),(1291,46734747541533),(1292,3726625139647538602013),(1293,12752126013),(1295,130857454665901),(1296,1071984269965525196),(1297,14966071328),(1298,11812462749),(1299,66498779337650835523969156),(1300,6198560919061575049245),(1302,9187541525778134745284),(1303,382836758209134612),(1305,116558702633013),(1307,130307430383805),(1308,70126110207819738898407560),(1309,8187912261),(1311,53332421566486),(1313,1783483730447679532),(1314,468430989853859887),(1315,7248453652),(1317,5704810556),(1318,1148538315798208669),(1319,14295728180),(1320,57181517570055),(1323,954848892909838389),(1324,463901551501844502),(1326,8043739796118229385349),(1327,8560320698775009263749),(1329,8117526762517597233299),(1330,32988905898004),(1331,32989107363860),(1333,9933226007),(1334,25995041347461024659521557),(1336,846773490727403542),(1337,102266125492383),(1338,1114135),(1339,382836758209249309),(1340,999886538451083406),(1341,53332622434333),(1342,1108007568553975958),(1344,10067542025),(1345,9408884439714316550316),(1346,2555846082063747991168796903096350),(1347,13490266260),(1348,463926290513526825),(1350,53332622417937),(1351,1071984268556165296),(1352,1098996520874180756),(1353,47834460495901),(1355,130857454641328),(1356,1026918033095172228),(1357,15101313231),(1359,4058752127208035762239),(1361,454910296507981865),(1362,15101255887),(1363,495453140528439334),(1365,16712122581),(1366,468430992672546863),(1368,1040455223410835663),(1371,117110606282804),(1376,32038821868278584254316548),(1377,262460215245514762277680726020),(1379,8523538463),(1382,1302580),(1383,123709018448029),(1384,3800484189480675614761),(1385,15101173917),(1386,123709756727453),(1387,123709353992393),(1389,69822545518633),(1390,51682885672991),(1391,32439351549988),(1394,8523259933),(1395,1228933),(1396,1108005919286091926),(1402,32039670441028920833007637),(1403,1035937873579024425),(1404,468429892288544820),(1405,95668787273879),(1407,4464566976134219612168),(1409,1121499673254854708),(1411,117658348609669),(1412,4095636594410358423596),(1413,9408911461309530554439),(1414,572023676686557206),(1415,544996034964144169),(1416,9999933525),(1417,55529968205861),(1418,140204511650014),(1421,1148555360443285679),(1425,76775349870719781284741294),(1426,11812569247),(1427,140204578685118),(1429,55529364168745),(1431,134705074331846),(1432,9150539889657476718621),(1435,16577634437),(1437,77078097902025242429808840),(1438,1148555360443547711),(1439,9408947485157673500831),(1440,125355601207437),(1441,125907840344228),(1443,77078097902025242631135432),(1444,1148547662855143593),(1445,74357424376962982666748052),(1446,9371972920119111884869),(1447,9371972920119112179817),(1448,8412616104406569263134),(1449,8412670170691841892436),(1450,140202833838287),(1451,382851053202612229),(1452,1035953266741813289),(1453,574473699359210129509103747205),(1454,17114202287),(1457,59380608049188),(1458,12684861492),(1460,16711868629),(1461,1148553161353314526),(1462,11811676221),(1463,954849990944653375),(1464,53332421115935),(1465,77078171598925696362324088),(1466,105011481059350),(1467,7932901679850289528979),(1468,17614238573117500627372516487536672799),(1470,123314344760838651036319788),(1471,544994385696727110),(1472,69825498669088),(1474,1062976521022120100),(1475,468430992672604201),(1477,9150589481488032718968),(1479,69825498636350),(1480,391843957262589959),(1482,110511590088839),(1483,140200350449823),(1484,544991083806138388),(1485,7932996253789706584092),(1486,876604),(1487,38085074311364760144543774),(1489,107),(1490,77078097902020837603975190),(1493,544982287713116165),(1494,74961555258889419034435704),(1498,1040453574143418569),(1499,1026879545892315177),(1500,140200350449836),(1502,67076719624269),(1503,401453),(1506,3837386691974577856580),(1507,3837377684772437008389),(1509,1302685),(1510,1148545463832150192),(1511,3837233546495422439429),(1514,140203236507838),(1515,1071983720276877513),(1516,1148544913740849353),(1517,8560194582591139094664),(1518,572024229395554336),(1521,5167947836),(1523,1040449725718405270),(1524,69825498431519),(1526,846773495492722782),(1527,139649856028688),(1528,1022374296796299300),(1529,73752740119739232385466516),(1531,5704917069),(1532,32040297805993102333558828),(1533,269902968788186869195566759980),(1536,9408947490108965724326),(1537,981902380337037398),(1538,77078171553884201188122744),(1540,6107603012),(1541,140204243140780),(1549,1040449725382860936),(1550,1117012568382709880),(1551,73752887671172173986431108),(1552,463926290714894377),(1554,884787),(1555,140203236565158),(1556,604183655986723406334272274580),(1557,122408425186410819356295234),(1558,119688342092277903713206338),(1559,8228216247351033626654),(1560,8228216240753963761694),(1561,1523889),(1562,463926292795433001),(1564,12684271684),(1568,59377789108262),(1569,56631627259945),(1571,884827),(1572,8080520668436440973452),(1573,70126110207819738898301060),(1576,70126110207823587592184006),(1578,1040453574142902404),(1579,8523726942),(1581,468429893161033801),(1592,140202431144134),(1593,9408947490108965724358),(1595,1076486768202145926),(1596,2656412220204165152772),(1601,123708951306399),(1602,67102983763327300746215558),(1604,609136020496080754009288392838),(1605,17114800357),(1609,2066274051777483743252),(1612,1212551),(1614,13490184327),(1616,17114652849),(1617,10671497351),(1618,572008835561726025),(1619,14429520007),(1622,53332153114655),(1623,1548415),(1625,3726494533608875917317),(1628,14429708436),(1629,30225949719762040749342724),(1632,53332622434321),(1640,1099008066954502308),(1641,16712122597),(1642,86321730297989),(1643,1108003720128938134),(1646,55531176370249),(1649,15101313225),(1652,103365905580191),(1653,423386197487042582),(1654,136905574121687),(1657,1148544913002610895),(1659,140202632265903),(1662,609136020754357694537387278470),(1663,53332152672285),(1664,67076786634805),(1665,1108012517094449353),(1666,9408884439714182586569),(1667,463901551300517910),(1669,140202162692255),(1670,6308945939),(1675,140202833731774),(1677,17114456223),(1678,1108003719927357575),(1679,2040037),(1681,127007486189734),(1682,3837359656632179630088),(1685,4058752127208774099017),(1688,1008892638194090080),(1691,1108003719927685270),(1692,495452590638293065),(1696,495453140528185385),(1697,1098995421161300116),(1701,138003609215111),(1702,123709353959581),(1703,66524010487828),(1707,1144032512986611838),(1708,127555094257828),(1710,12617851025),(1713,2039977),(1719,923334691171475592),(1721,2597141),(1723,9150634525732254580777),(1724,968356941871964223),(1727,314468809833471633322033012780),(1732,84023517582451372263194642),(1735,135803981824147),(1736,8187715613),(1737,8187715629),(1738,436900846270406673),(1739,436900845800644625),(1740,1116979029250982008),(1741,30789882757165),(1743,9039760383413524357277),(1744,1765472083670319150),(1749,47832514215955),(1750,140200484135007),(1752,1148544913942175945),(1754,12752224431),(1755,9261373532570748764310),(1756,67075914219597),(1757,69826371133527),(1761,51683154083866),(1762,981897982155816976),(1764,53331213131793),(1766,92919873962120),(1767,1144031963700273247),(1768,1144050652847808543),(1769,9408852905719624155286),(1770,1008893737839919200),(1772,123709957972125),(1773,128104447385748),(1775,1040455223679312073),(1778,666602570349469781),(1779,2576128491667288936085707345477676),(1780,9371954918371362455710),(1785,76775349870719781553152165),(1787,16616688734915021052845882554951286790),(1788,1008926177124515936),(1789,262470492037476332790507159556),(1793,572013781283414063),(1794,3726494533608876089364),(1795,1067474069576982676),(1799,1144032512785285246),(1803,486445391383273513),(1805,382838957433856029),(1809,120960574890117),(1810,1022421581635739802),(1812,9076870068535266394151),(1816,110511455912069),(1818,1148555359906750654),(1824,31434764786843090300469265),(1826,1204360),(1827,9150598493085333971064),(1828,9187527981989809660036),(1830,56629010014249),(1832,8523710524),(1833,571987941552021526),(1837,554003234286264358),(1838,14295302277),(1839,127008694263967),(1840,1116985626119446648),(1844,3837386689776091471913),(1845,10671521939),(1846,8302034752147570655388),(1847,15100870713),(1848,14295416979),(1849,69825498636368),(1850,14295474326),(1851,995412629462950021),(1855,572024229798355023),(1856,55531444805705),(1857,32947139744644019507281964),(1858,17614380569785721819540063253036343300),(1860,262463237744544753136515039236),(1862,7248240693),(1863,67076048461901),(1864,12617875615),(1865,1004359347591594057),(1870,1787976885251268612),(1871,38085664800831002338754590),(1876,954875284611965065),(1878,46733002711069),(1880,11812577445),(1881,11812511903),(1882,74357498236005666696560809),(1886,5030587289350263811487800436637816),(1887,9408956494009484279928),(1890,1112516666678870180),(1892,126455716831366),(1893,38085074311364760010285086),(1897,584377824689800799288105926788),(1898,105010273099817),(1899,1116979577060253719),(1900,9150296695278068752469),(1901,9371648620261259255829),(1903,55528894308372),(1904,3837359658831538847752),(1905,3837359656632179826705),(1906,136904834859108),(1907,8191340761509711290518),(1908,140204243230897),(1913,51682885648391),(1918,9371657627461319581781),(1921,1076487319165960318),(1922,128108607766600),(1923,436900846203306001),(1924,252230719546695721),(1925,73753035317191153860919429),(1930,1035953272043544681),(1935,270248416993779732),(1937,423386197487140871),(1939,3099179116718851145732),(1942,1008923424519667808),(1945,454896551471783977),(1946,3726494533608875991045),(1947,3800452665381654700063),(1948,12483657887),(1950,51682885550111),(1951,572004985190391839),(1953,139650795937950),(1954,11274756149),(1955,68914601461173289272934453),(1958,64078898002561989708546101),(1961,53331481927712),(1962,62871669742819887648219278),(1963,936859236700815505),(1966,1035945022283628572),(1969,9371657643955940237345),(1970,3099219652963989602310),(1975,9371981927318366920809),(1979,119860794826885),(1980,3099179117818564100100),(1986,1108007568553976006),(1987,544994385696464934),(1989,70126220901799928511668391),(1991,1639370194458026028),(1994,9113547359708362563741),(2000,1108010317802823878),(2005,9408884439714182652111),(2008,140203236565127),(2011,9076798001589674623108),(2013,12752109725),(2014,572013783632502857),(2016,5704687635),(2019,53331683172383),(2021,5704744980),(2022,140202833797321),(2023,53331683303455),(2029,123709756727509),(2031,68010305569533958764396671),(2032,77078097766906256881344662),(2033,12617990309),(2034,9076766438458326548575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3208dc10d1231 0x46c06f400d9256 0x1f4c6e487f681bf 0x40406f4129802e) (w 0xb34088811b0252 0x7c2d586e50392 0x1ec03a806d0092 0x3206fc009009a)) (q (w 0xb5408d81290202 0x1b42d586e50392 0x22ea006c07b00ea 0x6f441c409d813a) (w 0x20ca088c5d502f6 0x27408888db17d2 0x90c75a836d1e2a 0x10ac1c881cb03c6))) (q (q (w 0x2d940eb815f12ae 0x226408089cd1256 0x28406f800d022e 0x16ac37281c905aa) (w 0x13403d807500da 0x12400f8009059a 0x3636d826e8013 0x46c026c9331081)) (q (w 0x3ac48b409d801a 0x210467481e3060a 0x16ac37288d909e6 0x1b9446c83b71872) (w 0x398412840df8b56 0x44630581eb0c6e 0x208c08880df11f9 0x3448888c9013a)))) (q (q (q (w 0x2402482d50392 0x3600f85ab0dca 0xe6c1ca82e7135d 0x37e0eb83a5013b) (w 0x208c3bf84f31081 0x27544d8411181be 0x40404a411b9296 0x2444088801e812b)) (q (w 0x5a200fc00911fa 0x32bc488410182d6 0x4a64be88c88223 0x7e0048111003d) (w 0x4a431083b715f1 0x124657817d11b2 0x26c2088c0410012 0x3b8a094c1330272))) (q (q (w 0x24520b4c621076e 0xedc0208621195e 0x40446c811b1192 0x34488801f0222) (w 0x1244f880090092 0x841164009859a 0x3d4c54285b2801b 0x4066f289108093)) (q (w 0x2adc1738c3317d9 0x244437980090ace 0x46e3d881468223 0x1f443ea861f0001) (w 0x293c0bdcc9902d7 0x2cc00482e90236 0x33a40f1804103e2 0x2a640bd8ab7060a))))) (q (q (q (q (w 0x46e18280090082 0xc140f182d519d1 0x33a41738c3282f7 0x46c36981f10612) (w 0x46e735817b060a 0x2ce08d80b31d21 0x44446c81010011 0x20ca059c0b311e6)) (q (w 0x20da080c8cf0ad2 0x357404b4111958e 0x6240188b4108e2 0x3f8c4d5825f127e) (w 0x20ca018c30501be 0x46e44580df958e 0x23620bdc5090182 0x14240bd817d881e))) (q (q (w 0xb345818ab70012 0x45e08b87ea82f7 0x45a78ac716a1 0x64406f80268323) (w 0x45c04a86d302fa 0x14240508a4f1932 0xac3bf82cd0012 0x2745814095860a)) (q (w 0x27404a814c813b 0x13cc4114095860a 0x2408888f4813b 0x373c16a8322822f) (w 0x2cc08b80090a12 0x5f616680951302 0xe9454c8b071c61 0x30cc16c82e71132)))) (q (q (q (w 0x214c5f680090a12 0xc140be86f30012 0x260405981171b9e 0x2428482cd012a) (w 0x5f477e802682fb 0x2cc0048305022e 0x25616680951302 0x2b347f182e702f5)) (q (w 0x16a204ac305012a 0x250416680b38ab2 0x2d940048509027e 0x51c566860719c6) (w 0x5ee5438c99012a 0x534424802b1c91 0xae04a83630dda 0x5f601389b31311))) (q (q (w 0x350c1e984b71ea9 0x26cc17f81f90a06 0x5f20c8c9e31396 0x7261b1800901be) (w 0x7240ebc0c1081d 0xb3c3de82b10322 0x1cc407283cb032a 0x2d940048509027e)) (q (w 0xac04a835d06c6 0xe62072c1471932 0x39442682d9035a 0xb3446d40e5828e) (w 0x20a09fc00901be 0x6460a689711932 0x4fc06082cd081d 0x64400485090056)))))) (q (q (q (q (q (w 0xae566817b01ca 0x29cc072c50903ad 0x4fe004835d06c6 0x6463768ddb1091) (w 0x90c11f82090795 0xf2a0cac36303d6 0x9e40be41ad9ab2 0xd8c00485090e62)) (q (w 0xe644ae836d073e 0x51c0ca81ad048a 0x4fc1b18c99029a 0x2540bd802b0322) (w 0x1ffa015c02b0f8e 0x226441b88190372 0x246c7b185b2827f 0x1ef408b836d1b9e))) (q (q (w 0x2d940048509056e 0x45e166802b012a 0x2541ae83631e71 0x14246e785b282f7) (w 0xb341a58009006e 0xac08b817b027e 0x22fa015c09516ca 0x181c059403780a2)) (q (w 0x15ec498899519c6 0x1c3c56688330256 0x24060810d0a12 0x1424111802b022a) (w 0x256004802b022a 0x265c46d86cf1385 0x337447f40b3822a 0x2444086cd1f0c56)))) (q (q (q (w 0x2401580950166 0x30d446840b3859a 0x358c68f8041128a 0x45407580090c56) (w 0x2b3407241178056 0xac0048117132e 0x256059870f012a 0xb3446d85670871)) (q (w 0x233c46a89830142 0x2404a802b022a 0x2ce588802a812b 0x204ac009012a) (w 0x2208bc9111ede 0x1b402040b38166 0x2b34166811a80db 0x2cc25e80090a12))) (q (q (w 0x46e04a802b022a 0xb3465180df11b5 0x46c4678dc90ff6 0x21640048983132a) (w 0x37e059802b022a 0xb343fd873b11b5 0x233c67f8833172a 0x216446980df10ca)) (q (w 0x45400480b31306 0x2a4c015c0950056 0x254373881c812b 0x2c9c45c40b3929e) (w 0x1047a28d0681bf 0x240c40d411b85ba 0x20e20bdc6d70c76 0x5ec08d417d99ba))))) (q (q (q (q (w 0xac0be812b19ba 0x3a4c06f83871916 0x18ac26880b3012a 0x243c08d4095821a) (w 0x285c4a7881d0167 0x37e01584d11ac6 0x37c5e580b31075 0xac6b18955129e)) (q (w 0x10947224095812a 0x5a447f40b38266 0x1b6c6b18cd30082 0x18ac3718095010a) (w 0x235c09f85b081bf 0x1bb425685ab1dd2 0x2cec2ae86ad0c82 0x21436d894f1386))) (q (q (w 0x18ac20686e3012a 0x28a43f640df81be 0x20040208ee911ae 0x201c6458d630dda) (w 0x21436d802b01be 0x207206fc6e3012a 0x10446b83991daa 0x253c0158d6305b2)) (q (w 0xe6476a8040821b 0x4344838bef1ac6 0x37c058894f0056 0x46e48b87d0821b) (w 0x23450384910355 0xa1c08d8ae700e6 0x229c19e80b304d2 0x1bb41cd83990d62)))) (q (q (q (w 0x28cc66982d9133a 0x37c086817101ee 0x1b6c275894f0056 0x18ac3718095010a) (w 0x3d1450c881880e7 0x2d1c77488eb11ae 0x18ac20686db0056 0x358c02086cb0dda)) (q (w 0x214039899d129e 0x283a039c6e3012a 0x1cc48388ff169a 0x26743658d630082) (w 0x254042802b129e 0x1ce315840d0dc6 0x39c5528ad30135 0x286456888ed103a))) (q (q (w 0x1034015894f1e8a 0x2540428d630082 0x3932046c62b0dc6 0x1c0441c809b86f2) (w 0xac0468ee511d6 0x334c039862b081a 0x358c02086ed0db6 0x2363718095010a)) (q (w 0x24cc40d8bcb1071 0x2ce3ba82dd14ee 0x2340598aa30081 0xac6b18cd30082) (w 0x1b8c04a80850db6 0x102039c0730c56 0x1cc292408d986a 0x152c04240958dc6))))))) (q (q (q (q (q (q (w 0x232059c0730dc6 0x18ac37184bd012a 0x39a2046c0730166 0x2ce2b380958c36) (w 0x1cc0468d1f11a1 0x2b1c5e5883a80e7 0xb740ea89f9103a 0x1bb419280851dca)) (q (w 0xac6b1804116d2 0x236039894f0dc6 0x1b340878b37183d 0x1bb43198aab0d72) (w 0x9c441c40df80e6 0x358c020802b0142 0x2146dd864b0c66 0x1cc37686e316d2))) (q (q (w 0x9c440d40e7811a 0xac05080e709e6 0x192c3198d630082 0x1b8c5b480851b76) (w 0x37c04680730dda 0x206a073c62b081a 0x1043198ae51656 0x37c3bf834b0dda)) (q (w 0x103401580e71ac6 0x2cac3e840e78c56 0x16240548012821b 0x2cac47540a983ee) (w 0x3d1c0ea82f88237 0x363c075810d0152 0x39bc59b83db183e 0x39c015811b03ee)))) (q (q (q (w 0x10420680df0d9a 0x18cc55586b91ac6 0x1cc5b480850dda 0x206a054c62b0dc6) (w 0x18cc0548357186a 0x2da43768041010a 0x1b8c0158d6301be 0x234315840d00e6)) (q (w 0x2a60878654811b 0x1043198c3511fd 0x241c3158d630dda 0x1b344e1894f011a) (w 0xd5c38640df80e6 0x10941328d5681cf 0x355c0a5410d89ba 0x24d40868e5c8237))) (q (q (w 0x1b8c06f80851322 0x1cc36689c3011a 0x24d4086811b129e 0x23406f80851322) (w 0x1b8c03986cd1386 0x37340204073929e 0x2361268040810b 0x214206fc9df0081)) (q (w 0xbbc38a410d838e 0x23d432c8e511d1a 0xf94476898519a2 0xc9c47780a107be) (w 0x46e0ea88eb0396 0x23d45ea843f11d9 0x87c506836d062e 0x49439a879d0072))))) (q (q (q (q (w 0x46c28885150aba 0x74c0ea88eb0da2 0x188c46788ef0142 0x4fe19382dd1722) (w 0x81c68388211d39 0x3284547417b8142 0x18944c28673080e 0x14341dd8a1482fb)) (q (w 0x20da0c8c8ef11ea 0xe5c5cb836d1152 0x196c2ef41959942 0x28ec35484550357) (w 0xf8438e84850a16 0x65447a81910de6 0x290c3f2817b11da 0x280c56f87850696))) (q (q (w 0x23bc050896f054e 0xc9c16e8f090c46 0xc5c0be88f482f7 0xe4476821f141a) (w 0x1cd408d879d170e 0x23ac35184d90da2 0x5ec0e981d5027e 0x142400088cf1722)) (q (w 0xc9c16e88ef0142 0x37e201cc623081a 0x46e06e8625152e 0x3f441b812314e1) (w 0xd5c39f874f172e 0x7544778adf0baa 0x3ccc1a582dd1c0a 0xb7442282a71e12)))) (q (q (q (w 0x253c4798623064e 0x1af458a40fd83aa 0x37e409fc59d1f56 0x2d240c0862f08ca) (w 0x5ee33984fd1942 0x1af42938afb0c19 0x2f5458a8939070a 0x1b74339859d0802)) (q (w 0x1b7407e80088303 0x46c47585090082 0x37e44fd88bf1942 0x19cc27e817b0302) (w 0x23cc454802a8013 0xe1c41b836d129e 0x96207ec00911ba 0x24312817d1a0a))) (q (q (w 0x3f439586bd0d5a 0x33aa08dc6730dba 0x28dc1c9417b8256 0x3284221848d0d2e) (w 0x46c33980fd17aa 0x46c4d185a48237 0x1cac37e8bd51942 0x2433986dd01fa)) (q (w 0x2f641fd8fa08013 0x16646fc40fd8dba 0xb44146411b8b3e 0x1cc4a58d988303) (w 0x6560108f788323 0x151418985891e85 0x29b402188ac835b 0x7262648f568373)))))) (q (q (q (q (q (w 0x3eda0ebc6430081 0x3f820f1c6df0b42 0xfba0f4c6df026e 0x163c08d41eb8b1a) (w 0x46608c8a5c8237 0x19ea071c44301c5 0x131429f41ef8dbe 0x7e61c28db483e3)) (q (w 0x3a0a104c3851635 0x192c4fe42118c92 0x88e3248bfa843f 0x2cea0c2c4930309) (w 0xa54084423f8d56 0x90e1928a008213 0xfb2122c61d0799 0x74c003424d87d6))) (q (q (w 0x94630b89e0800f 0x14ea12cc0a1082d 0xc943774265887a 0x9c61928ac284df) (w 0x10213cc2cb0081 0xb0402041e583ca 0xa361698040850f 0x10214ac6370081)) (q (w 0x18f402042a58c52 0xace31780408563 0x10215ac6310081 0x1ec0204237846e) (w 0x1fe03f804080f7 0x102040c0810081 0x84c020407580ea 0x85610a80408427)))) (q (q (q (w 0x1020f3c1e70081 0x1e402041ed83da 0x8ee11d804080f3 0x102124c2490081) (w 0x93c0204247848e 0x1061258040849f 0x7d210bc21b042d 0x86c0fd41f58436)) (q (w 0x20e10d808283f7 0x394c48e81210111 0x48412b802a8113 0x2243f086df0a46) (w 0x112c1d583a9105e 0x15740e7811a8113 0x64c0f187e10d6a 0x1f2c19482070112))) (q (q (w 0x112c2288445073a 0x16ca0f1c7d30fd2 0x95c0ccc1990342 0x26c210dc2071c9a) (w 0xa54312863303c6 0xe0a125c5cd0c6a 0x37e43f081cf15b6 0xe743e589bd03d2)) (q (w 0x114422283ab0752 0x16841a442b78896 0x5c0878502857b 0x20bc15e87e115ca) (w 0xe9c12b821b0242 0xaf610383ab0752 0x1b8c28482b7003d 0x7e1d583a903d2))))) (q (q (q (q (w 0x1f5436882bd0f51 0xe9c4de8df9003e 0x112c22884450752 0x85a00fc82f0b9a) (w 0x1824157c603055e 0x92c1d483ad0dc2 0x1c1413b8210856f 0x242c384829f057b)) (q (w 0x46c62b891b177a 0xaf2160c6f30aba 0xc3c6fc8709177a 0x315c48d890b053e) (w 0x1bcc2258451088a 0x36e435585fa853f 0x9dc32c82230bc6 0x1c2473f85610e0a))) (q (q (w 0xb0414f86f30b9a 0x17341d6839d040e 0x1ccc6fc82b70fd2 0x11441d383a90496) (w 0x1443ea84450896 0xa7c0f487e0853f 0xadc3f4801f0fa6 0x7e41783ab0752)) (q (w 0x7a636983030bd1 0x28541a58bb90fc1 0x280c1a58ce8853f 0xade22381cb03ce) (w 0x1964331829f0e19 0x7a422382b70bce 0xa7e12583ad074e 0x1f8200fc82f003e)))) (q (q (q (w 0x1b8415742b7942a 0x18643e987e90b72 0xeb400f829f0c46 0x7e417824b0752) (w 0x26c414fc6cb19d9 0x7e125801f055f 0x142436f81eb0a39 0xb0614281f4857b)) (q (w 0xb2e3658a2d0bd2 0x17bc20685cd03c5 0x92c01582cb1362 0x178a0f1c3ad074e) (w 0x315a160c5e90582 0x180c3f086691fca 0x1aac0f187e9130a 0xe9c1d6802b0582))) (q (q (w 0x7a0f1c24b0752 0x48428f42cb86f2 0xb2c48d855d0a0e 0xe9c12581e90752) (w 0x93a165c1e3075a 0x148c090825703fe 0x365c3fb828d00f6 0x7a436f8fb70aba)) (q (w 0xaf46fc83ad074e 0xeac125801f03c6 0xea4222844b08a2 0x11447db85a7059b) (w 0x16ac00f81930896 0xb3e125829f1362 0x196416786df056d 0x92c1d683a70bc6)))))))) (q (q (q (q (q (q (q (w 0xdcc16687e0856f 0x26c415b86d10faa 0x7c1ce87cb053e 0xaf43f0429f8496) (w 0x11141d583a90596 0xabe12582ae856f 0xe9c1d6832703d1 0xaa15ec2af0496)) (q (w 0xabc15e82cb8656 0x1fdc2ae8cc0857b 0x1ccc6fc81c91f6e 0x114422283a9074e) (w 0xaf400f824b0896 0x78c3e9401f8d56 0xeb401582c1003e 0x1faa00fc24b074e))) (q (q (w 0xaf4157829f056e 0xa7e04084308393 0x92c00f81c90fa6 0x2f6a00fc3a9074e) (w 0xa7a03fc1d700fe 0xe9c3e981c983ae 0x1c9c7db424b8752 0xcf4349838d0e46)) (q (w 0xe641cd88a7146e 0xe9c3d48505088e 0xea44de801f088a 0x11044ff81f2855f) (w 0x2bfc1228089008e 0xc9c3a38e8106a2 0xe743e589bd0056 0xedc30e840d0752)))) (q (q (q (w 0x11e00f87d10496 0xedc0238d251bf1 0x18742258451088a 0x11e00f87d10496) (w 0x2ac614812f165d 0x37e42568dc9002e 0xea402387d5055e 0x112c22884450756)) (q (w 0x16c00f824b081a 0x19b4556871a808f 0xa5436885e88113 0x1fe43bb8a1a825f) (w 0x1f4c0f48081049e 0x183c30886170fa2 0x1f542f783ad074e 0x7ce11b8eb083d3))) (q (q (w 0x7ce0f981fd0055 0x280a122c3270629 0x91619382450696 0x72c122830303e5) (w 0x26c20f9c23703fe 0x7ce11d81f30dda 0x72211bc6dd18e5 0x8ee028878d03f6)) (q (w 0x7a20fdc1fb0495 0x1f9c0008619088e 0x1f5420681fb003e 0xe9c1d583a90476) (w 0xea411b87e90056 0x1a0c17641fb875a 0x3b1421786ad0cc6 0x1f4404085e90bce))))) (q (q (q (q (w 0xe9c30786110c32 0xeb41d482370fd2 0x90c3e841fb83f6 0x43f3801f0496) (w 0x10343e5802b03f6 0xeb41d482370fd2 0x1e3462181c883f7 0x7ec3ea80510fa2)) (q (w 0xeb41d382370fd2 0x235a0fdc3a90756 0xd5c00b823b888e 0x26645898bc4848b) (w 0xe7435482670dea 0x185c2e28c5b0f96 0xb74501836903b2 0x82c2fc4267864e))) (q (q (w 0x310c12282670132 0x17140fd87d30c2e 0x26474f42af8056 0x393410d8f090d3a) (w 0x185c1f28b87161e 0x106a15bc32705ba 0xcf41b542bd895a 0xb3e1cd8399059b)) (q (w 0xd040b742d38a0a 0xd2c67483910312 0x39c00b810f0e1a 0x111c127807b012e) (w 0x79c32c866108a2 0xa5409785e303e6 0x25e1d683a70da2 0x15bc097c9d91ce9)))) (q (q (q (w 0x1f8422388f10ace 0x5be1ab8245002e 0xeb415785810fd1 0x39cc3f341f38752) (w 0x3f943f342458dc2 0x180c3348dbb0e32 0x1bcc1d483ad048a 0x7f40238174848b)) (q (w 0x34e412e82870fce 0x112c3e886690d02 0x176472840478fd2 0x1a5432c8c471d1a) (w 0x39fc0448047088e 0x1bcc12287e90b8a 0x1f2c1ce81f30fc2 0x133404b87d10c3a))) (q (q (w 0x103422585ab088a 0x99a023c7f7095a 0x1f84379808902de 0x18743f485c5055e) (w 0x5d2044c0970fa2 0x1284063809103fa 0x1ec5728017048a 0x7cc02387e1051a)) (q (w 0x25c3e880890566 0x2261b688a8808f 0x20bc1c3894d0fc1 0x3e12044c3570112) (w 0x26f47a181eb0dbe 0xb4c1cc80890fce 0x1fac2828017088e 0x11140e487d3008e)))))) (q (q (q (q (q (w 0x1fda023c3a70752 0xcac15c82d91c82 0x1faa044c04703aa 0x25e1d38505084e) (w 0x15242a880911b89 0x2ec4928097017e 0xd5c3f48397002e 0x3ccc27f8c430696)) (q (w 0x342c4178b9901d6 0x1f9c023832b074e 0x2ee615871c812f 0x1f9428287eb13da) (w 0x196c3c18785002e 0x248456f8c2106ae 0x1bcc13182a71e66 0x75404480970fc2))) (q (q (w 0xcac1d387cb073a 0x1f42044c2dd008e 0x1f9c023808903c6 0x340c09b8de88113) (w 0x2ed45ec89730dc2 0x308407587e909fe 0x14407087d11c0a 0xeb41d380890fa6)) (q (w 0xb7426e80470656 0x1443e940898fce 0x25e30f86230fa2 0xada044c0470112) (w 0x18943f487cb0166 0xeb41d386d10582 0x22402380510fa6 0x324c0e98e848167)))) (q (q (q (w 0xd5c07582f905e6 0x1fac28280170a06 0x1fa41d583e50166 0x1b443e982c10c4a) (w 0xe9c3e5839d00a2 0x11c04b832b075a 0xcac79940b38112 0xd5c05987d1008e)) (q (w 0x2fe1d38505002e 0x11c0598c430fa1 0x1f842508e7282df 0x18b40fd833503c7) (w 0xaac10b41eb874e 0x3284306839703e7 0xeb43f08f030dba 0x91622884450752))) (q (q (w 0x2d8c32d89ed043d 0x91447d8dbb04ca 0x5bc3f481eb0fa6 0x1fac799834b06aa) (w 0xcac3e5839d017e 0x1f440ea8089012e 0x11e01580470166 0x1f9a044c1fb0fc1)) (q (w 0x7c1388a431d3a 0x72c56d80f901e2 0xd3c32c85e70cee 0x2244a68a1506aa) (w 0xe7430786230fa6 0x1f4401583a70f96 0x1f9a044c0470faa 0x1f540448001003e))))) (q (q (q (q (w 0x1f82044c7d1008e 0x96204bcfdf0b1a 0x9c450680b3807a 0x280c13b819b15ea) (w 0x28bc07c80f116c6 0x173430f81d502d6 0x1f543e5832b0112 0x245a044c02b008e)) (q (w 0xedc2ea8a4b05de 0x7c3e8861d017f 0x78c217401f8496 0x18743e9808103f6) (w 0x430783a9074e 0xac044801f0fce 0x33a20b5c0470faa 0x79c109882f06be))) (q (q (w 0x1fdc0ba824f037a 0xea41d3807f0102 0x32943e9407f888e 0x159c429801700fe) (w 0x1fa44c287e115ca 0x5ac3e8844703d2 0x7c3f380010c1e 0xea401580470faa)) (q (w 0x2c343f040178112 0x3edc28f86df0242 0x22444de882f012e 0x114422580170fd6) (w 0x11c01583a9088a 0x5c03989b0802f 0x311c50a8a84802f 0x183410b82b2803f)))) (q (q (q (w 0x2c5433986bd0c06 0x9e41438268808f 0x110c29988c880ff 0x2c5ad4089889a) (w 0x5be193802a82d7 0x52a0f1c0751cb9 0x840ef41e980da 0xd3c16f8adf05e6)) (q (w 0x329a0efc7690ef6 0x40c00b41eb80da 0x85e0908b0c83f7 0x58210fce771371) (w 0x159410f8c710a92 0x4d4098801682c3 0x43c040814c826b 0x2462188ec848b))) (q (q (w 0x91602888eb048a 0x147a0afc15f066d 0x216c0668df90b3a 0x99e796814c8497) (w 0x86444381390495 0x92e0048925070a 0x37e44d683fd0431 0xa04453870b0b2e)) (q (w 0x93c0ba824b0726 0xac04081d7068e 0x862125c4470012 0x322466b42ab9a3a) (w 0x17240f68a5e855f 0xf5c54841ed854a 0xb4e040814a856f 0x140427f841f1251))))))) (q (q (q (q (q (q (w 0x20da16ac84f1bd2 0xfc0db4217842e 0x37cc0fa42db8a3e 0x99e64e826683eb) (w 0xb7e1e4863510a9 0x335a157c4dd055d 0xb41ff404f809e 0x12e025804e805b)) (q (w 0x24ec17483030615 0x1b4698404f8daa 0x232173c1470296 0x99a046c1751d92) (w 0x446788bf0102 0x89a133c07311e6 0x99c1f28251153e 0x23cc088832704c6))) (q (q (w 0x22fa088c02b00e6 0x1443a0823100c6 0x36ac4758423062e 0x81c6108a511c9a) (w 0x233c01581110656 0x23cc477889f0002 0x93405e411180e6 0x233c30886f3104e)) (q (w 0x25fc30b88bf00a2 0x17bc03988f30222 0x3c2423f8b08817b 0xd3c38441118a2e) (w 0x23ca176c6f304cf 0x6ba17cc0730072 0x1aec4ae8269014e 0x5640af80e90516)))) (q (q (q (w 0x50c03687eb09c2 0x37545728819021e 0x20dc17c82a503da 0x23b42e48509158e) (w 0x14445f86d1017a 0x2fe2053c02b119e 0x98c1de8d0105da 0x173405384d10056)) (q (w 0x5bc05e86f311de 0xb4a053c07311e6 0x18744b488bf0242 0x1c72074c16f0c3e) (w 0x1f94379865b1bce 0x23ac47787050f0a 0x1bcc1de8263014e 0x23cc0b780bd113e))) (q (q (w 0x76c5e341af80e6 0x4b474e80e91966 0x15dc18886a30a2e 0x290c3b981af068a) (w 0x98c05388eb11de 0x5bc37983bd05ba 0x2f403988f3113e 0x29e01586f304ce)) (q (w 0x2f6053800911e9 0x3a61ab80f714c9 0x6be012802312dd 0x1a0edc77b0c8d) (w 0x99e4b78a67069e 0x144a145c34f1e3d 0x22fa169c51508fa 0x310c47580510072))))) (q (q (q (q (w 0xac30c8001119e 0x1cc47980bd11da 0x2a7c6d685168073 0x29c47a831d06da) (w 0x1cc47982dd02de 0x2f447683e50056 0xbe622389a285db 0x5d440c81cb01d1)) (q (w 0x14422388cf11ae 0x1cc479860f12fe 0x2f401580a711ea 0xb12074c0390102) (w 0x75c40c817502de 0x44678245088e 0x23cc45f808101d2 0xac05388f500e6))) (q (q (w 0x4ac17640e98072 0x29c47a82f9106e 0x23b407486170072 0xe603988f3017a) (w 0x29e32e81d90bb5 0x23b44bf8617006d 0x2f601c88dc806f 0xafa074c48b0929)) (q (w 0x28440ecc23100ba 0xd344dd80ed1d12 0x75470282a706a6 0x91616e8f351656) (w 0x296403a81ff0109 0xb74090855b063e 0x7ac15740858056 0xd7c595824b8496)))) (q (q (q (w 0x1ab4368820911d6 0x216c69b8df91a86 0xd2c36f800909ba 0xb1c5ae42098056) (w 0x233c07b881906be 0x3ac0e580850412 0x5bc16e88b105e2 0xac1a5800911da)) (q (w 0x5be36f8686810b 0x9640e9882112dd 0x81c7268f090413 0x48c093832705ba) (w 0x5bc41b823b04b3 0x142400488ed11de 0x20dc12c824a858b 0x206416b88cf1a16))) (q (q (w 0x23b44778121058a 0x92e36f85090012 0x29641b684470725 0x23b4193824b0a0e) (w 0x216042802b0012 0x1c2c22381e50081 0x7f2020c07903ae 0x157404a40798502)) (q (w 0x3cf212cc43f0497 0xf9412c42c58ad2 0xbb60908a5884b3 0x1a6217cc38717a9) (w 0x7e20abc67902ae 0xc9c50141f9914e 0xacc109897885fb 0x4c00a80168427)))))) (q (q (q (q (q (w 0x19fc67e400f801e 0x2daa009c6df0b1a 0x287c15140158d56 0x3a151c673179a) (w 0x20ca17fc6d903de 0x1a9417f43039152 0x6b4161800e860b 0xe640fb833d06d6)) (q (w 0x111c01588d70736 0x7dc1da800e835b 0x2a5c25a800e860f 0x17841598447179a) (w 0x14c6e943098ce6 0x24e436e80470c1a 0x163458a86bd0ce6 0x13043328696808f))) (q (q (w 0x11e0238401001e 0x3a185c1f7001d 0x7dc2dd84b50a8a 0x2a94007430f8b7e) (w 0xc2a189c7790b12 0x3a18acaa51fb6 0x3a191c5890b26 0xcd65528ad515a6)) (q (w 0xe6c12489c70731 0x7dc19182b3088e 0x198c5c24337861e 0x7fc12b434183ce) (w 0xd162c883068687 0x338c2c88587001d 0x11bc007434995ae 0x6360c688890b82)))) (q (q (q (w 0x288419184990b51 0xd460fb85bf1112 0xd4e0368075002d 0x9fe13f828502e9) (w 0x1472142c30d0b6d 0x1cbc35f8d4b18ee 0x5d2186c6df0e5a 0x3ac156435d80f6)) (q (w 0xcc52584f50696 0x128c7e742ad875e 0xd9614285ae86c7 0x3a1c2c449001d) (w 0x3dc4c5439d8146 0x49c106892e873f 0x211c6fb43a587d2 0x2fc1d288ad01e2))) (q (q (w 0x2074404881f06c6 0x3ab43288d9b0d22 0x268c01582dd064e 0xe9e22388d70142) (w 0x23b445f86170109 0x198c76943a7874e 0xe9e18283a68753 0x113c07980ed1bf5)) (q (w 0xce47a983571a9e 0x205441981bb074a 0x225c46a88d71346 0x234c19384470c2e) (w 0xac1d388cf1176 0xc0434843a5860a 0x4223803911ae 0x3cf21d3c3a500aa))))) (q (q (q (q (w 0xf944d188330202 0x234c46684471176 0xc0a080c3a5074e 0x3041cc89a306da) (w 0xe9408080cf088e 0x366c34241018056 0xe42181c2dd064e 0xa1c7dd43a5851a)) (q (w 0x15fc0ba43a78732 0x138c38581e70cc6 0xd1c06a800f0b2e 0xeae36f81d7088e) (w 0x7fc4b789f3063d 0x2040ba824f0396 0x111c0eb82dd064e 0x203c3dd41018202))) (q (q (w 0xaa1d6c1d70102 0xf4408641018202 0xfec15a8081053e 0x3a1dac5b9042a) (w 0x1af41518fab0982 0xa8e2f0858d162a 0x4c60a6813106a5 0x19cc27e813f001d)) (q (w 0x1bc42ae8b14827f 0x128432c87050b5e 0xacc0048bcd0d26 0xc2408084470ce6) (w 0x2a5c09f43b98202 0x111c33982b3027f 0x95c0558a6a877f 0x1cb2055c1ff042a)))) (q (q (q (w 0xdb409083df1b6e 0x1b7c7268a59087e 0x1cf43f98a42842b 0x20221e4c0a11f82) (w 0xdd452143cb9d5a 0x3a1e6cac106de 0xf5e35f86fd1562 0x26ea06dcf5301b5)) (q (w 0xf6619482dd054e 0x296410381230411 0xb7419483671c9a 0x2e4479382668413) (w 0x8ca1edc32b05ba 0x20fc13343e398f2 0x8741a582fc87d3 0x4ac1b68257072e))) (q (q (w 0x1eca10ec2b91152 0xbf65b88f530672 0x419cc08511b9 0x292c7c7870c87db) (w 0x3f045d580b287df 0xfd619482dd1e12 0x188c3fc82ef0605 0x95c1fa8233045a)) (q (w 0x1fcc7e08f091d12 0x2e8c0508bab05ba 0x24b415343f58652 0x1f6c3fa873f0ede) (w 0x20fc35086f70fae 0x292c1f7870d06d2 0xca45d18fcb0e12 0x13b417e83c287df))))))))) (q (q (q (q (q (q (q (q (w 0xbac5fb879d0376 0x3f1c39f87830f12 0x2e8c05083750332 0x291a17ec32f0652) (w 0x17425743ff8c7e 0x5dc39a805f0ce2 0x1e2c1ad83ff01de 0x1dbc3b587bf0fb6)) (q (w 0x8cc0f087670eda 0x28417e8ecb045e 0xfbc19783291746 0x2f3c41f84f480bb) (w 0x1d24252806680bf 0x1cfc0da82051f8e 0xa9c117823503b6 0x1a8437b83b70bae))) (q (q (w 0x2843848a4b0e1a 0xca43a3805f1746 0x2dc45bc85b280cf 0x2841ba87890376) (w 0xdfc52341b5865e 0xb94065831e85fb 0xd6c6b980fa8197 0x2a142eb8c0881f7)) (q (w 0x16cc2db8479003e 0xbf406580fb02ee 0xcbc0da8ecb045e 0x28402e874700ce) (w 0xca402f83f51746 0x1e94252874a803f 0x3f1c20883c3140a 0x7042db405d9746)))) (q (q (q (w 0x3bc033c41100ca 0x1e7c39c87650786 0x1741be87910f2e 0x9d41178235040a) (w 0x292c227870d08ba 0xca402f80a11f96 0x17207dc25304aa 0x16ba02ecfc717ee)) (q (w 0xf0c21b8bf70b06 0x1d943e18067036b 0xdf43c887970f3e 0x311c491820500ba) (w 0xd6413b822f046a 0xca402f80fb04e6 0x2d8a02ec25304aa 0x7c02e81d10cba))) (q (q (w 0x1c3401187f4803f 0xf0a02ecfcb1496 0x1e840dd84ed0ce2 0x6641e6878905d6) (w 0xcbc1948ba306ea 0x5dc05a887e80bf 0x1e2c1ff835b02f2 0x1dbc3b587bf0fb6)) (q (w 0x188c11481e10eda 0x1fd427a40678c3e 0x1fd461240b5948e 0x2cc175831f09da) (w 0x19c11680b50196 0x17c76581db053a 0x17419783f51746 0xca400f86230c3e))))) (q (q (q (q (w 0x1f5c07a83fe80bf 0x8b2033c73f0f12 0x3200ec025003a 0x80400e84f50036) (w 0x174197805f00ce 0x188c1fa83291746 0xc2006c01f0c3e 0x21f200ec81d16ca)) (q (w 0x19cc012cc2706f6 0x1cd40ff80ef003a 0xdf40cc8367063e 0x11741e1879d0f1e) (w 0x292c38686a101d6 0x28438787091f96 0x187c31186190652 0x7fc01240318772))) (q (q (w 0x66400e831f0ce6 0x761dc86190652 0x1e5c3cf87c30369 0x3ac00e837d0f22) (w 0x291c6238923184a 0x1c3c018835904ee 0xee430f86230a12 0x292a00ec25304aa)) (q (w 0x248a012cfcb0046 0x9413b8a470046 0xfd400f800d003a 0x761dc870f0a12) (w 0x20ec40e8389041d 0x5dc2d7855d162a 0x32ec090867117ee 0x30943788b91063e)))) (q (q (q (w 0x1fd41a58dab0e0a 0x2e8c387805d1d96 0x187c3118619195a 0x251439280230002) (w 0x2e4200fc3b90652 0x145474783f10d42 0x1eb474e83c305a6 0x1e443ca87930f3e)) (q (w 0x7c12a825306fa 0x1864311861f0046 0x134465689450e4a 0x1c3c00e80550002) (w 0x761dc83290142 0x22fc4758db10179 0x1864311861f11da 0x741f680258772))) (q (q (w 0x1bf4352800e803b 0x15436f858d0e5a 0xdb400e8d170182 0x1fcc7e08e88803b) (w 0x2e8c0508329141a 0xee40158bab0063 0x3ec40f9401d803a 0xb74784405f984e)) (q (w 0xca400e802b00cf 0x3f3417f401d8772 0x1a941eb40b38d4a 0x154059858d162a) (w 0x280c57a896e8167 0x24041948a0d0442 0x346c1c240b58c32 0x6640ed40cb870e)))))) (q (q (q (q (q (w 0xc4744829304ae 0x2845d587f31f82 0xac077cbbf1746 0xce41dc801d0e1e) (w 0x2cf405a40f58002 0x1bf436f802b0b2e 0x2d641a380d5001e 0x2bdc307801d0572)) (q (w 0x1fd462040d58772 0x2514392801f0046 0x945df80d500aa 0x3d4311861f044a) (w 0x7e00e83b90652 0x95c1498199173d 0x1740158023941a 0x188c3878ba3177e))) (q (q (w 0x3d411582250c3e 0x7c00483b9003a 0x19cc2f080468013 0x304059401d84ba) (w 0x7438540098012 0x6a40c4401d8b1a 0x8246178214803f 0x186416588d50056)) (q (w 0x1c3c25d826b0a12 0x9a2012c0090772 0xf640b281cb10ea 0x33dc0d986ab0d6e) (w 0x228c2cd8449102a 0x18d44198d1b001e 0x2344090812b0552 0x39341218a5906da)))) (q (q (q (w 0xb2c44b88d50056 0xee410386190012 0x233412c8a511176 0xb2c4698619004a) (w 0x1062012c0090772 0x8e400d83df035e 0x48c5958b990c1a 0x141c468883303fe)) (q (w 0x17c1c388bb141a 0x1cbc07e86bd06da 0xee416588d5162a 0x2401586730dba) (w 0x365c26287fa8037 0x27ec33288bb0d2e 0x1574617859d001e 0x19cc27e8ca10e1e))) (q (q (w 0x6c02f887c808f 0x12ec023872f01fa 0x19cc46783b90e1e 0x3d3200dc009004a) (w 0x2662023c36d070e 0x169451f829708ea 0x4ac454832102f6 0x234202ec55d0326)) (q (w 0xd2c4fd8b2b02fa 0x328468d8b97001e 0x17441940b38056 0x1bf40338bbd0166) (w 0x2f5471a855d0de2 0x225c46a802b008e 0x19cc46783b90596 0x2400d88cd004a))))) (q (q (q (q (w 0x11c50d8b2a8037 0x5f446888cd0056 0x941f38ca1003a 0xee400482cb0036) (w 0x14840908b748013 0x2426e86df061a 0x5c016814c8037 0x1b7c08a81a7009e)) (q (w 0x5a00ec6d509ba 0x366c4cc40259cba 0x121c4da80cc805b 0x11e2b2821f02c2) (w 0xaac0208133090d 0x97400d8a7d0a3a 0x2426e86df1816 0x139c5f9401b877e))) (q (q (w 0x47402389d305d2 0x69c28e85cb090e 0x137436f805113a2 0x2400d801d0daa) (w 0xa241cd401b877e 0x55c07482951106 0x2d5439486ff00fe 0x38426e80130cf2)) (q (w 0xa8a009c6df1f0a 0x2400d80130566 0x6e36882b68027 0x762048d7702ad) (w 0x33cc00a84fd1851 0x302c168801d0ce6 0x4cc00b81130036 0x1b8c7c28521034e)))) (q (q (q (w 0x4c00484dd0dbe 0x5c5d284c28027 0x29f40d381210266 0x2426e86df0026) (w 0x5601b80848027 0x5a009c0130055 0x8f4012401d8226 0x7ac2d9889900f6)) (q (w 0x16842ae80090476 0x5400440258026 0xefc01280130b1a 0x137408a8d42802b) (w 0x17cc1af40258daa 0x350c0e2846b0d5a 0x4a020c10f09fe 0xd402040479446))) (q (q (w 0x248201ac551021e 0x38c34b881b0cb2 0x6ec10d881d0ce6 0x88a020c6230012) (w 0x16bc1b48dc30946 0x39c0b98067048a 0x202441e83570702 0x226426282d90082)) (q (w 0x2426e86df006a 0x3c22b85a10aba 0x1034009859d0b2e 0x11c00a86230656) (w 0x3c00480250142 0x96009859d0b2e 0x9400a86230109 0x251a012c0130b1a))))))) (q (q (q (q (q (q (w 0x822020c1d70102 0xd4409404f80ce 0x1b7c3878c310376 0x165c007802509ba) (w 0x17600480130b3a 0x2bc0a2808f03f5 0x12fc21683fd0a36 0xf1c29a889900fa)) (q (w 0x3c2d0800900ba 0x11c009859d0b2e 0x4c2c68085008f 0xdc07188ea80bb) (w 0x1634004805d0c3e 0x4c2ce8597001e 0x88a009c015008e 0x1f8200aca151b26))) (q (q (w 0x50c023c0ff0216 0x158c3db809f0076 0x14a4007405d921a 0x17442180490146) (w 0x31c062808b1aae 0x201c03d828d1ade 0x16dc25084ad0946 0x3d4c009890d0a12)) (q (w 0x28400988db0b66 0x13bc34f80148093 0x1762b580a1122e 0x1fbc4eb808b140d) (w 0x3212042c9530286 0x275c29581591096 0x1ec03a83530fde 0xec02e80eb010a)))) (q (q (q (w 0x2842d58c2d013e 0x15ac2ae8f531702 0x15bc2db84ad0942 0x1762d980491746) (w 0xb8a042c39d0189 0x266428380d3069e 0x11041de8d7f0ebe 0x3d4c379832704c6)) (q (w 0x5c42b585610ade 0x50a047c8d50142 0xdb46bc83a5030e 0xa34063808b1236) (w 0x128425687fb00f6 0x12402e808f0b6a 0x1766b780848093 0x1fcc19383bd1331))) (q (q (w 0x16dc379826317ee 0x2e0446288930ad6 0x22ec2d980131196 0xe7c41240498092) (w 0x2fc00a40858026 0x562b0856b0de6 0x1240428f530142 0x2b9446d408f8b66)) (q (w 0x12404788150026 0x22ec1cf8812811f 0x11a024c049011e 0x254c023c0eb051e) (w 0xdb40d9815906a6 0x210c09b83270372 0x15744868509050a 0x2434023408f8026))))) (q (q (q (q (w 0xc9c0758a2e808f 0x16c0ba89530396 0x23fc421841b052a 0x23c05f836308fa) (w 0x23e00985ad088e 0x35bc02e84b9001d 0x22c6ab405d851a 0x11c03d8a070286)) (q (w 0x128425684a3100e 0x22e009808f0b5e 0xe0c1d887af07e5 0x27b400a80bf0846) (w 0x15bc0dc801586ee 0xc9c05085090b5a 0x1d94211408f93da 0x12b41b081b90382))) (q (q (w 0x5c4284808f0b5e 0xc9c04589ed0142 0x1ce2045c0491746 0x29b43a984f5035e) (w 0xc9c05080431b12 0xe42047cfc105ba 0xd4c03f89530306 0xdb40d9815902b6)) (q (w 0x15bc4188137011e 0x4c46585090aba 0x27e22388f080ff 0x4c04588cb00fe) (w 0x22e0f3817480ff 0x111c02d829519d2 0x28ec32d841d11a2 0x98c1de834b1332)))) (q (q (q (w 0x1bcc4a68a150fe6 0x225c46a85ad0ac2 0x24cc41989ed064e 0x1d8c29487808147) (w 0x1fec0e0807b00ba 0x28c2d784ad094e 0x1244f689331066 0x22ec44b88d502e2)) (q (w 0x176009807f11b6 0x201c1a5836d0749 0x6ec0df8e1b011e 0xc9c0098509104a) (w 0x284284801480ff 0x23c3288ba30b5a 0x1fc16e83270ade 0x27c284804900ba))) (q (q (w 0x56024805d00fe 0x236c024cae51029 0x56009805d002a 0x79c0c080330bcd) (w 0x57a019cce90cc6 0xe34023835309ca 0x7fc0c98363049e 0x141c18d808f0242)) (q (w 0x84c1af839106da 0x2d3c37084470b92 0x4c28488cb1ede 0x11e16e83270c1e) (w 0xde43348e290481 0x23a02ec56f0e3e 0x111c499894d16da 0x54284804700ff)))))) (q (q (q (q (q (w 0x111c5b64047810a 0x11a04fc08f010b 0xca023c50900fe 0x84c223803386be) (w 0x12446986e10b92 0x1724193805d1066 0x2d4c30b88d30dc2 0x183c02388db1176)) (q (w 0x175200ac013002a 0x34018404783aa 0x2eac284806701de 0x11412b400d8656) (w 0x73c23683c90472 0x3b9a018c94d04c6 0xc2024c00f0aba 0x2b6c0238fc11756))) (q (q (w 0x540508ba3001a 0x291c22e81a2801b 0xcac27a84ef1342 0x393423d87e28063) (w 0x1c7c1bc83650e82 0xcac56d82dd06ce 0xbbc0ec83c880bb 0x253413183f515ea)) (q (w 0x2b6c28483710062 0x2eac00988cb118a 0x29b418140318656 0x232c7e0805d0062) (w 0x2840098509001a 0x3600a8bab0656 0x13740818573002d 0x1acc20580168063)))) (q (q (q (w 0x140469b8ae90232 0x137408781370ae6 0x38c44e405d8dc2 0x4dc173407f81ba) (w 0x2be1aa819e8147 0x56453181850315 0x1b8409e40b3820e 0x51c0998352817f)) (q (w 0x78c0fd40c5829a 0x152400740c783d6 0xd5452140cd8aa2 0x2ba400740d3869e) (w 0x3861fd838a81ab 0xd4a071c0d9002d 0x4dc0a58cb90206 0x7bc0e1812881d3))) (q (q (w 0x3be36f84dd055e 0x7b409480311101 0xc626e86d101de 0x22a00dc1130035) (w 0x1674044408b8562 0x3d657288228113 0x3ab207dc4ad0b61 0x29c3c140fd864a)) (q (w 0x2a9c106820b0e82 0x19a417b80ed0b8a 0x11bc1348697065a 0x13fc0e581e508c6) (w 0x6408983d5048e 0x4a4309849706a6 0x23f410c823f0266 0xc40fc80ef055e))))) (q (q (q (q (w 0x22cc484844703d6 0x1b7c48282dd1192 0x208c07a891106ae 0x3bc0258ca68063) (w 0x23f2025c6df0da2 0xd5c018804b1656 0xc607a89111046 0x9240ba806d0431)) (q (w 0x12c0e582f68097 0x1b622382dd052a 0xd5c036891711f9 0x3f441180f703f2) (w 0x3d4488803111b2 0x2442018c8c91046 0x208c1df806d95ca 0x1fc00d80e281df))) (q (q (w 0x2caa03fc4dd0ae6 0x1fc47e80e386ae 0x3ab446c407f9046 0x3bc192807f01fb) (w 0xb32018c8230062 0xe6431c839b1e86 0x386a03fcaa5088e 0xd5c03f80ef82a2)) (q (w 0xc1418a88d91046 0xefc03f41078062 0x1de45748e6c80ff 0x1fa08ac58f026e) (w 0xd5c46c810701de 0xc64118031062a 0x100a03fc0f51221 0x7e410c800b180a)))) (q (q (q (w 0x204127807f0756 0x3be01881d7088e 0xd5c32d83670781 0x23f44208e170c2a) (w 0x208c27580511a16 0x3f416e8031081a 0x208c077807f064a 0x1dc0fa40ef920a)) (q (w 0x3d631a82df1686 0x25cc60e86891835 0x71c370813715d2 0x1b0c60e8f8a820f) (w 0x47611b888d18e2 0x3bc31683fb00fe 0xd7c74840318062 0x1fe512828704f2))) (q (q (w 0x52c0a380ff06a5 0x4a41a989f481df 0x4a601880ef0266 0x186c61583b11dc5) (w 0x3af20abc4ad0b5e 0x32e442041619716 0xb6a0b2c10f1266 0x1d8c0ab81c11446)) (q (w 0xdb41b8877b0f06 0x4dc7848e031c9a 0x5c448488b30326 0xc9416e816511b2) (w 0x23240188129120a 0x6842d84157809a 0x12b40de8e4d14b2 0x594244880482cb)))))))) (q (q (q (q (q (w 0x24440b78841064a 0x2414018812902ae 0xc20abc8f31192 0x3d447e41658322) (w 0x3fc2438edf0276 0x210409b8e3101d6 0x4a448888f31266 0x8c209dc1570062)) (q (w 0x1d0c47e81d50c2a 0x321435986c51716 0x26c402d815916ee 0x4ec4f2868d028a) (w 0x210409b83a31c62 0xc9447989111266 0x55c0948031040e 0x221c4cd413b920a))) (q (q (w 0x57c2128c33152e 0x1a340a289b109ca 0x216c718889d02ca 0x4ec36f840d0112) (w 0xc9417681570062 0x1cf2044c9050252 0x222093c1270246 0xbd2044c031066a)) (q (w 0x19642f381cb14da 0x1bcc16e82ad0e0a 0x4dc0b0413b8c4a 0x115c61585ae82af) (w 0xddc1b8878302ae 0x23f406e813b06da 0x22cc28484ad02d2 0x23cc46480891212)))) (q (q (q (w 0x3c2446c80310326 0x312209dc12905ba 0x257405f80911b32 0x22740ab84e30926) (w 0x34dc5d640bf9716 0x1b8457484dd00ba 0x36641af801e80bb 0x24c03482c90186)) (q (w 0x2fc62a8d6f098a 0x4dc24f82d919aa 0x7c09d8804803f 0x5bc488832500ba) (w 0x4dc09480890062 0xd427e889c803f 0x1374370867319e6 0x210401880891ba2))) (q (q (w 0x4fa01ac8f3003e 0x23f202ecca10ce6 0x1743078625008e 0x236404489331222) (w 0x4a400f8841006a 0xc419a88c911e6 0x19d42598c50803f 0x2102018c62d0886)) (q (w 0x7c04481071ba2 0xfec08e403591e6 0x12c44d8405d8c5a 0x17401a8ddf10ca) (w 0x7c0e383fb0c5a 0x424119401f8112 0x1cc00f40358406 0x179c5918ea8803f))))) (q (q (q (q (w 0x9e433181e702ea 0xfdc217405d84ba 0x2266ec8ebc80d3 0x131c028834906a1) (w 0x53408987b08127 0xc9452c40bf8296 0x268c39040c3920a 0x276c0ba4107888e)) (q (w 0x111c159867302fa 0x42403889048213 0x1ec07d88048213 0x23240dd806d0212) (w 0x239c08388410ad2 0x8ec390406d803e 0x2362036c06d1046 0x159c48f80fb817e))) (q (q (w 0x2442084c9a31222 0x247c46c409d813a 0x15a404e82bb0227 0x1b404081091082) (w 0x27600f88e7088e 0x19cc541827f0d25 0x13ec2a1411d888e 0x15c0b381490392)) (q (w 0x1c9c10c801100a6 0x9fc14086930726 0x4740b581fd04be 0x10444e81b10dfa) (w 0x5d4127801f00a2 0x75c22383470102 0x274089823b03f2 0x20408488410ad2)))) (q (q (q (w 0x7c473844700da 0x1064a889108023 0x2a3446c8e751045 0x239c48880410ace) (w 0x14446c4053803e 0xbe4488405791fa 0xbea036c55d0ace 0x246c1bb83710222)) (q (w 0x1b4061409d85ba 0x272061c01f11ce 0x232448883251262 0x201204ec01f11ce) (w 0x2f2c16c8823151a 0x30c04e81099346 0x30e5638910813b 0x7c473809d1082))) (q (q (w 0x239c2b480708223 0x33fc4114113803e 0x44c4828ca111ae 0x239c04e88410222) (w 0x7c038409d803e 0x7c06188e680e3 0x3ab454480568187 0x268c41183250572)) (w 0x1b4482809d1796 0x159c48885691082 0x2bc01f11ce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(2,48854727042712331440351341125077999620),(3,262469584605138265085242023954),(4,17114497145),(6,532378297340395715772730220597),(7,14631420108),(8,74957828471566851885039638),(9,17114521721),(10,64987585124560023427915816),(11,9798992004),(13,125908511531141),(14,117107988775046),(15,14429388853),(17,20937795367647073880737539564966871078),(18,140202161938505),(19,139649050722388),(21,52),(22,17614096554156082120637056937844162606),(23,66498447197157976588894352),(24,9076838532341147705542),(25,4706086068665628172455698777743400),(26,38387232159433358982848520),(27,8486511197329034125408),(28,15033172055),(31,126457260597391),(32,76775939671074799969017878),(33,544969643530821639),(35,3837377677628094717993),(36,62267206837506826906550367),(37,8560325174884228694056),(38,1116979577530286177),(39,2454434036766052348515796566482975),(40,15369674953),(41,628948498892352994055607730193),(42,17114513494),(43,74957828471586093338533910),(44,1144001177240453148),(46,628943666141044542923605385256),(47,1148544913941979177),(51,30789882716201),(52,70126220870273081382830216),(53,1044945627757289607),(56,74960780054225079094386710),(57,249),(58,9195003944),(60,1026924629963341877),(61,9731907624),(63,10671595560),(64,13490004008),(65,7379346223155702169641),(66,4228358184),(67,14362329174),(68,5030594721826276589204261368414328),(69,8449514106052710301736),(70,8560325168284608544808),(71,4464499422139070717982),(73,1044958822971121865),(74,463922444504735785),(75,8302039254093500825732),(76,66527902998575),(77,572013781081989151),(78,74960780054221777807941654),(79,36573179266162717565976606),(80,67),(81,8265109706363475066920),(82,28412966872730374338822148),(83,468429893160837165),(84,134155519828125),(85,571978776595704792991652028456),(87,252230719211118612),(89,66498779107938667360051345),(90,69517699212831709536362537),(91,9371846795141497995361),(92,572014332582895624),(93,67299590962999948704284397254835011650),(94,15034138720),(95,1117009816247664760),(96,123703179010133),(97,1144050652847448095),(98,14429618216),(99,118211795394600),(101,140204242993311),(102,121510330744989),(103,1013427578130604118),(105,1783483730649063470),(106,9076766471448373223574),(107,17614218290706688381977924330357768212),(108,8523427206779434082451),(109,2150175600420029868130521273597983),(110,127008962699471),(111,110512059777064),(112,8560329705424642711685),(113,55528894308381),(114,9372063005857702142037),(115,7248191517),(116,118211795476520),(119,10537320488),(122,76775276079239887086592041),(125,1116980127890079828),(126,9150539889655396343837),(128,1148544363044741160),(130,14647097636781151133702),(131,1116980126815846440),(132,9408956457718687473758),(134,8523364146483743998084),(138,9076811512392986124444),(139,76775940166527386445865045),(140,981901830580838533),(141,1004420928095117408),(143,7822122130718134927413),(147,1787965338030366724),(151,959353041151770654),(152,87421309059112),(154,10671546500),(158,74357461301979076927676551),(160,314467902622544037393637670943),(167,36874525164759746403885085),(168,15099961385),(170,5571511255235857678386),(177,1040453574143393942),(182,743160464674299933),(186,1044931881580167208),(189,423386197487042591),(190,1148544913942167752),(191,144297005627724252970433845712173331169284),(198,1067476821175042249),(202,3099219652964123844614),(205,20106723629182059750515935955864813576),(210,66196547653035009932132484),(213,3837377673229712662569),(214,140202833780776),(215,66525084426245),(227,127008023060627),(235,15638011944),(237,38085074311363110877102110),(238,463918595274096659),(239,973052911102129729205029929000),(241,14295277608),(244,10067435560),(245,14429511720),(246,1040457422299242536),(248,112710479126664),(251,15101239501),(260,2454434036766052348514146695061535),(263,140200350531743),(264,4021840609816753848364),(265,1108012517094187048),(267,67705675749659896844124213),(270,4464503908145639530527),(271,959379983817744517),(275,8523726910),(284,32038784961277988551409668),(285,17114046504),(290,2454434036765978471467509180866589),(291,792724804889280552),(292,1044931881714614312),(293,1004359347591520297),(294,69825901289551),(295,1044931881714384936),(296,314473344080171035315707248684),(299,66524010561558),(301,1806001728584532012),(304,105014568091701),(305,69827108970541),(306,38387305941925298331689004),(307,2454434031626383472586407809286162),(308,12483674284),(310,8301994195558983770256),(311,38085074491530738223456297),(312,32038489759326863750217732),(316,11879686184),(317,1108009218089869462),(318,123709353992325),(325,32439351549972),(326,11879456808),(328,67623723638829),(330,15638241320),(332,30789681405967),(333,963887428245569589),(335,1044945627757707304),(338,128108608659496),(339,3837174996401664630820),(345,15638257704),(346,128108608430120),(349,14295474312),(350,3837359656632313847816),(351,3910970979345934680080),(352,604184865318429929678664278057),(353,17114603727),(354,53332152991775),(359,96768567246901),(362,42207532678107937508605282399768707209),(363,66526158168093),(365,69521425950593788385943702),(368,549493036447866899),(371,1008892638260887592),(384,4464548962833879334941),(385,544982288988282900),(387,140202833780942),(388,140203236532264),(389,123709689602254),(391,15101313237),(392,8523472967),(393,123709488275615),(394,15101255893),(395,2576128482901691196567571035996166),(400,391845606932783135),(401,1013432526000717983),(408,968387732828618887),(409,3837359663229853835334),(410,15101255837),(411,9371986444667728461864),(413,8080633274370178130068),(416,1040457422299570216),(417,91817341526038),(418,140202833862869),(419,1148545462221480112),(420,140202833780937),(425,9799016488),(430,1044931881580240936),(433,53331616145439),(435,252229069675159559),(437,851282595698409525),(441,4685950429614746124319),(455,1040451924875878495),(464,14647138180724011745284),(465,118211393167519),(467,12751970344),(468,574473397053927716613052989572),(470,15101141032),(474,1040457422434017320),(477,1416245700833052628831042351110314079472173100),(478,572024226643877935),(482,11953940565911115702276),(484,32039670404996275724402692),(485,5829873735567090819102),(489,1031444175731146949),(492,2454434036764687140827306878279686),(493,20106723587091795888165155178432053252),(494,1026937276964839556),(497,17281424417359162290622143051237212164),(500,164714279970264383725115711373566401462277),(508,572010484829069329),(515,9408879935014238273736),(522,314470019349641102605624557612),(544,15053020595190753755202),(547,1450024),(559,1044961021390094500),(583,144297005627753963531376748892962360279044),(585,105016045330589),(590,131401304367238),(596,1010191111911868859714204352529),(613,14429708424),(621,14757823148216879308818),(632,3726625148993387438100),(636,1144031413340717084),(643,66524614664214),(646,572014332448677958),(652,69218862368651436592898098),(655,122060220711062),(662,544983389170999303),(666,117111747322013),(668,628947897159989211547749826710),(685,1008924524165496928),(697,127008023134343),(708,123709756711071),(721,9408956492908697215096),(758,2576128482901506729126833940480006),(760,4685945929314257789010),(763,436896997912944672),(766,468430990793498671),(767,1144019321397559454),(768,2576128493783278118354723858382920),(771,15101288649),(802,64685353471478738324987954),(809,1148553159809163421),(815,1639370194458083372),(823,1648378493358686254),(824,53332018831392),(827,38387859267675868310634516),(830,1148544913673674942),(836,116011966808201),(837,30789882527764),(838,118210990080135),(840,8486403079601895841820),(845,53331481567249),(884,1040449725718405255),(910,13503588686185123004494),(912,139654620708924),(914,5839167556),(922,1751936540138848260),(926,1787965337157812228),(927,1751958533056086060),(929,1099004218328064201),(930,1842008532686258180),(934,51683154108442),(936,3252501),(942,3318043),(946,3318049),(952,2150187976797812961937824321626118),(953,3252519),(957,1769972931565568044),(959,1540255),(961,1819512527466643500),(962,1842030525603495980),(973,2576140869556192473976843096408108),(976,3252549),(977,2576165633193382517393647515222069),(979,4685941425712079978543),(984,1116980128896811128),(986,14647120165776485146642),(988,218259904036963),(996,1556541),(998,122408425186410818081144864),(1017,483381),(1020,544982288988340277),(1032,17046528094),(1040,3837174991453258162181),(1043,544985588530061384),(1045,20106723626700437163608025727269748740),(1055,3837174995301750185989),(1063,1144037465621373086),(1074,127008694149255),(1086,1026930674324283433),(1090,1040449725382860933),(1093,9371959417022582866041),(1095,8301998720048258031644),(1096,68010121097625910757654649),(1098,17613609731753707957505723451719188486),(1104,8560320698224716275806),(1107,103915594154037),(1108,544983387828822047),(1111,572023678968438815),(1115,8486515701484524347494),(1131,17114202269),(1138,38387490409355038364647468),(1149,69825498636335),(1157,8523595835),(1165,8523595838),(1166,8523595807),(1168,486445941139087401),(1171,13503588675189469765710),(1177,8523620383),(1179,262474724126444745483950039069),(1185,391847256200224799),(1186,5839167508),(1188,9372008966515297222862),(1190,1040444),(1198,12819202207),(1199,311992928684890623010150793238),(1201,51682885673030),(1203,1148505326489878670),(1209,1040449725517078678),(1210,1108009217821393055),(1219,9371981942711529709673),(1223,15101296841),(1228,262470492037476332793191841836),(1233,17114202271),(1238,1044947826982305928),(1240,1116972980930379896),(1246,123709488152735),(1250,990889235472162964),(1259,118207634505758),(1260,83021986971678),(1262,1040449725516660871),(1266,110510986133649),(1274,10537205893),(1275,53332421566496),(1277,140203236368585),(1281,32989107363876),(1286,34088618991654),(1290,1040492),(1291,46734747541533),(1293,12752126013),(1299,66498779337650835523969156),(1308,70126110207819738898407560),(1309,8187912261),(1311,53332421566486),(1313,1783483730447679532),(1314,468430989853859887),(1318,1148538315798208669),(1320,57181517570055),(1323,954848892909838389),(1324,463901551501844502),(1334,25995041347461024659521557),(1336,846773490727403542),(1338,1114135),(1340,999886538451083406),(1341,53332622434333),(1344,10067542025),(1345,9408884439714316550316),(1352,1098996520874180756),(1353,47834460495901),(1357,15101313231),(1368,1040455223410835663),(1379,8523538463),(1383,123709018448029),(1389,69822545518633),(1390,51682885672991),(1391,32439351549988),(1394,8523259933),(1396,1108005919286091926),(1402,32039670441028920833007637),(1403,1035937873579024425),(1413,9408911461309530554439),(1426,11812569247),(1429,55529364168745),(1432,9150539889657476718621),(1439,9408947485157673500831),(1445,74357424376962982666748052),(1451,382851053202612229),(1452,1035953266741813289),(1463,954849990944653375),(1465,77078171598925696362324088),(1470,123314344760838651036319788),(1471,544994385696727110),(1479,69825498636350),(1480,391843957262589959),(1483,140200350449823),(1485,7932996253789706584092),(1486,876604),(1487,38085074311364760144543774),(1493,544982287713116165),(1498,1040453574143418569),(1499,1026879545892315177),(1502,67076719624269),(1509,1302685),(1514,140203236507838),(1515,1071983720276877513),(1518,572024229395554336),(1521,5167947836),(1523,1040449725718405270),(1528,1022374296796299300),(1531,5704917069),(1536,9408947490108965724326),(1537,981902380337037398),(1549,1040449725382860936),(1552,463926290714894377),(1557,122408425186410819356295234),(1561,1523889),(1569,56631627259945),(1572,8080520668436440973452),(1573,70126110207819738898301060),(1578,1040453574142902404),(1579,8523726942),(1601,123708951306399),(1602,67102983763327300746215558),(1609,2066274051777483743252),(1614,13490184327),(1616,17114652849),(1622,53332153114655),(1628,14429708436),(1629,30225949719762040749342724),(1643,1108003720128938134),(1646,55531176370249),(1649,15101313225),(1652,103365905580191),(1667,463901551300517910),(1670,6308945939),(1677,17114456223),(1681,127007486189734),(1685,4058752127208774099017),(1688,1008892638194090080),(1691,1108003719927685270),(1696,495453140528185385),(1697,1098995421161300116),(1702,123709353959581),(1703,66524010487828),(1707,1144032512986611838),(1736,8187715613),(1737,8187715629),(1738,436900846270406673),(1741,30789882757165),(1743,9039760383413524357277),(1744,1765472083670319150),(1749,47832514215955),(1756,67075914219597),(1757,69826371133527),(1767,1144031963700273247),(1779,2576128491667288936085707345477676),(1780,9371954918371362455710),(1794,3726494533608876089364),(1795,1067474069576982676),(1799,1144032512785285246),(1809,120960574890117),(1810,1022421581635739802),(1816,110511455912069),(1827,9150598493085333971064),(1830,56629010014249),(1837,554003234286264358),(1839,127008694263967),(1848,14295416979),(1850,14295474326),(1860,262463237744544753136515039236),(1870,1787976885251268612),(1878,46733002711069),(1881,11812511903),(1887,9408956494009484279928),(1899,1116979577060253719),(1900,9150296695278068752469),(1901,9371648620261259255829),(1903,55528894308372),(1904,3837359658831538847752),(1905,3837359656632179826705),(1907,8191340761509711290518),(1913,51682885648391),(1918,9371657627461319581781),(1922,128108607766600),(1923,436900846203306001),(1925,73753035317191153860919429),(1937,423386197487140871),(1947,3800452665381654700063),(1951,572004985190391839),(1953,139650795937950),(1961,53331481927712),(1966,1035945022283628572),(1969,9371657643955940237345),(1970,3099219652963989602310),(1975,9371981927318366920809),(1979,119860794826885),(1987,544994385696464934),(1991,1639370194458026028),(1994,9113547359708362563741),(2014,572013783632502857),(2016,5704687635),(2029,123709756727509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xe1c4fd85a317a9 0x20143d8805280db 0x10407d807d00ee 0x274084801f11ce) (w 0x3cdc473404180ae 0x208a029c325003e 0x1a4c46b865901ce 0x103478286731942)) (q (w 0x1f4029890480fb 0x27402088410186 0x39c44d8404180ae 0x2fc64e80770f62) (w 0x46020801080a7 0x210400f812b11cd 0x6ca020c011020e 0x328419f89050496))) (q (q (w 0x268c1c3877f1866 0x48409588410e42 0x4400f88e71192 0x327405640418082) (w 0x30cc163833f12ce 0x268c68d877f05b2 0x48402087211dae 0x4600f88e70022)) (q (w 0x1d941fc81c10b65 0x242448d83770f06 0xd5448885671192 0x445638357069e) (w 0x10600f88e71222 0xe1c1078f950ca5 0x15e2ae85691082 0x2e5c65080951209)))) (q (q (q (w 0x24146508a7080fb 0x1f4420812b00e2 0x8ec19282dd00ae 0x232402083571046) (w 0x441a5801f11ce 0x3bcc08289448083 0x22cc02988d909a2 0x23ec52185670082)) (q (w 0xd5400f88e71222 0x134008834f1212 0x3344e2404d9222 0x381a029cb971a36) (w 0x2a0c3498347019a 0x241478286731942 0x14408788fd1886 0x23f2038c23b081a))) (q (q (w 0x2cfc13785a30e86 0x56c6cf8e25120a 0x1b416882c71f2a 0x24245cb820f070e) (w 0x8ec387801f11ce 0x15c03888d91db2 0x1041ab8823009a 0x7c47380110696)) (q (w 0x76081801c8023 0x740a34041829a 0x78c3d8804d83d2 0x1ac451385c080af) (w 0x78c08780a9029a 0x392036c8f30a9a 0x15c59840718476 0x208c00f88e71e86))))) (q (q (q (q (w 0xe6c1cc833d06d6 0x337447e4057888e 0x6b402588d9052a 0xdac14080570612) (w 0x232400f88e7114e 0xe6c1cc833d075a 0x12e00888f3088e 0x1b403f807111b1)) (q (w 0x23cc00f88e70096 0x117c1d4404b8022 0x391c79f884080af 0x7c47381f7061e) (w 0x44479804b02a2 0x7dc75f830e80db 0x1b4488801111e6 0x208c5e580e480db))) (q (q (w 0x236400888f31526 0x1c600f88e700da 0x16541c38d1b0111 0x13c4078827080fb) (w 0x24140be88fd03aa 0x23245ab89091a0e 0x44479815105ba 0x239c03688d909a2)) (q (w 0x1fe038804b003e 0x484095807d1081 0x2364549882300fe 0x23cc00f88e700da) (w 0x3f200fc0710022 0x23cc02581510692 0x208c038801f0022 0x263c5b98ce28097)))) (q (q (q (w 0x23cc00f80710096 0x23da008c0730022 0x4c4077401f80a2 0x3a036c0eb0097) (w 0x7dc2c483231536 0x232c02888fe80e3 0xbcc7b28a0280e7 0x3446d407d85ba)) (q (w 0x34474407f8022 0x4400488db11ea 0x241c00988e08113 0x4400688d2812b) (w 0x19bc2b08414813b 0x1bcc7a98bdd0e3a 0x136c21e8926815b 0x36ec47740bf8f6a))) (q (q (w 0x4c42140c38c96 0x4c47a40e5906a 0xecc05d40f191ba 0x1bcc15e841d0622) (w 0x34405f40bb895a 0x290c12d87b90d52 0x13ac1a08269065a 0xc74021819481f7)) (q (w 0xc9c16e837115be 0x98c00840fd8022 0xc9c12884148207 0x3ef41f2850d049a) (w 0x366a082c0110c2e 0x41e00882dd064e 0x4262538be30825 0x2b40e080650175)))))) (q (q (q (q (q (w 0x1dec3c187630fba 0x2b940508adb1266 0x188c19581d515be 0x17c33e40bb8022) (w 0x4c46f405f880e 0x3445d411191fe 0xdc46741138022 0x80c72d8718806f)) (q (w 0x4c465411d8cda 0x4c40b4129917a 0x2446d4131904a 0x4fe1488d928277) (w 0x1d340e084a50f35 0x30ac2d985af18ae 0x1cfc3b087830142 0x5461d680bc828f))) (q (q (w 0xd0422380a9059d 0x55e06780a98da2 0x111c1cc85ff0735 0x15f46d041599cbe) (w 0x5620adc22703be 0x4400985c90426 0x39d440c415f8dc2 0x7b407d855b1a9e)) (q (w 0xb7437085c90426 0x1bcc1de81df0fba 0x23bc07882630b9a 0x5a07dc011064e) (w 0x4cc09c835313ea 0x1e419b416181de 0x1e622381e30736 0x2f44708055019e)))) (q (q (q (w 0x229c1cd40558022 0x4c19a844702b2 0x20720acc0550022 0x56404a833515ca) (w 0x3c204ac0550022 0x85a0acc01115ca 0x206400882e70146 0x25400880f102b2)) (q (w 0x78c707405580aa 0x4dc10b4095818e 0x55c00840a38022 0x2472063c05511c2) (w 0x40c37983bd02b6 0x1741b5415786f2 0xe641cd8315067a 0xa5419a8447075a))) (q (q (w 0x44063801300aa 0x17602a80c702be 0x20dc75680331031 0x111c07d8157119e) (w 0x23bc07885cd0426 0xc9c1da85c9054a 0x15405e88ed0dc2 0xe2019c05d0022)) (q (w 0x156019870f00f2 0x3acc1cc82610491 0xacc56384471066 0xe4060832700aa) (w 0x1e202ac0110066 0x44060813b0612 0x156019803900aa 0x17601980390152))))) (q (q (q (q (w 0x2c9402b807502e9 0x20cc1d684471d66 0x17400488db158e 0xe40608055054a) (w 0x241a02ac0110066 0x4d441d8ac7035a 0x15445b81e3009a 0x4401985090072)) (q (w 0xa7c1e7810c8073 0xad404083fb0dd2 0xbc40ca82f280ab 0x17626e816280af) (w 0xacc223835d016d 0x280c0e58087004a 0xe4193817106ae 0x9600881290bde))) (q (q (w 0x21a03cc161010d 0x1e4098802500aa 0x4841a140258022 0x1ec1468143048e) (w 0x1dcc00240558022 0x4b402b40058ea2 0x1ee16e8011064e 0xbc40108f230149)) (q (w 0x4419382dd05e6 0x15a43f9837c8153 0x141c12b82970152 0x84002879300f6) (w 0xb7419382f105e6 0x1601c80110602 0x18625680610839 0x4ac4a1877104ad)))) (q (q (q (w 0xe6a063c011064e 0x3c8c06340fb888e 0xe416e83270ad2 0xd2c07d40c78022) (w 0x17bc2758025000a 0x31c53a895e804b 0x31e00882dd064e 0xd3c06382bb103d)) (q (w 0xe4180800506aa 0x16040801109d6 0xc0448d80850151 0x102042c0110ace) (w 0x13ac0424041993a 0x2a62f78039004a 0x1d60548075025d 0x4403a80ab049d))) (q (q (w 0x1d622382b309d6 0x1d440b80e91011 0x942f780391266 0x943798d910152) (w 0x20940368842804b 0x23a45498cad128a 0xe4008800911b6 0x258a036c0250bde)) (q (w 0x36ec042890b11ca 0xef413180390ace 0x1d600883270de6 0x3bc025810b13b1) (w 0x24cc03a8645106a 0xe400882dd064e 0x12e03680250bde 0xad41fd8a390299))))))) (q (q (q (q (q (q (w 0x12c00a83b50102 0x4401285ef0072 0x4dc1d180d4804b 0x2642fe82a08097) (w 0xc9c1058299148a 0x2072036c01105ba 0x4448383010476 0x77403e4099804a)) (q (w 0x185c528832700f6 0x8ec404407d8022 0x4418087c9070e 0x15403088068153) (w 0x3a7401384f9035e 0x34c162895f0152 0x2dfc036810700fa 0xc9c050861707ca))) (q (q (w 0xc04275809905ba 0x8ec409406d8022 0x44180806d1196 0x846cd882a80db) (w 0x2e74501832d0192 0x9e41a5836b06a6 0xe9c1cc8395029a 0x141c345836d01d6)) (q (w 0x4416e83270142 0x1b401c804d0242 0x2ef44cc4021810e 0xdbc1f580a70d3e) (w 0xb141ba8513147e 0x17142b4812b1152 0x206c404881f0c22 0x1b600880a10602)))) (q (q (q (w 0x1403681510041 0x20402880410576 0x412002c0870042 0x2b1c41e8831020e) (w 0x78c02681350142 0x1427580850072 0x13ac04281508043 0x132010c021000a)) (q (w 0x8400281e302aa 0x1616e8011064e 0x1d2010c11711b5 0x21426880010be2) (w 0x22ea020c0110ace 0x30413188d5020a 0x840208039017a 0x1408080a10dc6))) (q (q (w 0x3bf2010c011004a 0x111c1a5808b19d2 0x405e89870ff2 0x1408088db1116) (w 0x2042068011004a 0x10603a80398042 0x21426885f10001 0xe402085670022)) (q (w 0x1c22010c02102a2 0x33c05e8373013e 0x1bcc47188cd0142 0x14080802111d2) (w 0x37a002c011004a 0xc9c1bc8a0d03fe 0x2022010c0810022 0x1404084cb02c2))))) (q (q (q (q (w 0x1060b080048073 0xe400a80e91012 0x140088ae51266 0x6bc22c848e8073) (w 0x16dc2b684f50d46 0x236c53d80f7142e 0xc9c486890705ba 0x142409880250026)) (q (w 0x232026c011000a 0x13ac0f5802703ae 0x132c7b180e5009a 0xe428480810082) (w 0x4401280050026 0x7402a80b6809b 0x13ac0f58079004e 0x4c284804d002a))) (q (q (w 0x5601c8011000a 0x236c0208ead0261 0x261c7b78051004f 0x14240128039002a) (w 0x4419380050026 0x132c1d68836802b 0x8600280810042 0x1ed451d80f909e9)) (q (w 0xd3c0698141024e 0x17d409186a90e12 0x283418e85750c96 0x2841bc891d044e) (w 0xc9c16e87a70a12 0x4400281030de6 0xa453c811e8073 0x4dc2c7814b007e)))) (q (q (q (w 0x20644de8cb901d2 0x10400280251012 0x353c07580c48053 0xe400280110052) (w 0x1428480330042 0x5d40b680368043 0x183c0128081075a 0xeb440c8011088e)) (q (w 0xc5445d40298082 0x9445f869105ae 0xcc01086170082 0xa400285090022) (w 0x25401340218042 0x142419380150042 0x1600880050026 0x388c216848d1bd1))) (q (q (w 0x561fd8bb5079e 0x17b437d834d029d 0xd9c18e83d90246 0xcac05082dd06f2) (w 0x2bda010c011000a 0x187c26e89dd003e 0x4e400280110c32 0x1dc0e38016804b)) (q (w 0x9c070810c804f 0x196414185e48053 0xd2c50a818f005e 0xcac05080af112a) (w 0x1a340758011000a 0x18d403588110076 0x15740098005023a 0x441fe81390a3e)))))) (q (q (q (q (q (w 0xce52b8148805f 0x14240728d95100d 0x24cc41d40378026 0x213c0198037005e) (w 0x128403580510aba 0x14e435b86ab1bd2 0x10cc24685a70a7a 0x44009806f0c6a)) (q (w 0xbe1fe81390a3e 0x3c4476809b106d 0xbc019c0050022 0x286c44a402f8a12) (w 0x1a3c48d80af06da 0x43c62583dd085a 0x2c050868d01d6 0x2044427806f0076))) (q (q (w 0xff409c851f0aba 0x4400980050656 0x24cc41c4039805e 0xbc28480331842) (w 0xfe00880050656 0x142401f8c210221 0xbc00880050656 0x2b6c01c881c805f)) (q (w 0xbc41d89070042 0x4e428f855d1022 0x44009800507fa 0x16bc5fb8146805f) (w 0x1d6c6a081530e2e 0xc5c12d8833008a 0x8c41b88379039a 0x29641038e4d1f0e)))) (q (q (q (w 0x1419580350142 0x3fc54040358022 0x38c400b80c9006a 0xcac0b88a590242) (w 0xd60288011000a 0x285c07b8c9302fd 0xde441988091756 0x2841038e4d1f0e)) (q (w 0xd400880050656 0x20e201ac50900a2 0xcac7268c2106f2 0xd401cc011000a) (w 0x243402780e4806b 0xcac0098509006a 0x241a01ac011000a 0xbc01a883b1266))) (q (q (w 0x4400985090066 0xcc45eb83dc805f 0x315429c884f0932 0x1b8400581390dd2) (w 0x7545f8400b87f6 0xde40ff88390c12 0xf44090850704ae 0xc42188539075e)) (q (w 0xfec37080050c5a 0x9c0e38017002a 0xbc00880130016 0x3ddc1c78036802b) (w 0x23d460d84a10992 0x2c0138017002a 0x44009802f038e 0x15746c88058802b))))) (q (q (q (q (w 0x44009833519c6 0x241a017c6f3002a 0xbc48680e5009e 0x1419580130a12) (w 0x221404b402f8022 0x131c0e38ce310ca 0x234a00ac015005e 0x241c00f8379016a)) (q (w 0x186430f80131076 0x7e0088005002a 0x20e40de856f0b69 0xf44400811111d6) (w 0x221421884a10992 0xfec0058017004e 0x4c284801f038e 0x1400a861f0c1e))) (q (q (w 0x2194014400b8022 0x131c2c5818d1292 0x54307800b19c6 0x692005c0110026) (w 0x87c087800f13ca 0x308440d40158a6a 0x14400a8ae5103a 0x4dc00880050656)) (q (w 0x132a00fc00b0746 0x3c2c28f82c10842 0x3c35586b70b32 0x1407a86350096) (w 0xe8c09b80110026 0x381446840278016 0x44002832b0cee 0x32e4005402985ba)))) (q (q (q (w 0x7c081802901d6 0x44200fc027081a 0x7c4838c21004e 0x4c002832b0a12) (w 0x13bc468401f8022 0x133c5f380051dbe 0x26b4313814501d6 0x71c09b89730d12)) (q (w 0x2c370804b07f6 0x3ab440e400b803e 0x44002832b11a6 0x345b78e4c803f) (w 0x2c0028011013a 0xebc7708210804f 0x5145488a1500b6 0x308401c81210da2))) (q (q (w 0x20ec08787f314b2 0x2b9449988091062 0xcac56d80670016 0xca014c011000a) (w 0xa62848029062a 0x39341bc83cb1065 0x9c0198335003e 0x44002832b0a12)) (q (w 0x115c10840278052 0x16640078029942a 0xdb41b882db0b3e 0x19c0058e4d1842) (w 0x1456d80110656 0x3b8c0e0402f826e 0x1f7454880ad075e 0x1e0c3bd86ab0eca)))))))) (q (q (q (q (q (q (q (w 0x24047ae87f31696 0x284572802f1186 0x4419580670016 0x4dc0c9800515b6) (w 0x84450a403189ba 0xb6c014811a8067 0x3934610836d06e2 0x4419580670016)) (q (w 0xa609b800515b6 0xc4c47640358062 0x272018c031006a 0x7a017c00b005e) (w 0xbc01488ed066a 0x13e200fc0270062 0x1b4428c8a9106ae 0x167c2cc808907a6))) (q (q (w 0x1419582db0b1e 0x2c00880130a12 0x394090836d0222 0x82452c8e4d1842) (w 0x19c00f890d120e 0x1419580130a12 0x51200fc2dd0022 0x1b8469b805d05aa)) (q (w 0x9e26e8573003a 0x20e2014c2451011 0x9c4eb801b0176 0x14499883d1062) (w 0x17bc00580110026 0xd8c4cc402f8b56 0x344381865b0a5e 0x3b7c490819d032e)))) (q (q (q (w 0x3a2408880db1656 0x6400d837506de 0x4846ab850704ae 0x243446580e5004e) (w 0x2c28480a1005e 0x4c03385ab003e 0x6600880050656 0x33400b80b30105)) (q (w 0x2ec5cd40278232 0xbe0028ae51036 0xbc09880e30221 0x350c40886d1004e) (w 0x335c0a2800f0aba 0x4dc5748d3700ba 0x2c28480670032 0x44002832b0026))) (q (q (w 0x15cc00e86e10bde 0xc2a00cc01f09ba 0x247441b802f84f6 0x1b8469b805d0aba) (w 0xc600c84dd003e 0xd613e8fdb001d 0x4cc05180171562 0x7c26e85730062)) (q (w 0x1b8401740318032 0x355a017c4dd1562 0x3c4558802f006a 0x4400985090062) (w 0xbe00c84dd003e 0x206436880e311d5 0x51400780271a86 0x4dc57489751a6e))))) (q (q (q (q (w 0x15cc00e8019005e 0x1b84002800b09ba 0x28ec1e24019803e 0x2fc0e080031dc6) (w 0x1d943ee86a9015a 0x1dec12d87a10f72 0x1fcc05d8a430f06 0x7c2f785090142)) (q (w 0x24cc56d811305ba 0x1bcc033800d11aa 0x2c00c807f15ca 0x44002832b0026) (w 0x361b383c88007 0x23bc41b8adb1756 0x19c16e88f5119e 0x7600880050656))) (q (q (w 0x20cc01083351029 0x4400988db11aa 0x202456d800c8043 0x2eac19a8131103e) (w 0xb7428480211d5a 0x74002832b00ce 0x4400980190006 0x233c19a8114801b)) (q (w 0x29b424180d6803b 0xcac050891b044e 0x1ffa010c011000a 0x9e02d806503e2) (w 0x9c05c804716f9 0x115c01083710f0a 0x23bc03385090142 0x3ab440c800b117e)))) (q (q (q (w 0xcac00988f515b6 0x3122009c011000a 0x124c6988c850122 0x574773813d12ba) (w 0x4dc370800f09c6 0x11c47540218236 0x2064009802101ba 0x3ab40c9800b117e)) (q (w 0x64001800d003a 0x14195801f0dc2 0x3400f8e5f0022 0xb0406c83d28007) (w 0x9400d86d1002e 0x21f406e85c90c1e 0x14008800315ee 0x1245de400d8016))) (q (q (w 0x2834108836d08ae 0xc0c09b8af5077a 0x1fcc4188263142a 0xcd445f83730ff2) (w 0xcac05082d71026 0x1bcc06e88c50c3e 0x14240948af710fa 0x188c005800d1176)) (q (w 0xe00880050006 0x2e0018933010d 0x197c7c7845b0839 0x3d4c3e6400d942a) (w 0x1f5c00680650382 0x1fcc3c1873f0eca 0x3657280050142 0x1419580fd0515)))))) (q (q (q (q (q (w 0x11d438e40138022 0x196c19d8c2b1806 0x308459589210696 0x284028853511be) (w 0x1e0c40b86f30536 0x2b94009877b0fba 0xc4718adb09d6 0x44002832b00ce)) (q (w 0x3461080ba802f 0x2b6c008832b00ce 0x238c00b88bd000a 0x2e001800b106a) (w 0xcac283804300ad 0x3616e8011000a 0x2e001800b010d 0x28fc28b83110f45))) (q (q (w 0x99c39e88210632 0x30c0098d0d1486 0x2b6c5728b8f0ace 0x2e442d580670142) (w 0x44002832b05ba 0x26640de8f06802f 0x99c41f8bbd057e 0x144c6868e890d3e)) (q (w 0x15a41ba8257147e 0x2844a1812b0642 0x44002832b00ce 0x29641a5807a8033) (w 0x204c461810f00a6 0xcac028817d1062 0x13ac0018011000a 0x293429a800e8037)))) (q (q (q (w 0x20e440d88c11a36 0x300200dc0730036 0x210c418883b0dba 0x241c6918014803b) (w 0x745cb88cb104a 0x7fc2ee82b90b86 0x3a7450681af107e 0x34c4af8b9f0242)) (q (w 0x2cac76f82a70696 0x28400d81d51842 0x14195806705ba 0x2c00c80170022) (w 0x1a6c1f1401589d6 0x1f6c506865f0526 0x1fcc00387451d12 0x39c1ec80ed01e6))) (q (q (w 0x28400a89371a9e 0xb740058b9100ce 0x1e00880050656 0x6bc41f8061057d) (w 0x257c0928e9d04ce 0xb74050834f01a6 0x44002832b00ce 0x343f981da802b)) (q (w 0x141958067002a 0x3600c80170022 0x3d4c2fb89f70881 0x1d8411980650382) (w 0x74c3a287350526 0x8041538dab141a 0xb745c880a1001a 0x6400880050656))))) (q (q (q (q (w 0x2cac1538014801b 0x44002832b03aa 0x143c2d7401585ba 0x95c32f845b0212) (w 0x1fcc3a28e890fb6 0xd5c07380ed01e6 0x1c00a800d1a9e 0xb745c880670142)) (q (w 0x5c00880050656 0x1e275800b0032 0x3641880511071 0x2314695817d1201) (w 0x19344868bb700a2 0x2c00b80070c96 0x1e27580050006 0x1c42ae891d1069))) (q (q (w 0x1c05e8003061e 0x2e00180870006 0x20c40068d4d0051 0x1419580a100e2) (w 0x12a415f40158022 0x18c41f80b9083a 0x99c1ed84d7035e 0x1e143dc82e10d52)) (q (w 0x2b6c16e80131486 0xcac03381050de6 0x2b940508011000a 0xb41f083ba8033) (w 0x248456f82650cb6 0x41400c81d51656 0xb7427580a1002a 0xc00380bd00ce)))) (q (q (q (w 0x1419588af15b6 0x20f200ac0110016 0x1c05e801500e2 0x4400588af0006) (w 0xc3c1a28072802b 0x34341f483a08037 0xdd41908a430256 0x1419580671286)) (q (w 0x1574187401d8022 0x1c05e821d003a 0xc00880050016 0x204c1a48824803b) (w 0xb6416882c704da 0x2cac122834b072e 0x250c1b6801d0036 0x2f4002832b0142))) (q (q (w 0x4400a800b000e 0xb0c183400b8006 0x7603888430037 0x74005801b1219) (w 0xc00a8007017a 0x236c56e88e8800f 0xc0c989331b9e 0x19da005c0110012)) (q (w 0x66c0a382ef0666 0x95c01e804502a6 0x1e0c74483c90eba 0x2eac56d894d1f82) (w 0x23344748ead0fe6 0x19c00480a111c6 0xc00380bd0016 0x2e00880050656))))))) (q (q (q (q (q (w 0x2c000801711b5 0xc0038009017a 0x1c067800b8022 0x224200ac0030022) (w 0x320c31a855d1142 0x222c45d860719c6 0x5e00180110012 0x20cc46a88d10032)) (q (w 0x222c00a8001115e 0x1c001800b0012 0x2b3c44840198022 0x22ec30384c71906) (w 0x2e200dc0030022 0x14052871d00c6 0x7600880010de6 0x746f383b30355))) (q (q (w 0x223c3bd87dd0036 0x308476f824515be 0x2354419801903aa 0x540008b91115e) (w 0x2c4458adb00ce 0x24002832b0142 0x44001800705ba 0x22f402888de8003)) (q (w 0x430f86230006 0xca003c0050022 0x23ec27580670026 0x2b943798567177a) (w 0x430f832b000e 0x1ca005c011000a 0x14457b800b02fa 0x430f86230006)))) (q (q (q (w 0x2c2a009c0050022 0x5ec28b836d03fe 0x1c09589430ad2 0x2c03986730656) (w 0x4c5ac86230c3e 0x5600880050002 0x5400689fb0195 0x2c03986dd10fa)) (q (w 0x4c5ac86230c3e 0x2e00080050022 0x1cc56380710019 0x188c0288af700be) (w 0x1400880010c3e 0xc00580bd000e 0x1c049887c800f 0x1400880010c1e))) (q (q (w 0x1e001800b017a 0x2eac47d8b910791 0x241c48082dd04c6 0x430c88d311c2) (w 0x1c00480050656 0x1a52005c0030022 0xae4007849d0922 0x8b477381b70162)) (q (w 0x48401e855d0382 0x1d8c22b8bbd0ce2 0x196410882710076 0x1dec1b68af505de) (w 0xc0c50a8fc10792 0x2b6c40b8835011e 0xdcc3f986f304c6 0x23a475687f91756))))) (q (q (q (q (w 0x183c05088e3119a 0xcac000861f0c46 0x440038009000a 0x2ef4019400d8006) (w 0x98c56d85671216 0x14000861f0de6 0x1a2009c00d0022 0x3b9c0db800f0922)) (q (w 0x8b42d7805b0aba 0x8c22b8bf706da 0x32ec1778121141a 0x210c4af8239075e) (w 0x4fc7e082dd1722 0x2eac39289451db6 0x236c4868cad0ff2 0xcac005800d0026))) (q (q (w 0x430f86230c1e 0x440038009000a 0x2b1c00b88328017 0x2f444580cf0182) (w 0x431180030016 0x440038009000a 0x36e430080bc8017 0x134406088270de6)) (q (w 0x22f445d88c51196 0x1400086190c46 0xc00880070012 0x2f447d83c8801b) (w 0x3045d582630a5a 0x23e446f88ff09a2 0x430f800b11a2 0x440038009000a)))) (w 0x15800d0006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h44 h46 h58 h59 h62 h64 h76 h80 h81 h91 h92 h96 h108 h120 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3910,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z941 27),Z1808,Z2630⟩,⟨⟨(R u76 Z187 76),Z4039,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1107 85),(R u37 Z1971 37),Z2858⟩,⟨⟨(R u76 Z488 76),Z4148,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1333,(R Z2166 u108 108),(R Z3155 u126 126)⟩,⟨(R (R Z697 u46 46) u142 142),(R u96 Z1583 96),Z2406,Z3522⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3956,(R u1 Z43 1),(R u1 Z43 1)⟩,Z993,Z1848,Z2663⟩,⟨⟨Z334,Z4086,Z334,Z334⟩,(R Z1154 u151 151),Z2011,(R u57 Z2925 57)⟩,⟨Z512,(R (R (R u27 Z1366 27) u59 59) u155 155),(R Z2219 u108 108),(R (R Z3237 u59 59) u191 191)⟩,⟨Z743,(R u37 (R u1 Z1672 1) 37),Z2427,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3978,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1028,(R u37 (R Z1888 u5 5) 37),(R u120 Z2691 120)⟩,⟨⟨(R Z401 u80 80),Z4106,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1213 96),(R u120 Z2051 120),(R u121 Z2941 121)⟩,⟨(R u76 Z593 76),(R u85 Z1487 85),(R u101 Z2322 101),Z3325⟩,⟨(R (R Z798 u12 12) u32 32),Z1734,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3701⟩⟩,⟨⟨⟨Z154,Z4017,Z154,Z154⟩,(R u85 Z1064 85),(R u101 Z1932 101),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z443 65),Z4126,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨Z651,Z1532,Z2385,Z3469⟩,⟨Z908,Z1770,Z2583,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3940,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,Z1814,Z2644⟩,⟨⟨(R Z270 u5 5),Z4043,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1111 85),(R Z1983 u167 167),(R u120 Z2895 120)⟩,⟨⟨Z495,Z4156,Z495,Z495⟩,(R Z1337 u92 92),Z2170,(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z718 u80 80),Z1595,Z2412,Z3598⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3963,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1005,Z1857,Z2677⟩,⟨⟨Z344,Z4090,Z344,Z344⟩,(R u85 Z1159 85),Z2024,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z530,(R u27 Z1403 27),Z2276,(R Z3258 u128 128)⟩,⟨Z765,(R u101 (R u65 Z1698 65) 101),Z2434,Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3989,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1037 u92 92),(R u101 Z1892 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z406,Z4111,Z406,Z406⟩,(R u120 Z1218 120),(R u120 Z2056 120),(R u121 Z2945 121)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1496,Z2362,Z3351⟩,⟨(R u21 (R u1 Z849 1) 21),Z1750,(R u121 Z2516 121),Z3755⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4023,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1936 101),Z2806⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,(R u121 Z1271 121),Z2112,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨(R Z666 u69 69),Z1543,Z2389,Z3489⟩,⟨Z923,Z1775,Z2591,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,Z1831,Z2649⟩,⟨⟨Z287,Z4049,Z287,Z287⟩,(R u21 Z1130 21),(R u101 Z1988 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u76 Z499 76),Z4166,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u27 Z1346 27),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3225⟩,⟨(R Z723 u80 80),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2416,Z3608⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3969,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1013 u148 148),(R Z1868 u108 108),Z2683⟩,⟨⟨Z353,Z4094,Z353,Z353⟩,(R u85 Z1169 85),Z2042,(R u121 Z2933 121)⟩,⟨(R u76 Z539 76),(R u21 Z1452 21),(R u101 Z2304 101),(R Z3262 u128 128)⟩,⟨(R Z772 u80 80),Z1723,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3997,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1041 u92 92),(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z415 1),Z4116,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u120 (R u96 Z1223 96) 120),(R u57 Z2067 57),(R u121 Z2980 121)⟩,⟨Z622,(R u62 Z1510 62),Z2373,Z3415⟩,⟨Z896,Z1754,Z2551,Z3769⟩⟩,⟨⟨⟨Z177,Z4027,Z177,Z177⟩,(R u21 Z1080 21),(R u101 Z1940 101),(R Z2830 u56 56)⟩,⟨⟨Z469,Z4136,Z469,Z469⟩,(R (R Z1310 u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105⟩,⟨Z671,(R u27 Z1566 27),Z2394,Z3500⟩,⟨Z927,Z1788,Z2600,Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3952,Z35,Z35⟩,(R (R Z988 u81 81) u91 91),(R (R Z1842 u44 44) u164 164),Z2656⟩,⟨⟨(R Z298 u69 69),Z4082,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1141 21),(R u101 Z1998 101),(R (R u120 Z2910 120) u128 128)⟩,⟨Z503,(R u27 Z1358 27),(R (R Z2196 u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z730,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2421,Z3612⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3973,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1018,(R u37 Z1875 37),Z2687⟩,⟨⟨(R Z377 u136 136),Z4102,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1182,(R u120 Z2047 120),(R u121 Z2937 121)⟩,⟨(R u76 Z547 76),(R u21 Z1462 21),(R u101 Z2313 101),Z3319⟩,⟨Z779,Z1727,(R (R Z2482 u108 108) u128 128),Z3668⟩⟩,⟨⟨⟨Z139,Z4005,Z139,Z139⟩,(R u21 Z1050 21),(R u37 Z1906 37),Z2753⟩,⟨⟨(R u65 Z434 65),Z4121,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 (R u96 Z1228 96) 120),(R u57 Z2080 57),(R u121 Z3027 121)⟩,⟨Z645,(R u62 Z1520 62),(R Z2380 u126 126),Z3430⟩,⟨Z901,Z1760,(R (R Z2562 u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨Z183,Z4033,Z183,Z183⟩,(R u21 Z1086 21),(R u37 Z1960 37),(R u120 Z2840 120)⟩,⟨⟨Z479,Z4142,Z479,Z479⟩,(R (R Z1314 u58 58) u154 154),Z2160,(R u57 Z3117 57)⟩,⟨Z688,(R u27 Z1572 27),Z2400,Z3506⟩,⟨(R Z932 u81 81),Z1798,(R (R Z2616 u59 59) u179 179),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3913,(R u1 Z5 1),(R u1 Z5 1)⟩,Z943,Z1809,Z2641⟩,⟨⟨Z190,Z4040,Z190,Z190⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R u120 Z2888 120)⟩,⟨⟨(R u76 Z489 76),Z4149,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1334,(R Z2167 u108 108),(R u62 Z3167 62)⟩,⟨Z703,(R u96 Z1587 96),Z2408,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3958,(R u1 Z44 1),(R u1 Z44 1)⟩,Z995,Z1850,Z2667⟩,⟨⟨Z335,Z4087,Z335,Z335⟩,(R u85 Z1156 85),Z2016,(R u57 Z2926 57)⟩,⟨(R u27 Z524 27),(R (R (R u27 Z1367 27) u59 59) u155 155),(R Z2220 u108 108),Z3255⟩,⟨(R Z747 u143 143),(R u37 (R u1 Z1677 1) 37),Z2428,Z3639⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3980,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1031,(R u101 Z1889 101),(R u120 Z2692 120)⟩,⟨⟨(R Z403 u80 80),Z4107,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u120 Z1215 120),Z2052,(R u121 Z2942 121)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u85 Z1488 85),Z2325,Z3326⟩,⟨(R u21 (R u1 Z836 1) 21),Z1735,Z2488,Z3703⟩⟩,⟨⟨⟨Z157,Z4020,Z157,Z157⟩,(R u85 Z1066 85),(R u101 Z1933 101),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z446 65),Z4127,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2102 121),Z3052⟩,⟨Z656,(R u96 Z1537 96),Z2386,Z3470⟩,⟨Z920,Z1771,Z2588,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3943,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z954 27),Z1817,Z2645⟩,⟨⟨Z284,Z4044,Z284,Z284⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R u120 Z2897 120)⟩,⟨⟨(R u76 Z496 76),Z4157,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1338 u92 92),Z2181,(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190)⟩,⟨(R Z719 u80 80),Z1599,Z2413,Z3601⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3964,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1007,(R Z1865 u108 108),(R u120 Z2678 120)⟩,⟨⟨Z346,Z4091,Z346,Z346⟩,(R u85 Z1166 85),Z2026,(R u121 Z2930 121)⟩,⟨(R u27 Z531 27),Z1409,(R u37 Z2287 37),(R Z3259 u128 128)⟩,⟨Z767,(R u101 (R u65 Z1703 65) 101),Z2435,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,(R u101 Z1894 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z408 1),Z4113,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1219 96),(R u120 Z2057 120),(R u121 Z2974 121)⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z1500,Z2366,Z3359⟩,⟨Z883,Z1751,(R Z2537 u81 81),Z3756⟩⟩,⟨⟨⟨Z174,Z4024,Z174,Z174⟩,Z1076,(R u101 Z1937 101),Z2823⟩,⟨⟨Z459,Z4133,Z459,Z459⟩,(R u121 Z1280 121),Z2117,(R (R Z3102 u92 92) u108 108)⟩,⟨(R Z668 u69 69),(R Z1551 u126 126),Z2390,Z3491⟩,⟨Z924,Z1782,Z2592,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3949,(R u65 Z27 65),(R u65 Z27 65)⟩,Z969,(R (R Z1839 u44 44) u164 164),Z2650⟩,⟨⟨Z288,Z4079,Z288,Z288⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u76 Z500 76),(R u27 Z1347 27),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3226⟩,⟨Z724,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2417,Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3970,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1014 u148 148),(R Z1869 u108 108),(R u120 Z2684 120)⟩,⟨⟨Z373,Z4097,Z373,Z373⟩,(R u85 Z1170 85),(R u120 Z2043 120),(R u121 Z2934 121)⟩,⟨(R u76 Z542 76),(R u21 Z1455 21),(R u101 Z2307 101),Z3263⟩,⟨(R Z773 u80 80),Z1724,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3999,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1044 21),(R u101 Z1901 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z417 1),Z4117,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1225 96),(R u57 Z2070 57),(R u121 Z2981 121)⟩,⟨(R Z639 u5 5),Z1517,(R Z2376 u126 126),Z3424⟩,⟨Z897,Z1755,Z2553,Z3773⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4028,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1081 21),(R u101 Z1941 101),(R u120 Z2837 120)⟩,⟨⟨Z476,Z4138,Z476,Z476⟩,(R (R Z1311 u58 58) u154 154),(R (R (R Z2142 u46 46) u58 58) u170 170),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z672,Z1569,Z2395,Z3501⟩,⟨Z929,Z1791,Z2604,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3953,(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,(R (R Z1843 u44 44) u164 164),Z2657⟩,⟨⟨Z308,Z4083,Z308,Z308⟩,(R u21 Z1142 21),(R u101 Z1999 101),(R (R u120 Z2911 120) u128 128)⟩,⟨Z504,(R (R (R u27 Z1363 27) u59 59) u155 155),Z2214,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z731,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2424,Z3613⟩⟩,⟨⟨⟨Z88,Z3974,Z88,Z88⟩,Z1019,(R u37 Z1878 37),Z2688⟩,⟨⟨Z383,Z4103,Z383,Z383⟩,Z1188,Z2048,(R u121 Z2938 121)⟩,⟨Z551,(R Z1470 u157 157),(R u101 Z2316 101),Z3321⟩,⟨Z781,Z1728,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3670⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),(R u62 Z2770 62)⟩,⟨⟨(R u65 Z437 65),Z4123,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,Z2086,(R u121 Z3028 121)⟩,⟨Z647,(R Z1521 u32 32),(R Z2381 u126 126),Z3446⟩,⟨Z903,Z1761,(R (R Z2563 u58 58) u178 178),Z3817⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4036,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u120 Z2841 120)⟩,⟨⟨(R Z480 u12 12),Z4143,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1320,Z2161,(R u57 Z3118 57)⟩,⟨(R (R Z694 u46 46) u142 142),Z1573,Z2401,Z3517⟩,⟨(R Z933 u81 81),Z1799,(R (R Z2618 u59 59) u179 179),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3915,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u27 Z944 27),Z1811,Z2642⟩,⟨⟨Z261,Z4041,Z261,Z261⟩,(R u85 Z1109 85),(R u37 Z1973 37),(R u120 Z2889 120)⟩,⟨⟨Z491,Z4151,Z491,Z491⟩,(R Z1335 u92 92),Z2168,(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z705,(R u96 Z1588 96),Z2409,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,Z996,Z1854,(R u120 Z2674 120)⟩,⟨⟨Z336,Z4088,Z336,Z336⟩,(R u85 Z1157 85),Z2020,(R u57 Z2927 57)⟩,⟨(R u27 Z528 27),(R u27 Z1396 27),(R Z2221 u108 108),Z3256⟩,⟨(R Z749 u143 143),(R u37 (R u1 Z1678 1) 37),Z2430,Z3641⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3981,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1034,(R u101 Z1890 101),Z2697⟩,⟨⟨(R Z404 u80 80),Z4108,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1216 96),(R u120 Z2053 120),(R u121 Z2943 121)⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R u85 Z1490 85),Z2356,Z3327⟩,⟨(R u21 (R u1 Z842 1) 21),Z1737,(R u57 Z2490 57),Z3752⟩⟩,⟨⟨⟨Z160,Z4021,Z160,Z160⟩,(R u85 Z1068 85),(R u101 Z1934 101),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z447 65),Z4128,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u121 Z2106 121),(R (R Z3099 u108 108) u128 128)⟩,⟨Z660,(R u96 Z1538 96),Z2387,Z3473⟩,⟨Z921,Z1773,Z2589,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3944,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z956 27),Z1818,Z2646⟩,⟨⟨Z285,Z4045,Z285,Z285⟩,Z1128,(R u101 Z1986 101),(R u120 Z2901 120)⟩,⟨⟨(R u76 Z497 76),Z4160,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1339,Z2183,(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z720 u80 80),(R Z1605 u91 91),Z2414,Z3603⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3967,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1010 u148 148),(R Z1866 u108 108),(R u120 Z2679 120)⟩,⟨⟨(R Z349 u69 69),Z4092,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),Z2029,(R u121 Z2931 121)⟩,⟨(R u27 Z532 27),Z1447,(R u37 Z2290 37),(R Z3260 u128 128)⟩,⟨Z769,(R u101 (R u65 Z1704 65) 101),Z2444,Z3647⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3993,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1039 u92 92),(R u101 Z1895 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z411 1),Z4114,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1221 120),Z2059,(R u121 Z2975 121)⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z1506,Z2368,Z3380⟩,⟨Z894,Z1752,Z2541,Z3757⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4025,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1077 21),(R u101 Z1938 101),Z2824⟩,⟨⟨Z465,Z4134,Z465,Z465⟩,Z1288,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨(R Z669 u69 69),Z1553,Z2391,Z3495⟩,⟨Z925,Z1785,Z2593,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,(R (R Z1840 u44 44) u164 164),Z2651⟩,⟨⟨Z289,Z4080,Z289,Z289⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u120 Z2908 120)⟩,⟨(R u76 Z501 76),(R u27 Z1349 27),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3227⟩,⟨Z725,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2418,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3971,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1015 u148 148),(R Z1870 u108 108),(R u120 Z2685 120)⟩,⟨⟨(R Z374 u136 136),Z4098,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1171 85),(R u120 Z2045 120),(R u121 Z2935 121)⟩,⟨(R u76 Z543 76),(R u21 Z1456 21),(R u101 Z2310 101),Z3317⟩,⟨(R Z774 u80 80),Z1725,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4001,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z420 1),Z4118,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 (R u96 Z1226 96) 120),(R u57 Z2074 57),(R u121 Z2982 121)⟩,⟨(R Z640 u5 5),(R u62 Z1518 62),(R Z2378 u126 126),Z3427⟩,⟨Z898,Z1756,Z2554,Z3774⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4029,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1083 21),Z1958,(R u120 Z2838 120)⟩,⟨⟨Z477,Z4140,Z477,Z477⟩,(R (R Z1312 u58 58) u154 154),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z674,(R u27 Z1570 27),Z2398,Z3503⟩,⟨(R Z930 u81 81),Z1796,Z2607,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3954,(R u1 Z39 1),(R u1 Z39 1)⟩,Z990,(R (R Z1844 u44 44) u164 164),Z2661⟩,⟨⟨Z309,Z4084,Z309,Z309⟩,(R u21 Z1143 21),(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨Z505,(R (R (R u27 Z1364 27) u59 59) u155 155),(R Z2217 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z734,Z1659,Z2425,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3975,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1022,(R u37 Z1879 37),Z2689⟩,⟨⟨Z386,Z4104,Z386,Z386⟩,Z1194,(R u120 Z2049 120),(R u121 Z2939 121)⟩,⟨Z556,(R u85 Z1475 85),(R u101 Z2317 101),Z3322⟩,⟨Z786,Z1729,(R (R Z2485 u80 80) u128 128),Z3690⟩⟩,⟨⟨⟨Z147,Z4011,Z147,Z147⟩,(R u85 Z1060 85),(R u37 Z1911 37),(R u62 Z2771 62)⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2093 121),(R u121 Z3036 121)⟩,⟨Z648,(R u96 Z1527 96),Z2382,Z3447⟩,⟨Z904,Z1763,(R (R Z2565 u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4037,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1104 85),(R u37 Z1969 37),Z2849⟩,⟨⟨(R Z481 u12 12),Z4145,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1322,(R Z2164 u108 108),(R u121 Z3143 121)⟩,⟨(R (R Z695 u46 46) u142 142),(R Z1577 u32 32),Z2402,Z3519⟩,⟨(R Z934 u81 81),Z1800,(R (R Z2619 u59 59) u179 179),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3917,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u27 Z945 27),Z1813,Z2643⟩,⟨⟨Z262,Z4042,Z262,Z262⟩,(R u85 Z1110 85),(R u37 Z1974 37),(R u120 Z2892 120)⟩,⟨⟨Z492,Z4153,Z492,Z492⟩,(R Z1336 u92 92),(R Z2169 u108 108),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z714,(R u96 Z1589 96),Z2411,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3961,(R u65 Z62 65),(R u65 Z62 65)⟩,Z997,Z1856,Z2676⟩,⟨⟨Z343,Z4089,Z343,Z343⟩,(R u85 Z1158 85),Z2022,(R u57 Z2928 57)⟩,⟨(R u27 Z529 27),(R u27 Z1398 27),Z2222,Z3257⟩,⟨Z763,(R u101 (R u65 Z1692 65) 101),Z2432,Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1036 u92 92),(R u101 Z1891 101),Z2700⟩,⟨⟨(R Z405 u80 80),Z4109,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u120 (R u96 Z1217 96) 120),(R u120 Z2054 120),(R u121 Z2944 121)⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R u85 Z1493 85),Z2359,Z3328⟩,⟨(R u21 (R u1 Z847 1) 21),Z1749,Z2511,Z3754⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4022,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1073 85),(R u101 Z1935 101),(R Z2804 u126 126)⟩,⟨⟨(R u65 Z450 65),Z4130,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),(R u121 Z2109 121),(R (R Z3100 u92 92) u128 128)⟩,⟨(R Z665 u69 69),(R u96 Z1540 96),Z2388,Z3488⟩,⟨Z922,Z1774,Z2590,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,Z959,Z1822,Z2647⟩,⟨⟨Z286,Z4047,Z286,Z286⟩,Z1129,(R u101 Z1987 101),(R u120 Z2904 120)⟩,⟨⟨(R u76 Z498 76),Z4161,(R u76 Z498 76),(R u76 Z498 76)⟩,(R Z1340 u92 92),Z2188,Z3211⟩,⟨(R Z721 u80 80),(R u96 Z1634 96),Z2415,Z3606⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3968,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1011 u148 148),Z1867,(R u120 Z2680 120)⟩,⟨⟨(R Z352 u69 69),Z4093,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1168 85),(R Z2034 u56 56),(R u121 Z2932 121)⟩,⟨(R Z534 u12 12),(R u21 Z1449 21),(R (R Z2299 u46 46) u173 173),(R Z3261 u128 128)⟩,⟨(R Z771 u80 80),Z1712,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3995,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1040 u92 92),(R u101 Z1896 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z414 1),Z4115,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 Z1222 96),Z2064,(R u121 Z2976 121)⟩,⟨Z621,(R u62 Z1507 62),Z2370,Z3412⟩,⟨Z895,Z1753,Z2547,Z3767⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4026,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1078 21),(R u101 Z1939 101),(R Z2829 u56 56)⟩,⟨⟨Z466,Z4135,Z466,Z466⟩,Z1305,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨(R Z670 u69 69),(R u27 Z1565 27),Z2392,Z3496⟩,⟨Z926,Z1787,Z2594,Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3951,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R (R Z983 u81 81) u91 91),(R Z1841 u164 164),Z2655⟩,⟨⟨(R Z296 u69 69),Z4081,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R (R u120 Z2909 120) u128 128)⟩,⟨Z502,(R u27 Z1353 27),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3231⟩,⟨Z727,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2420,Z3611⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3972,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1016,(R u37 Z1873 37),(R u120 Z2686 120)⟩,⟨⟨(R Z375 u136 136),Z4101,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1180,Z2046,(R u121 Z2936 121)⟩,⟨(R u76 Z545 76),(R u21 Z1461 21),(R u101 Z2311 101),Z3318⟩,⟨(R Z775 u80 80),Z1726,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4003,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1049 21),Z1905,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z421 1),Z4119,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1227 120),(R u57 Z2076 57),(R u121 Z3026 121)⟩,⟨(R Z644 u5 5),(R u62 Z1519 62),(R Z2379 u126 126),Z3428⟩,⟨Z899,Z1758,Z2560,Z3810⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4031,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1085 21),(R u37 Z1959 37),(R u120 Z2839 120)⟩,⟨⟨Z478,Z4141,Z478,Z478⟩,(R (R Z1313 u58 58) u154 154),Z2150,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z683,(R u27 Z1571 27),Z2399,Z3505⟩,⟨(R Z931 u81 81),Z1797,(R (R Z2615 u59 59) u179 179),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3955,(R u1 Z41 1),(R u1 Z41 1)⟩,Z992,Z1845,Z2662⟩,⟨⟨Z331,Z4085,Z331,Z331⟩,(R u21 Z1144 21),Z2009,(R u57 Z2924 57)⟩,⟨Z510,(R (R (R u27 Z1365 27) u59 59) u155 155),(R Z2218 u108 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z742,(R u37 (R u1 Z1666 1) 37),Z2426,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3976,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1027,(R u37 Z1885 37),(R u120 Z2690 120)⟩,⟨⟨(R Z400 u80 80),Z4105,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1206 u32 32) u56 56),Z2050,(R u121 Z2940 121)⟩,⟨(R Z564 u91 91),(R u85 Z1481 85),(R u101 Z2320 101),Z3323⟩,⟨Z792,Z1732,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3694⟩⟩,⟨⟨⟨Z151,Z4015,Z151,Z151⟩,(R u85 Z1062 85),(R u37 Z1915 37),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z441 65),Z4125,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),(R u121 Z2096 121),(R u121 Z3037 121)⟩,⟨Z650,(R u96 Z1529 96),Z2383,Z3449⟩,⟨Z906,Z1765,(R (R Z2567 u58 58) u178 178),Z3821⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,(R u85 Z1106 85),(R u37 Z1970 37),Z2850⟩,⟨⟨(R u76 Z486 76),Z4147,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1332,(R Z2165 u108 108),(R u121 Z3144 121)⟩,⟨(R (R Z696 u46 46) u142 142),(R u96 Z1582 96),Z2404,Z3521⟩,⟨Z936,Z1801,Z2626,Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
