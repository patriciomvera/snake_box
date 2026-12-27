import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2588322 : Store4 := (node (node (node (node (node (lf 57349) (lf 123709622493337) (lf 57349) (lf 57349)) (node (lf 1315075283132653572) (lf 16175194319) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 12617949332) (lf 3326251) (lf 12617949332) (lf 12617949332)) (lf 40136939708425)) (node (node (lf 11208351879) (lf 12839492374438441861196) (lf 11208351879) (lf 11208351879)) (node (lf 26940786647049) (lf 1007707) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738221977645) (lf 3277149) (lf 35738221977645) (lf 35738221977645)) (lf 7315529805)) (node (node (lf 117108257235091) (lf 1843297) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 8188182622) (lf 12684992677) (lf 12684992677)) (node (lf 532543) (lf 3187075) (lf 532543) (lf 532543)) (lf 53331750412361)) (node (node (lf 1253401) (lf 62129453998121) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 3326211) (lf 62125695672361) (lf 62125695672361)) (node (lf 117111747322053) (lf 2064508) (lf 117111747322053) (lf 117111747322053)) (lf 6174711890))) (node (node (node (lf 1089541) (lf 1794139) (lf 1089541) (lf 1089541)) (node (lf 11342749829) (lf 62129856946225) (lf 11342749829) (lf 11342749829)) (node (lf 3422871575) (lf 3260741) (lf 3422871575) (lf 3422871575)) (lf 468414498119122952)) (node (node (lf 40134925950983) (lf 14832853205) (lf 40134925950983) (lf 40134925950983)) (node (lf 468400752277356552) (lf 68727664902236) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 11658900736126696767532) (lf 3228003) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 1695823)) (node (node (lf 14295441557) (lf 8302034753247350751392) (lf 14295441557) (lf 14295441557)) (node (lf 7449485359) (lf 141304224686305) (lf 7449485359) (lf 7449485359)) (node (lf 1581121) (lf 98966247473176) (lf 1581121) (lf 1581121)) (lf 53331750363153)) (node (node (lf 972865490711134344) (lf 68727060930637) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106114751766697) (lf 3293473) (lf 106114751766697) (lf 106114751766697)) (node (lf 13490495621) (lf 105565196386356) (lf 13490495621) (lf 13490495621)) (lf 120960776315028))) (node (node (node (lf 13221798021) (lf 122060556427418) (lf 13221798021) (lf 13221798021)) (node (lf 3154452519) (lf 508966138500743216) (lf 3154452519) (lf 3154452519)) (node (lf 3355754518) (lf 3293511) (lf 3355754518) (lf 3355754518)) (lf 936859236700815496)) (node (node (lf 40134926016521) (lf 14832804045) (lf 40134926016521) (lf 40134926016521)) (node (lf 163831125229612) (lf 140754468831452) (lf 163831125229612) (lf 163831125229612)) (node (lf 12953559221) (lf 3228009) (lf 12953559221) (lf 12953559221)) (lf 6375989319)) (node (node (lf 1237015) (lf 1933508) (lf 1237015) (lf 1237015)) (node (lf 4228243471) (lf 141304157569216) (lf 4228243471) (lf 4228243471)) (node (lf 35738289045536) (lf 138548666662936) (lf 35738289045536) (lf 35738289045536)) (lf 123709085556937)) (node (node (lf 53330676293657) (lf 16175177933) (lf 53330676293657) (lf 53330676293657)) (node (lf 3557187603) (lf 3211559) (lf 3557187603) (lf 3557187603)) (node (lf 5302198343) (lf 109964048269376) (lf 5302198343) (lf 5302198343)) (lf 6376022039))) (node (node (node (lf 4764803079) (lf 68725987057749) (lf 4764803079) (lf 4764803079)) (node (lf 11745435815) (lf 679987) (lf 11745435815) (lf 11745435815)) (node (lf 1548349) (lf 3260747) (lf 1548349) (lf 1548349)) (lf 745551)) (node (node (lf 110512261243017) (lf 794719) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009381) (lf 1153060608667254972) (lf 4094009381) (lf 4094009381)) (node (lf 139100905971885) (lf 3285391) (lf 139100905971885) (lf 139100905971885)) (lf 7449731087)) (node (node (lf 1677910023) (lf 15839297700) (lf 1677910023) (lf 1677910023)) (node (lf 11745419407) (lf 3195139) (lf 11745419407) (lf 11745419407)) (node (lf 1613893) (lf 1638472) (lf 1613893) (lf 1613893)) (lf 745555)) (node (node (lf 123708011454617) (lf 1957999) (lf 123708011454617) (lf 123708011454617)) (node (lf 4026966066) (lf 3162411) (lf 4026966066) (lf 4026966066)) (node (lf 113812943986823) (lf 138551351017536) (lf 113812943986823) (lf 113812943986823)) (lf 6308904982)))) (node (node (node (node (lf 155655) (lf 119311307448473) (lf 155655) (lf 155655)) (node (lf 1315079681447600132) (lf 16175194287) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12148048020) (lf 3178813) (lf 12148048020) (lf 12148048020)) (lf 44535120453641)) (node (node (lf 13355901063) (lf 12839492372788973043788) (lf 13355901063) (lf 13355901063)) (node (lf 468400752277372964) (lf 1007675) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 68723839311917) (lf 3318163) (lf 68723839311917) (lf 68723839311917)) (lf 6241755205)) (node (node (lf 14295408787) (lf 53332622934096) (lf 14295408787) (lf 14295408787)) (node (lf 15906218149) (lf 8188182590) (lf 15906218149) (lf 15906218149)) (node (lf 4362592303) (lf 3219847) (lf 4362592303) (lf 4362592303)) (lf 62127843434569)) (node (node (lf 1677901832) (lf 7047028777) (lf 1677901832) (lf 1677901832)) (node (lf 62126769446953) (lf 3350935) (lf 62126769446953) (lf 62126769446953)) (node (lf 13758963909) (lf 105564391079976) (lf 13758963909) (lf 13758963909)) (lf 5704925252))) (node (node (node (lf 4630585349) (lf 6376104027) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 62129856716849) (lf 12148056197) (lf 12148056197)) (node (lf 4228177943) (lf 3293509) (lf 4228177943) (lf 4228177943)) (lf 468418346611163144)) (node (node (lf 40133315338245) (lf 123709890928845) (lf 40133315338245) (lf 40133315338245)) (node (lf 96768366002340) (lf 68727664902204) (lf 96768366002340) (lf 96768366002340)) (node (lf 106115557187765) (lf 3309923) (lf 106115557187765) (lf 106115557187765)) (lf 5436465223)) (node (node (lf 117108257235077) (lf 9445746397716005126304) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228243495) (lf 141304224686273) (lf 4228243495) (lf 4228243495)) (node (lf 35738356260897) (lf 105563317338136) (lf 35738356260897) (lf 35738356260897)) (lf 62127843385361)) (node (node (lf 972865490711117960) (lf 68727060930605) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 132504104607913) (lf 3178789) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295867589) (lf 109963242962996) (lf 14295867589) (lf 14295867589)) (lf 118761551593620))) (node (node (node (lf 1105927) (lf 1810525) (lf 1105927) (lf 1105927)) (node (lf 2751782919) (lf 1153054011731837104) (lf 2751782919) (lf 2751782919)) (node (lf 4161060886) (lf 3162443) (lf 4161060886) (lf 4161060886)) (lf 972888033719779464)) (node (node (lf 40134926082057) (lf 16980353237) (lf 40134926082057) (lf 40134926082057)) (node (lf 12483674284) (lf 140754468831420) (lf 12483674284) (lf 12483674284)) (node (lf 139101174472885) (lf 3178861) (lf 139101174472885) (lf 139101174472885)) (lf 7449731143)) (node (node (lf 1677910035) (lf 1933476) (lf 1677910035) (lf 1677910035)) (node (lf 7449600047) (lf 141303352131776) (lf 7449600047) (lf 7449600047)) (node (lf 869299194305052832) (lf 1376296) (lf 869299194305052832) (lf 869299194305052832)) (lf 132505178579145)) (node (node (lf 1297071879269580816) (lf 16175177901) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 417811) (lf 3227943) (lf 417811) (lf 417811)) (node (lf 4899528711) (lf 116561118134336) (lf 4899528711) (lf 4899528711)) (lf 5570617367))) (node (node (node (lf 2617434119) (lf 68725987057741) (lf 2617434119) (lf 2617434119)) (node (lf 95668787273862) (lf 67076786634802) (lf 95668787273862) (lf 95668787273862)) (node (lf 35738222026805) (lf 3293515) (lf 35738222026805) (lf 35738222026805)) (lf 181425459019852)) (node (node (lf 3422740499) (lf 6510338127) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 8255299679) (lf 7315234853) (lf 7315234853)) (node (lf 16980091061) (lf 3309935) (lf 16980091061) (lf 16980091061)) (lf 4058707078566841466894)) (node (node (lf 204823) (lf 15973531814) (lf 204823) (lf 204823)) (node (lf 1450033) (lf 3227907) (lf 1450033) (lf 1450033)) (node (lf 46734412161093) (lf 1736788) (lf 46734412161093) (lf 46734412161093)) (lf 679955)) (node (node (lf 1351717) (lf 7584211023) (lf 1351717) (lf 1351717)) (node (lf 3557179428) (lf 3195179) (lf 3557179428) (lf 3557179428)) (node (lf 13490512007) (lf 131954818023496) (lf 13490512007) (lf 13490512007)) (lf 5503500310)))) (node (node (node (node (lf 141838207991812) (lf 123709622395033) (lf 141838207991812) (lf 141838207991812)) (node (lf 11611218085) (lf 1974385) (lf 11611218085) (lf 11611218085)) (node (lf 103366241058964) (lf 3350935) (lf 103366241058964) (lf 103366241058964)) (lf 468418346611163204)) (node (node (lf 1122313) (lf 123709890978005) (lf 1122313) (lf 1122313)) (node (lf 468396903785332744) (lf 2072701) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 68723570810925) (lf 3162467) (lf 68723570810925) (lf 68723570810925)) (lf 7315497029)) (node (node (lf 117110136283283) (lf 53332622934048) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 8188051518) (lf 3288719399) (lf 3288719399)) (node (lf 516155) (lf 1245208) (lf 516155) (lf 516155)) (lf 53331750395977)) (node (node (lf 720660063086346376) (lf 1621357445551554600) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 62125695639569) (lf 3211553) (lf 62125695639569) (lf 62125695639569)) (node (lf 14295834821) (lf 109962437656616) (lf 14295834821) (lf 14295834821)) (lf 6174711876))) (node (node (node (lf 4630814725) (lf 8255152219) (lf 4630814725) (lf 4630814725)) (node (lf 810742502202318980) (lf 508967238281003088) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4161159206) (lf 3211591) (lf 4161159206) (lf 4161159206)) (lf 468418346611146760)) (node (node (lf 22541666164741) (lf 139103322218709) (lf 22541666164741) (lf 22541666164741)) (node (lf 92919873962120) (lf 68727664771132) (lf 92919873962120) (lf 92919873962120)) (node (lf 139101174472891) (lf 3342691) (lf 139101174472891) (lf 139101174472891)) (lf 6376005711)) (node (node (lf 117110136316053) (lf 2900067) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154436111) (lf 141304224555201) (lf 3154436111) (lf 3154436111)) (node (lf 35738221944865) (lf 109961363914776) (lf 35738221944865) (lf 35738221944865)) (lf 123709085573321)) (node (node (lf 14698111123) (lf 1639371844329504812) (lf 14698111123) (lf 14698111123)) (node (lf 434227) (lf 3227941) (lf 434227) (lf 434227)) (node (lf 14295801989) (lf 116560312827956) (lf 14295801989) (lf 14295801989)) (lf 120960574849172))) (node (node (node (lf 1543577607) (lf 68725987057755) (lf 1543577607) (lf 1543577607)) (node (lf 3154436103) (lf 1007699) (lf 3154436103) (lf 3154436103)) (node (lf 4228358203) (lf 3195211) (lf 4228358203) (lf 4228358203)) (lf 972891882211819656)) (node (node (lf 92919001325703) (lf 1826911) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288703013) (lf 140754468700348) (lf 3288703013) (lf 3288703013)) (node (lf 139101174472877) (lf 3211631) (lf 139101174472877) (lf 139101174472877)) (lf 5302181903)) (node (node (lf 1677910035) (lf 1605796) (lf 1677910035) (lf 1677910035)) (node (lf 4058562945784431820814) (lf 3162371) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 1153027620231151776) (lf 1474612) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 132506252353737)) (node (node (lf 12953329817) (lf 16980484269) (lf 12953329817) (lf 12953329817)) (node (lf 1482805) (lf 3309863) (lf 1482805) (lf 1482805)) (node (lf 1468216364308684806) (lf 123158187999296) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 6375923735))) (node (node (node (lf 4764917767) (lf 68725718556749) (lf 4764917767) (lf 4764917767)) (node (lf 1384489) (lf 1024123) (lf 1384489) (lf 1384489)) (node (lf 68723839311931) (lf 3342667) (lf 68723839311931) (lf 68723839311931)) (lf 14631420108)) (node (node (lf 10134659219) (lf 778331) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 8255168575) (lf 7315365933) (lf 7315365933)) (node (lf 1564735) (lf 3342703) (lf 1564735) (lf 1564735)) (lf 8781650092566125265038)) (node (node (lf 188435) (lf 7584161865) (lf 188435) (lf 188435)) (node (lf 35737416622121) (lf 3252619) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734143692805) (lf 1835104) (lf 46734143692805) (lf 46734143692805)) (lf 1744981)) (node (node (lf 29140078370853) (lf 7584210991) (lf 29140078370853) (lf 29140078370853)) (node (lf 4026966052) (lf 3244331) (lf 4026966052) (lf 4026966052)) (node (lf 1646665) (lf 131956428636256) (lf 1646665) (lf 1646665)) (lf 6308806678)))) (node (node (node (node (lf 9798992004) (lf 123159866572952) (lf 9798992004) (lf 9798992004)) (node (lf 12148088997) (lf 62129856946257) (lf 12148088997) (lf 12148088997)) (node (lf 103366241058964) (lf 3178821) (lf 103366241058964) (lf 103366241058964)) (lf 360328107062231048)) (node (node (lf 22541666164743) (lf 139103053766869) (lf 22541666164743) (lf 22541666164743)) (node (lf 468400752277372936) (lf 68727731888189) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 11658630518499585720364) (lf 3195235) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 7315628109)) (node (node (lf 12147957909) (lf 53332622835744) (lf 12147957909) (lf 12147957909)) (node (lf 4228259887) (lf 7382745150) (lf 4228259887) (lf 4228259887)) (node (lf 516143) (lf 92369177608216) (lf 516143) (lf 516143)) (lf 62128917192777)) (node (node (lf 972865490711134356) (lf 1941613) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106114751783081) (lf 3244321) (lf 106114751783081) (lf 106114751783081)) (node (lf 117111478853765) (lf 131952670539816) (lf 117111478853765) (lf 117111478853765)) (lf 120960776315076))) (node (node (node (lf 11074084997) (lf 6376087635) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 508967238012370992) (lf 1368103) (lf 1368103)) (node (lf 4161159190) (lf 3227975) (lf 4161159190) (lf 4161159190)) (lf 972891882211819716)) (node (node (lf 40134925950981) (lf 15101305045) (lf 40134925950981) (lf 40134925950981)) (node (lf 96768365985928) (lf 141304224653533) (lf 96768365985928) (lf 96768365985928)) (node (lf 139100906021045) (lf 3211625) (lf 139100906021045) (lf 139100906021045)) (lf 7449747535)) (node (node (lf 14295670933) (lf 15906414757) (lf 14295670933) (lf 14295670933)) (node (lf 7449468967) (lf 141304157569248) (lf 7449468967) (lf 7449468967)) (node (lf 35738289143856) (lf 131951596797976) (lf 35738289143856) (lf 35738289143856)) (lf 132505178595529)) (node (node (lf 1318945) (lf 16980517101) (lf 1318945) (lf 1318945)) (node (lf 3959857203) (lf 3309861) (lf 3959857203) (lf 3959857203)) (node (lf 1630279) (lf 138550545711156) (lf 1630279) (lf 1630279)) (lf 990910679573102740))) (node (node (node (lf 2617319431) (lf 68725718605909) (lf 2617319431) (lf 2617319431)) (node (lf 1324083581899038726) (lf 1007667) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 4094124083) (lf 3244363) (lf 4094124083) (lf 4094124083)) (lf 972891882211803272)) (node (node (lf 110512261111941) (lf 6510338139) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315267629) (lf 139104060407996) (lf 7315267629) (lf 7315267629)) (node (lf 16980123837) (lf 3244399) (lf 16980123837) (lf 16980123837)) (lf 7449862223)) (node (node (lf 1677910023) (lf 15839297700) (lf 1677910023) (lf 1677910023)) (node (lf 11879702695) (lf 3187075) (lf 11879702695) (lf 11879702695)) (node (lf 1153027620096835744) (lf 1572928) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 696403)) (node (node (lf 15100813465) (lf 1135039063399170220) (lf 15100813465) (lf 15100813465)) (node (lf 32988906012708) (lf 3326247) (lf 32988906012708) (lf 32988906012708)) (node (lf 13893181639) (lf 131954281152576) (lf 13893181639) (lf 13893181639)) (lf 6308905030))) (node (node (node (lf 4765048839) (lf 12839366271999406669900) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 8389615707) (lf 22542605918217) (lf 22542605918217)) (node (lf 68723570860085) (lf 3178845) (lf 68723570860085) (lf 68723570860085)) (lf 6241787981)) (node (node (lf 99516071190675) (lf 778319) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 7449862207) (lf 15906250925) (lf 15906250925)) (node (lf 4362592315) (lf 3252619) (lf 4362592315) (lf 4362592315)) (lf 1712209)) (node (node (lf 188423) (lf 7584161833) (lf 188423) (lf 188423)) (node (lf 35737416605737) (lf 3293443) (lf 35737416605737) (lf 35737416605737)) (node (lf 1459208065542299652) (lf 1966192) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 50583239802948)) (node (node (lf 29139809902597) (lf 1648379043718479918) (lf 29139809902597) (lf 29139809902597)) (node (lf 12617949348) (lf 3309867) (lf 12617949348) (lf 12617949348)) (lf 57729259987013) (lf 123709622493385)))))
set_option maxRecDepth 65536 in
private def p2588322 : Prog := (q (q (q (q (q (q (q (q (w 0x7e21bfc29d0589 0xa540ef438183ae 0xa5416243838552 0xe1e07680f8870b) (w 0x432098c1310201 0x20405881470122 0xb5c16e82eb05fa 0xbae00282d505b6)) (q (w 0x7e21c4c297021d 0x10c003438b8532 0xe36076810e8087 0x7a21c7c1d703c1) (w 0xd0c18a4391809a 0xdc410183728727 0xe5e14a82c0872b 0x504162439983ee))) (q (q (w 0xe7603a83568737 0x432074c0e90165 0x7ba066c0d1019a 0x3b407d40d182c2) (w 0xe7e13782b882c3 0x66c17f83230635 0x6e41cc43a18162 0x4cc15a41b5836a)) (q (w 0x2c417183008373 0x11c024836c8603 0xe6603b835c86db 0xb121d1c1d703c5) (w 0x9bc14943a58542 0xbfe17f80b08527 0x55a036c06d0421 0x342108c075026e)))) (q (q (q (w 0x5940f540d18462 0xea61338252874f 0x4321d5c29d0559 0x59412a43ad8282) (w 0x66c1c98334875f 0xb6a1c9c27f066b 0x1417e83b1867e 0x2fc06180ae8767)) (q (w 0x4e405940bf84ee 0xec418b412f825e 0x3da09cc19b000a 0x8e40fb427781da) (w 0xed613382508763 0xb821dbc0ed0219 0xc1c0af42e185c6 0x66c18982e385ae))) (q (q (w 0xeee0eb81f68773 0xeda1dec29d0551 0x56412a43bf8282 0x98407180a68783) (w 0x8e402d81fc8787 0xf1e0e38246878b 0xb6e16e82db0009 0x95413381590705)) (q (w 0x16c0fd42dd84a6 0x46008808c8707 0xaa219ec3010679 0xccc13643c9834a) (w 0x9b60cd831305ae 0x2c204cc0990165 0x1ec1e043338766 0xbf617e80b08767))))) (q (q (q (q (w 0x94a18bc3170335 0xa5c16243c184ea 0xb5c16a80048797 0x1417182d485af) (w 0xb8e0eb81fa85ab 0x90a0b6c16d04a9 0x5940f343cd8472 0xf461cd8356879f)) (q (w 0x26a1e9c33d04fd 0x71c1af409b81b2 0x95e0ac825681b3 0x6321eac29d0581) (w 0xaca0e5c0310396 0xb8400243d784de 0xf66018818c85c3 0xac6158826f06ed))) (q (q (w 0x7a20cac1d50329 0x4b405943db845a 0xa7416140b3826a 0x98c12f837a825b) (w 0x11e0238130826b 0x12098c23f0369 0xb6400241b585be 0xb6617c80b0800b)) (q (w 0x66a058c2fb0161 0xc540cd42df8626 0xbee18c819a85f3 0x66a189c31b0335) (w 0xca4126419b863a 0xc66196824c862b 0x93218dc3270499 0xc94126431d8656)))) (q (q (q (w 0xb661a082d8849b 0x93216fc34105bd 0xd0c002424d8682 0x2c61a180b0800b) (w 0xc6a17cc34305f1 0xcfc176431b8686 0xbce19f82f285db 0xcc2187c33f061d)) (q (w 0xcfc18a4325867e 0xc2619c8308862b 0xba217dc33905f5 0xc8c18542e98646) (w 0xc4619183108617 0xc4a0dac3230369 0xc1417b43138646 0x72e13081ca85ef))) (q (q (w 0x1fc07880ef0665 0xb6a182c0fd01f2 0x7e40fe81db02e6 0xc9e0ac81ec8647) (w 0xe92194c1c70319 0x6940f2432b846e 0xcb6079810e834b 0xa64087405380a6)) (q (w 0xcce01280a88663 0xce6119804f03d1 0x44214bc2970219 0xc0c093433f8126) (w 0x324161412785b2 0x31c0628297018e 0xa5e15182c4818f 0xcc0c54341827e)))))) (q (q (q (q (q (w 0x91c0d782c08687 0x27c088437b8476 0xcde19b827e813f 0xb0a1eec23b0589) (w 0xa7c15643df8546 0x37406f82fe87c3 0x73c0e9819c81bb 0x8ec11b831683a7)) (q (w 0x7ae02281ea846f 0x7ba11dc25d06cd 0x164170436782ca 0x4c40dd43e380aa) (w 0xd9a098c27b02e2 0x83c0f041bb83fe 0x8041c8420f8416 0xe46043810684f7))) (q (q (w 0xae2061c0c30119 0x3ac10842b9826e 0xf9614e839a8423 0x7ba1f3c0ed0535) (w 0x9bc129422b8456 0xf9611c83e487d3 0x53a1b3c04d06cd 0x59412843eb8282)) (q (w 0xd9e101836687db 0x30e12a80c304a1 0xe9a1f7c1d5032d 0x99c14840418082) (w 0xb241cf43f1856e 0x21c01f810287e7 0x40e1c58110807f 0x3a207fc08701fd)))) (q (q (q (w 0x30400840e781ce 0x9bc1cf825304a2 0x30603883448023 0x3a60e681d10339) (w 0xbb402f833f0101 0x20617f82fd036a 0x17c088801f03f5 0xbb610983aa839b)) (q (w 0xb021c5c39703f1 0x3fa1cbc29d0472 0x80c1d3412b8256 0xfde0cf822287eb) (w 0xdec0d582950761 0x10610180408357 0x4c60e1823f0261 0x4ec0e1c2330569))) (q (q (w 0xdee18c829a856b 0x4321fcc05b0701 0x6121fdc115022e 0x16c0314327864e) (w 0xffe189831c87fb 0x100602e80f30221 0x100e10e83c903bd 0xa3a041c0b50105)) (q (w 0xb02062c0c5019e 0xb0a147c2a1047a 0x8fc1d043898712 0x3bc07c4405847a) (w 0x91c0cf824481df 0x10260e083a0880f 0xfdc17dc2fb0641 0x102e11f82c687ef))))) (q (q (q (q (w 0x103616f831f043d 0x4e2207c0c904fd 0x80c0f7415b82b6 0x43a025c1670096) (w 0x5d20b3c0ed00b6 0x1aa208c317061e 0x95a01ec069007a 0x9ac1d0406b80f6)) (q (w 0x104e0b7825a84af 0xa6608882990705 0x7e220ac1db0535 0xf2c086441780ba) (w 0x16c1988382821b 0xa7c10b82a88663 0xf2e14e82aa853f 0x632077c11f01dd))) (q (q (w 0x5641d144198066 0x6400b82988837 0x2c4178401780b6 0xaa40cf828c8033) (w 0x6404b429984d2 0x50c09f82fe8033 0xbc60eb8402827f 0x18a201c08f0225)) (q (w 0x2a2013c02700b2 0x6cc1ea4059801a 0x107e11f81f7083b 0x4fc11f840f07bd) (w 0xf8610b83e0827f 0xb541a181ad0335 0x1560fa805507c6 0x20e0528083014d)))) (q (q (q (w 0xd0e005818105a9 0x6c400581810771 0x83c031c1fb00c6 0x7840f181a30702) (w 0x154031418183ae 0x78c0d1820f004e 0x9e1fc81d703c2 0x8fc14e82f10335)) (q (w 0xb41fe4055847a 0x4240414027804e 0xc64177820d0536 0xa6c188831c805b) (w 0x18e0cc820d02ea 0x6660ae81710271 0x18c20881b30815 0x34052810b0212))) (q (q (w 0x7402e834305aa 0x6d401640638346 0x75c0ae819905c2 0x68c00e805d0686) (w 0xe040eb81f700c6 0x4cc1668156805b 0x78401681e280c7 0x2c02c402d83ae)) (q (w 0x18e03c806280b3 0x1e603e812101f9 0xb140d982a10335 0x5141d24157858e) (w 0x1f416a82eb0332 0x74076805d02c2 0x78c0d1838103ee 0x5820ccc1d703c2))))))) (q (q (q (q (q (q (w 0xb40cc82d580fe 0x6660a28296805b 0xbae076807d05d5 0xd0e15181150589) (w 0xb7c184817102bd 0x68c110831f0642 0xc860b883fe8613 0xc840af824d060d)) (q (w 0x68c18482a70536 0xc1e18e829a849b 0xc8610e8217062d 0xe960ac826f04a1) (w 0xb2616482cb06e9 0xc7c0fd805d05ad 0x8e40d182210612 0xb540f081e3041e))) (q (q (w 0x8860eb80ed039a 0x43c16bc2bd06f5 0x886110802c8613 0xdee0b980290311) (w 0x7ec02e82e10631 0x864153824d0536 0x7840f1820f01f2 0x75c07681cd05aa)) (q (w 0xc1a110c221005a 0xc2c177424d8576 0x6c0c5808302be 0x6c40d681fb002a) (w 0x6c0fd40158002 0xbbc0b980290106 0x400a83130772 0x5615e829a8003)))) (q (q (q (w 0x372041c05d0659 0x2a406f80e3027e 0xcec170800d0016 0x8fc00083130336) (w 0x20a06fc1410106 0xac200ac0f3002a 0x4240fd40f38372 0x57400580a502ea)) (q (w 0x5414d82e1001a 0x42611f81d7063a 0xb84006800b0149 0x18c1bb40a58802) (w 0x3cc164834f06fa 0x2c05480db01c2 0xa8c1708405001a 0x24418e8109002a))) (q (q (w 0xbe40cd830d014a 0x8fc0eb80010626 0x84c107835501be 0x75c0f081e30346) (w 0x9d4046400b86c2 0x41878108802b 0x75c02a83210626 0xb411f823d0442)) (q (w 0xe3c0f1821d053a 0x9c11c800b03ae 0xa6a000c221005a 0x3b40e6400b87fe) (w 0xb601c83ee804f 0x95202ac00106a5 0x2960ac8063810e 0x36e10280390329))))) (q (q (q (q (w 0xe4206fc17303f5 0x81401640f38276 0x37e02f80de805b 0xd82084c05b0301) (w 0x57e1c7813f8432 0x20c04bc0cb012d 0x25c08841818802 0x5740f14097821e)) (q (w 0x56e0ae815a832b 0x2960eb80a503c5 0x67c0c6405580aa 0x15602a835482bb) (w 0x6e6161840f029d 0x84201ac035000d 0xbdc16b41cd8596 0x75c0fa8097021e))) (q (q (w 0x67c0c2420f81da 0x174170815b0336 0x410781fb032a 0x8f402a81d7004e) (w 0xc440ba4185847e 0x8fc0fa809705ea 0x68c0068138812f 0x7ec02e81e301f6)) (q (w 0x8f411f8185012e 0x75c01380ed0002 0x51c0ab400180aa 0x2e417082db05fa) (w 0xe1c07d8343001a 0xe0402e81e30346 0x9c07680010776 0x75c0f0805503ae)))) (q (q (q (w 0x9e05e81268003 0x2141e0405581a6 0x35c09780fe810b 0x25e04380ad015e) (w 0x95a056c23906fd 0x4dc1b440af84d2 0x3ee13c825a81af 0x3fe044816904b1)) (q (w 0x3ea097c07b04a5 0x1fc17540fb82de 0x4ce09983548273 0x56128801504a9) (w 0x55e0b4808b04a9 0x2ce05982830525 0xd4a0bac13506c9 0xd3a0c2c35f04be))) (q (q (w 0xfa20cac34704be 0x264055419f810e 0x4ac043808501ce 0x26607580b2810b) (w 0xe8a055c2cb06bd 0xecc0b040b3874a 0x23c07d40e78746 0x3ee0a18304811f)) (q (w 0x3da095c13901ed 0xc0c0414380fa 0x4ec02781008007 0x606071835e8203) (w 0x5d609a823b02e9 0xec4086808f058d 0x614000410d8472 0x7d60a0810c83c7)))))) (q (q (q (q (q (w 0x1a059c0b303c5 0x39c1aa41fb82f6 0xae2059c0b3014a 0x6ac12340e78466) (w 0x226044816c8357 0x53608c814d07e1 0xe2413c84130661 0x5b602d840300b6)) (q (w 0x5c05c81150031 0x4441fe83870196 0x16c076816102ce 0x23e047838a802f) (w 0x5a0b3c3c50206 0x16c0768161013e 0x59a04fc3fd06aa 0xd120b3c23900b6))) (q (q (w 0x31406a409f813e 0x51c06680c704fa 0x71c094830305b2 0x31611c834304ba) (w 0x31e11c83850219 0x17c088801f03f9 0x33601782da803f 0xe2c19181b3066d)) (q (w 0x50406340d583fa 0x3b403e8080818f 0x8f40ec81f880fb 0x4360ed84168103) (w 0xa40fe801b0785 0x2441db402982e6 0x3ec0a74111828e 0xc4053407980f2)))) (q (q (q (w 0xe6412440fb81ca 0x80402483da8253 0x32c180420f813e 0x1004041810d0612) (w 0x3b409c81db00ba 0x1760b083870172 0x17402fc05f067d 0x6d4126405d81da)) (q (w 0x43c041809303e2 0x5141fd83df0686 0x3b40b0807f00ba 0x20e107835c80bb) (w 0x79a049c26f07d9 0x51409540cb844e 0x4ae076805f021a 0x3dc02f82970271))) (q (q (w 0x17e076810d0256 0xd7c11982b50021 0x3de09b83568023 0x27a06bc13b01ad) (w 0x17402f412b81ea 0x3dc0e1405d8472 0x38c014807880bf 0xebc1ac40298472)) (q (w 0xd4c07e807b0052 0xd5402f81190022 0x461ae81c3056a 0x7a2014c2fb0445) (w 0x12c00a40798406 0xd5a00ac16506ce 0x904008804b8596 0xb04069827e81ef))))) (q (q (q (q (w 0x7e400e8410826f 0x364123401d83ee 0x1741b540d981ee 0x1240f7405d8202) (w 0x1740b282030273 0x6d602d834c80bb 0xebc03d83330321 0xa2c02e81b502ca)) (q (w 0x7e40b780d906be 0xfdc0ec828f03ee 0x91c10981bf0356 0x3dc05982a5048a) (w 0x101a02ec23906a6 0x5202ec05d0472 0x5d40b28251055e 0x9bc1f68370802b))) (q (q (w 0x59c0ca40d98596 0x17413180d9002a 0x56120801106a6 0x176133806b0151) (w 0x1ca026c04d06a9 0x72c01782db05ce 0xa40d1837b0652 0x29a035c1d903b6)) (q (w 0x14058802f01c2 0xb9407d8072800b 0x4340858145000a 0xf6402e8290800b) (w 0x192018c0e50062 0x2c41a180fd06da 0x284012807305ca 0xa44194827d01c2)))) (q (q (q (w 0xa40d381a3051a 0x1ac0fc805100de 0x1840e382430262 0x12012c2a50166) (w 0x94195828f01a6 0x7dc0fc81730062 0x71c121813100d6 0x5405982a50156)) (q (w 0x904008835300c2 0x7cc06a40058472 0x34c0c68327005e 0x5641c282950582) (w 0x141ab401583da 0x81c19c809e800b 0x9040be8005004b 0xbe1208024800b))) (q (q (w 0x59410182330271 0x16002803186b2 0x59404f804f03d9 0x161198005005e) (w 0x90400882cb0309 0x98c06c8376805f 0x14017836304be 0xe6a002c2410022)) (q (w 0x6ac014402f841a 0xbc20380b3054a 0xb4a017c005048a 0x8e4017405d850a) (w 0x7d40248014805f 0x2a200ac353000a 0x60c1a080dd025e 0x3340c4406584de)))))))) (q (q (q (q (q (q (q (w 0x76c0f6815906f6 0xc5c024806503ee 0x540e081c50626 0xe6a00ac353000a) (w 0x8cc00280150542 0x561af809306b2 0x904008814900b9 0xbc0608005002a)) (q (w 0xd6200ac239000a 0x12403c835304c6 0x9200ac0150466 0x54120826f07da) (w 0x524120801105a6 0x460e68005800a 0xa9401482a107a1 0x101c00880158166))) (q (q (w 0xd7c12282470382 0x441ab4025878e 0x2e40624011818e 0xa941af838702c2) (w 0xd52014c0ed0022 0xa41b680d70722 0x532014c0050166 0x71c12183870426)) (q (w 0x94014801106be 0xdb407983548023 0xc400280b30022 0x46080809f0472) (w 0x14165809907ad 0x7ec0c9402586be 0x80c01c804102ca 0x141ac80298112)))) (q (q (q (w 0x27c012801104ba 0x9140d58014804b 0x560128239080e 0x12012c25d06b1) (w 0xdda017c015033e 0x2141b84031810a 0x21c1d7803104ba 0xfc01a80968063)) (q (w 0xd3201fc34f006b 0xd601f825d006a 0x21c04483af02ce 0x540178011000a) (w 0xd5c16580e6802b 0xd7a017c0c704de 0x27c012c029004a 0xbc00880050062))) (q (q (w 0x4401780248053 0xebc01a4025800a 0x9404f80870112 0x54017802900e2) (w 0xd74002c011000a 0x5616683568023 0x412012c08706a9 0x20a014c2b7049e)) (q (w 0x5402f4005800a 0x8b413d40158022 0xc609d8004805f 0xd1401981810151) (w 0x41c0ba807b06a6 0xbc116803107e6 0x13c0088015000a 0xa200ac359000a))))) (q (q (q (q (w 0x18c008822d0276 0x140278015000a 0x3a40bd818e802b 0x6ec0658045000e) (w 0x22c008822d03fe 0x541d78165000a 0x46139808c800b 0x66a00ac1250285)) (q (w 0x5141ef4029842a 0xc61388250805f 0x2fa01ac22903d1 0x5a407f819703a2) (w 0x10611781e8807f 0x92a022c16b0455 0x51c093405d85da 0x384148405f828a))) (q (q (w 0x50402f406384c2 0x19609b82c480bf 0x454154805507a9 0x1c414e837f0756) (w 0x34c19e4055848a 0xa3c1bf80650686 0xd6a032c29d047a 0x454013406b8166)) (q (w 0x69c19a4027855a 0xa741d582ab0372 0x6dc14e82ad0416 0x1022038c12d06fe) (w 0x101c1228247042a 0x53c05b82aa80f3 0x34c1ea40838246 0x8404d408586fe)))) (q (q (q (w 0xfa010c25b037a 0x106c0c9403f806e 0xf401f80070046 0x814059803900d2) (w 0xd82011c07703c6 0x8c1a240398166 0xc841b040238212 0x5640ef81f7047e)) (q (w 0x2cc06d802d02de 0xf9a016c02303ae 0xb41a88349053a 0xbe2016c1d70166) (w 0xc94016403d847e 0x274132832f0636 0x40be80a5050a 0x8f401e402d8046))) (q (q (w 0xdbc14e83f905e2 0xcbc05280170166 0x8c142809d04ca 0x5e016817d0002) (w 0x107c00e83b5053d 0x44128402d83ae 0x8f41dc800904aa 0x5f41d18159005a)) (q (w 0xa7417880170046 0x2cc1b081d7083e 0x460bb80208013 0x1a010c1630061) (w 0x8d4208801300da 0x8240eb83f90706 0xa74178817d068a 0x78410981d7083e)))))) (q (q (q (q (q (w 0x814094401383ae 0x84c00e82350026 0x5f4120820903c2 0xa74178802303aa) (w 0x42009c1d7083e 0x7411a819d0502 0xbc401181d502fa 0x460eb841f053a)) (q (w 0xf8414f80bd00c9 0xe420f80130022 0x75c00481570042 0x2600b8023050a) (w 0xb8c005803b02b5 0xe8c0f0817f042e 0x2e00082f103ae 0x241ac81d701bd))) (q (q (w 0x107c14e800a8023 0x241ac801103ae 0x9da004c0b306c2 0x2e09283cb0176) (w 0xc7c057821f0779 0x864156401185be 0x45c08a810e8027 0x760d8841c802f)) (q (w 0x860d781ad07a9 0x212011c22504f5 0x3c1d7402d8472 0x9c1de400f8186) (w 0x6841544027853a 0x18a018c21b0486 0x68c1e4403984d6 0xf600283608077)))) (q (q (q (w 0x105201fc179031d 0x241ad406381e2 0x11e023835480cb 0xdca034c0b302bd) (w 0x1241fa406d8166 0x8fc0a3801080ef 0xf54096802f0532 0xd52008c29d051e)) (q (w 0x71c01c402f809e 0x13e08283548073 0xd52042c15706a9 0x8c1aa408783d6) (w 0x3e07a800e8047 0x226010801d0315 0x7f2020c2010081 0x5b415f8103011e))) (q (q (w 0xe5c008408b80b6 0x2360e981968023 0x3e0b28037001d 0xde0ce81cf007d) (w 0x8a401b8043074d 0xfe0b283cf0462 0x8a401f800f0119 0x1a007c165079e)) (q (w 0x34401a8037010a 0x5940078087005e 0x1c0ff835c800f 0xe2c00e8392800f) (w 0x51c10d8215078a 0x16c11c80ad077a 0x99c1428077068a 0x59c1a8400f800e))))) (q (q (q (q (w 0x1c03b826f001e 0x7e2003c16504a2 0x3e1c981d900b6 0x49a01ac0b504ed) (w 0x15c00b8113012a 0xedc00d838c802f 0x9601283528037 0xc9a01bc07706b1)) (q (w 0x12402040218042 0x860b88020807f 0x52c1de82870259 0x6fc125805d0426) (w 0x1c1ac404180de 0x10e0238344800f 0xd4a02bc07f00f9 0x4008405d81d6))) (q (q (w 0xdc403b83728003 0xc40d9800e8023 0x8e40168397078a 0x340b0400f853a) (w 0xe1c08f8056801b 0x4cc159405782c2 0x86401282dc80df 0x1fe035836080fb)) (q (w 0xe179800305b5 0x5202cc05903c9 0x2f4154401581da 0x3241e94085855a) (w 0xdd410c8378810f 0x47c09282fc811b 0x24e01f8344811f 0x6204ac3a90795)))) (q (q (q (w 0xd41f5401b8036 0x6c1df40358242 0x86c014401b8282 0x1e003835e8053) (w 0x4aa01fc03f0255 0xfc1ae40498092 0x261ae800906b6 0x6c0678239058d)) (q (w 0xd41d680f90236 0x6e0a080ed0012 0x74014403586ae 0x72401583cd030e) (w 0x4ac030807900e6 0xb417f82e90602 0x3411c81990016 0x341ca8066801b))) (q (q (w 0xe74001810300a2 0x2c1c3808f0032 0x4ac1bc8049005a 0x3b400f800503ba) (w 0xe00482390332 0x54c0aa805d059d 0xe1c03a813d0232 0x4ac11c824106fe)) (q (w 0x6c00183610017 0x22001c0050012 0x1fc01a82a50016 0x18c02b40038006) (w 0x44407782fd062a 0xf40018015053a 0x1613180368007 0x26034800306b5))))))) (q (q (q (q (w 0xc004806506b9 0x13c08c80948007 0xc012803d009a 0x241f2834a8013) (w 0x24c1ae4009807a 0xc02140098012 0xf2004c0090017 0xe41c9400d87ca)) (q (w 0x84c10a80210742 0x5140a38031004e 0x4413180ad07aa 0xa740ee8239001a) (w 0x36001804d007a 0x244051807b009d 0x46408e808707a6 0xa7409680710106))) (q (q (w 0x14008c0030282 0x8c0ce81a9050a 0xf4100804d008a 0x2bc14840058006) (w 0x5441f58041023a 0x8d411e827d01c6 0x4d41bf812d0022 0x1dc152800505a2)) (q (w 0x114011819d0352 0x341ae8201009a 0xd5c0018141007a 0x1600583450012) (w 0xf2c08c802f009d 0x9401e825304ce 0x22c00040098006 0x103401d815c8003)))) (q (q (q (w 0x68401d84188017 0xa741de808504da 0x224007800b04c6 0x77400382630066) (w 0xf402d8081053a 0x1c12f8000800f 0x60028009007a 0x2341c7400586b6)) (q (w 0x11c036824106e6 0x31c1a280030002 0x35c025839e800f 0x31c0028213027e) (w 0x69413640098006 0xef402f832b07ba 0xd8414e8013010a 0xc0048005050a))) (q (q (w 0x2e06383568013 0x9bc00582cb00dd 0x1f2004c0030012 0x2e00283610006) (w 0x5c16d828900b1 0x17c11b8053025a 0x97c042826900aa 0xd7c14e83ab077a)) (w 0x2c09f800306c2 0x1c0638009000a 0xe1ae800100d6 0x1800100c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2588322 : (runProg 5 (evenMask 217) (s2588322,get4 s2588322 0) p2588322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  intro h10 h14 h15 h28 h44 h51 h58 h59 h64 h79 h92 h114 h116 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u115 := (R (R (R Z3974 u15 15) u51 51) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R u123 (R u121 (R u115 Z3027 115) 121) 123)
  have u127 := (R u123 (R u121 (R u115 Z3036 115) 121) 123)
  have u107 := (R u123 (R u121 (R u115 Z3039 115) 121) 123)
  have u91 := (R u123 (R u121 (R u115 Z3040 115) 121) 123)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u27 := (R (R (R Z3965 u15 15) u79 79) u91 91)
  have u43 := (R (R (R Z3971 u15 15) u79 79) u107 107)
  have u60 := (R (R (R Z3978 u15 15) u79 79) u124 124)
  have u63 := (R (R (R Z3980 u15 15) u79 79) u127 127)
  have good : Claims4 f s2588322 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2262,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z906 u17 17) u50 50),(R u115 Z2838 115),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z3525,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,Z1822⟩,⟨⟨(R u65 Z126 65),(R Z2353 u14 14),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1001,(R u63 (R u57 Z3117 57) 63),Z1001,Z1001⟩,⟨Z1511,Z3746,Z1511,Z1511⟩,(R u37 Z1908 37)⟩,⟨⟨Z489,Z2435,Z489,Z489⟩,⟨(R u85 Z1107 85),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z3866,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,Z2016⟩,⟨⟨Z565,Z2666,Z565,Z565⟩,⟨Z1195,Z3327,Z1195,Z1195⟩,⟨Z1749,(R (R Z3979 u15 15) u79 79),Z1749,Z1749⟩,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170)⟩⟩,⟨⟨⟨Z35,Z2276,Z35,Z35⟩,⟨(R u114 Z925 114),Z2863,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R u27 Z1355 27),Z3637,(R u27 Z1355 27),(R u27 Z1355 27)⟩,(R (R Z1842 u44 44) u164 164)⟩,⟨⟨Z151,(R u78 Z2362 78),Z151,Z151⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R Z1524 u14 14),Z3769,(R Z1524 u14 14),(R Z1524 u14 14)⟩,Z1958⟩,⟨⟨(R u78 Z498 78),Z2483,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u21 Z1133 21),Z3304,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1606,Z3923,Z1606,Z1606⟩,Z2029⟩,⟨⟨(R Z616 u92 92),Z2767,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1219,Z3473,Z1219,Z1219⟩,⟨(R u114 Z1754 114),Z4035,(R u114 Z1754 114),(R u114 Z1754 114)⟩,(R (R Z2166 u105 105) u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2325 u105 105) u125 125),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z941 27),(R (R Z2885 u64 64) u184 184),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z3649,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,(R Z1867 u116 116)⟩,⟨⟨Z160,(R u78 Z2373 78),Z160,Z160⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z3205 u122 122) u125 125),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u78 Z1538 78),Z3795,(R u78 Z1538 78),(R u78 Z1538 78)⟩,(R u37 Z1969 37)⟩,⟨⟨Z512,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z512,Z512⟩,⟨(R u21 Z1143 21),(R (R Z3312 u124 124) u127 127),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3938,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,Z2048⟩,⟨⟨Z796,(R u114 Z2791 114),Z796,Z796⟩,⟨(R u57 Z1245 57),Z3500,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z1770 43),Z4067,(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u43 Z2183 43)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2341,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u115 Z969 115),(R u57 Z2928 57),(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1500,Z3666,Z1500,Z1500⟩,(R u37 Z1879 37)⟩,⟨⟨Z187,(R u63 (R u43 Z2388 43) 63),Z187,Z187⟩,⟨(R u21 Z1081 21),(R Z3210 u122 122),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1544,Z3823,Z1544,Z1544⟩,(R u37 Z1974 37)⟩,⟨⟨(R u43 Z521 43),(R (R (R u114 Z2593 114) u116 116) u122 122),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u85 Z1167 85),Z3319,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1712,(R (R Z3969 u15 15) u79 79),Z1712,Z1712⟩,(R u57 (R u43 Z2076 43) 57)⟩,⟨⟨Z822,Z2806,Z822,Z822⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z3517,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩,⟨Z1798,Z4077,Z1798,Z1798⟩,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2264,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z908 u17 17) u50 50),(R u115 Z2839 115),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z3598,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,Z1825⟩,⟨⟨(R u65 Z129 65),(R Z2354 u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u63 (R u57 Z3118 57) 63),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1515,Z3756,Z1515,Z1515⟩,(R u37 Z1910 37)⟩,⟨⟨(R u78 Z492 78),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u85 Z1109 85),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u63 Z1562 63),Z3868,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2017⟩,⟨⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u60 Z2667 60),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z1200,Z3328,Z1200,Z1200⟩,⟨(R u114 Z1750 114),Z4019,(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z2278 37),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z929 114),Z2869,(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R u27 Z1358 27),Z3639,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R (R Z1843 u44 44) u164 164)⟩,⟨⟨Z154,Z2366,Z154,Z154⟩,⟨(R (R Z1037 u92 92) u116 116),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨Z1527,Z3773,Z1527,Z1527⟩,(R u37 Z1959 37)⟩,⟨⟨Z500,Z2485,Z500,Z500⟩,⟨(R u21 Z1140 21),Z3305,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1609,Z3925,Z1609,Z1609⟩,Z2030⟩,⟨⟨(R Z617 u92 92),Z2768,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1226,Z3488,Z1226,Z1226⟩,⟨(R u114 Z1755 114),Z4038,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R (R Z2167 u105 105) u122 122)⟩⟩,⟨⟨⟨Z88,Z2329,Z88,Z88⟩,⟨(R u27 Z944 27),(R Z2907 u116 116),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z3661,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,(R Z1868 u116 116)⟩,⟨⟨Z161,(R u78 Z2374 78),Z161,Z161⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z3206 u122 122) u125 125),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1539,Z3810,Z1539,Z1539⟩,(R u37 Z1970 37)⟩,⟨⟨(R u27 Z515 27),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u21 Z1144 21),(R (R Z3315 u124 124) u127 127),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R Z1653 u92 92),(R (R Z3963 u15 15) u79 79),(R Z1653 u92 92),(R Z1653 u92 92)⟩,Z2049⟩,⟨⟨(R (R Z798 u14 14) u15 15),(R u114 Z2792 114),(R (R Z798 u14 14) u15 15),(R (R Z798 u14 14) u15 15)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3501,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u43 Z1774 43),Z4068,(R u43 Z1774 43),(R u43 Z1774 43)⟩,(R u43 Z2185 43)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2343,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z983 u81 81) u91 91),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨Z1501,Z3668,Z1501,Z1501⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨⟨(R u1 Z420 1),(R u63 Z2390 63),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u21 Z1083 21),(R u63 Z3225 63),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u78 Z1545 78),Z3824,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R Z1983 u167 167)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R u115 (R Z2643 u113 113) 115) u116 116),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1182,Z3321,Z1182,Z1182⟩,⟨Z1723,(R (R Z3970 u15 15) u79 79),Z1723,Z1723⟩,(R u57 (R u43 Z2080 43) 57)⟩,⟨⟨Z883,(R u63 Z2814 63),Z883,Z883⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z3519,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R u115 Z1801 115),Z4110,(R u115 Z1801 115),(R u115 Z1801 115)⟩,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2267,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u114 Z922 114),Z2859,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3613,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R (R Z1839 u44 44) u164 164)⟩,⟨⟨Z141,Z2356,Z141,Z141⟩,⟨(R (R Z1013 u28 28) u148 148),Z3158,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1518,Z3765,Z1518,Z1518⟩,(R u37 Z1911 37)⟩,⟨⟨Z495,(R (R (R Z2458 u44 44) u64 64) u176 176),Z495,Z495⟩,⟨(R u21 Z1130 21),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R (R Z3919 u15 15) u79 79),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,Z2022⟩,⟨⟨(R Z612 u92 92),(R (R Z2670 u50 50) u51 51),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1201,Z3470,Z1201,Z1201⟩,⟨(R u114 Z1752 114),Z4022,(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z2284 37),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z930 u81 81),(R (R Z2880 u64 64) u184 184),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z3644,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,(R (R Z1844 u44 44) u164 164)⟩,⟨⟨Z155,Z2367,Z155,Z155⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1530,Z3774,Z1530,Z1530⟩,(R u37 Z1960 37)⟩,⟨⟨Z501,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),Z501,Z501⟩,⟨(R u21 Z1141 21),Z3306,(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨Z1620,Z3928,Z1620,Z1620⟩,Z2042⟩,⟨⟨(R u78 Z651 78),(R (R Z2776 u50 50) u53 53),(R u78 Z651 78),(R u78 Z651 78)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3491,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u114 Z1758 114),Z4039,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R (R Z2168 u105 105) u122 122)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2332,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z953 27),(R u57 Z2924 57),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u21 Z1449 21),Z3663,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R Z1869 u116 116)⟩,⟨⟨Z175,Z2382,Z175,Z175⟩,⟨(R u21 Z1077 21),(R (R Z3207 u122 122) u125 125),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1541,Z3820,Z1541,Z1541⟩,(R u37 Z1971 37)⟩,⟨⟨(R u43 Z516 43),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1154 u151 151),Z3317,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R Z1655 u92 92),(R (R Z3964 u15 15) u79 79),(R Z1655 u92 92),(R Z1655 u92 92)⟩,Z2054⟩,⟨⟨(R u78 Z815 78),(R u114 Z2797 114),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1288,Z3505,Z1288,Z1288⟩,⟨(R (R Z1788 u33 33) u51 51),Z4070,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u43 Z2188 43)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2346,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z989,(R u63 (R u57 Z3106 57) 63),Z989,Z989⟩,⟨Z1504,Z3670,Z1504,Z1504⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨⟨(R u65 Z434 65),(R u63 (R u43 Z2394 43) 63),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1085 21),(R u63 Z3227 63),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1553,Z3825,Z1553,Z1553⟩,Z2009⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R u60 Z2664 60),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1187,Z3322,Z1187,Z1187⟩,⟨Z1727,(R (R Z3972 u15 15) u79 79),Z1727,Z1727⟩,Z2117⟩,⟨⟨Z894,(R u63 Z2815 63),Z894,Z894⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z3521,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩,⟨Z1818,Z4137,Z1818,Z1818⟩,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z2274 u107 107) u124 124),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u114 Z924 114),Z2862,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R (R Z1340 u92 92) u122 122),Z3632,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,(R (R Z1840 u44 44) u164 164)⟩,⟨⟨Z149,Z2361,Z149,Z149⟩,⟨(R (R Z1014 u28 28) u148 148),Z3168,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R Z1521 u14 14),Z3767,(R Z1521 u14 14),(R Z1521 u14 14)⟩,(R u37 Z1913 37)⟩,⟨⟨(R u78 Z497 78),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u21 Z1131 21),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z3922,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,Z2028⟩,⟨⟨(R Z614 u92 92),Z2753,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1213,Z3471,Z1213,Z1213⟩,⟨Z1753,Z4030,Z1753,Z1753⟩,(R (R Z2164 u105 105) u122 122)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 Z2287 37),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,(R (R Z2884 u64 64) u184 184),Z936,Z936⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z3645,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,(R Z1865 u116 116)⟩,⟨⟨Z157,(R u78 Z2368 78),Z157,Z157⟩,⟨(R (R Z1041 u92 92) u116 116),Z3198,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨Z1533,Z3794,Z1533,Z1533⟩,(R u37 Z1961 37)⟩,⟨⟨(R u78 Z504 78),(R u114 Z2586 114),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u21 Z1142 21),(R (R Z3311 u124 124) u127 127),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3936,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,Z2043⟩,⟨⟨Z777,(R u114 Z2790 114),Z777,Z777⟩,⟨(R u57 Z1242 57),Z3495,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1765,Z4048,Z1765,Z1765⟩,(R Z2169 u122 122)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2335,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z959 u17 17) u51 51),(R u57 Z2925 57),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u21 Z1452 21),Z3665,(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R Z1870 u116 116)⟩,⟨⟨Z183,(R u63 Z2385 63),Z183,Z183⟩,⟨(R u21 Z1080 21),(R (R Z3209 u122 122) u125 125),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u78 Z1542 78),Z3821,(R u78 Z1542 78),(R u78 Z1542 78)⟩,(R u37 Z1972 37)⟩,⟨⟨(R u27 Z520 27),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u85 Z1156 85),Z3318,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R Z1658 u92 92),(R (R Z3966 u15 15) u79 79),(R Z1658 u92 92),(R Z1658 u92 92)⟩,(R u57 (R u43 Z2067 43) 57)⟩,⟨⟨(R u78 Z816 78),(R Z2803 u117 117),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z3506,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u115 Z1797 115),Z4075,(R u115 Z1797 115),(R u115 Z1797 115)⟩,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z2351 u14 14),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,(R u57 Z3111 57),Z992,Z992⟩,⟨Z1507,Z3742,Z1507,Z1507⟩,(R u37 Z1907 37)⟩,⟨⟨Z488,(R u63 (R u43 Z2399 43) 63),Z488,Z488⟩,⟨(R u85 Z1106 85),(R u63 Z3231 63),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u63 Z1557 63),Z3854,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2011⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R u60 Z2665 60),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1193,Z3325,Z1193,Z1193⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z3977 u15 15) u79 79),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨Z897,(R (R Z2829 u51 51) u53 53),Z897,Z897⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z3524,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,Z1821,Z2260⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2588322 ok2588322)
