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
private def s2588322 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906480325) (lf 123156577386536) (lf 57349)) (node (lf 118757994471574) (lf 12839492374438441861196) (lf 118757994471574) (lf 118757994471574)) (node (lf 8781505959783715618958) (lf 8389615707) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16980123837) (lf 3309867) (lf 16980123837) (lf 16980123837))) (node (node (lf 4764917767) (lf 53331750395977) (lf 4764917767) (lf 4764917767)) (node (lf 1351717) (lf 53332622934048) (lf 1351717) (lf 1351717)) (node (lf 132504104607919) (lf 8255299679) (lf 132504104607919) (lf 132504104607919)) (node (lf 35738289045536) (lf 3342663) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 79791760533807327459983364) (lf 120960776315076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95668787273862) (lf 1621357445551554600) (lf 95668787273862) (lf 95668787273862)) (node (lf 12617949348) (lf 3195139) (lf 12617949348) (lf 12617949348)) (node (lf 954875284611965060) (lf 3211625) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 5704687621) (lf 123709622395033) (lf 5704687621) (lf 5704687621)) (node (lf 7315267629) (lf 16175194287) (lf 7315267629) (lf 7315267629)) (node (lf 35738221977645) (lf 3244321) (lf 35738221977645) (lf 35738221977645)) (node (lf 972891882211819656) (lf 105563317338136) (lf 972891882211819656) (lf 972891882211819656)))) (node (node (node (lf 1089541) (lf 7449747535) (lf 123157382692916) (lf 1089541)) (node (lf 14698111123) (lf 139103322218709) (lf 14698111123) (lf 14698111123)) (node (lf 62125695688745) (lf 2072701) (lf 62125695688745) (lf 62125695688745)) (node (lf 4362592315) (lf 3244349) (lf 4362592315) (lf 4362592315))) (node (node (lf 13355835527) (lf 53331750363153) (lf 13355835527) (lf 13355835527)) (node (lf 1315075283132653572) (lf 9445746397716005126304) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 434227) (lf 8188182590) (lf 434227) (lf 434227)) (node (lf 9445602264933595480224) (lf 3260747) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 2951695233922430500872) (lf 120960776315076) (lf 2951695233922430500872) (lf 2951695233922430500872)) (node (lf 26940786663433) (lf 62129722466349) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228177943) (lf 3293443) (lf 4228177943) (lf 4228177943)) (node (lf 1468216364308684806) (lf 3342701) (lf 1468216364308684806) (lf 1468216364308684806))) (node (node (lf 1677910035) (lf 6376104027) (lf 1677910035) (lf 1677910035)) (node (lf 7315365933) (lf 62129856716849) (lf 7315365933) (lf 7315365933)) (node (lf 11658630518499585720364) (lf 3195173) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 745551) (lf 138548666662936) (lf 745551) (lf 745551)))) (node (node (node (lf 13221568645) (lf 7449862223) (lf 123158187999296) (lf 13221568645)) (node (lf 1297071879269580816) (lf 1826911) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 62126769446957) (lf 68726725247036) (lf 62126769446957) (lf 62126769446957)) (node (lf 4362592303) (lf 3178821) (lf 4362592303) (lf 4362592303))) (node (node (lf 40134925950983) (lf 132506252353737) (lf 40134925950983) (lf 40134925950983)) (node (lf 12148056197) (lf 1933476) (lf 12148056197) (lf 12148056197)) (node (lf 417811) (lf 141304224686273) (lf 417811) (lf 417811)) (node (lf 46734143692805) (lf 3277149) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 417811) (lf 6375923735) (lf 417811) (lf 417811)) (node (lf 468400752277356552) (lf 16175177901) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 4161060886) (lf 3211535) (lf 4161060886) (lf 4161060886)) (node (lf 44535120453641) (lf 3309935) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 204823) (lf 53332555817045) (lf 204823) (lf 204823)) (node (lf 4228259887) (lf 508966138500743216) (lf 4228259887) (lf 4228259887)) (node (lf 11658900736126696718380) (lf 3211559) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 6241787981) (lf 1638472) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 1543577607) (lf 8781650092566125265038) (lf 131954818023496) (lf 1543577607)) (node (lf 12953329817) (lf 778331) (lf 12953329817) (lf 12953329817)) (node (lf 91880723694654925561987088) (lf 140754468831420) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 35738356260897) (lf 3162439) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 40133852274697) (lf 679955) (lf 40133852274697) (lf 40133852274697)) (node (lf 2751782919) (lf 7584161865) (lf 2751782919) (lf 2751782919)) (node (lf 12617949348) (lf 141304157569216) (lf 12617949348) (lf 12617949348)) (node (lf 13758963909) (lf 3195235) (lf 13758963909) (lf 13758963909))) (node (node (lf 5704687635) (lf 6308806678) (lf 5704687635) (lf 5704687635)) (node (lf 163831125229612) (lf 7584211023) (lf 163831125229612) (lf 163831125229612)) (node (lf 1548349) (lf 3277083) (lf 1548349) (lf 1548349)) (node (lf 468418346611163144) (lf 3219847) (lf 468418346611163144) (lf 468418346611163144))) (node (node (lf 2214797335) (lf 68725987057749) (lf 2214797335) (lf 2214797335)) (node (lf 7449468967) (lf 1007667) (lf 7449468967) (lf 7449468967)) (node (lf 12953559221) (lf 3162411) (lf 12953559221) (lf 12953559221)) (node (lf 5167947789) (lf 2064508) (lf 5167947789) (lf 5167947789))))) (node (node (node (node (lf 155655) (lf 1695823) (lf 131952670539816) (lf 155655)) (node (lf 972865490711134344) (lf 12839492372788973043788) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1450033) (lf 8389615675) (lf 1450033) (lf 1450033)) (node (lf 16980091061) (lf 3326251) (lf 16980091061) (lf 16980091061))) (node (node (lf 4765048839) (lf 62127843418185) (lf 4765048839) (lf 4765048839)) (node (lf 29140078370853) (lf 53332622835744) (lf 29140078370853) (lf 29140078370853)) (node (lf 106114751766697) (lf 8255168575) (lf 106114751766697) (lf 106114751766697)) (node (lf 35738154827808) (lf 3162443) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 79791760605869319544422404) (lf 14765719765) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 1941613) (lf 1384489) (lf 1384489)) (node (lf 4228276263) (lf 3227907) (lf 4228276263) (lf 4228276263)) (node (lf 1630279) (lf 3228009) (lf 1630279) (lf 1630279))) (node (node (lf 1243022086067339268) (lf 123159866671304) (lf 1243022086067339268) (lf 1243022086067339268)) (node (lf 3020201997) (lf 1974385) (lf 3020201997) (lf 3020201997)) (node (lf 68723839311925) (lf 3277089) (lf 68723839311925) (lf 68723839311925)) (node (lf 972891882211803272) (lf 109961363914776) (lf 972891882211803272) (lf 972891882211803272)))) (node (node (node (lf 73733) (lf 6375989319) (lf 131953475846196) (lf 73733)) (node (lf 120958896832652) (lf 15101305045) (lf 120958896832652) (lf 120958896832652)) (node (lf 35737416605737) (lf 68727664902236) (lf 35737416605737) (lf 35737416605737)) (node (lf 4362592315) (lf 3277117) (lf 4362592315) (lf 4362592315))) (node (node (lf 1122313) (lf 62127843385361) (lf 1122313) (lf 1122313)) (node (lf 1315079681447600132) (lf 2900067) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 3959857203) (lf 8188051518) (lf 3959857203) (lf 3959857203)) (node (lf 1153027620096835744) (lf 3293515) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 2951695242168969052172) (lf 6376022087) (lf 2951695242168969052172) (lf 2951695242168969052172)) (node (lf 468400752277372964) (lf 1639371844329504812) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 4161159206) (lf 3326211) (lf 4161159206) (lf 4161159206)) (node (lf 13893181639) (lf 3211631) (lf 13893181639) (lf 13893181639))) (node (node (lf 1677910035) (lf 8255152219) (lf 1677910035) (lf 1677910035)) (node (lf 3984766962290204639244) (lf 508967238281003088) (lf 3984766962290204639244) (lf 3984766962290204639244)) (node (lf 11658900736126696767540) (lf 3227941) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 181425459019852) (lf 1376296) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 11074117765) (lf 7449731087) (lf 131954281152576) (lf 11074117765)) (node (lf 1297089471455625232) (lf 6510338139) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 35737416572945) (lf 141304224653533) (lf 35737416572945) (lf 35737416572945)) (node (lf 516155) (lf 3227973) (lf 516155) (lf 516155))) (node (node (lf 40133315338245) (lf 696403) (lf 40133315338245) (lf 40133315338245)) (node (lf 810742502202318980) (lf 1605796) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1482805) (lf 141304224555201) (lf 1482805) (lf 1482805)) (node (lf 46734412128261) (lf 3293533) (lf 46734412128261) (lf 46734412128261))) (node (node (lf 1812127763) (lf 6308905030) (lf 1812127763) (lf 1812127763)) (node (lf 96768366002312) (lf 16980484269) (lf 96768366002312) (lf 96768366002312)) (node (lf 4228358203) (lf 3244303) (lf 4228358203) (lf 4228358203)) (node (lf 468418346611163204) (lf 3342703) (lf 468418346611163204) (lf 468418346611163204))) (node (node (lf 188435) (lf 68725987057755) (lf 188435) (lf 188435)) (node (lf 7449485359) (lf 1153054011731837104) (lf 7449485359) (lf 7449485359)) (node (lf 12953559227) (lf 3227943) (lf 12953559227) (lf 12953559227)) (node (lf 7315529805) (lf 1736788) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 2617319431) (lf 1712209) (lf 138551887888456) (lf 2617319431)) (node (lf 15100813465) (lf 778319) (lf 15100813465) (lf 15100813465)) (node (lf 91882494649641645491191824) (lf 140754468700348) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 35738356162593) (lf 3211591) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 40134926016521) (lf 1744981) (lf 40134926016521) (lf 40134926016521)) (node (lf 1324083581899038726) (lf 7584161833) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1540277) (lf 141303352131776) (lf 1540277) (lf 1540277)) (node (lf 14295834821) (lf 3228003) (lf 14295834821) (lf 14295834821))) (node (node (lf 3556974597) (lf 123709622493385) (lf 3556974597) (lf 3556974597)) (node (lf 12483674284) (lf 7584210991) (lf 12483674284) (lf 12483674284)) (node (lf 35738222026805) (lf 3293467) (lf 35738222026805) (lf 35738222026805)) (node (lf 468418346611146760) (lf 1245208) (lf 468418346611146760) (lf 468418346611146760))) (node (node (lf 2214797321) (lf 68725987057741) (lf 2214797321) (lf 2214797321)) (node (lf 4228243471) (lf 679987) (lf 4228243471) (lf 4228243471)) (node (lf 139101174472885) (lf 3195179) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315628109) (lf 98967321215016) (lf 7315628109) (lf 7315628109))))) (node (node (node (node (lf 141838207991812) (lf 5436465223) (lf 105565196386356) (lf 141838207991812)) (node (lf 118757994471560) (lf 123709890978005) (lf 118757994471560) (lf 118757994471560)) (node (lf 35737416622121) (lf 1007707) (lf 35737416622121) (lf 35737416622121)) (node (lf 16980091053) (lf 3178801) (lf 16980091053) (lf 16980091053))) (node (node (lf 10134560903) (lf 44535388905489) (lf 10134560903) (lf 10134560903)) (node (lf 24741763391493) (lf 8302034753247350751392) (lf 24741763391493) (lf 24741763391493)) (node (lf 132504104607917) (lf 7449862207) (lf 132504104607917) (lf 132504104607917)) (node (lf 869299194305052832) (lf 3195211) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 110512261243017) (lf 14497259716) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663461) (lf 68727060930637) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228276247) (lf 3252619) (lf 4228276247) (lf 4228276247)) (node (lf 5302198343) (lf 3178861) (lf 5302198343) (lf 5302198343))) (node (node (lf 1243039678253383684) (lf 123159866572952) (lf 1243039678253383684) (lf 1243039678253383684)) (node (lf 7315234853) (lf 62129856946257) (lf 7315234853) (lf 7315234853)) (node (lf 68723839311917) (lf 3293473) (lf 68723839311917) (lf 68723839311917)) (node (lf 647245) (lf 123155503644696) (lf 647245) (lf 647245)))) (node (node (node (lf 303109) (lf 7449731143) (lf 109964048269376) (lf 303109)) (node (lf 1318945) (lf 16980386013) (lf 1318945) (lf 1318945)) (node (lf 26941055115281) (lf 68727664902204) (lf 26941055115281) (lf 26941055115281)) (node (lf 4362592303) (lf 3326269) (lf 4362592303) (lf 4362592303))) (node (node (lf 22541666164743) (lf 123709085573321) (lf 22541666164743) (lf 22541666164743)) (node (lf 12148088997) (lf 15906414757) (lf 12148088997) (lf 12148088997)) (node (lf 3557187603) (lf 7382745150) (lf 3557187603) (lf 3557187603)) (node (lf 1613893) (lf 3342667) (lf 1613893) (lf 1613893))) (node (node (lf 1204243) (lf 6376022039) (lf 1204243) (lf 1204243)) (node (lf 468396903785332744) (lf 16980517101) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 4161159190) (lf 3350935) (lf 4161159190) (lf 4161159190)) (node (lf 113263121064070) (lf 3244399) (lf 113263121064070) (lf 113263121064070))) (node (node (lf 1677910023) (lf 122060556427418) (lf 1677910023) (lf 1677910023)) (node (lf 12684992677) (lf 508967238281003056) (lf 12684992677) (lf 12684992677)) (node (lf 11658900736126696767532) (lf 3309861) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 14631420108) (lf 1474612) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 13221798021) (lf 4058707078566841466894) (lf 138551351017536) (lf 13221798021)) (node (lf 1297089473536073752) (lf 794719) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 62126769446953) (lf 141304224653501) (lf 62126769446953) (lf 62126769446953)) (node (lf 516143) (lf 3293509) (lf 516143) (lf 516143))) (node (node (lf 40133852209157) (lf 6107603027) (lf 40133852209157) (lf 40133852209157)) (node (lf 1368103) (lf 15839297700) (lf 1368103) (lf 1368103)) (node (lf 4094074917) (lf 141303419248833) (lf 4094074917) (lf 4094074917)) (node (lf 1459208065542299652) (lf 3342685) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 3556974611) (lf 6308904982) (lf 3556974611) (lf 3556974611)) (node (lf 385069) (lf 1135039063399170220) (lf 385069) (lf 385069)) (node (lf 8254890043) (lf 3178773) (lf 8254890043) (lf 8254890043)) (node (lf 360328107062231048) (lf 3252619) (lf 360328107062231048) (lf 360328107062231048))) (node (node (lf 188423) (lf 68725718605909) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 1153054011731607728) (lf 4228243495) (lf 4228243495)) (node (lf 139101174472891) (lf 3309863) (lf 139101174472891) (lf 139101174472891)) (node (lf 6241755205) (lf 1835104) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 4764803079) (lf 53331750412361) (lf 123159530176596) (lf 4764803079)) (node (lf 15101075617) (lf 1843297) (lf 15101075617) (lf 15101075617)) (node (lf 106114751783081) (lf 139104060407996) (lf 106114751783081) (lf 106114751783081)) (node (lf 35738289143856) (lf 3227975) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 40134926082057) (lf 6241820741) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745435815) (lf 62129453998121) (lf 11745435815) (lf 11745435815)) (node (lf 1482916) (lf 3162371) (lf 1482916) (lf 1482916)) (node (lf 13490495621) (lf 3309923) (lf 13490495621) (lf 13490495621))) (node (node (lf 5704458245) (lf 123709622493337) (lf 5704458245) (lf 5704458245)) (node (lf 3288703013) (lf 1648379043718479918) (lf 3288703013) (lf 3288703013)) (node (lf 68723839311931) (lf 3178785) (lf 68723839311931) (lf 68723839311931)) (node (lf 119310502109321) (lf 92369177608216) (lf 119310502109321) (lf 119310502109321))) (node (node (lf 17593863946248) (lf 68725718556749) (lf 17593863946248) (lf 17593863946248)) (node (lf 7449600047) (lf 67076786634802) (lf 7449600047) (lf 7449600047)) (node (lf 12953559213) (lf 3244331) (lf 12953559213) (lf 12953559213)) (node (lf 6241755149) (lf 105564391079976) (lf 6241755149) (lf 6241755149))))) (node (node (node (node (lf 9798992004) (lf 6376005711) (lf 109963242962996) (lf 9798992004)) (node (lf 155037179535378) (lf 123709890928845) (lf 155037179535378) (lf 155037179535378)) (node (lf 26941189333009) (lf 1007675) (lf 26941189333009) (lf 26941189333009)) (node (lf 1564735) (lf 3178813) (lf 1564735) (lf 1564735))) (node (node (lf 11208351879) (lf 62128917192777) (lf 11208351879) (lf 11208351879)) (node (lf 29139809902597) (lf 9445746397716005191840) (lf 29139809902597) (lf 29139809902597)) (node (lf 132504104607913) (lf 8188182622) (lf 132504104607913) (lf 132504104607913)) (node (lf 1153027620231151776) (lf 3244363) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 1216014783430647814) (lf 14765695172) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 22542605918217) (lf 68727060930605) (lf 22542605918217) (lf 22542605918217)) (node (lf 3422871575) (lf 3260675) (lf 3422871575) (lf 3422871575)) (node (lf 4899528711) (lf 3309933) (lf 4899528711) (lf 4899528711))) (node (node (lf 1237015) (lf 1794139) (lf 1237015) (lf 1237015)) (node (lf 4094009357) (lf 62129856946225) (lf 4094009357) (lf 4094009357)) (node (lf 68723570810925) (lf 3178789) (lf 68723570810925) (lf 68723570810925)) (node (lf 745549) (lf 131951596797976) (lf 745549) (lf 745549)))) (node (node (node (lf 565253) (lf 5302181903) (lf 116561118134336) (lf 565253)) (node (lf 53330676293657) (lf 16980353237) (lf 53330676293657) (lf 53330676293657)) (node (lf 62125695672361) (lf 68727664771132) (lf 62125695672361) (lf 62125695672361)) (node (lf 532543) (lf 3350935) (lf 532543) (lf 532543))) (node (node (lf 40133852209159) (lf 123709085556937) (lf 40133852209159) (lf 40133852209159)) (node (lf 11342749829) (lf 1933508) (lf 11342749829) (lf 11342749829)) (node (lf 483379) (lf 141304224686305) (lf 483379) (lf 483379)) (node (lf 46734412161093) (lf 3178845) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 188435) (lf 5570617367) (lf 188435) (lf 188435)) (node (lf 468400752277372936) (lf 16175177933) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 3355754518) (lf 3178761) (lf 3355754518) (lf 3355754518)) (node (lf 1646665) (lf 3285391) (lf 1646665) (lf 1646665))) (node (node (lf 1677910023) (lf 1810525) (lf 1677910023) (lf 1677910023)) (node (lf 3288719399) (lf 508967238012370992) (lf 3288719399) (lf 3288719399)) (node (lf 11658900734477227950124) (lf 3326245) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 5436448837) (lf 1572928) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 1105927) (lf 14027448519) (lf 123158724870216) (lf 1105927)) (node (lf 1297089473536073744) (lf 6510338127) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 62125695639569) (lf 140754468831452) (lf 62125695639569) (lf 62125695639569)) (node (lf 1581121) (lf 3342661) (lf 1581121) (lf 1581121))) (node (node (lf 40134925950981) (lf 745555) (lf 40134925950981) (lf 40134925950981)) (node (lf 3154452519) (lf 15973531814) (lf 3154452519) (lf 3154452519)) (node (lf 32988906012708) (lf 141304157569248) (lf 32988906012708) (lf 32988906012708)) (node (lf 1459212463857246212) (lf 3318163) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 5704458259) (lf 5503500310) (lf 5704458259) (lf 5704458259)) (node (lf 483373) (lf 1957999) (lf 483373) (lf 483373)) (node (lf 4501284810151336230938) (lf 3326229) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 468414498119122952) (lf 3187075) (lf 468414498119122952) (lf 468414498119122952))) (node (node (lf 1253401) (lf 53332555767885) (lf 1253401) (lf 1253401)) (node (lf 3154436111) (lf 1007699) (lf 3154436111) (lf 3154436111)) (node (lf 16980091067) (lf 3326247) (lf 16980091067) (lf 16980091067)) (node (lf 7315497029) (lf 1966192) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 2617434119) (lf 62127843434569) (lf 131956428636256) (lf 2617434119)) (node (lf 123708011454617) (lf 53332622934096) (lf 123708011454617) (lf 123708011454617)) (node (lf 132503030849705) (lf 1153060608667254972) (lf 132503030849705) (lf 132503030849705)) (node (lf 35738289143840) (lf 3293511) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 79790579942186610048679940) (lf 50583239802948) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745419399) (lf 7047028777) (lf 11745419399) (lf 11745419399)) (node (lf 12617949348) (lf 3187075) (lf 12617949348) (lf 12617949348)) (node (lf 14295867589) (lf 3342691) (lf 14295867589) (lf 14295867589))) (node (node (lf 5704687641) (lf 119311307448473) (lf 5704687641) (lf 5704687641)) (node (lf 4094042157) (lf 16175194319) (lf 4094042157) (lf 4094042157)) (node (lf 68723570860085) (lf 3211553) (lf 68723570860085) (lf 68723570860085)) (node (lf 936859236700815496) (lf 98966247473176) (lf 936859236700815496) (lf 936859236700815496))) (node (node (lf 87971199107208) (lf 12839366271999406669900) (lf 87971199107208) (lf 87971199107208)) (node (lf 11745419407) (lf 1024123) (lf 11745419407) (lf 11745419407)) (node (lf 139101174472877) (lf 3260715) (lf 139101174472877) (lf 139101174472877)) (node (lf 14832738501) (lf 109962437656616) (lf 14832738501) (lf 14832738501))))))
set_option maxRecDepth 65536 in
private def p2588322 : Prog := (q (q (q (q (q (q (q (q (q (w 0x952210c2ff0655 0xbdc19544238466 0x109e0bc813a884b 0x3640ca80b70295) (w 0xd141b3837d0152 0x1419e8343067e 0x10ae16683168853 0x952216c2f90299)) (q (w 0x4a40a6442f85f6 0x10ce1ec83a48863 0x10d6206825f081d 0x94c21bc2f7064d) (w 0x103413084108873 0x10f60c7832a8877 0x36a21fc09907dd 0x3dc0a541238246))) (q (q (w 0xb3418f40f781f6 0xe041db83aa8883 0x10e2221c0d903d6 0xc6a107c20f0426) (w 0xd341c1421382f6 0x60c18d438381b2 0x111614782428873 0x111e204809f0809)) (q (w 0x112604d80990821 0xcaa225c09b07e9 0xb34179444d860a 0xe061c080d8889f) (w 0x952044c08904d9 0x6040d5426d884a 0x6ec12244518132 0x114e17f830e848b)))) (q (q (q (w 0xaca22ac18f0295 0x10cc1e544578376 0x116616e843383d6 0x6da22dc3d50685) (w 0x116c1d3445d8722 0x4da22dc1eb000a 0xa54129445f8252 0x118e16182ae88c3)) (q (w 0x36a232c1290295 0xd2a0bbc177030a 0xe440da4185869a 0xd2e0f583a3067e) (w 0xc2a1a6c23304a5 0x63c232446785fe 0xaf411381d888d3 0x1c412c446b807a))) (q (q (w 0x11be094814e88db 0x12236c29508d9 0x95a1a1c3450686 0x11c6119834580e2) (w 0xf4a239c0150165 0x7dc18544758706 0xcfc1e282ca88ef 0x36a1e2c1eb0746)) (q (w 0x17c1f64479817a 0x36223ec3db08f7 0xe9c0f5437d86fa 0x11fe076813a874f) (w 0xcf419f83670151 0xbe41954367800a 0xcfc19e80048903 0xcfe14a834c867b))))) (q (q (q (q (w 0xa7a241c1ad047d 0x6ec1204485852a 0x121e23982ae8483 0xc32244c47505b9) (w 0x212245c2c702ce 0x3fc060448d808a 0x3fe11383f68183 0x5ce0b9817d01b5)) (q (w 0x76a0bec2ff064d 0xad2115c03b0456 0xb3418c42b58586 0x6160c280048633) (w 0xc5e18b82cd0825 0x78223fc47f0279 0xa2412141e18462 0x5fc0ba80da891f))) (q (q (w 0x124e17f83288923 0x125615f82bb0831 0x83a24bc17b0275 0xd24002420f8536) (w 0xd061a080048693 0x362002c3470009 0xdec06c434786f2 0x3661bf80d886f3)) (q (w 0x7aa1bdc3a303d5 0xea40f5437f874a 0xe961d581ea8747 0xaaa0f5c3ad03d5) (w 0xefc15543a98776 0xeb61dc82aa8757 0xe62155c3bd0555 0xf5c1a3439987ae)))) (q (q (q (w 0xdee1eb837a868f 0xd021b4c3d906d1 0xf641bc434187b2 0xdfe1ec837e86f3) (w 0xdaa1d6c3d90759 0xf541b9436b87aa 0xe4e1ea839286e7 0xf0a1cec3d50739)) (q (w 0xf541d443b987aa 0x161e780048753 0xe8a06cc3cf01b1 0xedc1ad43a3879e) (w 0xd961db836486b7 0xe7a1cac3b70729 0xedc1d9439f876e 0xd261db83488767))) (q (q (w 0xdba1d2c3b70749 0xe3c1bb436f871e 0xd5e1c7835686ef 0x8aa1c6c38f0719) (w 0xad4188422b857a 0x4f215ac24904de 0x71c1a1438f815a 0xede12a82590472)) (q (w 0x76a1ddc1ad048d 0x1a41a143bd844e 0xa4e149844c80d3 0x532029c053010d) (w 0xbec0a643bf8262 0xf3e01580d08787 0x5bc1c5c0d90715 0xf5617c814a82df)))))) (q (q (q (q (q (w 0x1a21ebc0b9029d 0xe1c0b4406980da 0xc0c187406d868e 0x3c4079832882d3) (w 0x3c407783d507b3 0x46c1a3838487ab 0x1136050813e8237 0x3be07880ef02a1)) (q (w 0xcaa078c0f10295 0x126e0c58499860e 0xa5c1518209064d 0x127e0c5819e893b) (w 0xb72250c00d0199 0xc1c19444a3879a 0x129e180830e894b 0xe0224fc15d093d))) (q (q (w 0x8fa254c1050216 0x48406d4235846a 0xe541e340db824a 0x3c090c2cb036a) (w 0x58c186412581d2 0x12ae166831c878f 0x212256c2890491 0x100a012c081004a)) (q (w 0x6b423144af8572 0x1ac03781848963 0xe9c0f583b70967 0x7141078214896b) (w 0x96c120421585b2 0x12e612e8242896f 0xc7a25dc0ad0281 0x49c22844bd8302)))) (q (q (q (w 0x12fe17f843c88a3 0xaa2260c12905f9 0xa1c12444c3813a 0x131616682b0850f) (w 0x12ea25fc295097d 0x27c15344c782f6 0x5e425d42a78666 0x132e0c7819c8993)) (q (w 0x1336094818f0299 0x133e15883150281 0x902268c1bb055d 0x8c40f1424184be) (w 0x134e197844083c7 0x53a041c0450105 0x474091442f885e 0xb8408f82f2823b))) (q (q (w 0xada08fc31f02ee 0x9a40f54123839a 0x654221417783f6 0x3b423941cd8326) (w 0x1104179c2b1055e 0x1840c24441859a 0x8bc0f644d580b2 0x1c4136422d845a)) (q (w 0x340c28176845f 0x5de09b830f061a 0x2a2136c167061d 0xd241b5807507ae) (w 0xc4226bc38106fa 0xc460b3813701ca 0x1d40a7802304ad 0x136e10281c889b3))))) (q (q (q (q (w 0x95226ec26f08a5 0x7dc0e94437886e 0xbfc14a832689bf 0xadc10b812289c3) (w 0x85e12f82448247 0x1232271c1bb048d 0x114131448d84c2 0x12aa131c08100fe)) (q (w 0xbf2255c23f04de 0x7c414144e5860a 0x81417b846089cf 0xa6c10a44e9893a) (w 0x9dc0f54215843e 0xa3c18d427184e2 0xbf2276c18309d7 0x5140c284ef8756))) (q (q (w 0x95421081c700e6 0x8fc11981b104a6 0x1c421141458466 0x806100831e89e3) (w 0x1ae11c806b04ad 0xaaa18fc3bb03a5 0x4c40a743bb874a 0x11dc11f44f380e6)) (q (w 0xd5403144f584fa 0x37405544f7867a 0x1cc03a84f68157 0xa6419344f980e2) (w 0x10b419444fb860a 0x13f61d081c8885b 0x13fe14c829b0885 0x140615181f10541)))) (q (q (q (w 0x2ea281c21d0885 0xec2282c34906ea 0x139e27385078746 0x802284c33d069d) (w 0xebc13f41ff83fe 0x341b3420186f6 0x3e42324367826e 0x9d40e684430926)) (q (w 0x142e0b3815f04fa 0x143614d81c504a5 0x143e0e384d50755 0xb72288c04f09ed) (w 0x6bc22d451381e6 0x4a4038814c8a2b 0xe9c1ce81c88a2f 0xbfc14a8144873b))) (q (q (w 0x14661638442828b 0x13f228dc1c3056d 0xbec1a244fd830a 0x121c158451d829e) (w 0x147e11c82fc890f 0x52a290c07304a9 0xf0c1a2414b8902 0x142402043c380e2)) (q (w 0xc0413a830a8083 0x120601e80d08603 0x1212284c2ff0619 0x88c1784523844e) (w 0x149e09581368a4b 0x76a294c29908b5 0x2e41a1452b807a 0x57c186452d86fa))))))) (q (q (q (q (q (q (w 0x6c28e43038606 0xdc228ec071003a 0x7c4178452f86f2 0xc2c0f882ea8a63) (w 0x14bc05d4533858a 0x6440c583808a5f 0x13d611984f48317 0x4da29ac0b502a1)) (q (w 0x31409b453781ba 0x33a062c19d08ca 0x72400e85398046 0x84410382ee8a77) (w 0x94c01085108a7b 0x8d2288c2330846 0xe5c0f581b504d2 0x1506106817c8a7f))) (q (q (w 0xa022a1c29b04a6 0xa021d1c3a30762 0x136c12941e983d2 0x95c01685388763) (w 0x1292259c4b3030a 0xf361e6837d0a26 0x332253c275094d 0xb412b84db8046)) (q (w 0x2741fa453980de 0x61405585388a8b 0x13f2259c36f0966 0xdac1e645478416) (w 0x414055819b022a 0x151c29c853b01ba 0xe8412b820b00fa 0xb427e419b8966)))) (q (q (q (w 0x7c429583ef0336 0x17402b84b303d6 0x1c412b820b0266 0x8f427882690466) (w 0x7ac0d784fc8337 0xa640c781510172 0xfbc11982570416 0x15c03884b309e2)) (q (w 0x66c11f813300ba 0x7bc0da419b8466 0x13f422685388a8f 0x8cc12b820b02f2) (w 0x14ac0f881ea82f3 0x82c11e826902f2 0x17402b84b304ae 0x7aa226c2330266))) (q (q (w 0x5e40d785398532 0x95c105844d047e 0x4cc02e80570966 0x2ac06741798466) (w 0x5e40cd40ab819a 0x5e61f584f100e2 0x66e06f838b02d9 0xa6c17f84f503d5)) (q (w 0x5e423d438b8532 0xa340c0831a82f3 0x116a259c333089b 0x6aa2a4c1b1038a) (w 0x12820d5c17b0666 0x3406844a18016 0x11d4289454b8016 0x14442a581150216))))) (q (q (q (q (w 0xcb40a5820d01f2 0x126c1198253031e 0xfe22a6c17907de 0x33424b81490842) (w 0x5e4288800b001a 0x125e099854d0846 0xf6a083c10706f9 0x27c0d5451182f2)) (q (w 0x12a40b084ca8357 0x15361a1834906fa 0x7aa24bc49707d9 0xcb4195820d060a) (w 0x152428784e48a9f 0x154602c8233035e 0xa04135850f05f9 0x154411f81db03e2))) (q (q (w 0x20403f843b0056 0x13541da82330892 0x11a405b854c8057 0x19c094802b0936) (w 0x108c11982530042 0x144424b805900c2 0x12c020402b8612 0x10606f80e701a2)) (q (w 0x15440da81e509f9 0x16403084d5072e 0x64c24c426b8252 0x4a405184288877) (w 0x4dc0ac831a8893 0x8fc137843b0892 0x18402c812904d6 0x8cc12980210666)))) (q (q (q (w 0xfd424b802b0846 0x59c0ca837c8057 0x4dc1fc826b8842 0x1841a1843b0892) (w 0xac24b812900e6 0x8cc21182530042 0xc1c0a9832a8057 0x5b406f80ca8a1f)) (q (w 0x13f2288c18f0292 0x83416e82770a46 0x1194196854f016e 0x112409b826b0a22) (w 0xd0c1e983890876 0x4a4039806109aa 0x8cc1298021092e 0xeea015c02b0846))) (q (q (w 0xaac17e426b838a 0x43c084837c8713 0x9f413a83a6892f 0x41e08681068a23) (w 0x7a2086c15f0a4d 0x2dc1be41e583ca 0x5840ad84a90196 0x11a0f4c129026e)) (q (w 0x5c40ab40fb81f6 0x6bc0e3854882e3 0x136e00e84da8a4f 0x95c00f80190199) (w 0x44c04944db89b6 0x4d40c5819d033e 0xcbc21545498146 0xcbc19884108857)))))) (q (q (q (q (q (w 0xe8c0fd85308a9b 0x7a2298c53d04d2 0xd741a183490a92 0x4a426c8059067a) (w 0x55a0f4c0610466 0x4d42148193060e 0x1020abc1290146 0x5540b680d5008e)) (q (w 0x4dc020c3ab05fa 0x7ac0d781ef02ae 0x25414c829b010e 0xd7426a82330252) (w 0x141ac833d070e 0x11e02c834106a2 0x53406ac32309dd 0x9440e9804082ab))) (q (q (w 0x21c0ab813702aa 0xa040f281f1012a 0x7a4023823f04d2 0xe1c1ae84d5076a) (w 0xd440028359067a 0x18401580590682 0x5e4119812909b2 0x75a002c02b052a)) (q (w 0xe2a020c1c70062 0x1364002802b09aa 0xe22002c2330252 0xe541b640478642) (w 0x7c0ec80ab036a 0x82c10382570032 0x7c12b40198002 0xdb40e380310156)))) (q (q (q (w 0x400c83a50696 0xc619182fc8033 0xc4043c073077d 0x84c18b40318262) (w 0x107c0d584128263 0x4c6098854d07ce 0x55e08a854b09ed 0x5b6007852709f9)) (q (w 0x2aa0d5c00b03b5 0x2ae05c801d803a 0x1d405c801d04ad 0x2ca00ec3690682) (w 0xe640e441e585a6 0x6d41b783910156 0x7220dac1e70a7e 0x42c1bc41af835e))) (q (q (w 0xb7427b83cb0a96 0x4bc05c80b702ae 0x63c0a68151085a 0xd8c049819e83d3) (w 0xbf418380d902de 0x44c0a383cd0752 0x152c06681050216 0x55c27c800b001a)) (q (w 0x63c04381e900ea 0xac00282330536 0x13e412b40d982f2 0x41c06e811a820b) (w 0x14ec097836b01de 0x149c26c84db0156 0x8cc00e839b02da 0x6bc1d24107801e))))) (q (q (q (q (w 0xc01882ab073e 0xa6c14c8233020e 0xdac24b410784a2 0x1364055853b025e) (w 0x5b4293810b8736 0x44e0078233003a 0x125c1d282c905d9 0x64c15583a906fa)) (q (w 0x21c01880b7064a 0x8cc083811309e6 0x6aa083c29b0532 0x13e4203811383e2) (w 0x101415382610746 0x9bc184840907be 0xe340b8838282af 0xbf41ad83ab00a6))) (q (q (w 0xbac0878321008e 0x2dc0a481470262 0x342a580cd0206 0x13e40fd81f10016) (w 0xa4412b81570746 0xa640bc800501b2 0x8fc137802b0536 0x14e11980c30612)) (q (w 0xeb4183812f05f9 0x43c1cd839f0702 0x42a581c901de 0x7408584fc8003) (w 0x44c27b40018002 0x4c2066c0410746 0xdf2081c54b0206 0x4bc1b580ef01ba)))) (q (q (q (w 0x136426d80ab0a76 0x40c00e84fd0736 0xa6c14c80cd0002 0x944119823f04de) (w 0x1418480d900a6 0x606181790056 0x76c06480c701d5 0xe0c1cf816b0392)) (q (w 0x7f40fd81f1071a 0x55405b81930556 0x13cc04380310746 0x364000800300a2) (w 0x8fc14d8299000a 0x14c12882330612 0x102a000c0c30056 0x13cc064842b0a62))) (q (q (w 0x86c20380cd03b6 0xccc15382a904c2 0x10241ef8405088e 0x8cc11f826f0002) (w 0x3640bc80050522 0xac14d82990612 0x41c08240018186 0x141198001001e)) (q (w 0x30c015830901b2 0x13cc25080628003 0xac14a8000803b 0x71c0da40018186) (w 0x8cc03a801904ae 0x6606180050056 0x114c23380e90399 0x6427b80870532)))))))) (q (q (q (q (q (q (q (w 0x8cc27c82570416 0x30c0bc80050056 0x41fc800f047a 0x7dc23383f88033) (w 0x6611e80010032 0x13fc194810f0a25 0x13dc09781430a96 0x2dc1e8803105fa)) (q (w 0x741d283a90172 0xbfc13e851106ae 0x5e400282330716 0xfe4061802b04d2) (w 0x8cc00c823f0002 0x6061802b0536 0x1362002c3bb05f9 0x7626a80198252))) (q (q (w 0xfaa015c04503c5 0x131c1f640318002 0x17c259840880a3 0x76119801c80a7) (w 0x4da031c0ad0565 0x98404140ab85f2 0xd9c06e819c8107 0x17c20440c7826e)) (q (w 0x1140f040cd87ca 0x71c12b40d984c2 0x3be0c184ba81d7 0x3aa015c2610055) (w 0x4cc23e40eb80ea 0x38c06e80488207 0x41627883da81c7 0x41e1b3815b0701)))) (q (q (q (w 0x2ea049c0490125 0x13cc04380f581ea 0x9d413582fc8217 0xfbc26480308227) (w 0x3d40a7413187da 0x3e405d4143829a 0x8fc0888530828f 0xf4c1c581b305ba)) (q (w 0xddc1bf834106f2 0x4bc01180bb06e2 0x10b40a6815101f2 0x75a088c23304ae) (w 0x1452097c1b10016 0x88c0d541518362 0xf4c0d981c905ba 0xddc1bf8341073e))) (q (q (w 0x3e405d837106ea 0xcb40a58305041a 0x40c7843d00e6 0x108c11982530042) (w 0x15c02e81848177 0xa54000811080af 0x63c043829b0532 0x17403883da80bb)) (q (w 0x12341f840878262 0x8ec088c44b04c6 0x55e09784f882ab 0xc414a806702a9) (w 0x4c402e825102ae 0x7c40ed4031810e 0x8cc17f811280bb 0x44e1d584e4810f))))) (q (q (q (q (w 0xc609880310175 0x4da098c44b00fd 0x144c0ce415581ca 0xf640ce41578652) (w 0x149c096808682d7 0x1841a18510810f 0xe8a0b6c23f00b2 0xcc4228416f8226)) (q (w 0x103420d841902e3 0x5b413a808682f3 0x8cc28682ff09ea 0x5341bb80d4810f) (w 0x4a411982510286 0x67e0f881d281ab 0x1cc0c2815103d6 0x406a8257025e))) (q (q (w 0xa6401882330032 0xe7c0e440d58536 0xa6c128814306ea 0x3dc04981a0825f) (w 0x41a049c18f07aa 0x24e04980c702c2 0x7f41b0834f0086 0xd0c19e834903e2)) (q (w 0x63c0b680610746 0xa6c14c823d0252 0x354097825700e6 0xc400081290032) (w 0x142c0bb40c78466 0xfc207bc12905fe 0x41e14e844b0106 0x354097825700ce)))) (q (q (q (w 0x8cc00c81290002 0x4a40b741438062 0x11940a3832c82db 0x12c06f8536828f) (w 0x6540c980fb06fa 0x7f40ed803f028e 0xdc404a816d03e2 0xd041a98361069e)) (q (w 0x18400e8343067a 0x143405d81290002 0x8cc00c834d010e 0xfe018842300e6) (w 0x6c40a881850225 0x64094850d007e 0xc421180730466 0x108c0338107007f))) (q (q (w 0x12e14e80770286 0x3dc043c4b307d1 0x95c063807307c2 0xa6c06a812f08e2) (w 0x8cc00c81290002 0x12c082829d0062 0x19c02281308097 0x4bc238825707ca)) (q (w 0x414a80d5082e 0xc411980190252 0x7413840958096 0x13c4119850d007e) (w 0x112c131403f8062 0x39c06f8048818f 0x12407181368093 0x64c151837d0122)))))) (q (q (q (q (q (w 0x153c102820f032a 0xd34094827704e2 0x31c066404986c2 0xcf41a780430092) (w 0xfc030801d0686 0x2ec211806700e6 0x8ec025809509e2 0x8cc00c81330002)) (q (w 0x63c049403f8062 0x11c17540498252 0x31c04181788097 0x21c1f040938896) (w 0x124025809307ca 0x7bc0fb825700ce 0x7ac097804303f2 0xa6414d838b02a2))) (q (q (w 0x4a4000823b052a 0xd2400e823f00be 0xcf41a7834306c2 0xfc02c801900c2) (w 0xf6a021c0310466 0xa7a024c23b0222 0x154403380490a8e 0xe5c021834d0846)) (q (w 0x17c11f8061003a 0x8cc00c8129007e 0x600083eb0062 0x2e005800f0779) (w 0x512018c0e900d9 0x8c27e403f84f2 0x12614a84208087 0xca2025c2c50a31)))) (q (q (q (w 0x6440b5406d81f2 0x24e16b82b6810f 0x10a04ac0a10561 0x95c211814f0416) (w 0xec414f40438466 0x31e2a281a68177 0x1122049c1c30125 0xc4c04540d5814e)) (q (w 0x4e15982af0026 0x11cc0e0817f03fd 0xb3415782b1002a 0x4e0de8012802b) (w 0x22e15781e50565 0x1fe04081dd00fd 0x37e0de80b10565 0x2c4071c1ff0381))) (q (q (w 0x2ec26a83a08163 0x9bc18d40bb8466 0x118421180210176 0x113a05dc233052a) (w 0x3de24880e785c2 0x124406dc0db01cd 0x3ee18c817501cf 0xfaa082c49507fd)) (q (w 0x3ec083c3f70576 0x11341fa40fb8002 0x47406940bb8176 0x34c02283f081a7) (w 0x2ec0bf817508f2 0xf9a022c3db01f6 0xfea05dc3dd0576 0x41a069c40b0576))))) (q (q (q (q (w 0x34a07dc0010632 0x3ec0ba817b01ce 0x142073c0450002 0x2c2022c0e7008a) (w 0x5415882af02f6 0xaba00ac403059a 0x131416680af01c6 0xae400a83f70476)) (q (w 0x14611d81cf057e 0x1441fb812701ed 0x73c15f82b9002a 0x56000823b008a) (w 0x264009807f0115 0x4e14a842300ce 0x4cc1998331083e 0xaec0098400808b))) (q (q (w 0x4141998133008a 0x109c06940138662 0x121a009c3310026 0x4c0bf817b062a) (w 0x5419880010176 0x108c03382628027 0x2641fa82950476 0x4c00a83db0666)) (q (w 0x11619883f68027 0x400a80130572 0xaec18c83f68027 0x36c1fb40158002) (w 0xaec00a849102ea 0xa5402940158002 0x12cc200405189e2 0xa5400a80510976)))) (q (q (q (w 0x560c0801309e2 0x1dc27882950199 0x14600a83330026 0x14e00082bb07ed) (w 0x13c414a84c90801 0xcc4009805100a6 0x4e1f780150666 0x4da00ac0b50125)) (q (w 0x28c09b405181aa 0xe001810a80a7 0x10e203fc1830275 0xdc22d408b84de) (w 0x4541fb40938446 0x74c04981d6815f 0x12bc0824093857a 0x5419640b1892a))) (q (q (w 0x2d614a84610296 0x2d2066c1070001 0x3b425540d3831e 0xb3415781ad0562) (w 0x1fc24340db8466 0x36e06682cd01b6 0x4c11980d307e9 0xb34146811e8027)) (q (w 0x36c00980e3865e 0x112c033808281cf 0x10e14e81cf0086 0xfc2041c0e707ed) (w 0x4c08181290086 0xae4030805901b6 0x4e1f680010106 0x8cc11f84cf0115))))))) (q (q (q (q (q (q (w 0x36c03181ad015a 0x1bc12a40138026 0x1be00983f28087 0x20e0dd825b0959) (w 0x22e16682f309a5 0xa8a06dc28f0979 0x83427e40e789d2 0xb5c28d83c281db)) (q (w 0x1c429a8071085a 0x3ee11c850481ef 0x10bc00ac015086d 0x65407d410588da) (w 0x1c4117842f04aa 0xa54038810481f7 0xa5421280b4820b 0x42e0118258816b))) (q (q (w 0xd0a088c075029e 0x8342514113806e 0x47612c8437076e 0x14ac19e81f508b9) (w 0x11ac1138523038e 0x47e15d805500b6 0x10dc01e802d01d9 0x1092016c07d04b2)) (q (w 0x47421b825501fa 0x103415c81d681db 0x111420881ad04b6 0x1474011846d048e) (w 0x103c2098505051e 0x145c266814f032a 0x4be09480710026 0xbb403d83250059)))) (q (q (q (w 0xe0424b80e901a2 0x3541a48343026e 0x64c20980b90576 0x145c266814f032a) (w 0x16c0948071025e 0x38c208402d80aa 0x22c208407b820a 0x103c03d8105051e)) (q (w 0xb40388013099a 0x1ee0c780f6805b 0x1012045c18f0169 0xb601680b580f6) (w 0x31a051c0a309ad 0x2e61fa829d0666 0x3ec27e811f01d9 0x11b421b8111041a))) (q (q (w 0x61c0c080b9052a 0x4a403880130a2e 0xb6016805500b6 0x1c4217810b01f5) (w 0xb601683ec8173 0x952051c1290145 0x192063c299046e 0x4da032c33d06aa)) (q (w 0xf6a071c065001a 0x8e4290402d805a 0x65405b846481f7 0x45c01d80ce8217) (w 0x45e22582a48077 0xb408fc25d091d 0x4c603a83d6825f 0x534195824d008d))))) (q (q (q (q (w 0xd240c98307094a 0x11e094813101aa 0x38a097c12f07e9 0xb3426840e38252) (w 0x50e0c983808277 0x3ec032819b0a95 0x4c414a810b0a1e 0x64c02841458252)) (q (w 0x146094813101f6 0x4dc098849901a9 0x14609480fb00a2 0xfdc14784ed0881) (w 0x51e0c083ee81ab 0x1420a8c0fb00c9 0x14614a82bb028a 0x132a0a2c14709d5))) (q (q (w 0x56406a83eb022a 0xa0a06ac4eb028a 0xcc41f741478a0e 0x3f416e416b81aa) (w 0x841ce416d864e 0xa8a010c25304aa 0x101a07fc16b01fe 0x4c184807f00a2)) (q (w 0xf8a028c24100ee 0xf3c0ef416f80e2 0x5bc0dd84570142 0x3fc1fb82e900a2) (w 0x13ec12982550386 0x86c07384e7046e 0xc2415082a304de 0xa541f5816b0026)))) (q (q (q (w 0x14414a850080a3 0xabc189824080a3 0x1032073c0b10376 0x3fe19882cd09a2) (w 0x3fc07381050175 0x3541f58051057e 0xd0c1b0809080a3 0x1041de822b006e)) (q (w 0x8dc11c814703ea 0xdc08780ce8177 0x242067c34106f2 0x64c067835f0076) (w 0x52c01dc0fb0292 0xbc41de82db0192 0x51c0fd81f505d6 0x2ec12a8253038e))) (q (q (w 0x1dc113829f042a 0xea064c3090026 0x32414984fb01fa 0x2ec1298255038e) (w 0x114113829f042a 0x1dc02880130612 0xee14a80d507d6 0xc7c01b824f0239)) (q (w 0xbdc19380fd03b6 0x11612381ad084a 0x111201dc03b07dd 0x73c01d805184ca) (w 0xa74028403b853a 0x97c14782488177 0xec064c3f10376 0xec27180ba8077)))))) (q (q (q (q (q (w 0xcc4083403b851e 0x3fc20940bb81aa 0x2ec1fe82bb057e 0xcea01dc0d50076) (w 0x11406940bb85c6 0x342022c3eb0076 0x74424d84a9012a 0x44c0eb4095859a)) (q (w 0x8e412381ad0082 0xe941d3809504a6 0xec022821d0442 0xc1421e404187d6) (w 0xfc4147803b0082 0x2ea020c3f70276 0x10414e80d5032e 0xfc2020c2950076))) (q (q (w 0xa3c12083eb057e 0x134402840418082 0xcec020829d059a 0xec0cb829d01aa) (w 0x192020c1710077 0x1041f7400b8016 0x2c1fb40418116 0x10407d80770026)) (q (w 0xfb2005c1290222 0x32401d800b01de 0x10603f83ec8017 0x612005c2950015) (w 0xb2022c05b00aa 0xfc2005c07f0016 0xae41f84051842e 0xfbc19880da80ff)))) (q (q (q (w 0xfda04ac08b059a 0x25410b807f80fe 0xe3c016400b8016 0xfd4005c03b0016) (w 0x25619983ee8077 0x19205dc0ad07d9 0xab409f404f809e 0x2c09740c9863a)) (q (w 0xec04a81448017 0x33e0c1800a812b 0xf6c01e80af01a1 0x50405880a107d6) (w 0x47c14480cf09a6 0xfc401d80950016 0xa240c180c8812b 0x25400580630076))) (q (q (w 0x2c041803a8017 0xee19a84c28017 0x14b2041c2d10165 0x14440324095816e) (w 0x1a40a740af8686 0x4a402a805b012a 0x4c00583f28163 0x14e0b380528167)) (q (w 0x67a064c27303d5 0x7ec10040cf83ea 0x34e0c984a481a3 0xd2411b82990085) (w 0x16c02f805504fe 0x8cc11f40438766 0x36e0e283a481ab 0x1f2073c2cf055d))))) (q (q (q (q (w 0x68a077c02f003e 0xbd207dc0e901c2 0x57c04a40ff8246 0x41615f8480812b) (w 0x90a089c1ef036d 0x6fc143411d8516 0x48e26e82a8823f 0xbc2097c1730351)) (q (w 0xd2a09dc2bd021e 0xcaa09fc23f001e 0x44c0eb414182da 0x3f423a414583b2) (w 0x13ec21081410a1e 0xfca0a3c2ff0532 0x9a422c41498002 0xca407982e70422))) (q (q (w 0xf1c0fd819d0656 0x52e0b1845305fe 0xc618781530061 0xc340ab81fb0865) (w 0xc3c13482ff08a6 0x124c210821105fe 0x55e17d80ea82a7 0xa8415182730a05)) (q (w 0x384186416b8a02 0x137a0b2c165033a 0x33e067846703e6 0x5b621080fd02f9) (w 0xadc10c80270181 0x41c04f848c804f 0x27e213847d0002 0x26e04d848d0199)))) (q (q (q (w 0x40a060c01307f1 0x11fc16a41038136 0x2b403182b10372 0x40c066807b080a) (w 0xf6a031c013013e 0xf7a031c0630136 0x14441fc401d803a 0x6b411f82530536)) (q (w 0x4c06c802b0386 0x1302015c0630466 0xac1f483df05fe 0xeb41dc82330026) (w 0xb8c06182c10782 0x18c00081cf071e 0xac1c7847a8057 0xa74225847c8057))) (q (q (w 0x7409480b480f7 0x1ec17e82a504c2 0x7ac28882910752 0x18c11881cf0042) (w 0x9d413782ff09ea 0xc0200ec233047e 0x8cc2a1802108c6 0xacc04182ae80f7)) (q (w 0x1ec14c834b0012 0x18c0e7801d035a 0x150c17f84f50056 0x9bc01d40098466) (w 0x8cc1488299027e 0x1ec13a8482803b 0x150c004801d0042 0x73c11982ff09ea))))))))) (q (q (q (q (q (q (q (w 0x4c1fc80630462 0x760e580268013 0x1a013c1b901cd 0xa441ce80170112) (w 0x99c11984f1068a 0xbfc27a81cf07b6 0x4fc13782330a86 0xbfc27a854304ce)) (q (w 0x45a00bc233039e 0x84148801704c2 0xa74133813f04de 0x13d40318231039e) (w 0x5e119854305fe 0xa440f682df0039 0x18c11881cf0042 0x8cc2a182ff09ea))) (q (q (w 0xc040748146803b 0x150c00b801d094e 0x2406f80270182 0xac03182e30466) (w 0xc0409282348013 0x5e0f38275094e 0x50200ec07f0001 0xb2a013c3d30a72)) (q (w 0x2bc1e4846704da 0xbfc030805909aa 0xfc411980ea8057 0x15c013403b8012) (w 0xbfc27a82330a86 0x2401d801d05c6 0xe3c01583ec804f 0x13d4119854305c6)))) (q (q (q (w 0x415f83eb05fe 0x2400e803b004e 0x4c1fc800907e2 0x1424072845e8013) (w 0x9fc233402782ce 0xae1bd83af0096 0x150201dc0f10195 0x81c0be40578416)) (q (w 0xa1425b40638412 0xadc014810080f7 0xa1425c4029817e 0x22614a816c8107) (w 0x119a04dc27901a9 0xc2a018c2ff0062 0x27e13d829f03e6 0xea056c2c70275))) (q (q (w 0x7d423b403b816e 0x2d600583f8815f 0x54205fc1570261 0x150c01040c38222) (w 0x27c0e64021852a 0x33617f80270842 0x48206ac15f02d1 0x4b428f40d983ee)) (q (w 0x39600483f281bf 0xd9a073c42707d9 0x71c12c40eb80aa 0x4a406240f180ea) (w 0x59c04a40c582c6 0x4e009840e812b 0xdf2080c22503d5 0x53c05b80b18162))))) (q (q (q (q (w 0xc32081c12900e2 0x40a083c16702aa 0xa92081c12900a6 0x1ee03d825b045a) (w 0x14cc14d81950055 0x13ec0be849301a6 0x1ac294402b85fe 0xbba035c0cf04b2)) (q (w 0x3aa069c2db07b2 0xbfc245815f0256 0xdf402a834281d7 0x1ac0e880d301d6) (w 0x85401782ff0916 0x374055406b8572 0x58407d81a3078e 0x2b611380ac8157))) (q (q (w 0x34e057822303b5 0xfb2075c13907d9 0x4cc01640fb827a 0x18c02b81d8805b) (w 0x47612e811c822f 0x56217801504b1 0x3de03880f7064a 0xb2a015c4e10055)) (q (w 0x1274221412183f6 0x3e407e8464824b 0x3f615d810905de 0x35e06b81210605) (w 0x426122825b07e9 0x11b421b805708b1 0x119c0ca827b04e6 0xfe403882950092)))) (q (q (q (w 0x48616682c305c6 0x4b6233826f09c5 0xb0c084812107d2 0x2e2084c217059a) (w 0xaba090c05b052a 0x952084c1bb0212 0x4ce22c823700e2 0x9cc070849f0249)) (q (w 0x23c04381a304f6 0xbfc0b18453078e 0x23e06e845e810f 0x7e232801f0861) (w 0x119206ec2f90621 0x302036c19500da 0x63c0a5403f807e 0x654013814281c3))) (q (q (w 0x2ee05d83ea824b 0x302075c0a101d5 0x42420b409b8136 0x18c18f4139883a) (w 0x44c127809280c7 0x3f41c8846f043e 0x29c051833d012a 0x8dc11c81290262)) (q (w 0x36c0eb409382be 0xe0401b800f01a6 0x57c049803b00ca 0xbdc11c823701c6) (w 0x4a40298131057e 0xe0c17f84ee8127 0x14c15f803b021a 0x34027403b8252)))))) (q (q (q (q (q (w 0x18a04ac01f009f 0xb942494063838a 0x48c137819908ce 0x36e046821b0552) (w 0x1aa071c10907e1 0x13d40604035806a 0xa6170802880d7 0x28a00bc0170181)) (q (w 0x49c1f540a3814e 0x2f605e83ea81fb 0x103a000c0010055 0x4ca015c40d042e) (w 0x1384236809f041a 0x44e17f82950112 0x294082810f0281 0xedc17b81cd01ea))) (q (q (w 0x954078842f045e 0xdfc1e583a706e6 0x1412052c071018e 0x512011c02300b6) (w 0x16c00284b50496 0x3c61d38393007a 0x9fc08c82c50a49 0xe0c1a383b5070a)) (q (w 0x2408e83f281eb 0x94401e8034820b 0xd617f80cf01a6 0x43402d80f10151) (w 0xbfc24584ff0256 0xd40f5836f003a 0x1fc1ed80b307f2 0xa641f8821505c6)))) (q (q (q (w 0x2cc1fc82ff00da 0x2a602d84b4806b 0xf1c01e803901e9 0x27c069830b0606) (w 0x122c10a80a9058a 0x29201cc16d05fe 0x85401a803903ce 0x1fc1ed83f907e2)) (q (w 0x76171801d0166 0xa5429182730199 0x2cc1fc810507ea 0x761f88215003a) (w 0x4ba01ac0930075 0xa407f4039813a 0x3f401c82e1017a 0xe605d80fa8053))) (q (q (w 0xd0a01dc06f07f1 0xdf2001c3730006 0x1be02c834301aa 0x196094813100c9) (w 0xc2a029c12900a5 0x11ba03fc30f01d2 0x3cc244406980d2 0x104413c84148127)) (q (w 0x57c0b3837c813b 0x114c068830c814b 0x14bc03440a985fe 0x7c297406986fa) (w 0xb6414b83268167 0xb601683f88177 0x2f61fb81cf0039 0x2bc04b822503a9))))) (q (q (q (q (w 0x3541e480d6812f 0x11605f8103008a 0x8e403980c70009 0x117c16280a7008e) (w 0x1617f81290a12 0x85400281350069 0xd602d80ec800b 0x7341b2802f012d)) (q (w 0xd2407780230536 0x31c2378035024a 0x145c036805b00aa 0xbfc090802700e2) (w 0x8e01680bd05c6 0xb401182e30089 0x21c1fa4023817a 0x31c28680a8805f))) (q (q (w 0x2ac083807905f6 0x7ec0a580430316 0xbfc1e3816308a6 0x8c02f802f053a) (w 0x132a011c3db005a 0x53201ac161011e 0x4a40c9810d012a 0x63c05984688087)) (q (w 0x11e13d80c8808b 0x9b202ac0e307ed 0x12c096407381ba 0x64c05c80c70536) (w 0x107428b807100da 0xbfc02d805f082e 0x9bc03d801c80f3 0x12c03e8467011a)))) (q (q (q (w 0x1a4148829b0036 0xfcc05c80c708de 0x145c038806d0326 0x17c03c82ff0916) (w 0x8c016812100b6 0x103419a80288037 0xfcc0c381390212 0x6c1fb805f0a2e)) (q (w 0x12da00dc1210046 0xfcc0b1845304de 0x6c01783f10012 0x2c200dc023005a) (w 0x145c08580270326 0x6e1ed802d0036 0x241f983f5023a 0x13c09b400987ea))) (q (q (w 0xcb200ec01b00ee 0x56c02280f9052a 0xd422a801f003a 0x4a411d80090862) (w 0x1dc061401d831e 0x4a409b800d0036 0x75402b8046801b 0x2441148033090a)) (q (w 0xe0c00d807702d6 0x9c044838106ca 0x7e00782950876 0x19c00f84350101) (w 0x14bc21f8003085e 0x224013800d014a 0x2c11d801b082a 0xa5421d81290222))))))) (q (q (q (q (q (w 0x3f419b40038012 0x61c0ac81a5034e 0xa74210800d0132 0xfe4006c01b052a) (w 0x2400e823b0006 0xfc20640038016 0xc00484bf081e 0xfe404580128017)) (q (w 0xc004800b003b 0x5c03580208017 0xbfc070840f0466 0x6403084fc802f) (w 0x103c119833f00b2 0x5c17f80e10176 0x2400581cf003a 0x184037400b8006))) (q (q (w 0x3400a807504f2 0x9c184800b052a 0xec00482ff00da 0x12fc1f740038006) (w 0x4415a4009816a 0x112c0128085000e 0x117c05080a3009a 0x3140b1818d0312)) (q (w 0x6c1fa825d0006 0x1e00480b507de 0x2600d80770085 0x46a005c0510035) (w 0x152c08b81db0202 0x19411b800f006e 0xe0c1d480df05fa 0x42c094800906fa)))) (q (q (q (w 0x1dc001805305fe 0x65c11d800b0036 0x1dc00280508013 0x2400d80030476) (w 0x160a480b5000e 0x6c003c2bf00a1 0xec004c0050006 0x3600483f28017)) (q (w 0x1cc03080d908cd 0xafc00682790136 0x2c00180050576 0xc07283f48007) (w 0x1041fc40038012 0xc01c40058006 0x2e00180e68013 0x18c22180ad08b1))) (q (q (w 0x27c018826f04e6 0x1240be8193032a 0xa54045802b057e 0xc00282ff0476) (w 0x2dc07580ca801b 0x5640ae80930912 0xbfc249815302ca 0x1c007c003031e)) (q (w 0x20c0f6820305c6 0x1e002825d023e 0x36c0ae804b05e1 0xb6c08a81a10996) (w 0x124c00782910532 0x1c19c84950842 0x7b410182170612 0xfd412e811f0106))))) (q (q (w 0xfbc0c78005001a 0x1e00583db0012 0x172000c0f70001 0x14aa005c201015e) (w 0x1fc1e281f3015e 0x2c15f82ff08ce 0xafc01e81170226 0x31c17f823b00aa)) (q (w 0x2005c00500e2 0x24002800b0576 0x12c42334001800e 0x2740608233047e) (w 0x39c009829d081e 0xfd404580030002 0xc00080e48007 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  intro h10 h14 h15 h28 h44 h51 h58 h59 h64 h79 h92 h114 h116 h122 h123 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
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
  have u74 := (R u10 Z459 10)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2588322 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 Z1937 101),Z4025,(R u1 Z3 1)⟩,⟨(R (R Z614 u74 74) u92 92),(R Z2353 u14 14),(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,⟨Z1180,(R u57 Z3111 57),Z1180,Z1180⟩,⟨(R u78 Z1542 78),Z3524,(R u78 Z1542 78),(R u78 Z1542 78)⟩⟩,⟨⟨(R u1 Z103 1),Z2022,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z883,(R (R (R Z2458 u44 44) u64 64) u176 176),Z883,Z883⟩,⟨Z1217,(R u63 Z3225 63),Z1217,Z1217⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3651,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z163,(R (R Z2164 u105 105) u122 122),Z163,Z163⟩,⟨(R (R Z983 u81 81) u91 91),(R (R Z2670 u50 50) u51 51),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),Z3319,(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z1340 u74 74) u92 92) u122 122)⟩,⟨(R Z1760 u97 97),Z3794,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨(R u10 Z479 10),Z2267,(R u10 Z479 10),(R u10 Z479 10)⟩,⟨(R u21 Z1080 21),(R u115 Z2839 115),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1511,Z3471,Z1511,Z1511⟩,⟨(R Z1869 u116 116),Z3925,(R Z1869 u116 116),(R Z1869 u116 116)⟩⟩⟩,⟨⟨⟨Z35,(R u37 Z1961 37),Z4041,Z35⟩,⟨(R u78 Z651 78),Z2367,(R u78 Z651 78),(R u78 Z651 78)⟩,⟨Z1189,Z3158,Z1189,Z1189⟩,⟨(R u27 Z1554 27),Z3601,(R u27 Z1554 27),(R u27 Z1554 27)⟩⟩,⟨⟨(R u65 Z127 65),Z2029,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z906 u17 17) u50 50),Z2485,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1656,Z3666,Z1656,Z1656⟩⟩,⟨⟨(R Z376 u136 136),(R (R Z2169 u74 74) u122 122),(R Z376 u136 136),(R Z376 u136 136)⟩,⟨Z995,Z2769,Z995,Z995⟩,⟨(R u27 Z1358 27),Z3325,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z1788 u33 33) u51 51),Z3817,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩⟩,⟨⟨(R u27 Z515 27),(R u37 Z2278 37),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u21 Z1085 21),Z2869,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R Z1521 u14 14),Z3489,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u37 Z1879 37),Z3938,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u37 Z1972 37),Z4070,(R u65 Z65 65)⟩,⟨(R (R Z798 u14 14) u15 15),Z2382,(R (R Z798 u14 14) u15 15),(R (R Z798 u14 14) u15 15)⟩,⟨Z1197,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1197,Z1197⟩,⟨(R u63 Z1562 63),Z3632,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z151,Z2054,Z151,Z151⟩,⟨(R u114 Z929 114),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3305,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1727,Z3746,Z1727,Z1727⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R u43 Z2188 43),(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u114 Z2792 114),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z3384,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨Z1825,Z3824,Z1825,Z1825⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z2330,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u21 Z1131 21),(R (R Z2885 u64 64) u184 184),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R Z1526 u14 14),Z3500,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u37 Z1907 37),(R (R Z3969 u15 15) u79 79),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2009,Z4110,(R u1 Z90 1)⟩,⟨(R u78 Z815 78),(R u63 (R u43 Z2394 43) 63),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1203,(R (R Z3206 u122 122) u125 125),Z1203,Z1203⟩,⟨Z1609,Z3642,Z1609,Z1609⟩⟩,⟨⟨Z159,(R u57 (R u43 Z2080 43) 57),Z159,Z159⟩,⟨(R u27 Z944 27),(R u60 Z2664 60),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z3312 u124 124) u127 127),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,⟨(R u114 Z1750 114),Z3767,(R u114 Z1750 114),(R u114 Z1750 114)⟩⟩,⟨⟨(R u10 Z469 10),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u63 Z2814 63),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1500,Z3446,Z1500,Z1500⟩,⟨(R (R Z1843 u44 44) u164 164),Z3868,(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩⟩,⟨⟨(R u10 Z566 10),Z2341,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u21 Z1142 21),(R u57 Z2925 57),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u78 Z1538 78),Z3517,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u37 Z1912 37),(R (R Z3979 u15 15) u79 79),(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1958,Z4030,(R u1 Z9 1)⟩,⟨(R Z616 u92 92),(R Z2354 u14 14),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1182,(R u57 Z3112 57),Z1182,Z1182⟩,⟨(R u78 Z1545 78),Z3525,(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨(R u1 Z104 1),Z2023,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z894,(R (R (R Z2460 u44 44) u64 64) u176 176),Z894,Z894⟩,⟨Z1219,(R u63 Z3227 63),Z1219,Z1219⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3661,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z165,(R (R (R Z2166 u74 74) u105 105) u122 122),Z165,Z165⟩,⟨Z989,Z2753,Z989,Z989⟩,⟨(R u27 Z1352 27),Z3321,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z1765,Z3795,Z1765,Z1765⟩⟩,⟨⟨(R (R u10 Z480 10) u14 14),(R (R Z2270 u107 107) u124 124),(R (R u10 Z480 10) u14 14),(R (R u10 Z480 10) u14 14)⟩,⟨(R u21 Z1082 21),Z2859,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨Z1513,Z3472,Z1513,Z1513⟩,⟨(R Z1870 u116 116),Z3928,(R Z1870 u116 116),(R Z1870 u116 116)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u37 Z1969 37),Z4046,(R u10 (R u1 Z37 1) 10)⟩,⟨(R u78 (R Z723 u74 74) 78),(R u78 Z2368 78),(R u78 (R Z723 u74 74) 78),(R u78 (R Z723 u74 74) 78)⟩,⟨Z1193,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1193,Z1193⟩,⟨(R u63 Z1557 63),Z3602,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨Z141,Z2030,Z141,Z141⟩,⟨(R (R Z908 u17 17) u50 50),(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u57 Z1242 57),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1658 u92 92),Z3668,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩,⟨⟨(R Z377 u136 136),(R u43 Z2181 43),(R Z377 u136 136),(R Z377 u136 136)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z2776 u50 50) u53 53),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z3327,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R u115 Z1797 115),Z3820,(R u115 Z1797 115),(R u115 Z1797 115)⟩⟩,⟨⟨(R u43 Z516 43),(R u37 Z2284 37),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1102 u150 150),(R (R Z2880 u64 64) u184 184),(R Z1102 u150 150),(R Z1102 u150 150)⟩,⟨(R Z1523 u14 14),Z3491,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3963 u15 15) u79 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u37 Z1974 37),Z4075,(R u65 Z67 65)⟩,⟨(R (R Z799 u14 14) u15 15),(R u63 Z2385 63),(R (R Z799 u14 14) u15 15),(R (R Z799 u14 14) u15 15)⟩,⟨Z1199,Z3198,Z1199,Z1199⟩,⟨(R u63 (R u27 Z1566 27) 63),Z3635,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩,⟨⟨Z154,(R u57 (R u43 Z2067 43) 57),Z154,Z154⟩,⟨(R Z930 u81 81),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1288,Z3306,Z1288,Z1288⟩,⟨Z1730,Z3747,Z1730,Z1730⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1040 u92 92) u116 116),(R u114 Z2797 114),(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨(R u21 Z1449 21),Z3385,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R Z1839 u44 44) u164 164),Z3825,(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z2332,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u21 Z1133 21),(R Z2907 u116 116),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u78 Z1529 78),Z3501,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u37 Z1908 37),(R (R Z3970 u15 15) u79 79),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2011,Z4112,(R u1 Z91 1)⟩,⟨(R u78 Z816 78),(R u63 (R u43 Z2399 43) 63),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1206,(R (R Z3207 u122 122) u125 125),Z1206,Z1206⟩,⟨Z1614,Z3644,Z1614,Z1614⟩⟩,⟨⟨Z160,Z2117,Z160,Z160⟩,⟨(R (R Z959 u17 17) u51 51),(R u60 Z2665 60),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122),(R (R Z3315 u124 124) u127 127),(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122),(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122)⟩,⟨(R u114 Z1752 114),Z3769,(R u114 Z1752 114),(R u114 Z1752 114)⟩⟩,⟨⟨(R u10 Z473 10),Z2260,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u63 Z2815 63),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1501,Z3447,Z1501,Z1501⟩,⟨(R (R Z1844 u44 44) u164 164),(R (R Z3919 u15 15) u79 79),(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩⟩,⟨⟨(R u10 Z576 10),Z2343,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u21 Z1143 21),(R u57 Z2928 57),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1539,Z3519,Z1539,Z1539⟩,⟨(R u37 Z1913 37),Z4017,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u37 Z1959 37),Z4035,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R Z617 u74 74) u92 92),Z2356,(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,⟨Z1187,(R u63 (R u57 Z3117 57) 63),Z1187,Z1187⟩,⟨(R u78 Z1546 78),Z3545,(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨(R u65 Z116 65),Z2024,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z895,Z2483,Z895,Z895⟩,⟨Z1223,(R u63 Z3231 63),Z1223,Z1223⟩,⟨(R Z1653 u92 92),Z3663,(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩,⟨⟨Z187,(R (R (R Z2167 u74 74) u105 105) u122 122),Z187,Z187⟩,⟨Z990,Z2767,Z990,Z990⟩,⟨(R u27 Z1353 27),Z3322,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u43 Z1770 43),Z3810,(R u43 Z1770 43),(R u43 Z1770 43)⟩⟩,⟨⟨(R (R u10 Z481 10) u14 14),(R (R Z2274 u107 107) u124 124),(R (R u10 Z481 10) u14 14),(R (R u10 Z481 10) u14 14)⟩,⟨(R u21 Z1083 21),Z2862,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1515,Z3473,Z1515,Z1515⟩,⟨(R u37 Z1873 37),Z3931,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u37 Z1970 37),Z4067,(R u10 (R u1 Z43 1) 10)⟩,⟨Z777,(R u78 Z2371 78),Z777,Z777⟩,⟨Z1194,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1194,Z1194⟩,⟨(R u27 Z1558 27),Z3604,(R u27 Z1558 27),(R u27 Z1558 27)⟩⟩,⟨⟨Z149,Z2042,Z149,Z149⟩,⟨(R u114 Z924 114),(R u114 Z2586 114),(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u57 Z1245 57),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1712,Z3670,Z1712,Z1712⟩⟩,⟨⟨Z406,(R u43 Z2183 43),Z406,Z406⟩,⟨(R (R Z1013 u28 28) u148 148),(R u114 Z2790 114),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z3328,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R (R Z1813 u97 97) u107 107),Z3821,(R (R Z1813 u97 97) u107 107),(R (R Z1813 u97 97) u107 107)⟩⟩,⟨⟨(R u27 Z520 27),(R (R Z2325 u105 105) u125 125),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u85 Z1107 85),(R (R Z2881 u64 64) u184 184),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R Z1524 u14 14),Z3495,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3964 u15 15) u79 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1983 u167 167),Z4077,(R u65 Z71 65)⟩,⟨(R (R Z800 u14 14) u15 15),(R u63 (R u43 Z2388 43) 63),(R (R Z800 u14 14) u15 15),(R (R Z800 u14 14) u15 15)⟩,⟨Z1200,Z3199,Z1200,Z1200⟩,⟨(R u63 (R u27 Z1571 27) 63),Z3639,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩⟩,⟨⟨Z156,(R u57 Z2070 57),Z156,Z156⟩,⟨Z936,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z936,Z936⟩,⟨(R u10 Z1305 10),Z3310,(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨(R (R Z1735 u33 33) u50 50),Z3749,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨(R u10 Z462 10),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u21 Z1044 21),(R Z2803 u117 117),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u21 Z1456 21),Z3412,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R (R Z1840 u44 44) u164 164),Z3854,(R (R Z1840 u44 44) u164 164),(R (R Z1840 u44 44) u164 164)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z2335,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u21 Z1140 21),(R Z2910 u116 116),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1530,Z3505,Z1530,Z1530⟩,⟨(R u37 Z1910 37),(R (R Z3972 u15 15) u79 79),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2016,Z4115,(R u1 Z92 1)⟩,⟨(R u78 Z819 78),Z2435,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1213,(R (R Z3209 u122 122) u125 125),Z1213,Z1213⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3645,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z161,(R u10 Z2135 10),Z161,Z161⟩,⟨(R u115 Z969 115),Z2666,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122),Z3317,(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122)⟩,⟨(R u114 Z1754 114),Z3773,(R u114 Z1754 114),(R u114 Z1754 114)⟩⟩,⟨⟨(R u10 Z474 10),Z2262,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨(R u21 Z1077 21),(R (R Z2829 u51 51) u53 53),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1504,Z3469,Z1504,Z1504⟩,⟨Z1859,Z3922,Z1859,Z1859⟩⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z2346,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1144 21),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u78 Z1540 78),Z3521,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u37 Z1914 37),Z4019,(R u37 Z1914 37),(R u37 Z1914 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u37 Z1960 37),Z4038,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z2366,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z1188,(R u63 (R u57 Z3118 57) 63),Z1188,Z1188⟩,⟨Z1553,Z3598,Z1553,Z1553⟩⟩,⟨⟨(R u65 Z126 65),Z2028,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z897,Z2484,Z897,Z897⟩,⟨Z1226,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z1226,Z1226⟩,⟨(R Z1655 u92 92),Z3665,(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R (R Z2168 u74 74) u105 105) u122 122),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,⟨Z992,Z2768,Z992,Z992⟩,⟨(R u27 Z1355 27),Z3323,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u43 Z1774 43),Z3816,(R u43 Z1774 43),(R u43 Z1774 43)⟩⟩,⟨⟨Z512,Z2276,Z512,Z512⟩,⟨(R u21 Z1084 21),Z2863,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1518,Z3488,Z1518,Z1518⟩,⟨(R u37 Z1875 37),Z3936,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u37 Z1971 37),Z4068,(R u10 (R u1 Z44 1) 10)⟩,⟨Z796,(R u78 Z2374 78),Z796,Z796⟩,⟨Z1195,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1195,Z1195⟩,⟨(R u63 (R u27 Z1560 27) 63),Z3613,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩⟩,⟨⟨Z150,Z2048,Z150,Z150⟩,⟨(R u114 Z925 114),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3304,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1723,Z3742,Z1723,Z1723⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R u43 Z2185 43),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u114 Z2791 114),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z3351,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨Z1818,Z3823,Z1818,Z1818⟩⟩,⟨⟨(R u43 Z521 43),Z2329,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u21 Z1130 21),(R (R Z2884 u64 64) u184 184),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R Z1525 u14 14),Z3496,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u37 Z1906 37),(R (R Z3966 u15 15) u79 79),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨Z88,(R u101 Z1985 101),Z4105,Z88⟩,⟨(R (R Z801 u14 14) u15 15),(R u63 Z2390 63),(R (R Z801 u14 14) u15 15),(R (R Z801 u14 14) u15 15)⟩,⟨Z1201,(R (R Z3205 u122 122) u125 125),Z1201,Z1201⟩,⟨Z1606,Z3641,Z1606,Z1606⟩⟩,⟨⟨Z157,(R u57 (R u43 Z2076 43) 57),Z157,Z157⟩,⟨(R u27 Z941 27),(R (R u115 (R Z2643 u113 113) 115) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z3311 u124 124) u127 127),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1737 u33 33) u50 50),Z3756,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩⟩,⟨⟨(R u10 Z463 10),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u21 Z1046 21),Z2806,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1470 u157 157),Z3420,(R Z1470 u157 157),(R Z1470 u157 157)⟩,⟨(R (R Z1842 u44 44) u164 164),Z3866,(R (R Z1842 u44 44) u164 164),(R (R Z1842 u44 44) u164 164)⟩⟩,⟨⟨Z565,Z2340,Z565,Z565⟩,⟨(R u21 Z1141 21),(R u57 Z2924 57),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R u78 Z1536 78),Z3506,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u37 Z1911 37),(R (R Z3977 u15 15) u79 79),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2017,Z4137,(R u1 Z102 1)⟩,⟨Z822,(R (R (R Z2456 u44 44) u64 64) u176 176),Z822,Z822⟩,⟨Z1215,(R Z3210 u122 122),Z1215,Z1215⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3649,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z162,(R (R (R Z2138 u44 44) u58 58) u170 170),Z162,Z162⟩,⟨(R u115 Z981 115),(R u60 Z2667 60),(R u115 Z981 115),(R u115 Z981 115)⟩,⟨(R (R (R Z1339 u74 74) u89 89) u122 122),Z3318,(R (R (R Z1339 u74 74) u89 89) u122 122),(R (R (R Z1339 u74 74) u89 89) u122 122)⟩,⟨(R u114 Z1755 114),Z3774,(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩,⟨⟨(R u10 Z475 10),Z2264,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u21 Z1078 21),(R u115 Z2838 115),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1507,Z3470,Z1507,Z1507⟩,⟨(R Z1867 u116 116),Z3923,(R Z1867 u116 116),(R Z1867 u116 116)⟩⟩,⟨⟨(R (R Z612 u74 74) u92 92),(R Z2351 u14 14),(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨(R u85 Z1167 85),(R u63 (R u57 Z3106 57) 63),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1541,Z3522,Z1541,Z1541⟩,⟨(R u101 Z1936 101),Z4022,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2588322 ok2588322)
