import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2613440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155503644696) (lf 57349) (lf 57349)) (lf 1433773) (lf 972888033719779464) (lf 8121032777)) (node (node (lf 84122371432581) (lf 139652204838996) (lf 84122371432581) (lf 84122371432581)) (lf 106114751783057) (lf 101553310987325458780586000) (lf 2056439)) (node (lf 10256632912558071889926) (lf 12685107355) (lf 9076798002144061472918) (lf 3187075)) (node (lf 15101075617) (lf 35738289045536) (lf 16980386013) (lf 3178821))) (node (node (node (lf 11074084997) (lf 2080894) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 7315497029) (lf 16175177933)) (node (lf 13758734477) (lf 3691421747) (lf 132506252353737) (lf 16577650871)) (node (lf 1677901832) (lf 11658900734477227950124) (lf 119311307448473) (lf 3227927)) (node (lf 11342749829) (lf 117111747322053) (lf 123710025195735) (lf 3178833))) (node (node (node (lf 9597689991) (lf 136351522422836) (lf 9597689991) (lf 9597689991)) (lf 12819243183) (lf 7449747535) (lf 8523735119)) (node (lf 1812127763) (lf 4026966052) (lf 14698586323) (lf 17114816731)) (node (lf 155037179535378) (lf 16980091053) (lf 6376087635) (lf 3227941)) (node (lf 3691307015) (lf 4899528711) (lf 53332622835744) (lf 3195245))) (node (node (node (lf 22541666164741) (lf 131954281152576) (lf 22541666164741) (lf 22541666164741)) (lf 62125695688721) (lf 16040714383) (lf 508967238012370992)) (node (lf 14295441557) (lf 855784546461073558) (lf 972894631594852500) (lf 69827243663455)) (node (lf 990895282853200012) (lf 106115691405495) (lf 12839366271999406669900) (lf 3309873)) (node (lf 468396903785332744) (lf 44535120453641) (lf 15168209060) (lf 105562780467216)))) (node (node (node (node (lf 1106053) (lf 139648178307096) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 745549) (lf 66528037642281)) (node (node (lf 110511187370117) (lf 138552827412566) (lf 110511187370117) (lf 110511187370117)) (lf 97318390276241) (lf 123709085573321) (lf 2056419)) (node (lf 100615582834835) (lf 16845856923) (lf 136903762043093) (lf 3252619)) (node (lf 123708011454609) (lf 869299194305052832) (lf 16980353229) (lf 3293509))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 14832771277) (lf 132507057627309)) (node (lf 113261375774854) (lf 3691405331) (lf 8855446076609906966728) (lf 16712122584)) (node (lf 119307280507029) (lf 12685107381) (lf 136904298930329) (lf 3162395)) (node (lf 12148056197) (lf 117111478853765) (lf 140202833862863) (lf 3195229))) (node (node (node (lf 10134610055) (lf 109963377180726) (lf 10134610055) (lf 10134610055)) (lf 11745419407) (lf 7449862223) (lf 140203907735727)) (node (lf 10134659219) (lf 99517749035156) (lf 14698569875) (lf 68726792364093)) (node (lf 119859250946194) (lf 69823350956091) (lf 14967070931) (lf 3227943)) (node (lf 100616656707719) (lf 12027664488512367419398) (lf 123709890961569) (lf 3342701))) (node (node (node (lf 40133852274697) (lf 116561655005256) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605713) (lf 62127843434569) (lf 132507124990128)) (node (lf 12147925125) (lf 1107989974220062870) (lf 52232641470535) (lf 69827176546398)) (node (lf 35736342700049) (lf 140200686117039) (lf 12839492374438441812044) (lf 3309875)) (node (lf 92919941079177) (lf 468414498119122952) (lf 7047012391) (lf 131951059927056)))) (node (node (node (node (lf 1089541) (lf 1572928) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 1794253) (lf 68727060930637)) (node (node (lf 110512261177481) (lf 138553498501216) (lf 110512261177481) (lf 110512261177481)) (lf 132503030833297) (lf 123709085573265) (lf 1859763)) (node (lf 118209782161559) (lf 68723839311931) (lf 123709622509721) (lf 3326211)) (node (lf 29139809902597) (lf 106115624206496) (lf 53332690001999) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 138549740404776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 15906480325) (lf 139104127393965)) (node (lf 114910844559501) (lf 12148170899) (lf 8855446076609772716176) (lf 8523849851)) (node (lf 720660063086346376) (lf 12953559221) (lf 9150593986187843240088) (lf 3178785)) (node (lf 25841275035655) (lf 14295801989) (lf 1144037465621479630) (lf 3342685))) (node (node (node (lf 13355901063) (lf 131953610063926) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 14966989007) (lf 139654017433774)) (node (lf 10268876947) (lf 34638307680295) (lf 6174711890) (lf 68726725247036)) (node (lf 12684894357) (lf 69823216705591) (lf 1810525) (lf 3195179)) (node (lf 1384489) (lf 118211393151111) (lf 1013431976714698912) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 136352864600136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62125695639569) (lf 62127843418185) (lf 132506990543024)) (node (lf 1237015) (lf 4094124083) (lf 51682885648406) (lf 140203773386943)) (node (lf 1297071879269580816) (lf 1144019871287689390) (lf 139103053766869) (lf 3309885)) (node (lf 792726454291169416) (lf 119311039013063) (lf 7449665575) (lf 1245208)))) (node (node (node (node (lf 4630618117) (lf 1835104) (lf 4630618117) (lf 4630618117)) (lf 11879686309) (lf 5436448837) (lf 1639378441600868396)) (node (node (lf 9731940485) (lf 139654083887216) (lf 9731940485) (lf 9731940485)) (lf 132504104607889) (lf 114912724066449) (lf 16712130775)) (node (lf 963853893275631750) (lf 68723839311917) (lf 123709622493385) (lf 3227913)) (node (lf 99517413531813) (lf 42336097181701) (lf 69825364418639) (lf 3244363))) (node (node (node (lf 4764803079) (lf 109963242962996) (lf 4764803079) (lf 4764803079)) (lf 4228243471) (lf 8707854109071898083468) (lf 7584211023)) (node (lf 7674638256168252850316) (lf 33538661834789) (lf 5704933395) (lf 8523833403)) (node (lf 972865490711134344) (lf 16980123837) (lf 1794139) (lf 3293473)) (node (lf 2751782919) (lf 5302198343) (lf 53332689952801) (lf 3293535))) (node (node (node (lf 40133852209159) (lf 109964048269376) (lf 40133852209159) (lf 40133852209159)) (lf 26941189333009) (lf 16040714439) (lf 62129722695729)) (node (lf 14295408787) (lf 34088551858198) (lf 121510599237781) (lf 139104999932092)) (node (lf 12684796045) (lf 11732696719620923932726) (lf 53332555767885) (lf 3326251)) (node (lf 26940786663433) (lf 1646665) (lf 15906660517) (lf 1179664))) (node (node (node (lf 110510650499207) (lf 123159530176596) (lf 110510650499207) (lf 110510650499207)) (lf 91882494649641645491191824) (lf 62128917192777) (lf 811091)) (node (lf 47830433718279) (lf 4228341787) (lf 9076798002144061571270) (lf 1148555359906676926)) (node (lf 12953329817) (lf 35738356162593) (lf 139103322218709) (lf 3277119)) (node (lf 385069) (lf 119311039013001) (lf 60480119423014) (lf 105563317338136))))) (node (node (node (node (node (lf 155653) (lf 131951596797976) (lf 155653) (lf 155653)) (lf 1532077) (lf 972891882211819656) (lf 8121032745)) (node (node (lf 92918464454789) (lf 123159664394326) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607919) (lf 101553901283135817486237712) (lf 2023651)) (node (lf 10256777027746147745798) (lf 16845873339) (lf 9076798001593970114710) (lf 3195139)) (node (lf 106113677861009) (lf 35738154827808) (lf 139103053717709) (lf 3195205))) (node (node (node (lf 13221568645) (lf 100066832859176) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 7315628109) (lf 16175177901)) (node (lf 918828891648401540) (lf 3959857203) (lf 123709085524113) (lf 2039929)) (node (lf 17593863946248) (lf 106115557187765) (lf 136903762026649) (lf 3277079)) (node (lf 99517413499013) (lf 13758963909) (lf 140202833862875) (lf 3211601))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (lf 11879702671) (lf 6375989319) (lf 8523735087)) (node (lf 3422740499) (lf 103915996881045) (lf 14295916691) (lf 17114816699)) (node (lf 155037179789339) (lf 9298023808194401697964) (lf 4501428942933745877018) (lf 3309861)) (node (lf 10846928735012546469894) (lf 5839118407) (lf 53332488618016) (lf 3244397))) (node (node (node (lf 40133852209157) (lf 136352327729216) (lf 40133852209157) (lf 40133852209157)) (lf 35737416605737) (lf 8781650092566125265038) (lf 508966138500743216)) (node (lf 99516071190661) (lf 1107989974220161190) (lf 990909030104334484) (lf 69827243663423)) (node (lf 990895282450497676) (lf 140200686117051) (lf 12839492374438441861204) (lf 3326257)) (node (lf 468400752277372936) (lf 57729796874309) (lf 129757540286628) (lf 109960827043856)))) (node (node (node (node (lf 1204357) (lf 1376296) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 745551) (lf 62129453998121)) (node (node (lf 110512261111941) (lf 139652339056726) (lf 110512261111941) (lf 110512261111941)) (lf 132503030833321) (lf 132505178595529) (lf 2056403)) (node (lf 118207768879251) (lf 9224227824150620029082) (lf 119311441764505) (lf 3260675)) (node (lf 1008911880453030032) (lf 106115624304816) (lf 1826911) (lf 3342661))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 15906513101) (lf 16980484301)) (node (lf 1187857) (lf 11289668611578937106450) (lf 8265082710607389065360) (lf 16712122584)) (node (lf 119307817394327) (lf 139100906021045) (lf 136903761928345) (lf 3277083)) (node (lf 810742502202318980) (lf 13490495621) (lf 140202699612375) (lf 3244381))) (node (node (node (lf 11208351879) (lf 116560447045686) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 7449731087) (lf 132507191861423)) (node (lf 10403111059) (lf 846776247694688404) (lf 1744981) (lf 68727664902236)) (node (lf 10805797013) (lf 35738356211759) (lf 14967070875) (lf 3260711)) (node (lf 100617059360903) (lf 118211393167559) (lf 1013431976714764496) (lf 3211631))) (node (node (node (lf 40134926016521) (lf 117661166649416) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446957) (lf 62128917192783) (lf 1085498367919390896)) (node (lf 14295408773) (lf 9076653868811560468630) (lf 52232641470487) (lf 69827176546366)) (node (lf 53328528744465) (lf 140200551866551) (lf 123709890978005) (lf 3178813)) (node (lf 97318121808009) (lf 468418346611163144) (lf 7449894983) (lf 136349106503696)))) (node (node (node (node (lf 2483101701) (lf 1638472) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 1794255) (lf 68727060930605)) (node (node (lf 110512261243017) (lf 139653010145376) (lf 110512261243017) (lf 110512261243017)) (lf 106114751733905) (lf 132505178595473) (lf 1728691)) (node (lf 118209782145171) (lf 68723570860085) (lf 136903762043081) (lf 3350935)) (node (lf 29140078338053) (lf 106115489988768) (lf 69825498701911) (lf 3342663))) (node (node (node (lf 1105927) (lf 139649252048936) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 13758931085) (lf 1135039063399170220)) (node (lf 6493974569610265067656) (lf 12550856883) (lf 1728595) (lf 8389615707)) (node (lf 7969714099905612644488) (lf 139101174472885) (lf 9150562459341049888920) (lf 3211553)) (node (lf 3154452519) (lf 954875284611965060) (lf 1843297) (lf 3211615))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 16040730831) (lf 1974385)) (node (lf 99516071190675) (lf 30239992635415) (lf 5704925252) (lf 139104127525053)) (node (lf 14832378005) (lf 69823216672815) (lf 53332555817045) (lf 3244331)) (node (lf 26940786663461) (lf 113263121064070) (lf 1013431976446263456) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 138551887888456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62126769446929) (lf 44535388905489) (lf 1007715)) (node (lf 30238247673875) (lf 4094124059) (lf 47834259308566) (lf 1148555360443678942)) (node (lf 1297089471455625232) (lf 1581121) (lf 14832853205) (lf 3326269)) (node (lf 92919873962120) (lf 119310502125705) (lf 60480119652422) (lf 92369177608216)))) (node (node (node (node (lf 4630814725) (lf 1966192) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 6241787981) (lf 1639371844329504812)) (node (node (lf 11611021453) (lf 139654620758136) (lf 11611021453) (lf 11611021453)) (lf 8855301943827497320616) (lf 132506252353741) (lf 16712130743)) (node (lf 1253401) (lf 68723570810925) (lf 136904298930389) (lf 3293449)) (node (lf 11611218085) (lf 46734143692805) (lf 12913153249393756520526) (lf 3260747))) (node (node (node (lf 2617434119) (lf 116560312827956) (lf 2617434119) (lf 2617434119)) (lf 7449600047) (lf 1695823) (lf 7584210991)) (node (lf 7674638256168252850312) (lf 32988906012708) (lf 6107619411) (lf 17114833147)) (node (lf 972865490711117960) (lf 12685058221) (lf 6376104027) (lf 3326241)) (node (lf 30239724199943) (lf 43435608825863) (lf 53332555735073) (lf 3318163))) (node (node (node (lf 40134925950983) (lf 116561118134336) (lf 40134925950983) (lf 40134925950983)) (lf 62125695688745) (lf 13893165199) (lf 62129722499121)) (node (lf 117110136283283) (lf 30239925518358) (lf 119311307415701) (lf 1139548160517701820)) (node (lf 846764701211852940) (lf 11732696719620923932718) (lf 68725987057749) (lf 3178801)) (node (lf 26940786647049) (lf 44535120453701) (lf 15906414757) (lf 92368640737296))) (node (node (node (lf 92919001325703) (lf 131955623329876) (lf 92919001325703) (lf 92919001325703)) (lf 106114751783081) (lf 53331750363153) (lf 811059)) (node (lf 47832447000599) (lf 8254906427) (lf 8191327264458147414166) (lf 1148553160883421374)) (node (lf 15100813465) (lf 35738221944865) (lf 15101305045) (lf 3309887)) (node (lf 483373) (lf 972891882211819716) (lf 8121098345) (lf 109961363914776))))) (node (node (node (node (node (lf 155655) (lf 136349643374616) (lf 155655) (lf 155655)) (lf 1532079) (lf 972891882211803272) (lf 7047028777)) (node (node (lf 110510650499205) (lf 131955757547606) (lf 110510650499205) (lf 110510650499205)) (lf 132503030849681) (lf 101553901350691461298487312) (lf 2023635)) (node (lf 10256777044238889312262) (lf 12819325083) (lf 123709622509781) (lf 3219847)) (node (lf 123705863905425) (lf 106115691421873) (lf 14832804045) (lf 3227973))) (node (node (node (lf 10000375941) (lf 105564391079976) (lf 10000375941) (lf 10000375941)) (lf 15906349229) (lf 3984911095072614285324) (lf 139104396091597)) (node (lf 113809185431687) (lf 3557187603) (lf 132505178546321) (lf 16712122584)) (node (lf 2147688456) (lf 12953559227) (lf 136904298930377) (lf 3293463)) (node (lf 12148121765) (lf 112713432342661) (lf 123710025162959) (lf 3293521))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 7449731143) (lf 13503584177088541343790)) (node (lf 5570224147) (lf 103366241173668) (lf 14698602707) (lf 2072701)) (node (lf 14698111123) (lf 1564735) (lf 14967087323) (lf 3326245)) (node (lf 100617059377319) (lf 5302181895) (lf 123710025212065) (lf 3260781))) (node (node (node (lf 40134925950981) (lf 138551351017536) (lf 40134925950981) (lf 40134925950981)) (lf 26941055115281) (lf 1712209) (lf 132507057660081)) (node (lf 117108257235077) (lf 1107989974220161174) (lf 990910679573102740) (lf 69827243532351)) (node (lf 990895282853150860) (lf 106115691372719) (lf 12839492374438441861196) (lf 3162419)) (node (lf 468400752277356552) (lf 44535120437257) (lf 15839297700) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 1474612) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 181425459019852) (lf 66527500509225)) (node (node (lf 92919001391241) (lf 131956428636256) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766673) (lf 114912858284177) (lf 2056371)) (node (lf 100615582834823) (lf 1548349) (lf 123709622509769) (lf 3293443)) (node (lf 1351717) (lf 106115624304800) (lf 53332690034775) (lf 3211591))) (node (node (node (lf 13221666949) (lf 131952670539816) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 14027432077) (lf 16980484269)) (node (lf 26940249612297) (lf 12282405043) (lf 8855378520966094717072) (lf 2040024)) (node (lf 119307280507017) (lf 16980091067) (lf 9150593986187843240136) (lf 3293467)) (node (lf 1368103) (lf 14295867589) (lf 140202699579599) (lf 3277149))) (node (node (node (lf 13355835527) (lf 117659958689846) (lf 13355835527) (lf 13355835527)) (lf 12819226767) (lf 4058707078566841466894) (lf 140203773255855)) (node (lf 14161207443) (lf 103366241058964) (lf 51132995625029) (lf 68727664902204)) (node (lf 12684894363) (lf 69823350956087) (lf 16846119067) (lf 3326247)) (node (lf 95668787273862) (lf 113812943986823) (lf 8302034753247350751392) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 123158724870216) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 53331750412305) (lf 1085498367919390896)) (node (lf 14295670933) (lf 1531963) (lf 52232641372183) (lf 69827176415294)) (node (lf 53330676293657) (lf 140200551833775) (lf 139103322218715) (lf 3244349)) (node (lf 792726454291169416) (lf 468418346611146760) (lf 7449894951) (lf 138548129792016)))) (node (node (node (node (lf 4630585349) (lf 1736788) (lf 4630585349) (lf 4630585349)) (lf 7315365933) (lf 14631420108) (lf 62129722466349)) (node (node (lf 7379454313395251101828) (lf 136355548954736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607913) (lf 123709085556937) (lf 1126035161941164210)) (node (lf 118209782145159) (lf 35738221977645) (lf 119311441666201) (lf 3178761)) (node (lf 1315075283132653572) (lf 1613893) (lf 69825498701903) (lf 3162443))) (node (node (node (lf 1543577607) (lf 100067638165556) (lf 1543577607) (lf 1543577607)) (lf 3154436111) (lf 15906611405) (lf 1957999)) (node (lf 7674566190327676371080) (lf 12282388627) (lf 5839167571) (lf 8389615675)) (node (lf 972865490711134356) (lf 12953559213) (lf 9150593986187843141784) (lf 3244321)) (node (lf 30239321546759) (lf 1630279) (lf 53332690051153) (lf 3244383))) (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 14027448463) (lf 62129856946257)) (node (lf 117108257235091) (lf 34638307581975) (lf 6174711876) (lf 139105000063196)) (node (lf 12684894349) (lf 11732417495893935570990) (lf 68725987057755) (lf 3260715)) (node (lf 22542605918217) (lf 117661167575174) (lf 1013430876934635680) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 139651399532616) (lf 84122371432583) (lf 84122371432583)) (lf 91880723694654925561987088) (lf 62128917192781) (lf 1007699)) (node (lf 47830433718291) (lf 8254890043) (lf 51682885550102) (lf 1148555360443678910)) (node (lf 1297089473536073744) (lf 35738356260913) (lf 16980353243) (lf 3162431)) (node (lf 96768366002312) (lf 119311039013061) (lf 60480119652390) (lf 98966247473176)))) (node (node (node (node (lf 9463472261) (lf 2031736) (lf 9463472261) (lf 9463472261)) (lf 15906250925) (lf 7315529805) (lf 1639378441399271468)) (node (node (lf 13758505101) (lf 139654889193596) (lf 13758505101) (lf 13758505101)) (lf 8855234388183685070992) (lf 123709085556881) (lf 17114783959)) (node (lf 18143619768329) (lf 11658630518499585720364) (lf 123709622493337) (lf 3162391)) (node (lf 99517145063557) (lf 1459208065542299652) (lf 12913288357932669026382) (lf 3293515))) (node (node (node (lf 4764917767) (lf 123157382692916) (lf 4764917767) (lf 4764917767)) (lf 4058562945784431820814) (lf 5436465223) (lf 69826572574799)) (node (lf 7674638256168252833928) (lf 4026966066) (lf 5839151123) (lf 16980599003)) (node (lf 1269787) (lf 139100905971885) (lf 6241869907) (lf 3178789)) (node (lf 3691372583) (lf 5839069255) (lf 53332622934096) (lf 3342687))) (node (node (node (lf 13745036271621) (lf 117660629778496) (lf 13745036271621) (lf 13745036271621)) (lf 35737416622097) (lf 16040845519) (lf 508967238281003088)) (node (lf 10268876933) (lf 34088551759894) (lf 990910679573217476) (lf 139104060407996)) (node (lf 990879889287708812) (lf 11732696719620923899950) (lf 68725987057741) (lf 3211569)) (node (lf 216195324652584968) (lf 40136939708425) (lf 15839543492) (lf 98965710602256))) (node (node (node (lf 110511187370119) (lf 136353669906516) (lf 110511187370119) (lf 110511187370119)) (lf 97318524493969) (lf 62127843385361) (lf 679987)) (node (lf 47832446984211) (lf 4501284810151336230938) (lf 9076798002144061571222) (lf 9408965512754617893054)) (node (lf 12953329809) (lf 35738289143856) (lf 139103322218701) (lf 3326271)) (node (lf 483375) (lf 7969930299079227113608) (lf 7584161865) (lf 116558433779736))))) (node (node (node (node (node (lf 141838207991812) (lf 138548666662936) (lf 141838207991812) (lf 141838207991812)) (lf 12483674284) (lf 647245) (lf 66528037642313)) (node (node (lf 92919001325701) (lf 136353804124246) (lf 92919001325701) (lf 92919001325701)) (lf 106114751766697) (lf 101553901350691461298454544) (lf 2023603)) (node (lf 10256777044238822162438) (lf 16845889723) (lf 119311441764553) (lf 3227907)) (node (lf 123708011454617) (lf 106115691421857) (lf 16980353237) (lf 3260741))) (node (node (node (lf 11074117765) (lf 109962437656616) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 14027432133) (lf 139104396091565)) (node (lf 113811198713999) (lf 3959873587) (lf 132506252353681) (lf 2040054)) (node (lf 88520954929301) (lf 139101174472891) (lf 123709622395033) (lf 3326231)) (node (lf 11611185285) (lf 14295834821) (lf 140202833862871) (lf 3178845))) (node (node (node (lf 13355786375) (lf 105565330604086) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 5302181903) (lf 140203907735759)) (node (lf 369322658980085779) (lf 103366241173652) (lf 14430134419) (lf 68727731888189)) (node (lf 14698373275) (lf 35738356244535) (lf 14832853147) (lf 3211559)) (node (lf 96218610196615) (lf 5839052807) (lf 123710025179297) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 139650862661696) (lf 22541666230281) (lf 22541666230281)) (lf 62125695672361) (lf 53331750412361) (lf 132507124990160)) (node (lf 117110136316053) (lf 1107986125593821334) (lf 1761367) (lf 69826438225983)) (node (lf 1318945) (lf 140200686117047) (lf 12839492372788973043788) (lf 3227955)) (node (lf 97318121824421) (lf 468418346611163204) (lf 7449944135) (lf 117657408552976)))) (node (node (node (node (lf 9798992004) (lf 1490998) (lf 9798992004) (lf 9798992004)) (lf 7315267629) (lf 1695949) (lf 1941613)) (node (node (lf 110511187435657) (lf 136354475212896) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607917) (lf 132506252353743) (lf 1859795)) (node (lf 118207768879239) (lf 35738222026805) (lf 136904298930391) (lf 3318163)) (node (lf 29140078370853) (lf 869299194305052832) (lf 69825498701915) (lf 3227975))) (node (node (node (lf 13221798021) (lf 136350717116456) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 14832738501) (lf 15906480301)) (node (lf 44533509529617) (lf 12550840499) (lf 8855446076609906933904) (lf 2056315)) (node (lf 119307817394313) (lf 106115557138605) (lf 8265118743802991411352) (lf 3326235)) (node (lf 30239724216359) (lf 13758931077) (lf 1008928926708973774) (lf 3293533))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 14027448519) (lf 131957436039342)) (node (lf 7748434236364146507923) (lf 1499191) (lf 50583239802948) (lf 68727664771132)) (node (lf 10403094669) (lf 69823350956079) (lf 9224371956933029675162) (lf 3162411)) (node (lf 100067236438150) (lf 118210990497927) (lf 1013431976714764448) (lf 3342703))) (node (node (node (lf 79790579942186610048679940) (lf 131954818023496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62126769446953) (lf 53331750395977) (lf 132507124760752)) (node (lf 117110136283269) (lf 4228358203) (lf 51682885648454) (lf 69826371108926)) (node (lf 53330676293649) (lf 864796144299327662) (lf 15101305051) (lf 3277117)) (node (lf 96768366002340) (lf 110514274869385) (lf 6644359207) (lf 139647641436176)))) (node (node (node (node (lf 2483134469) (lf 1753174) (lf 2483134469) (lf 2483134469)) (lf 3984766962290204639244) (lf 1679437) (lf 1639378441600868428)) (node (node (lf 7379454317793297612932) (lf 138554572243056) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 132503030800529) (lf 132505178579145) (lf 17114800375)) (node (lf 819738705199775878) (lf 68723839311925) (lf 136903762043033) (lf 3211529)) (node (lf 1315079681447600132) (lf 46734412161093) (lf 69825364451415) (lf 3195211))) (node (node (node (lf 2617319431) (lf 105565196386356) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 15906480269) (lf 8523751535)) (node (lf 7674638247921714299016) (lf 1482805) (lf 6107603027) (lf 8523833435)) (node (lf 972861642219094152) (lf 139101174472877) (lf 9150593986187708924056) (lf 3277089)) (node (lf 3691323431) (lf 47834058006599) (lf 53332690051105) (lf 3277151))) (node (node (node (lf 22541666164743) (lf 139650191573046) (lf 22541666164743) (lf 22541666164743)) (lf 35737416622121) (lf 14966972615) (lf 62129856946225)) (node (lf 12147925139) (lf 34088551858214) (lf 121510599237843) (lf 139105000063164)) (node (lf 14832607393) (lf 96114251527134608856891438) (lf 68725718605909) (lf 3309867)) (node (lf 57727112241189) (lf 117661570228358) (lf 1859683) (lf 83572547584016))) (node (node (node (lf 92918464454791) (lf 117661971955796) (lf 92918464454791) (lf 92918464454791)) (lf 91882494582086001678942224) (lf 53331750395921) (lf 1007667)) (node (lf 30238247673863) (lf 4228341811) (lf 119311441649815) (lf 1148555360443547838)) (node (lf 10805780625) (lf 35738356260897) (lf 123709890928845) (lf 3211583)) (node (lf 96768365985928) (lf 119310502109321) (lf 57181181886502) (lf 100065759117336)))) (node (node (node (node (lf 10000343173) (lf 2064508) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 6241755205) (lf 16980517101)) (node (lf 13758472325) (lf 1466419) (lf 132505178579089) (lf 17114783927)) (node (lf 2147688470) (lf 11658900736126696767532) (lf 136903762026697) (lf 3211543)) (node (lf 12148088997) (lf 1459212463857246212) (lf 12913288357382577635406) (lf 3342667))) (node (node (node (lf 4765048839) (lf 131953475846196) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 6376005711) (lf 69826572574767)) (node (lf 1204243) (lf 3557179428) (lf 14430150867) (lf 16980598971)) (node (lf 155035032051730) (lf 16980091061) (lf 8255152219) (lf 3195173)) (node (lf 3154436103) (lf 47833655336967) (lf 53332622934048) (lf 3178861))) (node (node (node (lf 40133315338245) (lf 123158187999296) (lf 40133315338245) (lf 40133315338245)) (lf 62126769446959) (lf 14966972559) (lf 508967238281003056)) (node (lf 12147957909) (lf 100617327796375) (lf 990910679573217428) (lf 2089087)) (node (lf 990895282853200020) (lf 11732696719070832541742) (lf 68725718556749) (lf 3260721)) (node (lf 468400752277372964) (lf 57729796874311) (lf 15839543460) (lf 100065222246416))) (node (node (node (lf 110512261111943) (lf 138552693194836) (lf 110512261111943) (lf 110512261111943)) (lf 132503030849705) (lf 62128917192721) (lf 67076786634802)) (node (lf 47832446984199) (lf 12819341499) (lf 9076770979996205891734) (lf 3162371)) (node (lf 15100813457) (lf 35738289143840) (lf 15101305037) (lf 3350935)) (node (lf 163831125229612) (lf 936859236700815496) (lf 7584161833) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ba44fc3bd09dd 0x2142450c3c30b22 0x1a1c17448a38bf6 0xcec16642e185c2) (w 0xb92174c0e90346 0x67416648a5855a 0x1ac437648a781d2 0x22ae25a84f09153)) (q (w 0x22b63658675099d 0xd8e1b18369040d 0x3a457c6750dd9 0x28a458c07d0112) (w 0xa8415e48b38866 0x22de19882c6916b 0x22e634e85ad09f1 0x22ee2fb867b05b5))) (q (q (w 0xb5a45ec3bd09e9 0x6540ff8353035e 0x1c04384873d0ea6 0x22fe00386ff0e0e) (w 0x47a460c5450829 0x18dc37548c381f6 0x1a1434586f2918b 0x232630f86d4918f)) (q (w 0xc040a448cb8d7a 0xb62466c15d02ca 0x19f427848cf8cee 0x234e06c800e91a3) (w 0x1b5246ac2a105b1 0x12d426848d78d76 0x236e34e84fc91b3 0x237606980e3001d)))) (q (q (q (w 0x13ee27d86850a01 0x1382280c5a50796 0x238607788df8752 0x210a3a5c7cd0e95) (w 0x1b52471c83f0c3e 0x14ac43448e58d02 0x148443e48e78a46 0x1ff2473c8e710e2)) (q (w 0x239c40287fb0a3e 0x14ac294886c91cf 0x223c293887091d3 0x149440048e991d2) (w 0x23a647488050ff6 0x137a475c6bb0db1 0x187c46b48ed81ce 0x2194433886111df))) (q (q (w 0x20cc477883091e3 0x1f543cb48f3905a 0x1f163e687c491eb 0x23aa47bc1871031) (w 0x201c40488f98666 0xcf436c48fb8ff2 0x17ec33048fd8d76 0x21b428a888291ff)) (q (w 0x1444293886a9203 0x148442d49019202 0x19d4374490390b2 0x1372483c4ef120b) (w 0x149c42f49098742 0x149c40c490b90b2 0x1aec36b490d9026 0x24461e784fa921f))))) (q (q (q (q (w 0x2042489c34d0dd9 0x1c7c080491582f2 0x246606f880c922f 0x40a48dc687058d) (w 0xa1c103491d8e3e 0x20e42958840923f 0x8e411a82d69243 0x8e61d084e4846b)) (q (w 0xafa491c4a10ba9 0x1a6444549258542 0x39c41c49278d2e 0x187c36e492990d2) (w 0x1c3e38787249257 0x1c9642280e71101 0x21ea496c19f0589 0x1e72497c83f01ce))) (q (q (w 0x7fc20687570f76 0x24ce32482069263 0xb9a49ac6990d51 0x1a6c35449378392) (w 0x24ee15882c69273 0x241a49ec0db001d 0xe2a223c4470896 0xf3c007444b852a)) (q (w 0x24fe0cc82cc920f 0x1d624a0c3330db1 0x137a3acc1ff0e26 0x1a7c1724943897e) (w 0x251e0e482e0928b 0x81a4a4c33f0db1 0xd141c0494b8d7e 0x1c863e88720929b)))) (q (q (q (w 0x20ee06f80e11075 0x10524a7c58709bd 0x254e2b989518b0a 0x404393c7130e4d) (w 0x255e10c820692ab 0x16244acc6250db9 0x161406c84e492b7 0xcfc163495d8742)) (q (w 0x25860e282e092bf 0x138a4b1c36b040d 0x67c1d382cb0d26 0x259e34b86a692cb) (w 0x25a641e8187106d 0x25ae0bd817910bd 0x134a4b6c17b1031 0x1684488496f896a))) (q (q (w 0x25c60bd81329223 0x1bb24b9c2950725 0x187c33349758d6e 0x1a1434982e692ef) (w 0x25ee35e854e92f3 0x10524bec69f05cd 0x19f4269497f8aea 0x1d5e3ab81fe9303)) (q (w 0x25224c1c6970d51 0x116432849858b02 0x15142178414930f 0x26262e985d508ae) (w 0x51626481450a9d 0x1326143819903ed 0x13c24c5c6810db1 0x42c007498d915e)))))) (q (q (q (q (q (w 0x1a84173498f821e 0x257e156895e9323 0x264e0868109001d 0xe4a4cac29503e9) (w 0x24f24cbc1790672 0xeb420a493d81de 0x266e2c282389333 0x3a4cec3a709c1)) (q (w 0x4ca4cfc0e501aa 0x9bc1c049a1811e 0x269630785de9347 0xe0a4d3c0990165) (w 0x1ac436749a982ce 0x26b621585dc9357 0xd341c049af884e 0x26ce1d684dc9363))) (q (q (w 0xe224dac34d05ad 0x3a4dbc247047e 0x26ee06e89b981a2 0x17824dec0dd0275) (w 0x130420a49bf874e 0x270e28f86aa9383 0x3a4e2c67d0579 0x160c4d949c78192)) (q (w 0x272633b89129367 0x1bca4e5c593136a 0x1ac3eb49cd8d76 0x27463e88706939f) (w 0x17724e9c0070ea6 0x1e041cf49d5872a 0x275e20687950e02 0x17742f082230c65)))) (q (q (q (w 0xcac19e820693b3 0x1c4e8879893b7 0x6c0f049d1881a 0x1c0c382891693bb) (w 0xa8415d4705800e 0x277e15682c8922f 0x17724f0c59309dd 0xa8416b49e38c56)) (q (w 0xcb41a0820693cb 0x279e2c4897e865b 0x1c424f4c2490151 0xac406747118e26) (w 0x27ae06b800e8e27 0x275426749ed81d2 0x1c043c0839c93ab 0x27c6206879513df))) (q (q (w 0x81a49dc0d71275 0x3a44af49f38566 0x27de25a84ee93eb 0x27924fcc6b10d95) (w 0x19e426949fb869a 0x27fe315841493fb 0x16fa500c3610719 0xc341c74a0382da)) (q (w 0x281e18b86ce940b 0x199a504c4790b85 0xdfa505c66f043a 0x1b0c1034a0d862e) (w 0x284618b8382941f 0x11e41f54a1382da 0x285e0368a158c16 0x13d250cc0fb101d))))) (q (q (q (q (w 0xa8416d4a1b81f6 0x286a50fc0fb143b 0x184c3664a218b26 0x289623c85c09447) (w 0x78a513c2550705 0x195c3664a298c16 0x28b607881229457 0x170a517c47f0b81)) (q (w 0x183c3654a3188ca 0x28d618b88b49467 0x1c1e3848707000d 0x1792384c67d09a1) (w 0xafa51bc60f031a 0x5b409247098e12 0x28ee07d84f29473 0xbc0d54a3d896a))) (q (q (w 0x2906078811e947f 0x1792521c4210d95 0x1efc30d4a4583ce 0x10343ca8701148f) (w 0x292e15682c49493 0xe22526c2b1001d 0x274c0ff4a4f8526 0xb1c0d48a4c93a7)) (q (w 0x6945254a4d859a 0x294e21883b294a3 0xaf252ac47b0b85 0x281c18b8a578cee) (w 0x296623c83e6940f 0xb5a3a9c75303fd 0x19d43654a5b8cf6 0x1b41f44a5d89a2)))) (q (q (q (w 0x29860b3812494bf 0x81a3ccc7990819 0xca41034a638646 0x19d43674a658676) (w 0xeca534c4cf14cf 0x260415f4a6b805e 0x29be10f82c694db 0x1c04538c73d0329)) (q (w 0x2042539c0070dfe 0x26c1144a7582da 0x11e423f87e294ef 0x29ee31686da94f3) (w 0x1f6e03680690fb5 0x134a53ec62d0bbd 0x19dc3764a7f872a 0x2a0e2ac84ce9503))) (q (q (w 0x1c0638086ff000d 0x27bc37f4a8581ee 0x156c46c46ff800e 0x2a1e2c585be93df) (w 0xd52544c0f70245 0x12d42794a8b8eee 0x2a3e35d86f4951b 0x2262548c0fb102d)) (q (w 0x15c420a4a938b26 0x3a54bc583152b 0x6a40074a998986 0x13cc33e82da9537) (w 0x2a7e1d885e0953b 0x19f42794aa1801e 0x2a9607d8a9c9547 0x3a284c5090d55))))))) (q (q (q (q (q (q (w 0x26c05c4aa7805e 0xaf433b86ce9553 0x1ca63e987289557 0x1392556c5930b79) (w 0xe9c26e4aaf8762 0x20a42c988329563 0x130c15a86949567 0x2ade2c985be956b)) (q (w 0x12a255cc5230d55 0x2aee05980bb013a 0x2d228bc5170d55 0x28fc2ee4abd8102) (w 0x2b061128632957f 0x13f2561c9131021 0xc6c3664ac5897e 0x23d43d94ac78c26))) (q (q (w 0x2b262cf88f5881a 0xd0a55ec0991579 0x24c09d43018602 0x2b2e0b787d88687) (w 0x206a566c26d0705 0x11e42de4acf88f2 0x2b4e2c9882095a3 0xb22531c32f14c5)) (q (w 0x59c2e84ad58352 0x14943524ad78aa2 0x2b6e2d3881895b3 0x138256ec18d0581) (w 0x1b45144adf897e 0x2b8603681e29453 0x13cc571c6790be5 0x2b9e31b866095cb)))) (q (q (q (w 0xe341c9828d06c5 0x24d2575c33115d3 0x8641624aed8a1e 0x2bbe10e86d70d1a) (w 0x1ba2578c47d07d5 0x146c3544af38c6e 0xd841b282068d53 0x2c004811895eb)) (q (w 0x91410d829c95ef 0x81a57cc391071a 0xe441c6821b064a 0x44c26384fe95f7) (w 0x44c0074afd8d42 0x2c062d386f695ff 0x13fa581c6a106ce 0x1f8a2e3c5030b8e))) (q (q (w 0x81a582c06d00ce 0x1e0a583c325066a 0x6041c947838faa 0x14402982e69613) (w 0x190432189309617 0x2c3e33c85f6961b 0x4e2588c1b70bf1 0x841644b13808a)) (q (w 0xe4258ac0e30276 0xd945834b178506 0x280258cc3910726 0xa3c1418207160e) (w 0x19cc2f94a019632 0x2c7624a85d49637 0x1ac43744b1f8afa 0x2c8e24785d29643))))) (q (q (q (q (w 0x2c9624785a50ba5 0x2c9e2d0856f0b9d 0xb9411f810d0399 0x2244de4b2985c6) (w 0x2cb631a86f29657 0x4d2597c0f105cd 0xb32598c139003e 0x11f41f64b3381be)) (q (w 0x2cde11f8390966b 0xd841b2828f040d 0x13ca59cc38d0726 0x12843374b3b961e) (w 0x2cfe1b08206967b 0x2d0634f836705c5 0xb325a1c5051589 0x178a5a2c01f0042))) (q (q (w 0x187c36b4b478c1e 0x255e12089569693 0xe4c16382cd055e 0x2d3607384e09697) (w 0xb125a7c6371641 0x1a441644b518d22 0x2d3625f8b4c96a7 0xd8c1c882450de9)) (q (w 0x2d5e21585d496ab 0xfb2388c711000d 0xa0c5314b5980d6 0xd9459b82e296b7) (w 0xe441b28a6296bb 0xef42794b5f8726 0x2d8e1de85f896c3 0x19c25b2c2ff06e1)))) (q (q (q (w 0xdb44b14b678942 0x2da612582e292c7 0x1a7c35d836d0dea 0x229412382e696d7) (w 0x11f45734b6d855a 0x22945b68b6495cf 0x29be53782c896cb 0xb825b7c5a711b5)) (q (w 0x2dce0d68b71868a 0x1bf25bac6370cbd 0x9b43f44b778c6a 0x8fc1704b7984de) (w 0x2df64b188a496f7 0x2d961568b65058d 0x1b725bec69f16f9 0x9c44014b7f8446))) (q (q (w 0x1a7c4524b818fae 0x18dc5b14b8386ce 0xab45b589da970b 0x2e2650786f4970f) (w 0x2ca5c5c4a10805 0x1f8a5c6c0450096 0xb8a5c7c86f04e2 0x11f43eb4b91809e)) (q (w 0x2e562bc84de9727 0x81a5cbc245141d 0x2a3a5ccc337064e 0x1bd25cdcb99048a) (w 0x2dec1c84b9d8d1a 0x9c44304b7b86ca 0x1ac43754b9f8fc2 0x2e8e29286ac9743)))))) (q (q (q (q (q (w 0x1bec37b8649141d 0x2e9e30889f0974b 0x2ea6306860910dd 0x2d7e5af8b5b1671) (w 0x2eae197828f0725 0x1b545d6c6890bc5 0xccc5a5838c975f 0x1be434086fa9697)) (q (w 0x1bee01488b28df3 0x1402459c04b13d1 0x1a6c45245018a1a 0x2ec634d86a693d3) (w 0x2d32284c6990a11 0x37c45b4b4d8a16 0x2af60bb8abc916f 0x111a577c33d15dd))) (q (q (w 0x17f45c244478b32 0x2b9e2fe8ae6970b 0x1a386c70d000d 0x1c2c00347038e06) (w 0x1c2e3a781fe800f 0x7fa3a7c75103fd 0x1d9c15541ff8eaa 0x1d563b482aa8ea3)) (q (w 0x1032155c7650555 0x1e5c20647658f2a 0x1da63cd840c8ecf 0x10323cac79d0819) (w 0x1f4c3ba440d8f3e 0x1c763e9871c8eeb 0xaaa385c7d30e15 0x1f4c3b242ab8fa6)))) (q (q (q (w 0x1cfe3ea873e8ecb 0x1f023cbc7d50f51 0x1f54381479b8faa 0x1d3e3ea874e8e07) (w 0x1c623b3c7d50ecd 0x1f443a047198fa2 0x1d263e887488e83 0x1e3a3c2c7d10f09)) (q (w 0x1f443a8478f8fa2 0x1e1e3e687868ea3 0x1a3afc7cd0ebd 0x1f340ff40078f9a) (w 0x1da63e6876883ff 0x1cb238dc7bb0e35 0x1eec39c472d8f76 0x1e263dd87888e73))) (q (q (w 0x1e923c8c7bb0f21 0x1eec3d7479d8f76 0x1e963dd87b88f3f 0x1e52386c7bb0e19) (w 0x1dfc3be47958f76 0x1d163bf87448efb 0x1d32397c77f0e5d 0x1dfc3b9474d8efe)) (q (w 0x1cee3bf873a8ee7 0x2e6a3b1c77f0ec5 0x19ec15f4385870a 0xa9415189d28eff) (w 0xb0415e81910f53 0x12841d584048f5f 0x1eee2d484148f73 0x89436c47c18b46))))) (q (q (q (q (w 0x67c15882c88f9b 0x1f4e4b189448fa3 0x273437b824f06dd 0xefc38347d58d76) (w 0x2e6e27884f5097a 0x3a5d9c2730701 0x6741644bb5821a 0x7240074bb7855a)) (q (w 0x16a424785ca9773 0x181c23e86629777 0x2e5e10d8b96977b 0xe145dfc3690721) (w 0xa3459f43859732 0x2cfe1c9838d0502 0x138a5e0c3650721 0xe141c64bc3872a))) (q (q (w 0x2f1631a86ea870b 0xb125e3c16d1411 0x12dc4e84bc98056 0x11e41f64bcb8972) (w 0x2f3e4c082bc979b 0x1b7436c821d1295 0x6cc0dc89d29297 0x2f4e35d86f697a3)) (q (w 0x2f561468281040d 0xe225ebc0f30e0d 0x163c4ba4bd9868a 0x11ac23a840c97b7) (w 0x306060814097bb 0x2f7e5ee86b70dd1 0x2f8609182d503c5 0x2f8e31a858b0de5)))) (q (q (q (w 0x1c8a5f2c26f0705 0x1872391c107000e 0x13525f3c7950f8e 0xaa416c4be98842) (w 0x29025f6c0f317d7 0x154c2674bef82ce 0x154c2c785be97e3 0x2fd634e8bd297e7)) (q (w 0xd661ac81fd06b9 0xd7640783671041 0xb625fbc5ab0829 0x1afc36c4bf98cfa) (w 0x1dbe0ff876e97f7 0x6dc2fb43218642 0x2ffe1e588b897fb 0xb5a484c5831211))) (q (q (w 0x6d416d4c018cee 0x26404280bc9807 0x301e2a884d0980b 0x30263be86b906a9) (w 0x2f5a605c4750b85 0x18dc32e4bd781ee 0x303e0be87d8981b 0xc72608c55b0b85)) (q (w 0x1de2609c70b0ed6 0x305e1ad8c1583fe 0x1ad43674c1985de 0x307634e86fc9837) (w 0x1baa57fc11515fd 0x1bba60fc22f0462 0x307a610c22f0462 0x3006117822d1802)))))))) (q (q (q (q (q (q (q (w 0x9e4611c70b0eb5 0x309e3b287a0984b 0x30a6153835105ad 0x13f2615c2ad058d) (w 0x1d4a616c4bf0a0e 0x2e92617c2f70ea2 0x30c61b3838b065e 0x1032619c67b0bed)) (q (w 0x8b416e4c358ec6 0x8bc16b4c37845e 0x30ee10686d09873 0x17da61ec3111835) (w 0x1840924c3f807a 0x310e22485f29883 0xec61f4c458886 0x311e1a282d6987f))) (q (q (w 0x312620584090905 0x312e165868d0db1 0xd24626c6b90dd9 0x314625f84e2989f) (w 0x1b52629c30d06fd 0x1b41f54c558c1e 0x170422086e898af 0xd241bf4c598b2a)) (q (w 0x3176036812498b7 0x30ea62fc0571511 0x1a844524c3b841e 0x318e2c588a898c3) (w 0x319625f80ed09c5 0x13ea633c3450dd9 0x3c4634c3b50b16 0x31b62ca86ec98d7)))) (q (q (q (w 0x243a637c6b90dd5 0xbaa638c33d0c4e 0x22b2639c0f1035a 0x292263ac419083a) (w 0x1acc3674c77842a 0x316e1888c5a98f3 0x31ee12b82630ead 0x2e9263ec34f0701)) (q (w 0x1a7c1b38c31051e 0x31fe3bc835e9863 0x13f2640c6890df9 0x13fa641c6a115fe) (w 0x321635083cf022a 0x1aec63889630ded 0x322625f8502990f 0x1b6a645cc4f1261))) (q (q (w 0x272416c4c8d8d7e 0x323e1b18ba49393 0xa3c14183631711 0xcc40768c2a9713) (w 0x32460db81e09857 0x133a649c6bd0829 0xed427d4c958966 0x105264cc0f1192f)) (q (w 0x1b5a64dc48b092e 0x163c3ca4c9d8d7e 0x163c3cc4c9f8b2a 0x14ec2cf4ca18b2a) (w 0x2fc625b8bf08b3f 0x16fa651c33f12b5 0x11dc2e14ca58ab6 0xa3c141820688ef))))) (q (q (q (q (w 0x32a634682c8994f 0x32ae07883b50a05 0xb32656c55b10a9 0xf2c20a4caf8662) (w 0x238625f88e09963 0x2722659c3190705 0x129420149c9869a 0x8c1fd4cb580f2)) (q (w 0x36c2704cb78806 0x2f265e482c69973 0x193a65dc1b703bd 0x2fd44e68cbd849e) (w 0x330602183fc997f 0x330e1e7811509f5 0x235a662c09d02c9 0xb1a663c6250b06))) (q (q (w 0x9da664c0ed14ca 0x110c2e04c35986a 0x310a665c46707ce 0x150433f4ccd8772) (w 0x334662285c0999f 0x1f1a669c03f0791 0x335e1ce8cd58f12 0x6f416b4cd98c36)) (q (w 0x70416d4cdb8696 0x1d4c3868bd719bb 0x10f42f94cdf8eae 0x33466688ce18882) (w 0x20e03b8083001d 0x338e05d801d0171 0xb8a134c2690705 0x16ac27c4ce5838a)))) (q (q (q (w 0x1bf431a85f499cf 0x33a636786af0ce6 0xf4a675c3170d99 0x32c0a44ced88b2) (w 0x33c634c851699df 0x1ab2523c70b148d 0x11ec2e04cf38a3e 0x1b6a67bc16b19eb)) (q (w 0x3c41704cf98c3e 0x37c1634cfb835a 0x33fe24485d299fb 0x3a680c45707ad) (w 0x38c09d4d0380fa 0x1a7c5474d058112 0x342629489389a0f 0xe161b3869f0709))) (q (q (w 0xc9c5cc8ca71781 0x44409a4b399672 0x17e45b986ea9a17 0x2bea686c6b10c6e) (w 0x34461b38d0f96f6 0x13fc2d2804707a5 0x183c2f24d1389fa 0x345e31086709a2b)) (q (w 0x13f268cc5291305 0x25e427f4d1b8222 0x2d5458349798222 0xe545a34b55866a) (w 0x347622b83d2968f 0x347e31c83b90be5 0xe32690c6370ddd 0x34965d58d2386c6)))))) (q (q (q (q (q (w 0x4ea693c601104d 0x1782694c1350086 0x1ae44984d2b8d06 0x1bbc37684450c7e) (w 0x13042714d2d89de 0x34c619a83889a5f 0x6b4587cb0f113d 0x22f41a280f105c2)) (q (w 0xef430088a91a67 0x188c0d285de9a6b 0x34e6303882c9a6f 0x4c22edc5db09c5) (w 0x2da269dc0dd0102 0x3bc56a4b69849e 0x34fe25f84fe9a7b 0x27a26a0c3a709c9))) (q (q (w 0x2e46156869b1722 0x23aa6a1c04f0399 0x3a6a2c3390b0e 0x3e43884d47809e) (w 0x10345cd8d4981ea 0x111c2264b9b8f32 0x113631e83b7088f 0x239630f88e50d4d)) (q (w 0x13726a5c7410f31 0x144c3554d4d897e 0x354634b8bd29a9f 0x1be437b8b69141d) (w 0x3a456a4d5392c6 0x2ac628c8ab09aab 0x250a6a0c5191a81 0x1a459a4d578a0a)))) (q (q (q (w 0x356611f81cc966b 0x2bc26adc5790db9 0xcec5284af180d2 0x15542c685be9abb) (w 0x35862ae8a089abf 0x358e18c8c3b0705 0x14346b2c4a10ba5 0x14ec2a084d09acf)) (q (w 0xe3418289569ad3 0xb426f4d6b8726 0xac45534d6d89ba 0x47a6b7c2cd058e) (w 0x28ac3754d7182da 0x23b628e88ec9457 0x35ce250850d0b95 0x35d607583a909c9))) (q (q (w 0x23326bbc19f0599 0x16a437c4d79813e 0x6aa6bec6471af7 0xce436e4d7f8446) (w 0x360e14a89969b03 0xb326c2c3390db1 0xcdc36b4d6b9ad6 0x6526c3c62d0d76)) (q (w 0x1aec4c24d898e82 0x36361d385e49b17 0x3740b2801d0265 0x363e24885d2803b) (w 0x364627e845709fd 0x13826c9c62b0db9 0xe026cac4df085e 0x18d42f94d9784da))))) (q (q (q (q (w 0xc2418286f69b33 0x366e35889128613 0x17426cec5290d59 0x15dc2724d9f8302) (w 0x13e402884fc9b43 0x36961e884fa9b47 0x48a6d3c61f0bbd 0x32f437b4da980d2)) (q (w 0x6dc4e54cbd8de6 0x36ae14b866e9397 0x253a6d6c5931b35 0x122c2024daf81c2) (w 0x36ce04e88cc9b63 0x368a6dac55111d5 0x1b726dbc6810d16 0x61c2e74b5796ae))) (q (q (w 0x36ee24a85cc9b73 0x36f624a83a307f9 0x35da6dfc6371741 0xa543384dc18662) (w 0x371612286669b87 0x244628089110829 0x137a6e3c5a70b95 0x187c64e4dc98986)) (q (w 0x372e120866c993b 0x36962d2810f1b49 0x24423dcc0890f71 0x1f408783cf1b7a) (w 0x36f611386329223 0x25ea6e6c4c31339 0x154099497b8b42 0x37461a6837c9b9f)))) (q (q (q (w 0x374e2d186c10a9d 0x375622884530df1 0x1b526ebc3a707f5 0x10ac26e8dd98d16) (w 0xc645114ddb884e 0xa841a682d89447 0x368a6efc0fb1bbb 0x1a646a74de1898a)) (q (w 0x378e13786609a9f 0x24aa6f2c09d0179 0xcfc5a44de7867e 0xc345a44de98d76) (w 0x37b6245866e9bd7 0x19a26f7c09902b5 0x11441fe4df18c96 0x37ce08784fb00fa))) (q (q (w 0x13e26fac6470cdd 0x37543364df787a6 0x5e406f815e9bab 0x39c28589429bf3) (w 0x35361d38d4c9287 0x13f26fdc34505d5 0x35fc2ee4dfd898a 0x37fe3478d7f8bc2)) (q (w 0x3732700c4a10809 0x1f409c4e0381aa 0x198a703c10d1c0b 0x17da704c6db0c1e) (w 0xd9c1704e0b835a 0x383e04984049c1b 0x235a708c57909b9 0x39c1644e138af2))))))) (q (q (q (q (q (q (w 0x11402389789c2b 0x10442d84e178d42 0x386e34882e69c33 0xaf2562c6a11589) (w 0x14ac49c4e1d853e 0x38862a886da9c3f 0x388e0cf80d30591 0x149c712c0930271)) (q (w 0x38a60cf89de9c4f 0xb6a26dc4db0bc1 0x2740ae4e2b91a2 0x1a8428b4e2d8afe) (w 0x67c15782c48a2f 0x247e13d891e9c5f 0x101422c804707ad 0x14ec2064e3187f6))) (q (q (w 0xd4c4984e338846 0x87c51f4e3586a2 0x70a71bc5df0bba 0x38e62f985f7046e) (w 0x11c4365841f07cd 0x4742e04e3b8c22 0x17f468f4e3d87d6 0x38fe0b687f09a3f)) (q (w 0x3236103832d1919 0x1872534c55b14d1 0x13144bd4e41862e 0x125420a497b8ada) (w 0x258c6834e438912 0x89417f82069a0f 0xaf2112c6d90daa 0x131467347a98f52)))) (q (q (q (w 0xc6c3674ce78d3a 0x24c290813a9c8b 0x4d4047852c9c8f 0x6c3824e498262) (w 0xaf416082a1054a 0x44428884fa9c97 0x3fc60181949c9b 0x1d5c3a9870d0e82)) (q (w 0x394610986d09c9f 0x394e12884610c9d 0x395618d8e510575 0x2d5472bc68d16b9) (w 0x1a7c1b3838d160e 0xb6c01f84f296ab 0x164c4c64e5981fe 0xe542f2498d869a))) (q (q (w 0x24de08a89369cb7 0x238272eca6f16f9 0x169c72648e18a0e 0x72406581189cbf) (w 0x241648284f09cc3 0x4e2731c0670249 0x1a4c1644e179c2e 0x24b6199892c9ccb)) (q (w 0x2672733c1a514f9 0x1b6a734c4bf0a0e 0xe0c2a8860f061a 0x11fc0b785c30cc6) (w 0x10841f34e6b84e6 0x18d42c586f89cdb 0x39c634585029cdf 0xcbc1b14e738dfa))))) (q (q (q (q (w 0x1ac42c98af29ceb 0x1ac42c986e89cef 0x39ee30d86cc9cf3 0x38ba73ec0f10a05) (w 0x59c54343238646 0x298c1b18b16950f 0x267258bcd251756 0x1ec0984bab8a42)) (q (w 0xe9c2714d25821a 0x37b63238dec9cff 0x38aa740c51f1305 0xacc1714e8381f6) (w 0x248e29389229d0b 0xd0a743c3390719 0x24c29643438a4e 0x33e2744c1350262))) (q (q (w 0x302a67cc4cf0aa2 0x161c36c4e8b8ab2 0x3a3e3248b989d1b 0x159a748c4510ba9) (w 0x164c5014e938836 0x10f433a89e09d2b 0x11942e04e9798b2 0x3a6e043813a9d33)) (q (w 0x3a76312849b0ce1 0x2d225abc57d16ad 0x14145ca4e9f8672 0xce44ad4ea1897e) (w 0x3a962bd84de9d47 0x35326dec4371b79 0x14847014d4d8a0e 0x376e2148dda9c07)))) (q (q (q (w 0x1ee2753c6970ded 0x1a8449b47b98a4e 0x37e61988df8926f 0x232a716c17f1c59) (w 0x1a844bc4ea98ae2 0x244628a891092f3 0x32fa643c69f190d 0x5e45aa4cbf8d3a)) (q (w 0x39061088e4096ab 0x3442755c26b1965 0x16642264d118302 0x354e34f8d52889b) (w 0x12be258840f095d 0x31d2258c2b11c45 0x164c44f4c758abe 0x1136234844c9c47))) (q (q (w 0x1032756c07f001d 0x379a757c5530ab2 0x1a2c2ed4de78b02 0x161c36c86dd1896) (w 0x349a2edc0ed067e 0x273c3fd4c4b8c06 0x12d444f49cf960a 0x6e402b81e0960b)) (q (w 0x3ac607d88aa9a4f 0x3ace35e85751291 0x1b7275ac79d0f8d 0x1b40904eb78862) (w 0x29aa75dc0fb1d73 0x23942ee85df085e 0x3d427948e58c3e 0x14ca75ec3bd097a)))))) (q (q (q (q (q (w 0x3afe2e785d10942 0x3b0617782f105ad 0x8bc52dca5b0be9 0xef42f94ec38462) (w 0xf9c2598bc29d8b 0x3ec0904bc389de 0x1a5634f86949d8f 0x1342764c03b0bf1)) (q (w 0x3d42784ecb8cf2 0x3b3e1e189d09d9b 0x3b4645584ef01ea 0x3b4e3b387b30b39) (w 0x3b5634e84c50a05 0x3b5e07e82a905b5 0x3b662af8a43099d 0xedc4fb843f07d5))) (q (q (w 0x3b7610581969db7 0x4d276fc73d032d 0x4ea770c10b01a6 0x205a771c51d030e) (w 0x12c40074ee595a6 0x11fc23d886e9dcf 0x3a4674885ce9dd3 0x134426a839b1795)) (q (w 0x140a775c6c90c22 0x1742776c69d0b4e 0x1982777c49b0afe 0x3842778c22d046e) (w 0x16a42e84ef38a0a 0x83c5f34ef58912 0x1b3a77bc65d0cc2 0x5a41344ef98632)))) (q (q (q (w 0x10c02384fa84d3 0x1adc2cb86e89df7 0x3bfe46786ea9dfb 0x3c062cb85991261) (w 0x1052781c2a30579 0x138a782c49d0922 0x106c2df4f078d1e 0x187c3354f098b82)) (q (w 0x1ec0e481f49e17 0x3c3e07884f09e1b 0x3a4c788c7690f59 0x3c562a285b09e27) (w 0x21aa78bc3c10bed 0x5240b14f1988f2 0x9e005802b004e 0x1cc0b1c7010e29))) (q (q (w 0x5dc04681388e2b 0x1d4c3a481c29e37 0x3c7623c86608e93 0x3c7e2c685530b7d) (w 0x31ea790c5930ddd 0x3c8e1bf8383068e 0x3c9623383b707cd 0xe3a584cb071611)) (q (w 0x19ec2fa4f2782fa 0x6dc795c2db1e53 0x361e6c383629e5b 0x3cbe0de835313c9) (w 0x131c350811309f9 0x3cce30f86709e63 0x2a3a75bc42f1d6d 0x22c0074e8f9d1e))))) (q (q (q (q (w 0x3cde34686d49e6b 0x2e4e4018b930ff5 0x3ce60c385110ba9 0x3cee0878efb0265) (w 0x1582562c1111589 0xf4a79ec7650f4e 0x10fc32e4f3f889e 0x31fa7a0c63d0dd2)) (q (w 0x14544d04c7f83fe 0x16442c687989343 0x1f4c0e289f29e87 0x38c56a4f4585c2) (w 0x3d264b186fc9e8f 0x13927a5c39713a1 0xea61d480e50a42 0x3d3615080fb05b1))) (q (q (w 0xb9a7a7cee51151 0x17b416b4f518222 0x3d562c98b049ea7 0x3d5e09c80c90275) (w 0x17927acc1b713c9 0x309c2404f5b8766 0x3d7e30989309ebb 0xb927b0c1b703c5)) (q (w 0xb726a1c2e31a86 0x3947714f638dce 0x3d96072813a9dc7 0x396a7b3c3bd07cd) (w 0x19c0f14e5b831a 0x2afe55f85de9ed3 0x4c27b5c4bd0cfd 0x3f42784f6d81ba)))) (q (q (q (w 0x2c4e0278b129edf 0x27227b8c1110271 0xe0a4e4c59301f6 0x26ec0994f73861a) (w 0x15ec2e84f7582ee 0x3de654082d69eef 0x3dee07d8bf91475 0x35b2779c4bf1de5)) (q (w 0x133a7bec579097e 0x13b416e4f7f8aa2 0xc3c18a87589f03 0x3e16457889e9f07) (w 0xe027c3c55b140d 0x30cc4da4f8982da 0x1c443c94f8b836e 0x1c0c48e4f8d8792))) (q (q (w 0x2c3e1de8b0e923b 0x2cea038c16300e1 0x1d4a0b1c3c701fe 0x155c3654b3b8e82) (w 0x30cc16b4f8f8d66 0x2dc44574c33836e 0x162c7bc4b7181e2 0x3e4e0db82dc9f23)) (q (w 0x3de27cac06d03c9 0x6dc1a68f8b1f02 0x3e5e02983d29f03 0x1b327ccc63b1261) (w 0x38f427a4f9b8d62 0x38f623c83bd0bfa 0x36fa7cec34d0ddd 0x15545864f9f869a))))))))) (q (q (q (q (q (q (q (q (w 0x2e160db8b849f43 0x13427d1c0e10269 0x1341e94fa58966 0x3ea60318bd69f4f) (w 0x1d4a7d5c18d0bc5 0xac0d54fad97ae 0x3ec6079811e9f5f 0xaea69ac5931a69)) (q (w 0xa9c16b4fb38546 0x30a66148c249f6b 0x3ede2ca86410dd1 0x3ee6388878b073d) (w 0x7827ddc2a50e45 0x309c2424fbd8be2 0x3efe5eb811e984f 0x3da27e0c34918dd))) (q (q (w 0x1b41f64fc38466 0x3f1e25185cc9f8b 0x1c1a7e4c23303c5 0xdf27e5c753036a) (w 0x14ec3654fcd84de 0x15545ee4fcf8d66 0x1b327e8c5bf0b82 0x24c47e9c6b50626)) (q (w 0x3f5e20e861c9fab 0x38d27ecc20d1261 0x9ac1be4fdb8c26 0x2f742e04fdd8632) (w 0x3f86107865c9fbf 0x5b45064fe38cc2 0x3f962ac85c2941b 0x3f9e187825f1261)))) (q (q (q (w 0x198a7f4c2f90285 0x106c32e4feb8836 0xf9a7f6c6110d96 0xe547f7c43f0886) (w 0xd3c1a487569fe3 0x3fd658d88c49fe7 0x10327fbc4b51db1 0x16046c04ff9888a)) (q (w 0x2abe0758aae9ff7 0x3a221f7c3ef0bc9 0x19cc2fa4ffd81be 0x400631b8af31fff) (w 0xfaa801c1b71dad 0x6dc587500580d6 0x11de2ae8476a00f 0x1d4a804c0ff0e0d))) (q (q (w 0x7040b14d899b12 0x8cc11d85f4a017 0x403e0728136a01b 0xff2808c1b91e2d) (w 0x854331501388ca 0x3e8e0bc8fa2a02b 0x24926cbc16f1b2d 0x3e40905017832a)) (q (w 0x10fc330501980ae 0x6c0f2501b8892 0x407e1e384f2a03b 0x19fa810c6110cc5) (w 0x111459050238a7e 0x409e2cc84ef204b 0x40a63b487ad0ac9 0x35246b487b10ac9))))) (q (q (q (q (w 0x134c20f84f309de 0x14c2815c4b509a2 0x40b620083ff0942 0x31e2205c40b0ac9) (w 0xbdc3aa502f8aae 0x15bc2bf8414a063 0x1e9c2218764a067 0x107c6b485652056)) (q (w 0x40ae25a84d109a6 0x164408f8d491d5d 0x40d625a84d10b6e 0x159281bc03f03c1) (w 0x379c44c50398f4e 0x215a81dc8eb1126 0x40ea81ec8511bd2 0x9bc1bc86ef067e))) (q (q (w 0x7840f2816d0be2 0x1bfc00a801b1882 0x3d425a84ef077a 0x40fe20f855101f2) (w 0x1efc820c6b51cf5 0x155c3b289312087 0x9bc131881f208b 0x7840f2837b0366)) (q (w 0x1bfc00a801b1882 0x411e20f83bd0786 0x411a824c6b50d99 0x13442698811207e) (w 0x3e407a84b509de 0x160440c503f9156 0xe4a81dc33f2076 0x59c12a90478666)))) (q (q (q (w 0x5400d8c4103ca 0x3e407a83bd0dfe 0x134c20f84ef1156 0x1bfa825c4b509a2) (w 0x3e407a904d877a 0xe22827c41f09de 0x2c84828c35d0662 0x59c12a85f1103e)) (q (w 0x6c62081e103ca 0x134c825904f002a 0x13bc45580fb09a2 0x103281fd03f096a) (w 0x352437f8c57087e 0x1d92825c4ed01ea 0x9bc81d90538b32 0x1b142b287a71022))) (q (q (w 0x17b433f503b8b6e 0x1d948229038a0ab 0x1c2c06082fca073 0x1b3430d87bf0e52) (w 0x17cc40f867b0ce6 0x98c1bc90390892 0x40ec408837b04de 0x30611685b709da)) (q (w 0x78281dc6371ded 0x5400d81e50182 0x406420f904b1882 0x12d426884d31ad2) (w 0x414c3d340c1a07e 0x1b1447c85651042 0x41545d050538aa2 0x24c481c82ef05e2)))))) (q (q (q (q (q (w 0x167413882650d62 0x1da439d87b702ea 0x8b42db84b5081a 0x41442cc81e503c2) (w 0x16dc0b39053103e 0x3041b981e504aa 0x412c00a801b1882 0x406481f8d6901f6)) (q (w 0x12d426884d3083e 0x1b403089f08183 0x30427981210886 0x13442698d69083e) (w 0x4102060d03f096a 0x60440c42658622 0x1b942f7867e8ed3 0x40fe1a686ea8f6f))) (q (q (w 0x3b760f08edd03c5 0x410600a83dd0dfd 0x110c00a83dd13e1 0x492828c4f30242) (w 0x40d42db9053802a 0x40d625a84d309a2 0x4142060c0c11015 0x134c20f88ab1ad2)) (q (w 0xb7282ac4b509a2 0x416677f90578be2 0x134282dc2730cc5 0x12d445584d3209e) (w 0x1dbe3b7831ea09f 0x17c4377505d841a 0xdec160880ca0bf 0x6c62081e51022)))) (q (q (q (w 0x12d4269904f002a 0xa8c82e50618182 0xdcc40682bf0582 0x2c842228930a0bb) (w 0x41961e18930a0c7 0xc6c831835d0711 0xafc16082a3061a 0x8b482e8557101a)) (q (w 0x6c0f081e504aa 0x13442698167083e 0x418482780611882 0x12d445584ef01f6) (w 0x412c828504f8182 0x134c20f8d692032 0x412e82784b509a2 0x10323aac70d0ea9))) (q (q (w 0x165c2cc86b11fee 0x306060880ca0bb 0x7941168c431261 0xa8c1068c4383c2) (w 0x30415f82c10cf6 0x107c00d84ed03ca 0x13442698d690242 0x12d4827904b00c2)) (q (w 0x7842f88ef68183 0x413e0b685c2a097 0x1bb4377853f1ff1 0x12b27fcc70d1fe6) (w 0xbaa256cb570c3e 0xe3c340894b136e 0x8ec83149b78db2 0x202a830cb211152))))) (q (q (q (q (w 0x362c40350638182 0x419e3fa88011012 0x2082834c4a107f5 0x149c8344d8b9b16) (w 0x41ae2f5867ea0d3 0x1594836c53f1dfa 0x30c3c287ab20df 0xf420f86ff073a)) (q (w 0x168c20a507189de 0x41d61de89f0a0e7 0x547dec01b1f79 0x155c590844520ea) (w 0x257e06f895ea0ef 0x22ac27783bd20e1 0xd1482f5071896a 0x211a82fc1ad05c2))) (q (q (w 0x13bc078905f036e 0x41b4832505f896a 0x98c7c087530ea2 0x784116905f189e) (w 0xc00a801b03ca 0x12d4277841f20e2 0x13bc20f90771156 0xcfc4754751896a)) (q (w 0x41962a8882120bf 0x206440f8d8b1019 0xb4e169867e9b17 0x362a838c70f0201) (w 0xab472e4d8b8ea2 0x20dc433884701be 0x107c1e189f09cbb 0x24c41889038a0ef)))) (q (q (q (w 0xc4482450398aae 0x1e6c132874ea093 0x9bc1e1903884cb 0x7940f0822d04c6) (w 0x1e6e20f80150036 0x1e6c81cc3bd20ed 0x39762ab80f11cba 0xef40db89dd0dfd)) (q (w 0xedc4e849dda082 0x3f44ee50778736 0x1d446c58e5d20f3 0xf426884d3083e) (w 0x1fc445584b509de 0x17bc76e4751a0c6 0x14fc3c5867f0e8a 0x1bfc4f8839d0186))) (q (q (w 0x21526c5c03d083e 0xe4c1998a6316f6 0xccc4954e5d830e 0x397672e8891111a) (w 0x79482582710901 0x25a4491883ea097 0x412c72e883d1072 0x17c477e87650f42)) (q (w 0x6c0f281e104aa 0x107c2a880f11b16 0xf0c1de83731156 0x41b23d0c4b509de) (w 0x5482089f10186 0x107c1de83c30f42 0x22ac25a84ef007a 0x107c01e90788f43))))))) (q (q (q (q (q (q (w 0x22ac25a84ef0f42 0x207c832880c8f43 0x3ef483a47a18f42 0x12d42778b21088a) (w 0x37e41988d6a92d3 0x25ae1b9896b01be 0x20f44228d111069 0x39d41c8483d92d6)) (q (w 0x41e441e496b8726 0x107c2a880f112d2 0x22ac25a84ef007a 0x20f24b4c7a10aae) (w 0x27c407e84451642 0x25a400a83dd2082 0x1fc43a887a10aae 0x107c2a880f120c6))) (q (q (w 0x13bc01e84d109a6 0x3fe23a8c8ab096a 0x15444a447a18e22 0x25262ad8807107b) (w 0x25a61e181b31261 0x402688c2f50cfd 0x3abc4f887270006 0x1ba448984451ad7)) (q (w 0xf420f89490d5e 0x35aa6c5c7f90aa6 0x40726b5c553083e 0xc4ee4df9802a) (w 0x2c1445089f11ad6 0x13bc01e841f20c6 0x27762a988ab096a 0x22da72ec36705c9)))) (q (q (q (w 0x1aec6c24e75855a 0x134c4ee87509f7b 0x34823a8c4b509a2 0xb924eed00116e6) (w 0x319e34086af18ce 0x31ea7fccaf505c9 0xab44be501da0e2 0x6160c287d8a097)) (q (w 0x1c12832c8a9103d 0x12d42779071807a 0x418c3f850759156 0x41ee0c39046a0f3) (w 0x41f60c783150581 0xb040f283751501 0x1e8400a801b057e 0x1e86269907d083e))) (q (q (w 0x41fe0c7820d0581 0x1bb422286b70819 0x83c0f250818dde 0x18dc77e89f0a107) (w 0x40a2842c3bd0786 0x1bb437786b7088a 0x1e241de839ca10f 0x2044844d0871fe6)) (q (w 0x41d415282bf031e 0x134c20f86c509de 0x25d2845c4b509a2 0x1bfc45f907706a2) (w 0xa8407e8925031e 0x107c45584ef007a 0x25d625a84d109a6 0x2bcc430508ba116))))) (q (q (q (q (w 0xb0433b830d1256 0xc0c887a1057e 0xf426885512116 0x1d4445584b509de) (w 0x6444ba508ba0c6 0x1a347fc4975924a 0x18b436c88510d02 0x4214846c6dd1256)) (q (w 0x41d415282bd061a 0x154427788ab01e2 0x12d426884d3083e 0xc34579908ca11f) (w 0x64415f82c10cee 0x154445580f1211e 0x42364ba84b509a2 0x22fa626c3511899))) (q (q (w 0x1b6245fc2a1031e 0x418c846508f8d5e 0x178a845c7512116 0x4224432508d8c5a) (w 0x1344269841f09de 0xc4c8305089896a 0xaf484490918aae 0x6440c79075054a)) (q (w 0x1344269841f09de 0xc6c8305089896a 0xa8c3d088650aae 0x422415f82c1054a) (w 0x107c45584ef007a 0x418625a84d109a6 0xa9415e9091103d 0x1344269841f09de)))) (q (q (q (w 0x2c8418f5089896a 0x41fc385876b0be2 0x7840f282a3045a 0x64400a82bf0582) (w 0x424625a84d309de 0xa9415f818f2111 0x41841b9909120ea 0x418c845875112ea)) (q (w 0x40c42228794a0c3 0x40c633b8a810dd2 0x27c24b4c96903c1 0x1bb2844c8a1113e) (w 0x4222845c6b905de 0x15642a984d30322 0x41d2844c4b509a2 0xafc15287a12122))) (q (q (w 0x13bc01e84d12112 0x1d444ba88ab096a 0x17023d0d06120c6 0x23bc4284975887a) (w 0x644382506190ae 0x40740f25075807a 0xafc1519071002a 0x397280ec03d20ea)) (q (w 0x6448264e5d8d3e 0x107c8265071883e 0xf4826c4d109a6 0x41d645584b509de) (w 0x25a43b58557063d 0x79483f822d0e16 0xa8c83a801503c2 0x407483882bf0582)))))) (q (q (q (q (q (w 0xf426884d3083e 0x407645584b509de 0x1d943c383b70739 0x107c2b287a70f5a) (w 0x41c647588208f0f 0x154481c8557103e 0xc15282bd061a 0x13bc26884d3203a)) (q (w 0x1e848318751096a 0x407634f82ea8f43 0x1d4a83ac339108d 0x187283fc26704b6) (w 0x155c3cc50898846 0x160443650918abe 0x425630f85e4a127 0x102a7d9c3131f65))) (q (q (w 0x107c37f440b880e 0x207a84bc4d109a6 0x64449250998b02 0x426c25a904ca137) (w 0x427621086d0a09b 0x413607f80fd2099 0x427e16b82fb0cfd 0x1d42850c6770d95)) (q (w 0x1e8445584ef209a 0x3a7c41f4751896a 0xccc5a488508f43 0x1a7c4b18bd29d3f) (w 0x232436a88510c5a 0x2b745d7504d8d76 0x2b7630f892b061a 0x428e2c585512099)))) (q (q (q (w 0x42961cb83bf20ed 0x2e944e682ff1265 0x42542ee821f0d06 0x429e35d8b490c3e) (w 0x133c40d83950b16 0x1d4440f84b52146 0x1b542478c92a147 0x16040bd8eef0ba2)) (q (w 0x42a47728892a153 0x202444e88990c3e 0x162c83184e72146 0xe481b50a38ea2) (w 0xec01a81e0a06f 0x40a281bd03709e6 0x42ae26990a9883e 0x324c46450ad89a2))) (q (q (w 0x165c2cc90aca15f 0x12d485187510b26 0x42c630f8d80a147 0x2f9c33185b52051) (w 0x134c6b4907d083e 0x42ce137901b09a2 0x14ec81484231fd5 0x12d48594feba036)) (q (w 0x2f4a859d0a30ea2 0x17d285ac69f06ce 0x160447550b797a2 0x41d65e9869f20ea) (w 0x41d440481871d0d 0x3a1e408881906ba 0x21944038b5510a9 0x3a1e2c58e87113a))))) (q (q (q (q (w 0x2f4c83ac69f101d 0x162c772881106ba 0x418c2738e87103e 0x40ea743d0b30ea2) (w 0x162c40c85d108ca 0x164c47b85990b2e 0x154420f88110fe2 0x418c25a84d109a6)) (q (w 0x428c74387512166 0x1c1638284f29d0f 0x1e9c27980fd0e01 0x1e1e20f85650f0e) (w 0x13ca851c0fd018d 0x1c1c1de90b381fa 0x1e1c2c88f4313e2 0x13442698d69083e))) (q (q (w 0x12d41508e592136 0x42e60db82da8f0f 0x110c85dc4491621 0x3d6437385f8a17b) (w 0x1e1c3a850bf836e 0x41dc38247879d0e 0x1c1625a82a50dfe 0x6cc2ce8b0d0bf1)) (q (w 0x3a1e3b389310f66 0xe742fc81d507d5 0x6cc2fc50778f16 0x112483b90c18eb2) (w 0xc4c81c8e87087e 0x1c1415f82bd031e 0x35a4268855f0ab6 0x1212382c4b509a6)))) (q (q (q (w 0xfac0f1825b04b2 0xefc02d87a30362 0x6c64f887671262 0x1e143e3907f1cf5) (w 0xfac0f1839d0f12 0x10fc27980350076 0xa8c15c81b10886 0xae681b818f0cee)) (q (w 0x6c427984491d91 0xae415e83132072 0x156c3829037031e 0x134c6b484d10abe) (w 0x25a462141b1896a 0xb0433d82a30636 0x6c40c88015057e 0x13442698d690abe))) (q (q (w 0xd9c37b41b1896a 0x9bc82242b98d3e 0x1672382c55f04ae 0x1ecc382837d1fe6) (w 0x14ec2ad87950ece 0x418c0d847058abe 0x41da0d8c7870ea2 0x3f421f84490e22)) (q (w 0xc4c81c84f31d0e 0xaf42ad855f031e 0x134426989251ad2 0x12d41508e592136) (w 0x6c60d887870ea2 0x1e1e4008ebf1005 0xe743d1c7890e85 0xec1f58edd12d3)))))))) (q (q (q (q (q (q (q (w 0x110c21f84f3006a 0xec2794c438002 0x1d0c1df805b1dba 0x4621879513e2) (w 0x310e34485dc877f 0x2034407895f0fe1 0x39ee0d89063103e 0x2faa764d0bd1da5)) (q (w 0x540f04beb81fa 0x40de76b87110036 0xefc2069039836e 0x35a47648599096a) (w 0x12d426884d3083e 0x219c0c38b4aa08b 0x6aa83bc8091126 0x6c440650bd8c5a))) (q (q (w 0x43161378662a187 0x1be27d5c60f1f55 0x17dc31a867b188e 0x1052863c1b71622) (w 0x39ea864c57d0ada 0x1d440d89045a08a 0x41de83b8844a197 0x432a866c2a70cfd)) (q (w 0x427a867c1d10d8a 0xb4433f509f854e 0x156481b840c85a3 0x6dc0b184d109a6) (w 0x39ec86785910b1a 0x7443a884b50d8a 0x433e109819682c7 0x4332868c9f9103d)))) (q (q (q (w 0x23dc3f850cd8d6a 0xd9c5ae8d4291ef 0x203a5aec2ad0d3e 0x9541c450d39cea) (w 0x1541f5890ca1ab 0x37c0bc8131026a 0x110c21f84f301e2 0x157c3a88d691da6)) (q (w 0x74425a84d113de 0x1a0c59650d79022 0x2e044ec86c10cc2 0x3bd424a84a3082a) (w 0x17442e784650a66 0x20240c087871d7e 0x139c26590d71002 0x1d442c580c10d46))) (q (q (w 0x27bc408816303a2 0x134c1ca84d10aa2 0x7448614787896a 0x58e0b1881f0f0e) (w 0x1e1e40690d30fe1 0x12d482e83bf2071 0x7443a885970362 0x134c3c38b2d8abe)) (q (w 0x6c406084b511b2 0x41140e881631022 0x6c43a881630b26 0x99438f416383a2) (w 0x5cc1c042658202 0xd7c1f5806b03b2 0x1e2c39c8779073a 0x6cc3ac875703fe))))) (q (q (q (q (w 0x110c21f84490bf2 0x1e1e18c83111da6 0x1ac0ec81730705 0x1cec3c4839d07d6) (w 0x1b3430d87c90f8e 0x3afe2f985f90ce6 0x1ce41ce900502e5 0xd7c3bb877b0f06)) (q (w 0x7e4131837d0706 0x11246f18ebf03f6 0x1e1c7698443087e 0x1d446b484d30182) (w 0x12d4268855f13de 0x9923c1c1d102c6 0x13cc12b826304de 0x6c00a879b03ca))) (q (q (w 0x134c1df89ef0006 0x58c6b484d10abe 0x74406087510362 0xc647434265896a) (w 0x1ac0b947878622 0x98c109838303ca 0xef43c387050d9a 0x1ac482e89f10e76)) (q (w 0x30413287830b32 0x27bc3a88d6909a6 0x58c25a84d10abe 0xd2c3ab40c183a2) (w 0x134c5968ec882c7 0x13442af89ef1ad2 0x7443a880c1096a 0x134c1df90368183)))) (q (q (q (w 0x23642ac8eaf036e 0x39ec86585910b1a 0x6c43a884b50182 0x8cc5d040c183a2) (w 0x38d47694173846e 0xab447e8d528363 0xefe13d8b0684cb 0x1c161b38391071a)) (q (w 0x348a3a8c2a11cb1 0x25ac13d828714c6 0x1e1e0498e008f07 0xe341c9828706c5) (w 0x66c31185de8f37 0x25ae060880a91fb 0x2cb60cd86230bc9 0x396634f89631749))) (q (q (w 0x39ee1b1891f0721 0x3a1e3cd8337064e 0xc8c48f4ebf82f2 0xd8448f4ec9a08e) (w 0x2f0277ac393071a 0x3bd41938b99123e 0xabc49986fc9783 0x398417150058d1a)) (q (w 0x3d1410382b30616 0x30fc71c4e618d3e 0x40e604c8030a06f 0xaea822c3170da1) (w 0x17bc16d50478cee 0xc3c18a8756a187 0x434e11985f8a197 0x2e2a86bd0470d9d)))))) (q (q (q (q (q (w 0x35da5c5c5270126 0x149c3c350d9867e 0x436e31a86f88f0f 0x11fc86ec1770fb1) (w 0x23aa86fc1670b86 0x43863629099065a 0x438e34f8bd306da 0x201a872cd771015)) (q (w 0x156c2a8905f206a 0x37c87250e791b2 0x304873881f067e 0x292a872c8d90ab6) (w 0x28f440750e7833e 0x14ec76984430fe2 0x197a874c8d90abe 0x43a440f50eb8d92))) (q (q (w 0x43b620f84d2a1d3 0x419c51e84432155 0x439446c853b096a 0x4394874880f0d8a) (w 0x42ae8768ed2a0cf 0x439446c853b096a 0x43be744882aa1d3 0x4c402a8edb1025)) (q (w 0x37c877896b0686 0x30435184e70996 0x110c54680f112da 0x3b6e83390e521d2) (w 0x17e2833c31106fd 0x2a3407882e7035a 0x14ec76984430892 0xab434f88d90abe)))) (q (q (q (w 0x43be4b18ce4a1d3 0xdb44b18a65127d 0x3b6c87290e8927f 0x25f60e4897ca1cb) (w 0x3b6c8728265103d 0x99646c85510b16 0x14ec2ad855f1da5 0x3b6e51e844311b2)) (q (w 0x39ea132c2651019 0x1e6e3cd8325066a 0x39ee46c855b1031 0x251a872c01113e1) (w 0xa2c1034947821a 0x3fa485150e984fe 0x134c00d870717d6 0x12d43a882a1057e))) (q (q (w 0x40d43f84fe98e5e 0x428e07d9054a06b 0x204281ad0351031 0x43c648a881f070a) (w 0x1984177823b06bd 0xd7e1398bb30706 0x3f9a879c7d9209a 0x258c1c0837f0412)) (q (w 0x3fa44074fe7868a 0x164475785590f32 0x43d613288d90a76 0x16d42a8817721e5) (w 0x207c878877d0b6e 0x15643cc8fe921ea 0x14ec13285911d5e 0x162c73d903511b2))))) (q (q (q (q (w 0x2d84872800ea1e7 0x1f6472480f10212 0x134c351904d06be 0x202c8798d25096a) (w 0x3fa473d90f1103e 0x14ec13285590f32 0x16dc2c88eaf0efa 0x30446c85510b6a)) (q (w 0x40d487a84cb09ce 0x3f9c826435f8b16 0x374405800f128e 0x154440f835f01a2) (w 0x30487a90f10b6e 0x3abc2ac87991fd2 0x40d446c853b0b22 0x2064132858b1cf6))) (q (q (w 0x39ee29d90aa86bf 0x102c3d88fe90f55 0x3f9e25a853b1cf6 0x20427f4c1811021) (w 0xd7c7f490358e0a 0x29c2826c80f20f2 0x6c36687010426 0x2f3c15e82c10cee)) (q (w 0x42ae06080f901ea 0x413418b8a8d0fe2 0x99429d8ed30886 0x23642af835f0b66) (w 0x40a43bf8c44a09b 0x134c815841f0036 0x14ec25a904d0fe2 0xd7c2d9826511b2)))) (q (q (q (w 0x40ae85a8810988b 0x4136411879b108d 0x413481a8b551049 0x21625aac5b312da) (w 0x2d52712c90b1c4a 0x2d561af8c450182 0x19dc0c68d150d99 0x134c15e82c1072a)) (q (w 0x99468ac317096a 0x3fbc73d503596aa 0x1f14844865c9cf7 0x3fac3d6844904d6) (w 0x107c83085652052 0x3d9c42a853b0aa2 0x174429384651092 0x15442c590350b9e))) (q (q (w 0x31145aa817b0b66 0x207a2b2c8d906be 0x162c2b2903521c6 0x3a1c42a456586be) (w 0x6c37f4b55908e 0x31161ec892509a6 0x2494380831b14e1 0x204c73d839b1c96)) (q (w 0x110c27980fd188a 0x16cc29d80c11da6 0x3b6c2af84b50ea2 0xd7c46c82650aca) (w 0xd7c2d988d91fce 0x99641082650aca 0x134a1afc1811781 0x159625a8d4920a6))))))) (q (q (q (q (q (q (w 0x15942e0843d1d5d 0x31161438d3094e3 0xa1c7304d319e8a 0xce41b3838b04f6) (w 0x1fdc3fc88070d76 0x49400a8ed09cc3 0x39ee25a80f902ce 0x2d54408835d1a61)) (q (w 0x22ac07884d31cf6 0x41e425a84e71cc2 0x23642ac855b0aa6 0x1548094b5584ca) (w 0x1fea698c1250b82 0x25bc1ca83db07f6 0x139c29885c108ca 0xed42d984cb0d46))) (q (q (w 0x1002730c4b509de 0xef43fd83950122 0x39840b787d712de 0x1a8c273853120f2) (w 0x13bc1da85b30996 0x39861328b55096a 0x39840b68a7109a1 0x12d45aa88ab09de)) (q (w 0x3ac43f84a7184ca 0x29c61328a7116ab 0x2f4c547845d0b5d 0x39ee4b18f449cc3) (w 0x209441881790709 0x5e462243859046 0x3afc42a83671cf6 0x3041c288ab01e2)))) (q (q (q (w 0x3b6e31388d6988b 0x11fc3f04f4590c2 0x3f9e0b381770b82 0x1b6c111821d03d9) (w 0x374068800f0392 0x4d27f5c3410262 0x24c007852d01a2 0x3f9c7f5808700f6)) (q (w 0x22ac0788e7b1e8a 0x16cc35184e70996 0x311443288470d76 0x23642a8855b070a) (w 0x6c84b43858182 0x3d1649284d3188b 0xef44394fe787b2 0x13bc7fe88431fce))) (q (q (w 0x3f407f8ebf02f2 0x139c26588ab01e2 0x156c2d986a3096a 0x29c41c2896b11b2) (w 0x20321c2c81104ca 0x15442ad881f20be 0x156c40f484391b2 0x28ba7f5c8d91fcf)) (q (w 0x11941ff4a2f82de 0xe5427783b50b82 0x206a7f7c4b509a6 0x23647fec55111de) (w 0x11146b550139fd6 0x16ec725837b0cc2 0x3fba6b5c4d3007a 0x3c6c3f14fef8126))))) (q (q (q (q (w 0x132c6b58fef0a5a 0x3c42d986a309ce 0x12d427788ab077a 0x29c408d88d91086) (w 0xe148098a2f12d6 0x3f47a2438584ca 0x22ac01e83bd070a 0x99442184b509de)) (q (w 0x14b610f86dc870b 0x39ea421c4070739 0x3c483c880f1aba 0x29c640682651156) (w 0x29c26aec6b30a85 0x25f2538c26516aa 0x21c773497d855a 0x37c078813100f6))) (q (q (w 0x2034455896d12d6 0x29c65388265070a 0x3a226b5c3851031 0x429484b4e7b9376) (w 0xb0426982a50036 0xc5c81784b5057a 0x311415f4ee7807a 0x10c0f64f1b89a6)) (q (w 0x203c3b487049e8b 0x2d5483c83851022 0x6b42fa470584ca 0x258c68382eb0c6a) (w 0x18b433d829f0d3e 0x207c46b83bd1e36 0x13bc773803d01e2 0x3d425a84d10aa2)))) (q (q (q (w 0x1c143f8880f1156 0x9945aa826514e2 0x29c662282c08e0b 0x31160788e271025) (w 0x31127f7ce2710e5 0x13bc4b6896b077a 0x35ac38282651156 0x99641084b5070a)) (q (w 0xe1677a8b7b1731 0x5b42df85651d5d 0x1c1631d86608acb 0x2dee1a5825f0701) (w 0x203a622c39b07d1 0x35ae4b5833121ce 0x20446b590a30fe1 0x1edc16d4d6b901a))) (q (q (w 0xbdc83547b785b2 0x370217bc6b10dd2 0x247c0fb4dc181be 0x25aa809c19f0646) (w 0x20344088d6b1b82 0x370600887109ad7 0x13ca81ac5271c0d 0x3d2a826c4b520b2)) (q (w 0x17c47bc4f4b8736 0x12d4277834d0dde 0x165c8284f7984ca 0x9943588ff7096a) (w 0x25ac714880ea0a3 0x17842eb8e38a0a7 0x1d342698395033e 0x99406084b520ba)))))) (q (q (q (q (q (w 0x413282cc0f909da 0x1fc2826c265069a 0x4144269505f81f6 0x40a43f89059096a) (w 0x165c46c841f0b26 0x99425a84d30b32 0x17dc37082d2a0a3 0x67c2f085d70be6)) (q (w 0xe54828904d09da 0x25ac6b584b509a6 0x18fc37542d384ca 0x414606f90528dc3) (w 0xd0c409505385a6 0x41667a584d28687 0x9941a68beb096a 0x612830c0ff1ad6))) (q (q (w 0x4e440d81671766 0x204c48687870126 0x418426983951032 0x414c1a6904d01e2) (w 0x164c2cb859905a6 0x25ac1328d6b096a 0x40c2826cb0505a7 0x155c2f5867f0186)) (q (w 0x1ac45908ff711b2 0x99445584b509de 0x1efc30b8216a063 0x17ac33f82ab185e) (w 0xde435b8efd15e6 0x421c814834f06ee 0x641e187f1024a 0x313c25a80150036)))) (q (q (q (w 0x1ec48374019883e 0xf462787110eaa 0x13ba10bc4b509de 0x85c82884b50032) (w 0x22ac81888d9083e 0x25bc1328d6b05a6 0x2bcc35b90288033 0x67c84a42178786)) (q (w 0x3d440390851006 0x13bc4b580190006 0xe5482888ab096a 0x236420f82d32062) (w 0x425a00cc96f04ca 0x28e46c542ab896a 0x252230bc373002a 0x3c43fb82ad18ce))) (q (q (w 0x185c15547559156 0x236400c875501ea 0xf4828904d12de 0xb4c45584b509de) (w 0xb4c7bc82651ad6 0x25d200cc80d1ad6 0x12d4277856502da 0xb4e10982ba8557)) (q (w 0x17422b2cff31741 0x84c0ca4617891e 0x1d5618b82c10d9a 0x13b45008d0d1035) (w 0x1d544088b6101e2 0x6406084b50736 0x271a3aac2650d62 0xd0c71390351656))))) (q (q (q (q (w 0x25b43aa8813121a 0x107c20687450b26 0xd0e13285990b2e 0x40a23aacc1f06f9) (w 0x165c2c9841f0686 0x23644b782650b32 0x203c13285931032 0x84c00d81948687)) (q (w 0x1ec618b86cd0582 0x3c02486c63f0cbd 0xc4c6df863721a6 0x206c27690ab158e) (w 0x20447f48a0120aa 0x1ec47fb83430fe2 0x994358905d0e8a 0x2064060801912de))) (q (q (w 0x42a21a1c2650b26 0x9942cc85970b26 0x203c46c834312de 0xd521a1c0c11016) (w 0x1d043bb82f70f62 0x3fdc2ab90910ece 0x1114269823b0d62 0x134425a84ef1642)) (q (w 0x99406084b51152 0x389217bc3430032 0xe162d98fef070a 0x1e5408082a520d9) (w 0xc547f983c30e1e 0x16cc20f90871c96 0x12d4277803d0236 0x242c04984008203)))) (q (q (q (w 0xef41c2818710b2 0x3c427783b50202 0x6413284b51156 0x25bc1ca82f70686) (w 0x187c62141018b66 0xd0c58243859192 0x6c1bb82c08f63 0x3d48209097024a)) (q (w 0x242e01e841f096a 0x16cc20f90870fe2 0x13bc00c82650f62 0x25261a188ab096a) (w 0xd7c44b8fe91401 0x107c13282171022 0xd7e25a84ef0b66 0x2bcc20682331811))) (q (q (w 0x99469083c32002 0x12d4277896f083e 0x1d3c545496b8686 0xd0c4a4835e92eb) (w 0x406080896f05ee 0xd7e40383851005 0x3a4a4c195057d 0x2c3437749c780f6)) (q (w 0xc547254a8b9fe6 0x2a2e20f87951516 0xd144b689471cf5 0x139c2658553210e) (w 0xf0c54549478d46 0x313c4a38a8b807a 0x251e078811b083e 0x21644398d8310dd)))))))))) (q (q (q (q (q (q (w 0x3a2401589b89813 0xffc23285c102ce 0x24c14a81f71e1a 0x2232617d0291036) (w 0x154c44881791672 0xf0c6048811185e 0xe5435184e70996 0x277407883b5083e)) (q (w 0x3c427787b1128e 0x6413284b51156 0x4044b782f70686 0x20044859086928f) (w 0xaac545490b883e 0x13bc627890b0aa6 0x1f82155c8ab096a 0x34c4816816b0122))) (q (q (w 0x139c26587f910c2 0x13bc1da83950d46 0x42c4401490b896a 0x40341aa4c09900e) (w 0xafc33d82a31502 0x1df46048ed10036 0xf42a883c31d5e 0x20642a988131216)) (q (w 0xaac45584b509de 0x14c41328b0505ee 0x40426586a309ce 0xd0c4b7841f128e) (w 0x20642a9896b0032 0x6458282f70556 0xd0c4b78101128e 0x2a2a080c80f04ca)))) (q (q (q (w 0x2362155c553189e 0x122c32841018202 0x248c10b882c85ef 0x3b9c269841f02f6) (w 0x13bc83c801904ca 0x16cc1a188ab096a 0x3043d888270aa2 0x2cc44dc42178202)) (q (w 0x20940c39035026a 0x1ec44138527042e 0x22ac078882320f2 0x13441a180c10202) (w 0x8440ca4217896a 0x20b23d8c2bd0a63 0x20940bc8b3913ba 0x156c4b788310556))) (q (q (w 0x208c83c906304ca 0xd0c45584ef01e2 0x6425a82171056 0x12d426880c10202) (w 0x40620d83e68183 0x274210bc4ed0f6d 0x134c15f841f0036 0x166410b84f301fa)) (q (w 0x12d43a882a10b2e 0x85e060801904ca 0x1c1c3a983532101 0x422c00d82110e22) (w 0x134c20f8e4b057e 0x85c4fb88ab01fa 0x12d43a882a10236 0x66060801904ca))))) (q (q (q (q (w 0x30400c821716a9 0x439a00cc4b509a2 0xefc58c40c1861a 0x14a409a42179dea) (w 0x3fe45b2426582f6 0x304a155c2ad14de 0xefe11d8343842a 0x2dda3a8c0191039)) (q (w 0x264c5b647b78b16 0x33f44ef8a65033a 0x20c634d82ad01be 0x462485c55b156d) (w 0x71417182411e8a 0xb0c34d82ad14ca 0x248e87380d709ce 0x3a44918bb905cd))) (q (q (w 0xab44188e2901ae 0x20c640687510d36 0x439a491c2091261 0x66c53e494794ca) (w 0x27462c988aa92d7 0x19b24fbc16f14a9 0x1b4c13f8a558c96 0x10741f34a8b93b6)) (q (w 0xc8c48f907a96ab 0x2dde14f82c48647 0x81a599c33f1665 0x29f41034bb98c5a) (w 0x8fc4ed8e2f16a2 0x24c604c1f303ee 0x21c4e34c2f833e 0x33f62ad84d0938f)))) (q (q (q (w 0x37e06f8a650599 0x271c0fb81f3047e 0x3022686c19f0962 0x12c44e38c09833e) (w 0x177c0168a528963 0x1a1c16489c78bc2 0x67c3538a538d06 0x35ae3a884cb1a63)) (q (w 0x22a26c5c22b040d 0x18447af4e258b26 0x201c67e88009c4f 0x1a9a717cba3096a) (w 0x392e0cf82c90d0e 0x71c16d8a6516ed 0x3c03f81f3035a 0x213c07d80d701d2))) (q (q (w 0x12d467e885496ef 0x67c5d18e4b16ee 0x3a2607d8d709cf7 0x67c7178b771cf6) (w 0x27aa5bbce4b1746 0x217c809807f0116 0x229c49d8eac93d7 0x156c43283312026)) (q (w 0x2e8c72589eb11b2 0x38be07d89d093d7 0x34344188b7713d5 0x1f42418c7511ad6) (w 0x1fc045800f13da 0x35ac41889eb9812 0xce441b4831901a 0x2cac7ab800e96ef)))))) (q (q (q (q (w 0x302611b86ea9657 0x343633184410cbd 0x85a6b5c24f0659 0xe8c2f242178302) (w 0x14ac3564e4b8c42 0x3ab677288aa9cf7 0xfd633883f50bb9 0x33aa3aac34f0ea9)) (q (w 0x2432768c31714ae 0x1640904ee784be 0x101422783d69deb 0x12d45b04f0d8802) (w 0x3d7e6ee880e9e8b 0x203a7bcc01b179d 0x2c2c0074fef946a 0x40a611f81cea027))) (q (q (w 0x4162816c1f703e6 0x24c2818c0fd01fe 0x2f6281ac55f0aae 0x8cc60c504d861a) (w 0x3d34829c2db20a3 0x5ac23f85c2a0ab 0x191c311866ca0bb 0x418e24d85d4a0c3)) (q (w 0x3592835c4970ce1 0xed41ff4d658a4a 0xddc461506d80aa 0x213a837c8b51e9a) (w 0x39ec3f85079946a 0x1e6e0c0879aa103 0x42160bc8b070725 0x204a297c52f0d59)))) (w 0x259c4105081a102 0x424647486aca10f 0x42964278ba31091 0x42a61a281670719))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(12,66527433515093),(14,66498889919009148279898245),(19,8117549280517546090629),(56,21761550277852453192908804),(65,92918531629193),(96,100617462030397),(111,99517480599705),(128,3837341644433029382212),(162,1126021967399051411),(177,14905261980171605827628),(185,69827377356839),(194,123705863905296),(216,237713202851774116047855476780),(255,220455974060076),(267,123708011634857),(274,1139548159443722414),(282,30239925592079),(284,8117540287063462060180),(306,1121520012542263444),(308,292766964148019217),(341,9372053975570247237780),(348,1148555358832697527),(360,4501446951832817950759),(361,490925348289396781),(368,104465886920854),(372,12148121733),(379,9372031488360315429038),(384,9298023808193998979227),(388,1148553159809392795),(400,4575067281746565644332),(401,9335065917328211648665),(406,16980091054),(417,4021678471983831351342),(428,1432213955031851062),(430,106115690905654),(431,8117450181530373455896),(433,140200686117036),(450,139104395952324),(468,990909029500002437),(479,33551713172779043142451252),(503,1062960026334036105),(506,8892393617299441524912),(517,1567320846489067599),(518,224306412503116),(547,38387453479846891496267846),(549,1085473625820594345),(550,572019280922140745),(571,563003284902903825),(598,42041642854912337310820561757572169872),(599,1080987069898621072),(600,139100369002649),(612,869294245496037512),(621,1017932827092877461),(637,999917878962077846),(640,1013428127551529110),(644,16711868629),(651,136903627563161),(662,1139540462862180517),(663,9187487472685860585624),(664,1315084628981489668),(690,14905541237436853002284),(719,12913288357382778961998),(739,74357239909522245437104278),(749,16980287669),(779,8892344075504718569632),(842,9408965501757622247602),(852,136905708282069),(880,572024230469156911),(892,140203706269886),(893,108313439240333),(895,2804229396311381688324),(896,213856219611140),(897,216055242866692),(898,508963937866612783),(899,218254266122244),(900,50583239565348),(901,213858904293420),(902,222652312633348),(903,3318039),(904,224851335888900),(905,7748447747163028619411),(906,21762140573662811898560516),(908,3252489),(909,3318025),(910,3186967),(912,3252503),(913,3173083187703512612868),(914,9371635122109512581172),(915,3350807),(916,3186971),(918,3318043),(919,3350811),(924,3318049),(925,3350817),(927,3219749),(928,3252517),(930,3350821),(932,17531416839961858464342022),(933,3285287),(934,3350823),(935,216057927548972),(936,136346421878869),(937,217707194990636),(938,572024227247915055),(939,222105241501740),(940,224854020571180),(943,3285297),(945,3350833),(946,213861052039244),(947,216060075294796),(948,12953329760),(951,4575080794195117850668),(953,3350845),(954,3187007),(958,3350847),(959,6644211748),(961,1148524019999645856),(962,3252549),(963,8892344063958235553945),(964,3318085),(967,3252551),(968,3318087),(970,222657145061452),(971,3219805),(972,217709342736460),(973,140202833617065),(974,3318097),(975,3318109),(976,9335178507318828335156),(977,2662693),(978,3318111),(980,2213848004917117108228),(983,2213848004917117394950),(984,10773137257317104132100),(987,9408965512751395758175),(988,1085491218744549509),(989,1148541615004664012),(992,140202833862860),(994,3285357),(998,1139548160584810669),(1000,99517144924307),(1001,1148518522240204950),(1002,77078356160941473930887350),(1005,756683907134595081),(1048,761165517469425716),(1053,84122639433780),(1054,139104999612509),(1057,1459209714809741316),(1103,51682885648457),(1104,53332153090127),(1105,1080963974248079414),(1106,1107989974220185750),(1107,103366241099909),(1108,69827377741886),(1109,51682885672982),(1110,563009333223923780),(1111,69825297276990),(1112,110511187443849),(1113,13825794191),(1114,4026982453),(1115,106115020243097),(1116,9408812373322977894598),(1117,468412847844802582),(1118,51682885574678),(1119,2576009637333004807194080471728132),(1120,122610379243724),(1121,47832447057945),(1122,69827176570942),(1123,140203706269907),(1124,139105000104156),(1125,139104395952347),(1126,8117549265121833009292),(1127,67624126308374),(1128,51682885394454),(1129,117107988676740),(1130,34088551882774),(1131,140204713017564),(1132,6174728277),(1133,9408839395470833500310),(1134,99516071190662),(1135,7969952822025367224453),(1136,968391031363379333),(1137,1067452076055724084),(1138,9335174030110567858376),(1139,977347095474798616),(1140,977347096280104984),(1141,140204712886460),(1142,8302025742199402438809),(1143,140204713058524),(1144,8117432152838212812864),(1145,8117324066447155920936),(1146,192970331111500),(1147,106113677393944),(1148,1148557007965921461),(1149,66497598484775708381413400),(1150,132506319167657),(1151,544997684701429808),(1152,977365238222078024),(1153,8006751703236677795904),(1154,572017632124526614),(1155,968384434159108228),(1156,9335025395928628043977),(1157,4686035998007800537120),(1158,4685981960860726591535),(1159,140204713017532),(1160,1013428127148482695),(1161,572024229194113079),(1162,10805780544),(1163,32989040255012),(1164,10268876852),(1165,135802303979668),(1166,3172948079714691497988),(1167,106115355779241),(1168,8006697660043565269044),(1169,6382978816356022435886),(1170,3691421732),(1171,136905774579798),(1172,7379386762146062336052),(1173,139104395952316),(1174,1139516820744978601),(1175,8855126288044705611828),(1176,3320765255823988736044),(1177,1148550412171165868),(1178,16711876823),(1179,968374537145360519),(1180,16711876791),(1181,12617949331),(1182,117110136283270),(1183,9408699765738161119380),(1184,1139548159443738805),(1185,990910129817165977),(1186,1148522370866495638),(1187,100617462071465),(1188,10773137257317372592132),(1189,1139531664621707438),(1190,105007722922016),(1191,1139529467276443796),(1192,121510666346702),(1193,14832804046),(1194,15089679859869974413318),(1195,105015844151461),(1196,1139543211641512124),(1197,139104395829436),(1198,972894631259349139),(1199,139100503318681),(1200,855784546259771542),(1201,140200551833772),(1202,66498779297106896220397716),(1203,2089209),(1204,1319596477093814276),(1205,139103388934313),(1206,10805780576),(1207,5839167556),(1208,8302007694811517321352),(1209,1085473625686220960),(1210,2361467000100808409132),(1211,139104396099792),(1212,7969961822626344386713),(1213,1139534415481462938),(1214,9408663735840825065607),(1215,139103053660364),(1216,5704810547),(1217,17114800344),(1218,139104999973045),(1219,139654017376430),(1220,8302007725051375820960),(1221,139104798605500),(1222,4685909891719199383574),(1223,118207768879236),(1224,968374537145335958),(1225,100615582834820),(1226,1085473624411127944),(1227,139101174366361),(1228,119861063303365),(1229,972894631259349140),(1230,972894631594893460),(1231,117108257235078),(1232,64987179116064012466552977),(1233,508942496181854240),(1234,15167946861),(1235,6493974569610265034885),(1236,88515048603696),(1237,69827377725500),(1238,124258841370820),(1239,15168315597),(1240,571992890495336480),(1241,1139529467276443853),(1242,571992890495352870),(1243,5131994381678839590510824705491094),(1244,84122639843460),(1245,10268876934),(1246,972865490711019653),(1247,124259109773476),(1248,117112150016204),(1249,136905708183753),(1250,5570527285),(1251,1017930077441392789),(1252,4685909891719199383577),(1253,4685909891719199383593),(1254,1148557009711120606),(1255,900803498021822473),(1256,572010484829167638),(1257,2140029502323630850052),(1258,1062973763048087634),(1259,3320792278522472734724),(1260,1135039062660972740),(1261,139100905971886),(1262,6752183940748373983326),(1263,100617461989524),(1264,572010484829143110),(1265,139103389196484),(1266,34088551882790),(1267,16980353230),(1268,1121500773102297238),(1269,139101711278249),(1270,12147925126),(1271,68725987008597),(1272,3320765255824928448516),(1273,100617327853740),(1274,139100503318661),(1275,436899746289295377),(1276,69827377856604),(1277,571992890495377446),(1278,6644473924),(1279,139104127500494),(1280,132504104657056),(1281,436900847075991577),(1282,869299193499615293),(1283,68725651284021),(1284,508960090381426720),(1285,132507124760749),(1286,4612122903329531928601),(1287,140204578291884),(1288,562985691106377760),(1289,4612122903328927907865),(1290,4169401049959085973512),(1291,4169401049959085973529),(1292,100061396803607),(1293,423386198426705945),(1294,30240126844950),(1295,391843407708078105),(1296,4685909891719534927897),(1297,563017031214440493),(1298,508960090515644448),(1299,97311141625888),(1300,4169292949822187552793),(1301,38388007008284184792236081),(1302,83015275585544),(1303,508960090515578897),(1304,114905475416096),(1305,130300517498972),(1306,68723839262773),(1307,13154230309),(1308,53330676228104),(1309,391858252256043033),(1310,391859901523484697),(1311,887308094182588581),(1312,10133700633),(1313,563017029805252677),(1314,1062957276078612647),(1315,4132561606655657492524),(1316,4132561614353581309996),(1317,103366375415972),(1318,103366240927878),(1319,7121298999746523037841),(1320,103366375415981),(1321,1112505669616312484),(1322,8892393607403165581487),(1323,8254881845),(1324,4169432588350818664516),(1325,495453137776599078),(1326,68726725247061),(1327,3837251568591855493145),(1328,10804731912),(1329,106115557138606),(1330,12685058222),(1331,68725651431484),(1332,563003285440069692),(1333,954875284611965093),(1334,46733808017444),(1335,99517749108884),(1336,210474592314458674608302342150),(1337,1623493642813708484612),(1338,105559626096665),(1339,8707709976289488437393),(1340,900799097895395409),(1341,1139548159443697837),(1342,139103388934308),(1343,13221142610),(1344,69825297104947),(1345,436895898602676292),(1346,14351814601070975533060),(1347,122606351818844),(1348,247715573369208839),(1349,626470505813431943620986314921),(1350,47834460635158),(1351,1148557009711120574),(1352,117651435364375),(1353,9372026914934182633559),(1354,1139532216055480524),(1355,139103053717710),(1356,117112149426308),(1357,99516876472454),(1358,391851654179504150),(1359,124259109470341),(1360,1017930624781140102),(1361,47833453846550),(1362,391851654179504153),(1363,108312969494662),(1364,7674638263316085088398),(1365,68725651243061),(1366,572010485164728400),(1367,120960776315013),(1368,1013430876733325513),(1369,9371909852130196578344),(1370,9224480046622218576019),(1371,572010485164728352),(1372,136905708183705),(1373,4868332964281059952614886513688712),(1374,936832844864536709),(1375,1062973768954380456),(1376,1135039063399170237),(1377,864760955631550519),(1378,8191327264458348617881),(1379,563017031214342189),(1380,4649007398023202455628),(1381,79171347292193),(1382,292766963879641105),(1383,131947905556553),(1384,508960090515800137),(1385,139644487065687),(1386,99517748904069),(1387,1013431975908450337),(1388,136905708282057),(1389,140202699579488),(1390,1139543211641438261),(1391,972895731307806868),(1392,3837251556495415623705),(1393,60480119529542),(1394,495453139454443542),(1395,572019279982362641),(1396,1148524020469334161),(1397,1148524019999572113),(1398,16711950551),(1399,139100369068205),(1400,4169432575156477435921),(1401,69827176570974),(1402,106115691372716),(1403,117657945956485),(1404,72544367589844176610787472),(1405,106115624190112),(1406,972895730301067411),(1407,118209782145156),(1408,9408965512753745420478),(1409,9408965501208202059959),(1410,51682885673033),(1411,12953559214),(1412,123708011577518),(1413,1107994922022486151),(1414,4685972943763988234284),(1415,468426044132106278),(1416,495453138313469993),(1417,972869339471618183),(1418,7969808689242353901701),(1419,1148550409084117152),(1420,106115154444448),(1421,67627347935302),(1422,8302025743848334500000),(1423,9335065929974206242976),(1424,69827377872990),(1425,8892344075504450134176),(1426,8892344072205848141984),(1427,1013430327178879136),(1428,74355948493304304097362073),(1429,7969898751338826760326),(1430,132504305901737),(1431,1107986125593821207),(1432,972865490711134341),(1433,139100368961689),(1434,4169432575156343218193),(1435,869299193432563872),(1436,1139543209829392544),(1437,161082346160172),(1438,1085498367181136048),(1439,869298094457749649),(1440,1148524020133937318),(1441,9076811516241478590614),(1442,103366240837765),(1443,124255820685381),(1444,139105000104124),(1445,1139516820744831124),(1446,968391031027835033),(1447,69827377897566),(1448,124807187701924),(1449,124806717800596),(1450,4021858624766025973828),(1451,9335065929974206136480),(1452,3837283095438514528273),(1453,1085473625753428145),(1454,9408708772937415852192),(1455,1085473625350774944),(1456,47834259333142),(1457,495453139454468134),(1458,76775866208404963610247316),(1459,1085497267669508272),(1460,1108016912255041711),(1461,1148557005482770607),(1462,1107986125795221654),(1463,9408852906269715611798),(1464,6752255998341136670743),(1465,100615380787239),(1466,572019282331631664),(1467,1139514621653680180),(1468,1080943079768596521),(1469,508942495712141344),(1470,1148518522441531542),(1471,1139531664621674661),(1472,8855121781692070961176),(1473,1148524020133961878),(1474,4685981949313774182441),(1475,1148557005885464757),(1476,9408947495607329104049),(1477,8892344063958369771673),(1478,6494006103054195196039),(1479,8855337954475728314409),(1480,1121500773102297223),(1481,8855337958878606925848),(1482,9335065929974743187604),(1483,1148555909729329329),(1484,139101174472878),(1485,232759931426677612220204130308),(1486,1148553160883159219),(1487,8855301925678172479529),(1488,69827377872958),(1489,16711950537),(1490,9408947495606255337644),(1491,309519165997544756919897989124),(1492,1080973869852729385),(1493,959382182840967316),(1494,138004548583588),(1495,1139540462862368932),(1496,2039991),(1497,508942496181780497),(1498,824242854582960260),(1499,824258248953725061),(1500,139104127238318),(1501,9408924968811891458255),(1502,4464621031974131597329),(1503,1148524019664150688),(1504,1139516820879122592),(1505,4462657519994195737160312458649670),(1506,131400163344446),(1507,4169401060404647960601),(1508,103366241173637),(1509,3136320334185749331972),(1510,4169432588350818648072),(1511,46733808074805),(1512,2140020493476518051844),(1513,1148557009710989502),(1514,106115355779217),(1515,1787959290313760772),(1516,869298093987987519),(1517,69825498669118),(1518,1837530776884428881),(1519,123315119582654135588864081),(1520,257510570782376071020819980296),(1521,1148555360442638431),(1522,508942496047636512),(1523,4575283472122610548780),(1524,59929558425677),(1525,47832917008403),(1526,34088551653395),(1527,10805764121),(1528,53332421550148),(1529,572010485097603104),(1530,1148557008100319422),(1531,1148540514956067020),(1532,45633893752854),(1533,139102986404027),(1534,468428242014363689),(1535,9408812373322977894601),(1536,69822679752751),(1537,247725470047715335),(1538,7674750854956036792453),(1539,14831755346),(1540,572024227046481959),(1541,508960090381459488),(1542,572019282331631696),(1543,12953329680),(1544,563003285440167968),(1545,2361457992901419450412),(1546,175375997321260),(1547,4648867771589467684908),(1548,4648867771589669011500),(1549,68725651243067),(1550,9408965508355497582782),(1551,69827176046639),(1552,69825296998447),(1553,167679415926828),(1554,33852284393686771224117264),(1555,33853465129440271045066768),(1556,2576143337577404545406726624821264),(1557,117110941868213),(1558,9076798001594171465878),(1559,1139521218791415961),(1560,9408924967160811806901),(1561,468412848314703913),(1562,2271852728392916064217720206721040),(1563,30239858483222),(1564,247725470584791078),(1565,68725651152941),(1566,68725651284027),(1567,57181181501447),(1568,22542136057861),(1569,16846258372),(1570,3837305613436785328133),(1571,105007051849766),(1572,12396716470724299653136),(1573,109962438058089),(1574,69825297080375),(1575,69825297129531),(1576,990910129817288852),(1577,103908211408928),(1578,139104999932013),(1579,3837283095438648746009),(1580,572024229395554336),(1581,572025876515348512),(1582,40134926139417),(1583,247720521641435143),(1584,968378385771700374),(1585,122604070346814),(1586,990910129817288885),(1587,9261089781600605954142),(1588,972895727079120967),(1589,972895723387936791),(1590,572024229395554366),(1591,69826370846779),(1592,1148557009375109293),(1593,9076653868811559428119),(1594,68725181653069),(1595,4132561614353581310013),(1596,68725651497020),(1597,1819489987478298665),(1598,571992890025566240),(1599,4648863265240792809516),(1600,9408947493957323702462),(1601,8191327264458147291268),(1602,7969961829224622252167),(1603,9408979020803646873781),(1604,9076798001594171441302),(1605,314465183056012789434441646124),(1606,1139540462862188716),(1607,9408947495606255362220),(1608,468404600568053768),(1609,139105066926284),(1610,116004651442244),(1611,999917878961684551),(1612,999917878961037335),(1613,132505782591689),(1614,139104395690171),(1615,1824027674583752780),(1616,1783495277937418316),(1617,139104395829429),(1618,563003286044188704),(1619,132504104681649),(1620,138000857333908),(1621,9076798001593969074199),(1622,9297978721614351212598),(1623,106115020128404),(1624,981902929958609095),(1625,562985690770808864),(1626,8892303531561723240583),(1627,972891882211819653),(1628,7969952822025031950483),(1629,468404601037856804),(1630,9408965512754752110798),(1631,9408979020253891322062),(1632,65289669010057028514799751),(1633,8191327264457543311495),(1634,8117490733720645304465),(1635,1148557009375371469),(1636,117110136520878),(1637,3837359659931050475552),(1638,468428243692281929),(1639,549493036985049138),(1640,468428243826499616),(1641,12027664488512367419431),(1642,2990405),(1643,1643855650264489988),(1644,33853944681730844303654916),(1645,35737819299887),(1646,30239925387271),(1647,143617669132005410184198504452),(1648,57181181976655),(1649,7674638256168252850309),(1650,9076653868811560542377),(1651,1148538315999994054),(1652,5172623582532897679568862473322534),(1653,563017030878896181),(1654,131405062922374),(1655,119859250946199),(1656,16711868569),(1657,16711852233),(1658,436900845800652817),(1659,436900845800595473),(1660,76473782548133020070199364),(1661,104465885880343),(1662,68725986992210),(1663,8302034751047723458720),(1664,122609909424262),(1665,905307647540011140),(1666,7969898762884168753285),(1667,1148557009173799084),(1668,136904298651801),(1669,7969961814378463568020),(1670,508966138500735024),(1671,869299193969377430),(1672,441397847553171506),(1673,609134509375722247366001213577),(1674,562997787881906229),(1675,132505111470256),(1676,140204444491929),(1677,74357129233564152391721113),(1678,122608969900166),(1679,62128984285257),(1680,69826572435518),(1681,1148524020469432480),(1682,6752269527285920596103),(1683,468396903651024903),(1684,972865490711117959),(1685,16577495204),(1686,2576145822525718206518734099038252),(1687,990912328840544404),(1688,1121512868871053481),(1689,55312193593522814957699135),(1690,55313042283380487353983049),(1691,132506319233197),(1692,8855193826645483528232),(1693,720660063086321797),(1694,117110136520837),(1695,9076770979996407218326),(1696,1013430876733251732),(1697,9076653868811560534184),(1698,140204712829121),(1699,91819355553924),(1700,1842020078028251140),(1701,161084493905996),(1702,120960709206217),(1703,16711868617),(1704,1148557009912316094),(1705,1148539963052540076),(1706,12148162693),(1707,1013430876867567764),(1708,97318054715526),(1709,1139540463198052540),(1710,4612109407376003186714),(1711,563003285842878496),(1712,4612194978516762697760),(1713,563000535318634528),(1714,9187564039927510933664),(1715,8892344075504382976160),(1716,6376087637),(1717,139104261497021),(1718,990910679573217413),(1719,887312492832915590),(1720,53330676228118),(1721,8892344075504718635209),(1722,990910679573143685),(1723,103366241099924),(1724,66498963782546636447826053),(1725,1148548761964372158),(1726,1148550411231813822),(1727,1017921280006226052),(1728,139104060408001),(1729,1139543209829277849),(1730,139104999932097),(1731,140204712665279),(1732,2140029502325107499012),(1733,12483657775),(1734,129756667912356),(1735,8302034751047723122833),(1736,9076770979996205965462),(1737,139102986543292),(1738,972894631594926228),(1739,436884902143926289),(1740,131398619643974),(1741,572025878461554743),(1742,16711950489),(1743,1013431976714698945),(1744,8302007727800557535380),(1745,9076798002144061571207),(1746,8302007728900203028615),(1747,139104396001444),(1748,328780366661992465),(1749,1085498366040023185),(1750,4686035998007800373303),(1751,1139529467276443801),(1752,8892303534860459868296),(1753,66498963782546636447826065),(1754,140204712624221),(1755,1130525566757953671),(1756,8302034753247350628505),(1757,68010268698602297154412704),(1758,138554573168781),(1759,69827377897534),(1760,224859053506566),(1761,1085497266528592041),(1762,1085497266528460975),(1763,9408852908468806017232),(1764,990910679572709523),(1765,8892402629995650343087),(1766,972894630990479507),(1767,7969714099905612644361),(1768,571992890830938160),(1769,9408852908469007302810),(1770,77077913403062605470744752),(1771,972894631460675782),(1772,139104060408019),(1773,1139529467276435661),(1774,571992890495377430),(1775,4685864843627626668057),(1776,9076798003793396162695),(1777,4169459613797343305769),(1778,7674768869354546274440),(1779,139104395993269),(1780,140204713058485),(1781,139105000103997),(1782,1148550410023805104),(1783,6936696432327499325573),(1784,1085497266461343919),(1785,534855084371945943980223701127),(1786,1148550410090963120),(1787,609133602681357536394523246726),(1788,468412297619251205),(1789,9076622340864584368191),(1790,9076798003793396162710),(1791,950367285595668612),(1792,8892344072204908527752),(1793,117111478493331),(1794,7969898751338826875015),(1795,7969898763983680381063),(1796,626473225859542464713911304240),(1797,91816201044038),(1798,1148524020133838998),(1799,7969930299079092674713),(1800,9335065929974743187652),(1801,1148557009039925461),(1802,959366238378950809),(1803,65289927183388373549236359),(1804,1144037465621381325),(1805,1108010315185176726),(1806,12012978229),(1807,136902688039065),(1808,1139548160517439581),(1809,572010484829143113),(1810,572025878663061566),(1811,37783101318059662709833774),(1812,100617462030484),(1813,423386197419933718),(1814,1013422626436186257),(1815,4685909891720541560857),(1816,8818516562414382162116),(1817,1837528577726980174),(1818,38386715538020300621275180),(1819,1062973769558425768),(1820,88859885105833825941127174),(1821,37783433377475084505653318),(1822,4169401061505099178009),(1823,83569393803297),(1824,110016271317448633482649637),(1825,123709689569481),(1826,563017029805056045),(1827,7859218291844841676948),(1828,5030592243528567605032049909596305),(1829,132504910110884),(1830,8302034750497363517593),(1831,1764713253186827332293595865694212),(1832,563000534983090213),(1833,16108085391),(1834,563000534513369133),(1835,9261373516625682489504),(1836,1148550411030290604),(1837,15838257189),(1838,1148524020133937302),(1839,9408852905718818726041),(1840,77078356160942575187574974),(1841,22542136057873),(1842,116010624778388),(1843,139103388999853),(1844,118211795820692),(1845,76473781971626089083576337),(1846,4021858626415561875526),(1847,140200484135007),(1848,9261373532570748764310),(1849,631423777755100336306609701014),(1850,106115154485401),(1851,572025879736885335),(1852,572025879535558743),(1853,16711753881),(1854,9076798001593970114583),(1855,990909030104375444),(1856,140204444393673),(1857,423386197419933721),(1858,1107989974488637606),(1859,1148557006153785504),(1860,436896996973273113),(1861,508960089911697440),(1862,139104999874748),(1863,77078356160951919358492861),(1864,1013430876934627488),(1865,12839492372788973043793),(1866,4685909894469454929945),(1867,4685909891720273322016),(1868,114905475432480),(1869,7969754636150751002757),(1870,1139543211977056432),(1871,76473782331956945864228918),(1872,1139534415213011092),(1873,139104395829441),(1874,1013428677710069908),(1875,1148555360644874430),(1876,139104395944149),(1877,563012080190726176),(1878,9371909813096862621718),(1879,1837521980522930254),(1880,423386199433338905),(1881,16980336821),(1882,2990417),(1883,139101979844796),(1884,40134926082070),(1885,391853303446970393),(1886,47833654960147),(1887,1148557006153785497),(1888,33539064520742),(1889,468404601105014822),(1890,495453140192780361),(1891,47832447000584),(1892,1139516820744904864),(1893,6644531285),(1894,423386199231766547),(1895,27204041017110587443822596),(1896,68726725025845),(1897,4649011904371877331020),(1898,9408839397120100843670),(1899,47832447107091),(1900,563017029335531597),(1901,1148557009375428781),(1902,88255421988844984502124548),(1903,1747425245675167748),(1904,7969961813278951940243),(1905,8301994206003068993669),(1906,139652338819167),(1907,4685981960860726730799),(1908,1080973868241920017),(1909,309519165997522238921828179974),(1910,9408852905719624155286),(1911,1085491220154261664),(1912,508963937866604583),(1913,1139534415213011140),(1914,40133852315655),(1915,307043285955930541509908742220),(1916,563017029805154349),(1917,999917878961578119),(1918,69826371084375),(1919,572017629976780822),(1920,38386900045993434027507756),(1921,4027015221),(1922,123709689569425),(1923,1022438075987951764),(1924,53332622811168),(1925,1139543212849496240),(1926,7969957320676856627334),(1927,83019436843090),(1928,191870819483724),(1929,37480131907821365780660300),(1930,1144037465621504206),(1931,468428242215550983),(1932,7896107245602079424593),(1933,25692699257127271913373702),(1934,4169459613798484222000),(1935,436899197473169440),(1936,572017632325853246),(1937,14905261978522136944672),(1938,3837359664329499680836),(1939,869299194305052817),(1940,60480119267366),(1941,495453137306697750),(1942,495453137306722326),(1943,69822679785519),(1944,999917878961954963),(1945,139104395854000),(1946,905316443633033350),(1947,139104060407987),(1948,8302025743298779947161),(1949,67103352950413652806238343),(1950,3542193746401240399948),(1951,114912388505734),(1952,4686022496006420889679),(1953,1783478785128718412),(1954,47834460659734),(1955,99517748945029),(1956,77078245480485829779841196),(1957,27203967239142594794635270),(1958,391847256133115929),(1959,9371909829592087273534),(1960,9076766458802244731033),(1961,499953988624900146),(1962,572010484829167689),(1963,972865490711109768),(1964,34088551882793),(1965,8707818078075520057476),(1966,29017540449518823783596048),(1967,819724955532304406),(1968,468404601037856776),(1969,4685972946511357853718),(1970,7969952794534355206277),(1971,468422195371647044),(1972,3837138962656239230993),(1973,549493036447842323),(1974,720660063086248069),(1975,423386199232012307),(1976,7969961814378463568008),(1977,103908211294240),(1978,7969682573058617966726),(1979,1013431976244936864),(1980,382838957232398341),(1981,391851654649405465),(1982,9335065929974877429893),(1983,121501739794500),(1984,4685941416916590977065),(1985,1842007985816510510),(1986,572008835561627710),(1987,563003285440045109),(1988,436884902143983641),(1989,4685941407570742140969),(1990,25994783138088232987705348),(1991,68726725238869),(1992,1004372540053184550),(1993,34088551784470),(1994,3837251556495415607321),(1995,113263121064103),(1996,34156249986664490223484972),(1997,69827377856572),(1998,572017632124346423),(1999,572025879736623159),(2000,314474553005963631645853958188),(2001,972894630453649558),(2002,14160724053),(2003,113263121064079),(2004,14647043587536429703177),(2005,124257968168997),(2006,17531453733450004876681220),(2007,810742502202318997),(2008,30238717452307),(2009,68723436593188),(2010,34088820334630),(2011,69827176439887),(2012,3099395315889243996164),(2013,25993897608793307228454916),(2014,140204712886465),(2015,1787959290783539204),(2016,69826370871355),(2017,31434395815932269334568977),(2018,3837283095438514528281),(2019,68010268698602296885641361),(2020,3837206520499544596488),(2021,143617668984422448746939432964),(2022,508942496182009897),(2023,68726725271643),(2024,15053106176229332729888),(2025,68726724976693),(2026,309517654139239919536151314476),(2027,1639378441399312428),(2028,27203708975711765798461486),(2029,2576175538829759688598221079699511),(2030,563012080190865453),(2031,15053052124237509902368),(2032,4169459613797343174701),(2033,508967238012370989),(2034,436895898468458528),(2035,138544975421525),(2036,15100813376),(2037,138544975372373),(2038,4612235519711716900941),(2039,100063947268149),(2040,887266307572621385),(2041,1819524072808636460),(2042,4685981961960238399550),(2043,563017029469773901),(2044,9076667379610442629270),(2045,139104060448961),(2046,140204712001629),(2047,67627347935270),(2048,572019282063114278),(2049,47832447131667),(2050,631423777865780787003830722732),(2051,3837346153530214768681),(2052,14647106637931078631428),(2053,57180443566087),(2054,57181181829167),(2055,7969952790685863182469),(2056,468428242215575559),(2057,9076694401208206639236),(2058,4169432579004164341805),(2059,10773146266165894774788),(2060,47831507476487),(2061,508963938873499696),(2062,9408695262138332397718),(2063,47834258915335),(2064,4612194982365254754352),(2065,441403896880578610),(2066,572025878461669447),(2067,572025877991931983),(2068,100067437764742),(2069,1148557008100057152),(2070,819748051920945286),(2071,68725584339004),(2072,222855504344260898252313255959),(2073,15101305038),(2074,37782363340203724858834988),(2075,88859885105833825941127191),(2076,7231862348606625349765),(2077,314474250848327227831791239244),(2078,9334872255943473496118),(2079,572024230267854903),(2080,2804224892711754342406),(2081,117270416693082401068769324),(2082,563009333223759925),(2083,67623992074276),(2084,68726725025851),(2085,1148518522441482390),(2086,869291495843684413),(2087,436899746759057433),(2088,4648867771589668995111),(2089,311980235037594166445973274646),(2090,20937105661722705870220209271324483606),(2091,499938595462111254),(2092,27203967257159742351622150),(2093,4169450606598088564753),(2094,508960090381033489),(2095,83568722632727),(2096,9408924959465169879213),(2097,8892344074404938490016),(2098,138546988695614),(2099,562985691710447648),(2100,8892344063958369992857),(2101,1085497266327330992),(2102,936859236565573641),(2103,391848905400557593),(2104,139102986403966),(2105,1148541615004565708),(2106,17114783798),(2107,628950009975867557095984758808),(2108,8264961068879980273717),(2109,9335065917328211706009),(2110,35737685041193),(2111,1783487578738401321),(2112,16710696984),(2113,4021858607171692167176),(2114,106114684666009),(2115,2039934),(2116,1639378441399410732),(2117,69825297096763),(2118,1139534963693428900),(2119,139102986403963),(2120,1121462284355960856),(2121,1139532215182164040),(2122,139104395755684),(2123,3136315827283694764036),(2124,15101304956),(2125,30240126869509),(2126,563000536124137532),(2127,441397847418920998),(2128,68726725247027),(2129,47834460512281),(2130,1121496369216421942),(2131,1148557009375445188),(2132,106115489062945),(2134,4575224925327924543566),(2135,1139543211641520332),(2136,139104395952321),(2137,391858252256043027),(2139,272378244329916712253816717316),(2140,30239925542934),(2141,3837350652731594301481),(2142,9335119953376042066052),(2143,38387232123412259082248233),(2144,123616723807704897261240361),(2145,445895399463862294),(2146,4169450606598088564777),(2147,9408839333888450289705),(2148,139103322218702),(2149,1819489987679658030),(2150,563003834994483255),(2151,1315111018065862660),(2152,138546988810332),(2154,869299194304921649),(2155,563000534983155748),(2156,139100369002644),(2157,140202632265839),(2158,10805780496),(2159,725163660230271068),(2160,140204712927406),(2163,103366375415977),(2164,132503634845865),(2165,37783101322570959925256240),(2166,51132995616845),(2167,77078097622773475076047017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613440,get4 s2613440 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613440 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x42ae150818d057d 0x274a767c3c71d9d 0x1adc57950b58382 0x1982871c59721a7) (w 0x5bc5d950e588fe 0xc2ac89f09767 0x43c678d84d309a2 0x154c0a187290e79)) (q (w 0x31c18a830f032a 0xafc268800301fa 0x12d41508f1b057a 0xafc18a81948e53) (w 0x3c7c7ef50f3857a 0x3f7e18a83770eb2 0x58a87ac4530829 0x1a246d34163868e))) (q (q (w 0x17409250f79192 0x43ee24d8414a1f3 0x29c45e750fd891e 0xe8c62186d494e3) (w 0x8443b750ff8c56 0x3772881c2ef2203 0x12d42cc85972062 0x19ec87950319062)) (q (w 0x42be87f90aea20b 0x3fc15084b51e35 0x44264e8910781fa 0x1d42394c1d10e51) (w 0x227a885c80f1762 0x40c688584b52062 0x377407f80fd1e35 0x442c41882a1096a)))) (q (q (q (w 0x2ec44074f1ba062 0x259c78d8820a063 0x39ec4094f1b8ea2 0x44366ce8818a217) (w 0x2364887c5b71185 0x3d32888d0311d62 0x444e461830d2152 0x1544186898b0d4d)) (q (w 0x40c441888d9116a 0x22fe0c888be9063 0x407a4c5d10709e1 0x4424848501f81fe) (w 0x42fc27751078d46 0xe34120894aa17f 0x42fc40551158726 0x20c425a9107077a))) (q (q (w 0x441e23783eca17f 0x445e27880f113b9 0x2d6288ccbb10fed 0x1a6c424511b88f6) (w 0x227c35686a70a56 0x42fc88c84b50b26 0x203c6848818a23b 0x42fe85f9119223a)) (q (w 0x348a88ccd870ded 0x4476487862d02f2 0x2f4a85fd0bf210d 0x447e35d86f508ba) (w 0x14a44108e231031 0x2032890c4b50d5a 0x44843f851238666 0x448c88e5081a102))))) (q (q (q (q (w 0x204485f90810fe2 0x42fe717880ea103 0x4202731c16b1cc5 0x6dc71550bfa17e) (w 0x24940ea8120a23b 0x448607d82a105b6 0xc341605125901e 0x2e144718ffaa24f)) (q (w 0x238e36288351072 0x42fe353869b217d 0x17742ef8337147d 0x449251fc61f1692) (w 0x202c84086a70d36 0x2e1440950819062 0x238c1998b491036 0x1a6c34088191746))) (q (q (w 0x42fc353869b101e 0x20c6418880b2102 0x421a471c24b05c1 0x2122418c8111062) (w 0x2492840c84f0a4a 0xfd20ebca1f03ae 0x206a1fac61f052a 0x14ac472910b0bfa)) (q (w 0x20c426586ad0fe2 0x214250fc6a70d06 0x74415b81d7147e 0x1e8634087a083af) (w 0x3ac429285931119 0xccc5a4886f1132 0x1ab434b86810f42 0x1e8474f88348f43)))) (q (q (q (w 0x1a042ff860503ae 0xaf20ebc69b0d06 0x23923d0c2a12226 0x42021fac6ad07ea) (w 0xfd442885fd2222 0x1a0c26587a11046 0x287c0eb86ad0d36 0x20321fac8310d4e)) (q (w 0xfd4343880b125a 0x1a9c4188a1f03ae 0x10d446041d79022 0x75e0eb881c87eb) (w 0x10d62ee90bd0bc1 0x1e861d581a90bc1 0x1ba2418c9ff121d 0x122c33848c1a11e))) (q (q (w 0x1af465383a3082a 0x3274653492d8bba 0x28fe5d48826943f 0x3a7e40d86091015) (w 0x2d2464e86891259 0x914327492d8c3e 0x1fec49688029d63 0x423e4968812a103)) (q (w 0x2d242a8868913a9 0x624eac61f1256 0x42fe0eb90bd8c02 0x2bca888c62b121d) (w 0x128479951138ce6 0x44a615290969e67 0x62895c6030031 0x14c445a512d8bf6)))))) (q (q (q (q (q (w 0x447c1fa512f924a 0x44c6847881a87eb 0xce40eb80190bf6 0x642fd882c83af) (w 0x42fc0eb482da256 0xe8c4f141d79022 0x209461787f893c7 0x42fe3138206985f)) (q (w 0x341a899c23f0cd1 0xd0619683410c92 0x44ca89ac64b0ccd 0x38dc5a451338496) (w 0x38de30f86810d06 0x1a9a89bc55111b1 0x8642ef4e379c6e 0x38dc40e5139957e))) (q (q (w 0x1ba41a48b0ca277 0x3adc535513d8dda 0x2d2434485dd0bbe 0x18dc460513f8c3e) (w 0x45063278a8e9183 0x492236c46d0b81 0x24c28a1c06702d2 0x1054103843b0456)) (q (w 0x1b7435e86bf0c5a 0xc5418791458db2 0x43fc0eb8383061a 0x1aec7b986d8a28f) (w 0x15442ac914710ea 0x75c0b68f1f1406 0x2ee635f8bb89ee7 0x432c36c86dd0456)))) (q (q (q (w 0x15643ca8383061a 0x3c7c13788d90aa2 0x3dcc2c881d702da 0x215a115c1d704de) (w 0x12d44048e1f1316 0x1a9429587f09317 0x8ac4c58f738d2e 0x43c24c5c8131036)) (q (w 0x387c42b82a1203e 0x16342c884b51012 0x8ac4c588131ee6 0x259c449422b9036) (w 0x8ac4098ba31317 0x162436a422ba276 0x387c3f84f738c56 0x3a4483985ce9c3f))) (q (q (w 0x8ae115880aa03f 0xc5436c86af2279 0x154478f8a71061a 0x3e425a8a030ab2) (w 0x75c0b6811f01ea 0xd347ac50f18b26 0x154c87f9144a277 0xc3c26885510ab2)) (q (w 0x75c25a830d062a 0x29c401e89e0a1ff 0x1a2455f513d896a 0x43fc45a51458daa) (w 0x301c36c50ff8fee 0x452625a830d228f 0x13c28a5c5ff16e9 0x164c25a9149227a))))) (q (q (q (q (w 0xa948a482bca27b 0x14ac3528681227a 0x43c68788e1f21fe 0x43c48848bb11091) (w 0x43c45d18818a1e3 0xaea115c22b1026 0xd3c7ef50f1917e 0x3f7e0eb830f0b26)) (q (w 0x34b454083150579 0x34b47ef8a709a5b 0x47c2ac80f901ea 0x12d40b68a031e3e) (w 0x2f9a696c59303ae 0x8ac4064f1f883a 0x3f7e02b81228457 0x3d2a87fc16d18b9))) (q (q (w 0x5fc05d510980b6 0x44de89b8224a27b 0xcb436c8bb90db9 0x354412791369773) (w 0xef4277858b139a 0x354625a86970d76 0x4502870c24f21c1 0x447c8395137a23e)) (q (w 0x35466a88820a0e7 0x35448a0cf551031 0x81c31886dca293 0x14b453e4631865a) (w 0x3c14671452d8c5a 0x165c25a90ac94fb 0x16cc3628b050b32 0x42b610f85e2960b)))) (q (q (q (w 0x2c166a88b052291 0x28526a8c1770261 0x182c78e514980b6 0x453e12f90caa29b) (w 0x2ee2115cb050455 0x18e47cc4b058b02 0x126404e84389f33 0x10e631583a30b12)) (q (w 0x1bda8a8c18f0575 0x152c0a45073a0e6 0x455602d81e2a2a7 0x3b528abc075001d) (w 0x142c5624ed58b56 0x3d1e1568f46958b 0x2dd27bec5051ef9 0x180c7b04b758bf6))) (q (q (w 0x3d2634f8f489ec3 0x40128acc1811401 0x6f476150058d0e 0x319e3468c669d87) (w 0x1ab28adc33f1275 0xe4820515d8a36 0x3dce7b98414a083 0x2396353868311c9)) (q (w 0x208435d883d11b1 0x914103483d8456 0x4586338866722bf 0x75c07d834d1f25) (w 0x399c8b05163901e 0x327420a86890916 0xcfc6518eb30dae 0x3482115c22b0c3e))))))) (q (q (q (q (q (q (w 0xc341be4ca38b26 0x23a43528681228e 0x39ec401826f1946 0x8ac0eb834d096a) (w 0x20f45d8880f22c6 0x328e26588e48457 0x8ae405822b1025 0x40c2651c3d91945)) (q (w 0x34243f84e679d76 0x342640791411cce 0x223273dcf1f0cc1 0x34246518b851396) (w 0x2e144014eb383ae 0x34247598ca31b3a 0x20f4115880b1cce 0x20f64f884d28457))) (q (q (w 0x42fa651ce891031 0xcb436c86dd0d7e 0x122c325866e9a13 0x2144684827f215e) (w 0x164c50185511a5a 0x20645d881d71092 0x16cc5d890a49407 0x34b4501880c9a5b)) (q (w 0x280c70f88129407 0x280e843822b101e 0x34b60eb8ddf1019 0x75c4e880ff0e51) (w 0x421c5018d2d2122 0x248435647298456 0x280c69687290fea 0xf341ff4729a10e)))) (q (q (q (w 0x27460cf8da69243 0x1ca426589eb1a61 0x432447747298456 0x280e034812493d7) (w 0x239440d4d2d82d2 0x3c6c2fe84cb07b2 0x8ae115872903ae 0xbaa394ce310ccd)) (q (w 0x2072698c6810d1a 0x310c36d422b8456 0x197a621c551072a 0xbcc0a14e1f842a) (w 0x38c62ff81de85e7 0x4e2733c191057d 0x16a467f4eb39326 0xffa78dd01f2192))) (q (q (w 0x4ca78fc12300aa 0x97c3ac50918102 0x310c26850a584d6 0x20aa621c4b512de) (w 0x180c3f9482b8c06 0x42fe3018832a15f 0x28fe5d48d39147d 0x23ba69cc37714ad)) (q (w 0x6425a90bf180e 0x179c00c4c078456 0x1a0c34882e4a283 0xe5410f8cf8a28f) (w 0x451c2ee85df157e 0x208a55fc61f18ce 0xd1455f834d0c06 0x3c44f091410dde))))) (q (q (q (q (w 0x64415859309e2 0x8ac25a81d7180e 0xaac1618c42957f 0x187c84a85dd0d06) (w 0x164c27880f10dbe 0x12d460380191056 0x33e2161cabf0456 0xb0c67cc395067e)) (q (w 0x164c27880f118ce 0x12d460380191056 0x208a161cabf0456 0xb0c30185e71f3a) (w 0x301c415859313c2 0x8ac0eb8019096a 0xd146a1880e8587 0xdf46e886830d22))) (q (q (w 0x199c12a9139048a 0x187c62584a11e66 0x3714799482b861a 0x20ac4ed8c4b0942) (w 0x187c1618c0713aa 0x8ac00c81d7096a 0x20820ebc22b105a 0x28c433842c391de)) (q (w 0x4252415c38304aa 0xc341ca82c1031a 0x187c25a8c4309a6 0x27562f384ee905b) (w 0x2782416c82d1019 0x3d42ac81252082 0x5b44b7811f0b7e 0x33e2518c593096a)))) (q (q (q (w 0x67c6d390950d12 0x75e41681d7096a 0x20b64ed8bfb040d 0x642fd81d71035) (w 0xc3c15e41d78456 0x2afe0788ddc8457 0x645fdc5fb1035 0x200c049886e980f)) (q (w 0x319e2fd886e9887 0x47a67cc2a5057d 0x1af436a4d4381ea 0x364261894e9b8b) (w 0x3e761b3911e929f 0x252a6c0c5871b01 0x235a4a5c38f0502 0x27823e6c6bb0f9a))) (q (q (w 0xce44a551398976 0x3a5c2e051418fd2 0x164c31b89049d2f 0xdfc8a78380a2c3) (w 0x1c328b1cff3229f 0x15e44a551658322 0x202c03387d8a2cf 0x9041035169824a)) (q (w 0xe0c1358ff2a2d7 0x1adc2a1516d86fe 0x432a8b7c5970976 0x458e8b1916d03f2) (w 0x3826186837b1c11 0x15e4558868b1b09 0xb041058382a2db 0x2c7c20a5171862a)))))) (q (q (q (q (q (w 0x18fc778823ca2e7 0x1c2c1a982351802 0x181c23c831f0ed6 0x13d23b5c5932116) (w 0x45d607f82db007e 0x1052296c52d2289 0x181c32e5177889e 0x45ee0b6837ea2f3)) (q (w 0x393a7efc0f91fbd 0xd2463d4e4f831e 0x393a8bec38306fe 0x51420a4e4f8542) (w 0x46061a0895aa2ff 0x278a8c1cf4d101d 0x8c05a49e38d1e 0x12ec27851858052))) (q (q (w 0x3dbe25e8f6ea30f 0x27928c4c67d0575 0x43128c5c353035e 0x1b542ea860f08ca) (w 0x463e01488cca31b 0x46462c58db91021 0x300a8c9c96d0b99 0x3aa487d40ff81fe)) (q (w 0x14742bc85d51d22 0x1a7c7ce4c0382f6 0x15c426084dc9f3b 0x361e6c3911ea1f7) (w 0x398288fc4510cd9 0x42e28cac69f1d52 0x15c447550b98542 0x1aec6f588b4a32f)))) (q (q (q (w 0x398474791969bd7 0x139c1ae880f0d3e 0x16ba8cbc6df0b66 0x1be42b886d31baa) (w 0x465a2d7c64911de 0x86c88f4dd59bd6 0x8944b189cd0da6 0x1aec20a8e610c8e)) (q (w 0x15c4478511f8d3e 0x243a2b8c6df0d8a 0x258c1b68627223e 0x16cc27385711cc2) (w 0x211c34f8cc70ca6 0x13ba2b8cdeb1baa 0x329c2d74dd58cf2 0xcdc1938b9906c6))) (q (q (w 0x23ba2d7c5b309ce 0x16bc5a44e618b0e 0xd8c74745af8d76 0x19f444f4e8f866e) (w 0x189c10d866ca23f 0x80c1b7519788a2 0x19f44f051998402 0x46763448b48a337)) (q (w 0x26628cfc5871b09 0xe1646483850d7a 0x138a8d0c68b09b9 0x2952271c5e31f5e) (w 0xc9e1938b99194e 0x1a7c68391971399 0x39c1634a558c8e 0x43a46f882069f5f))))) (q (q (q (q (w 0x187c34486bf12d6 0xa546f88b9892d7 0x35ee1b48d7a9be3 0x15e4464896b0709) (w 0x2426290890892d7 0x36ba552c1b71549 0x3a428cbc51d0982 0x35ea8d1c51d030e)) (q (w 0x5ec7484d7b8c9a 0x3c44db51a58a3a 0x26de092812102ce 0x3ec7a690a90245) (w 0x215c57a89b6a153 0x18b434688452152 0x21d403683391ab6 0x15e48cf868b1562))) (q (q (w 0x319a4dbc8331012 0x1a341624c678c02 0x42a61998941033e 0x3dec572834521b5) (w 0x12242e550db81f6 0x469420a51a78a32 0x7145cc5197a32e 0x46a629186aca34b)) (q (w 0x27fa354c6810d51 0x38428d5ce130b52 0x15e44cc89ff1bb2 0x15e435486d89bb3) (w 0x18142ff886e8d53 0x436c2c584f4a35b 0xd443ab50db81f6 0x39be1a28e6ea35f)))) (q (q (q (w 0x22f444f82d5115d 0x60c59c51b1961e 0x46d612b8380a367 0x137c09984c31a05) (w 0x16be2d78810a36f 0xea629083a9236d 0x2a0416b85f113c1 0x164c1a688af0dde)) (q (w 0x46d61a791b4a36f 0x20828dccd451021 0xd4487845af8b5e 0x43c615080ff1ede) (w 0x21645878c731179 0xe9c8788d81108e 0x1a0430f8f3715ba 0x1bb41a2892b061a))) (q (q (w 0x16bc2c988c90d5e 0xccc19b914498e7 0x20da19bc92b0c3e 0xcde63983370bb6) (w 0x19b2193c327152d 0x1abc3748635143e 0x204430f83271692 0xcdc2a885bd08ca)) (q (w 0x202c30185af0b26 0x3c40d68d30864f 0x22f458783451046 0x2acc41386ed1226) (w 0x312c35784e711e6 0x227c0ea9188866f 0xef41f48ee5161e 0x19b22d7c4e710ea)))))))) (q (q (q (q (q (q (q (w 0x17041c1846504aa 0x2ace24987d891e7 0x19b45dc82850fb1 0x18d4479816f1566) (w 0xcdc2d785930dd2 0xe541d389991896 0x23bc32986c515ba 0x232435e86af0c3e)) (q (w 0x176c406892b061a 0xa1640c83270b0e 0x20fa193c1831295 0xa1440d43378bb6) (w 0x23ce703800e8b5f 0x2dda4a5c3391021 0x46e44104ab3867e 0x2bcc17d835496ef))) (q (q (w 0x1abc62a42fb9a42 0x2bcc33a91169773 0x31ce2598f0e98ab 0x381e5798675113d) (w 0x3ba41d3852109b9 0x1bb41a283270fd2 0x154436c868b0d5e 0x4502193c5bf0b82)) (q (w 0x18b457a8e63181e 0x16fc42885510dba 0xcdc40185932242 0x252c4058593064e) (w 0x2302142c28516ee 0x164c14285bf0aa2 0x4452142c94b16ee 0x1b62193c1670b0e)))) (q (q (q (w 0x9545ec4337a342 0x3c3e0db900097b3 0x2044142894b064d 0x45d48b282ba850b) (w 0xc9e0b18f6f0542 0xc341428be51015 0xa848a8494b8b5e 0x41d45474327864e)) (q (w 0x235c307865f0c6a 0xc9c2c3826f1042 0x9bc304837d068a 0x1be44104327901a) (w 0x162c2dc8de30c6a 0x18241be8345064e 0xc9e2ed830d04de 0x18dc5ba8fd70cc1))) (q (q (w 0x63c3ac87c9151f 0x164c62786c50582 0x18241be8327069e 0x16bc4a5880b04de) (w 0x176c4068285061a 0xc9e11d8c7e850b 0x252e142858720e1 0x252c2c385931181)) (q (w 0xa1640c82850b5e 0x16be5798bb916e9 0xe0c1bf826b02c5 0xa7c07889449297) (w 0x227c87c8c489773 0x5b4865879d0e1a 0x13c407a8bdb069e 0x3c442b34c498976))))) (q (q (q (q (w 0x137c63983a89e23 0x1846a443a98a42 0x3cde2c98e9698e7 0x4004690823305f5) (w 0x2b3e56785c085f7 0x2f0a7ebc0e109c9 0x16f42a880e1077a 0x39c406507188f2)) (q (w 0x28de1ca8a3681cf 0x1ac5ac866303ca 0xef450b4b5984e2 0xea607083a8a0eb) (w 0xe9c29085871fad 0x204a878c8751faf 0x1a3c2f14fd79fae 0x20963018824a1f3))) (q (q (w 0xef433c903709e9 0x28944095117913e 0xed42768f1ea283 0x388e71188209e3f) (w 0xa128a2c41f1ecd 0x59c1c842858b66 0x45d66a28820a2cb 0x203a6c1cd830509)) (q (w 0x219a5e0c1671782 0x1adc56145718ae2 0x2b0e0eb86c51e22 0x12ec3a387971d25) (w 0x203a3cbc89f222e 0x3422749c821232a 0x203c749836d0b0e 0x22f40d68b709a13)))) (q (q (q (w 0x2c3e4238b0f113e 0x38409880f11179 0x2dc60b38acb011a 0x4da1d4c3a91025) (w 0x2b0c4104e939326 0x119c7848d8311de 0x206c2df85510b82 0x360c4084ac3944a)) (q (w 0x46c42c382c2a22f 0x8443b588208587 0x3afc40d88b5124a 0xa8414282c30d8a) (w 0x35dc406476b9022 0x75c3b5883b1566 0x183c36e476b850a 0xc341bd86631aef))) (q (q (w 0x11e42de88b50aa2 0x2b0c3b582c31036 0x20ec86c880c8587 0xb0e14281d70586) (w 0x1dae3298b0f11e1 0x1b142e087970b7d 0x1daa478c1d103ae 0x23c43628bc10b0e)) (q (w 0x23c45b882850586 0x206a161c2c3050a 0x383a161c2c320e2 0x370c42c8903074e) (w 0x1484202476b8c3e 0x310c43783a711e3 0x14847074ac38236 0x46dc43a4b0f874e)))))) (q (q (q (q (q (w 0x2c3c4094bc191de 0x2f043b54c4388ca 0x2f061428b0f03ae 0x310e1428c430b81) (w 0x310c0b385870751 0x15442e142c38586 0x19a42328453070a 0xe1630f82951b86)) (q (w 0x214441f892f1c51 0x394479880e8753 0x14840498e471eae 0x3f480440e582ce) (w 0x24be2ed880c91e7 0x2d242a8830d1055 0x20ae30f86bb11de 0x139c1c288111dca))) (q (q (w 0xe7a621c2c3050a 0x383e1f583e7002a 0x11e47a18785077a 0x11e48a285c29c53) (w 0x75c40d8e299c52 0x203a621c2c31886 0x1e147a14e47a056 0x3a1c4084ebf9c1e)) (q (w 0x3d5e25e90b29d0f 0x23bc40d8e091169 0x59c1428e870b0e 0x1aec1618c430b72) (w 0x1c5c7ab87029c13 0xf9c1f5801500de 0x24ba037c3bd2016 0x38261618ad31c12)))) (q (q (q (w 0x3824161858b1c8d 0xec40d090389c8f 0x2340988109001e 0x59c4078acb1a4a) (w 0x310c1428e4701c2 0xb0c2738ee51c12 0x15c68ba85708587 0x252a617cc2f106d)) (q (w 0x3f5a621c7952196 0x39440942c38586 0x34961de90da81cb 0x382632e84231e21) (w 0x3a24161c2c30fe1 0x38242e14e47a372 0x17c448288209c13 0x2412743c0fb09ea))) (q (q (w 0x2bcc4104f578be2 0x3a1e7438e2a9faf 0x3b9416180fb1c8e 0xffa723ce4709ce) (w 0x43bc4ed5009874e 0x40ae34f82ad067a 0x13a633c84e90be5 0x206c14283851021)) (q (w 0x1ddc77e8766870b 0x11ac41082fb0c6e 0x391c2e08f09070a 0x1fc79a4385a372) (w 0x12ec6688f128eef 0x3ff42df4f358cf2 0x13bc25d8f129ffb 0x1f640489008a073))))) (q (q (q (q (w 0xa141da84651026 0x3c2481c86bb1cd6 0x17042df879708d6 0x75c14281d11c8e) (w 0x3ff61c28ffd0d8a 0x18d41c182551e15 0x3c4c624cefd1892 0x3c2442b88511e6e)) (q (w 0x16fc08f80f908ca 0x3c2e36281d70b82 0x3e42328c4910e9 0x1704784811f1e26) (w 0x16fc36281d70786 0x7a43418e1a9893 0xe9c80485e50bba 0x3c42328c490c3e))) (q (q (w 0x1e5c08f83b51e16 0x170414281d11c8e 0x1b140eb82c30b7e 0x14fc7eb41e99036) (w 0x228427781e91e26 0x3c240eb86c51e6a 0x3ff440685bf0b82 0x1dfc81b41e9870a)) (q (w 0x4942768d490026 0x16447044385823e 0x1d341c2453f8b1a 0x16345ee853e870b) (w 0xce486a4385870a 0x139c684881a8a7f 0x7a42c98e470b66 0x1dfe0f484e71dca)))) (q (q (q (w 0xe9c0cd862d0bc9 0x1aec40788131e92 0xe1431a8e290b16 0x391c16181e90efe) (w 0x1b140eb828503a2 0x7a640681e915a6 0x7a21c2ce47101d 0x5b48dc41e98bb6)) (q (w 0x206a3bfc2c303d2 0x20440b3833912e6 0xb0c0f4816d050a 0x1fbc1ae8a4e8f2f) (w 0x293e19c8c5512e7 0x1de401d874b0385 0xbec80089051842 0x219c2c386370b5e))) (q (q (w 0x7443bf8797149e 0x5b40b38e47050a 0xe1416181e902d6 0x219c19c8972870b) (w 0xe140b385932372 0x5ac0b68e47050a 0x26520f4c2c303d2 0x125c54a42c3a266)) (q (w 0xe9c6e18df106be 0x360c3fd90810c3e 0x7a430085fb0d8a 0x3a64561435f850a) (w 0xe1630085fb1006 0x122c24b90fb0829 0x240c42c876b074e 0x75c1c2835f0ff2))))))) (q (q (q (q (q (q (w 0xd7e0f48601050a 0x45d441b857110c1 0x7a42fd835f0b26 0x15c607d8e8686bf) (w 0x3c4433786351df9 0x17042df8f0908ca 0xa5441085931d2e 0x1d2e14281d70d8a)) (q (w 0x226445185930ae1 0xd7c0f485fb0e96 0x20ac1afc8111a8a 0x7a42fd881b0ae3) (w 0x214430388488e97 0x2c3c5e088488ed7 0x17042df84650aa2 0x164c8784779850a))) (q (q (w 0x1de60f486010ef2 0x1dfe3fb91b71011 0x1de444c85930709 0x7a414285fb0efe) (w 0x27821c2c74b06be 0x3c4425d8efd0bce 0x3cdc74a85e79e12 0x1b1474488570b26)) (q (w 0x7a41c2835f03ae 0x3a2442845718ae2 0xd7c1c285fb0ae2 0xe9c84a435f83d2) (w 0x12c40cf87fb070b 0x12c60f48601050a 0xe9c42c8333211d 0x1804142819f212a)))) (q (q (q (w 0x11444e6457183d2 0x2a5c3418a8b0c8e 0x1aec4e888ef1692 0x263443a474b850a) (w 0x3ec0cf9095074e 0x15c40f48601050a 0x12c61af874b0962 0x12c4424819f0709)) (q (w 0xd7c0f482850c02 0xe162fd880286bf 0x12c671585e909e9 0xd7c2b8cbfb03d1) (w 0x1d2e300881286bf 0x1de630f8d811021 0x161c47791b721e1 0x1e5c730877e8f2f))) (q (q (w 0x7a41af816d0c02 0x1804072477f8ef2 0xa143bf816d0fee 0x3961af877903d2) (w 0x113c20a89e31211 0x24c58790fb0802 0x2a4a3bcc3a70a42 0x7a42fd84b12372)) (q (w 0x228c3bc838501f6 0x3940f4828518ce 0x319c3bc83848963 0x394258816d0eff) (w 0x3960f4828506be 0x43d21afc60110b1 0x370c3348ea91bb6 0x14d41af861f052a))))) (q (q (q (q (w 0x469449644b18d46 0x1a444088af505c6 0xe9c59685dd0d06 0x139c88b861f0962) (w 0x3940f482850b66 0x243c52a8a968963 0x21d23cbc61f11de 0x44e4789482b8c02)) (q (w 0x16fc2e08f0907be 0x1b145b885931e6e 0xa1425881e903ae 0x1e5c41588130b26) (w 0x16fa1efc1e901ca 0x179e2c98f370bce 0x5b441bc6010ff5 0x1e5c41585e71207))) (q (q (w 0x7a40eb86c507be 0x1b6a0f4c4b101ca 0x161c1efc689224e 0x42542ee818d101a) (w 0x7a630f81e9074e 0x276c87481c503dd 0x7a40cf90e70656 0x2182072c0e5050a)) (q (w 0x3942b841e98bf6 0xa1675d881281cb 0x2062258c3bd14bd 0x12c4409457181ca) (w 0x42b427145e7872a 0x1a2c40587f10bce 0x187c49588c90d12 0x312c2b885791806)))) (q (q (q (w 0xe9c39444e38bb6 0x138c28c84a10c3e 0x45e2271c4e70ae2 0x175c232852d0c1e) (w 0x12cc708452d8ba2 0x162c1f3889f072a 0x14742ea85cf08ca 0x179e1de8579030e)) (q (w 0x162c76288f70a59 0x200c4db8e070c6e 0x35142bc80e50bce 0x10543078dc48a5b) (w 0x17542328ddb0cba 0x18dc0c391a30a3a 0x14b443a886f0ff6 0x14b66a28579147e))) (q (q (w 0x6e42068dc10869 0x113476285f90bae 0x3af462b83950832 0x18dc77e83bd0962) (w 0x1ae41338c14886b 0x2bcc2d782fb0366 0x10d440942fba002 0x14b408d89b71036)) (q (w 0x465a21aca3f1a8a 0x14b62bc8e130c56 0x20422d7d1911c0d 0x202c2b884e3086a) (w 0xd140c4838e886b 0x2dd437582551702 0x4452394c8fb0c6e 0xccc62e879782ce)))))) (q (q (q (q (q (w 0xd140c4916691f7 0x18dc5ba86eb171e 0x202c39488fb10ea 0x1abc47c86c51036) (w 0x23b41998d5b0c1e 0x10d42bc89410d16 0x10d640884e30ae2 0x17548c68ddb1925)) (q (w 0x14740bd85791d22 0x28fc40587f11036 0x6e40c88fb88e53 0x9bc51481e5101a) (w 0x12c462b84191036 0xef475e880b00da 0x15c421a872903ae 0x176c40984e3147e))) (q (q (w 0x176e07084de886b 0x1fe2394c67b2019 0xbea47ccd450a5a 0x11942e5858b1e1e) (w 0x105217dc6370cba 0xe9c87d91ab234e 0x1a2c36a862b0a32 0x24262bc88fb9562)) (q (w 0x242417d919f10cd 0x3a7c36a860f1036 0x15e4558868b0a32 0x9bc4d4918c85f7) (w 0x3a7c19b830d1036 0x2ac43458519074e 0x202c2b882fb0af2 0x202217dc4e3086a)))) (q (q (q (w 0x11417544358e4a 0x2e641c38ce489c7 0xcde19b86930d0a 0xb4677f86e505a1) (w 0x17ca1c3cbf916c1 0x3b32372c67309da 0x5fc7e34725897a 0x3e41e38ae49213)) (q (w 0x23ac18688b481f3 0x1a7c83943c78af2 0x384c315852d0fee 0x258c3fb49738d76) (w 0x14b431683c712e6 0xf1e2b888211c26 0x25ce57282d50bf1 0x1bac4c6c6731d89))) (q (q (w 0x18dc4b949a98c6e 0x1de440983bd1036 0xf1c3f882fb12d6 0x464462a49b78ae2) (w 0x15e42f38861108e 0x25ac3bc88130a3a 0xf1c4db87f105f6 0x179c43749b78ae2)) (q (w 0x3b1440945e790c2 0x179c31b86eb0ce6 0x1fc417d896b0ef2 0x179e1e38571136e) (w 0x3c041f383990e19 0x162c2e684652196 0xa8466d83bd1f0a 0xc541a68beb2016))))) (q (q (q (q (w 0x23143728d20936f 0x8ac4db886f0c6e 0x3774150896d057a 0x9ac33046e5869a) (w 0xec2e6874908ca 0x381c57285f90b16 0xd3c1a488510c6e 0x33ec2fc49b7877a)) (q (w 0x26dc40d863715ca 0xd1428e81d1077a 0x3c409c49b79026 0xe5470884b316c2) (w 0x11941f583e700aa 0xef47c2858b0b9a 0x26dc409851d0af2 0x15e407286e512da))) (q (q (w 0x179c1e387790a3a 0xf1e17d857112d6 0x9ac3b3861516e9 0x179e0e187490e8e) (w 0x113457285f90076 0xd2431b8efd077a 0xf1c3f84615869e 0x21b43bc8800878f)) (q (w 0x1b963bf860112d6 0x75c47c843520ed 0xc8c430477f81ca 0xc8c42c483f907e) (w 0x1dfc41f85af1072 0x15e407286e5078e 0x1de42b8851d12d6 0x67c732432385f6)))) (q (q (q (w 0x147421a8845172a 0xd344d4881a886b 0x67c73288ec8b5f 0x26a23bfc8391252) (w 0x1dfc2d783a90c2a 0x1de4191852d086a 0x1b941e381d103ae 0x15c44b5857901ca)) (q (w 0x2b92072c7f105f6 0x3ec7a688bd0dce 0x18c1f54323877a 0x1d1c3b3870308e2) (w 0x19cc37582330386 0x3e477e8ec50bf2 0xc8c40d8637089a 0x7441de8ebd16ee))) (q (q (w 0x21d20e1c57112d6 0xc8e8dc886722da 0xb421d4c96b1035 0x25cc48285ef09d2) (w 0x3d3416d83a90c6e 0x70c19180fb0542 0xcdc2e742d18ae2 0x204c28c83a71562)) (q (w 0x15e44078c550b16 0xc8c168881b1022 0x70e2b8896b0386 0x3dec57286e709e9) (w 0x42a440642d181f6 0x15c42bc88110647 0x70e17d80e50386 0x70c0f4916d18cd))))))))) (q (q (q (q (q (q (q (q (w 0x70e17d857112d6 0x18d4762867b0579 0x1f34186880f1a0e 0x8aa19bc57911d6) (w 0xcdc410422b8546 0x204a19bc57120de 0x70c19b857911f6 0xcde41080e50ae2)) (q (w 0xea61cc806307d1 0xaf43df8375151d 0x2dd21e3c22b0e16 0xf1c135831505a6) (w 0x17d433d8673118a 0xf1e31b822b0bce 0x7e412f8e7b1dcd 0x18dc77e83c3078e))) (q (q (w 0x16641a785e6878f 0x17cc3399113118a 0x3bf411583c70bf2 0x377c40d863701f2) (w 0x25ac0e886c5066e 0x3940e182fb0ae2 0x1ecc1d4870281cb 0x12ec224859d1da6)) (q (w 0x402c51d8ae509ea 0x3e675e83bd01f6 0x24ba0e1c19f1019 0x390c20240e581ca) (w 0x43ec2618777066f 0x319c28c83a71562 0x15c42bc896b01ca 0xd3c1be40e585f6)))) (q (q (q (w 0x276c5bf882c85f7 0xf1e61182768753 0x92c21ac4590c9d 0x1be43458d310a06) (w 0x13e2226c69f0dee 0x1a2c274c5a70a1a 0x1742296c6a11606 0x3e5c170457182fe)) (q (w 0x16be06287228b3b 0x13e22f3c6030be5 0x344a30ac4bf0a0a 0x32dc00746e5898e) (w 0x1de64e284d08eef 0x77a3bfc551061a 0x6bc7e547cd8026 0x23e63078cea905b))) (q (q (w 0x186a47dc9ab1041 0x10fc6ea49058842 0x5bc2e0492999c2 0x26a61238b3692d7) (w 0x5364bd814d0db1 0x5344dbc1d7102d 0x5362b685cf0d7a 0x13045ca814b0a9d)) (q (w 0x173c40a856d0d7a 0xfaa0a5c14d0ada 0x3eea091c1231956 0xaf401a80630542) (w 0x20520a6c11f024a 0x274640b89c581ca 0x278e33e82a514e1 0x2044527c1690fb1))))) (q (q (q (q (w 0x297e02982ea94ab 0xae2538c1d71389 0x15b46c24a8b8b46 0x146c40e4a8f8d7a) (w 0x3948ae881c9527 0x16946ec4ac3902a 0x12fc2828f7d1906 0x2b0c40a8a8f102e)) (q (w 0x113c21584149587 0x2c3e7ff86ea95a7 0x26dc5614b378c6e 0x2dc660f81e29587) (w 0xf2c6618f310eed 0x12262d2850d0912 0x3fec3158a8f0829 0x57c01280a28eef))) (q (q (w 0x140c677802582c2 0x16942e88491089e 0x18b434586bf0eee 0x3fec0c086d90c56) (w 0x2b0c3508a8f0672 0x1f6c4e788268d7f 0x1afe2c086be8fb7 0x209e28685a519fd)) (q (w 0x2eba547c69d1399 0x63420a842b084e 0x2b0e18682a10576 0x3a4456184ad0db9) (w 0x14442e785a11e72 0x2d6442844ad830e 0x208c3ef849b0c1a 0x12b420a88531092)))) (q (q (q (w 0x11947488cf10d7e 0x14442e785a11e72 0x12b62c0880d030e 0x3a4479c8415093a) (w 0x61c28885cf0b42 0x2b0e24890c890a7 0x61c2e985a50829 0x2dde2b6857d0a22)) (q (w 0x2ddc4298ac30959 0x16946c744ad90a6 0x4454120829d2192 0xccc5778a1f071a) (w 0x14440c384ad20f6 0x214e1498996895b 0x2b0e256827b132d 0x2d5a5bbc5a10295))) (q (q (w 0x10540c385111732 0x2b0e2888b771586 0x21445de860f0dad 0x3c446a88490fbe) (w 0x2dfe40e834509f6 0x20e441f8bbd0fb9 0x1afc1b98b7f1082 0xe344298ec919e2)) (q (w 0x2c94256839304aa 0x174c22786d70c1e 0x144456185a5030e 0xe4c1c6891f060e) (w 0xc1e0c384ad1732 0xac13d89a903d9 0x3c18380871d36 0x113c27d810f0216)))))) (q (q (q (q (q (w 0x12b456185a50ba6 0x45ca183c511030e 0xc1c413851116ee 0x2ddc20a4307830e) (w 0x13a634e84e8895b 0x1f764138bef0a01 0x13ec27f85490b61 0x165431e86ee8a93)) (q (w 0x20fe2fe8f669073 0x32ca27bc4f707a9 0xc44780484184c6 0x169c5e948538632) (w 0xc6c8a8491f8d3a 0x6a45a98a9e9353 0x2b0e10881de953f 0x2f2a5bfc5550819))) (q (q (w 0x13542688035002a 0x355a5c0c11f024a 0x44c0674b9581da 0xe02067c4c7056a) (w 0x1a4c27c4baf986e 0x75c4254bbd8d0e 0x6442e4bc1909a 0x2d6623e8b5897a7)) (q (w 0x2fbe3ac87c90c39 0xdf25fcc5931c0d 0x3e6432e4c03862e 0x2b945f184f4986f) (w 0x2bee0c08afa97c7 0x227a08cc0c90231 0x1792624c4bb0b2e 0xaf40c6867711f2)))) (q (q (q (w 0x21e247cc3170582 0xaea641c1d701ca 0x16b45fb4c93862e 0xf243c787529967) (w 0x1e3484f874e996f 0x1d3a672c3c91796 0x30fc3e582db054e 0x339600c8ce50c8a)) (q (w 0xb5c01c80c31f19 0x3b0c8068f6105ba 0x231c2744cef836e 0x14442e94cfb8b4e) (w 0x12ec29d84ee99ff 0x40620f81009a0f 0x166a684c65b1c1d 0x169c54748f591ea))) (q (q (w 0x2b1468e84fe9a27 0x142c25f86a10222 0x34c635d8b489a3b 0x39ca6abc57f1b75) (w 0x360634e845b08c2 0x360e0e083c10bf1 0x140a6c2c4b909a1 0x15dc58e4d8f87a6)) (q (w 0x33fe2d38cfe963b 0x9d26ddcc9f1fe5 0xd446374c239846 0xe5c30888ac9b83) (w 0x371608b8502915b 0x37562df85511a99 0x334e2fa8cd30be5 0x1b1e33b86c70579))))) (q (q (q (q (w 0x2d0a6ecc57b09c9 0x45c27e4b438b4e 0x16842b585ce9bb7 0x9cc0b483829bbb) (w 0x2e562bd8b949be3 0x1ac41a68a2b1ba1 0x11641b386f89457 0x169c34e83d31bb6)) (q (w 0x381e01b81209bb7 0x22b2704c6110d95 0x141427048ad8abe 0x1e643c78cd29c23) (w 0x386e2ff8f0e9c27 0xe32714c55b0b79 0x2e5e37c8391172e 0x137234ac2ad0d29))) (q (q (w 0x3f3c2774e2b8a3e 0x16342de4e478976 0x14746ec4e6188f2 0x39962d28da29bb3) (w 0x13ca73dc5a11b45 0x182c44a44f38cea 0x3a5e25a84ce9d0f 0x2c824d6c9ad13b1)) (q (w 0x2d0274cd01b0c7a 0x2e0e1568b83009e 0x2b324bec10d12f9 0x156c44e4acd82de) (w 0x3aa62ae85c29d37 0x11540594ecd88de 0x3b9e0be8455817a 0x2c1a77fc6210bb9)))) (q (q (q (w 0x9bc71842818502 0x3c2e1378c029c63 0x32424f9c9f31ff1 0x1b40914c9180da) (w 0x3c4e2bb90629e1f 0x2c947898ddd0829 0x85410783829bbb 0x2a2602c8a889e6b)) (q (w 0x56a79bc34511a9 0x5227b3c0c90196 0x130c65c45478a8e 0x3e36189882c9973) (w 0x31fa649c2a11925 0x10fc2414fb98466 0x17327ddc5c30b7e 0x1f2430d4fc78a32))) (q (q (w 0x57418081649f97 0x3f5e82982d88603 0x3a927fdc419073d 0x16846fe4ea581c2) (w 0x40e61ca88f89ffb 0x3762829c57309bd 0x148c09a4dd981c2 0x3f1e2bd8fc6a0c7)) (q (w 0x41be26180db09bd 0x41c6106820b0581 0x4ec26f80231531 0x5ec2bd8dd91a52) (w 0x156c63a85c29533 0x41ae314906a9a53 0x137a064c0c91cd1 0x41ce26585511076))))))) (q (q (q (q (q (q (w 0x35e26d0c3ad1b41 0x4ca6bcc4110afe 0x944054507781ba 0x2be657c86f484a3) (w 0x434a83dc45b1579 0x1e343c787671942 0x3a2c6688e12a103 0x37762828ddc9c27)) (q (w 0x3ac637a8eb10715 0x20b2847cb07071d 0x144c4c1509f854e 0x5e45df9084a153) (w 0x9c61388f68a10b 0x3da61a883531825 0x182e30582670cc5 0x2cfa856c6351641))) (q (q (w 0x345a140cb190502 0x33bc6724b3f892e 0xa0c5cc8a1e99cb 0x339c6f083d2943f) (w 0x94623082509733 0x118603180590e0d 0x33be25f850b09f1 0x22e268bc6a11a35)) (q (w 0xd347b448b9918e 0x114c22788b89a37 0x3da63c28e0e9173 0x33727fac6371fe9) (w 0x1a746c34cdd987e 0x42ce34e91189b0f 0xb7e34982df0a05 0x32fa467c8cf207d)))) (q (q (q (w 0x2fcc70950d38b4e 0x38662078e189c27 0x3c9a6d5c4a51b55 0x16b454750d98532) (w 0xe5c5414a8f8c8e 0x1ba422283e69507 0x16f286dc59508ce 0x2c82877c59508ce)) (q (w 0x26ac17786cb077e 0x323a1dfc6b11152 0x44c17350f18d3a 0x402287ac6a1056a) (w 0x2aba804c07f079a 0xa6405e50fb8af6 0x3844b851138306 0x445e07588d292e3))) (q (q (w 0x44662df816d077d 0x422c498831906a9 0x1ac43768b210476 0xe02893c7950ef6) (w 0x5ac6d45133841a 0xfac7fd83e89b53 0x451603483eaa273 0x233265ec6c11979)) (q (w 0x93c4e651518016 0x89635d86f7044a 0x3d22127c17f0b99 0x11843cc49339266) (w 0xa421983b2a2cf 0x1bf434682e28053 0x10f449444338d3e 0xbfc10d916a9253))))) (q (q (q (q (w 0x26a28b5c1ed05ff 0x24928b9ca230cee 0x462609291758026 0x3fea3edc7db0241) (w 0x6c109890519aa 0x13bc33c903699ab 0x1efc30c503789ea 0x10242b146198e16)) (q (w 0x3b9459045638ad2 0x2a6e54d8aa08ad3 0x2a86036860d07d1 0x3a89ec49d2279) (w 0x6440b518da1ea 0x69419e82caa323 0x465e2c186daa32b 0x294657a8a6314a1))) (q (q (w 0xab453787d316c9 0x1ff40eb87fea33f 0x468e4db8814a343 0x2e7a846c1a52119) (w 0xd9c1c44b9f96f2 0x469e3e48904a34b 0x21c28d5c9631d09 0x20be51f882f1d0e)) (q (w 0x233251fc0191029 0x155c6ae418b8316 0x10744984d5d896e 0xe0c1bf86d1045e) (w 0xd0a743cd63187a 0x46c6367834385de 0xde01c80371539 0x15c254ec6771369)))) (q (q (q (w 0x17a416e4571894e 0x20327bdc0fb1ef6 0x1a745a14b95972a 0x19cc6cc86fc9687) (w 0x2fbc32e4d998d5e 0x27e41cc8b54a36f 0x2c343ab81010e1a 0x83c36643998c86)) (q (w 0x43325aac31906fa 0xe6427582a71ea6 0x22a45f583870b2e 0xe62275d00b077a) (w 0x1b9c7b7889f0976 0xef480584eb06a2 0x27e420e8e6c8733 0x8ec59044eb8202))) (q (q (w 0x13da736c8a917d7 0x168c0a544f780a2 0x2a7e0778a9e8297 0x2a2a67fc18719fd) (w 0x117c6c04a8b8d82 0x36062628e7a88bf 0x38426ebc51f1bad 0x16b445c4e11897e)) (q (w 0x25c628e89709173 0x18c21b2c36514a1 0x2c6bc46318b12 0x12c630284b094a3) (w 0x2c426bcc10d1c2d 0x18146484e178c06 0x2ebe1a58bae9923 0x463a3edc11b0fb5)))))) (q (q (q (q (q (w 0x1964684402d805a 0xf566ed83d48cb3 0x2f405a82430151 0x342630088728487) (w 0x2a326edc6011091 0x134420f81212082 0xc0273dc96f096a 0x75c40f43018df6)) (q (w 0x3d4e3118b668df7 0x162c26885511b3d 0x149c8c950cd896a 0x155c268518f8b66) (w 0xe544b75193896a 0x202a4b7cc070f0e 0x644b791b98c06 0xd347bd496f8fe2))) (q (q (w 0x428c4074f7b8032 0x3b5c73d496f92de 0x3ec54680190bd2 0x2a362b78d9e8bd3) (w 0xe040b38f7f0ba1 0x8642f28395104a 0x188c5b382550516 0x168c37b834512c6)) (q (w 0x209634f8a8b0d82 0x410a545c551231d 0x190c3b28b0d10a6 0x17922b2c7950aca) (w 0x2034429c19f14fe 0xc647cd860f1016 0x180c3298d150aca 0x409c3588ff70032)))) (q (q (q (w 0x183c7cd4a7f896a 0x214e8738853061a 0x12848668a7f1021 0x2c8253fc539180e) (w 0x6453f89d593aa 0x75c40f8821096a 0x6425a896f104a 0x1fe2412cc070942)) (q (w 0x1fd651e87f51926 0x1fd441a8d15108d 0xa540f583ff076a 0x392c0cf818d0746) (w 0x1fd68518856833f 0x1fd441acded0829 0x25be6038b3f104a 0x2cfc4b788351011))) (q (q (w 0x211a41ac825180e 0x253437c496fa146 0x1f7c32385a902d2 0x1fd44b785e9082a) (w 0x67c3f88c07104a 0x20d412a8295052e 0x67e37d8c070942 0x67c41190a30fe5)) (q (w 0x17a68518822833f 0x2cf2134c31904d1 0x128414a90cd215a 0x25bc7bd880e8feb) (w 0x1bec60385e90fea 0xd345aa85648bd3 0x1fcc3fa87f91b36 0x3fdc81385e90fee))))) (q (q (q (q (w 0x12d40cf86b12326 0x180c37d8c070ca6 0x392c20a419f8032 0x282c5b386470432) (w 0x39642b2c4a10c46 0xe0c06088448bd3 0x1fbc43381691a2a 0x2cf46d58255052a)) (q (w 0x2112060c6fb180e 0x219a3facd15128e 0x85e37d87f5042e 0x9fc3258b3f0829) (w 0x20cc40482170182 0x180c0cf8825180e 0x3a1487440c18032 0x1eec7258b3f03ce))) (q (q (w 0x258c40585e90d3e 0x209460380c10aca 0x30600c8603033e 0x67c4298d151019) (w 0x204425a86fb0182 0x27520cfc0192372 0x64060819f219a 0x1bec60384a1096a)) (q (w 0x10542a88bba8183 0x42fc1ca83a3099e 0x27541da8b8b20d2 0x209460384b509de) (w 0x6406085270df6 0x301c2508a8a833f 0x202a0f3c58b0182 0x79c26783950f0e)))) (q (q (q (w 0x30460384b5033e 0x45ba060c0190c06 0x42f4409419f827e 0x84c48b40c18182) (w 0x27e20f3c31b1f36 0x1d943d38e270ac2 0x149e2ad86ce842f 0x1596359853b0d9d)) (q (w 0x3f922f4c5a70449 0x3ec4388478788de 0x1eee092806300b2 0x80c102864f1e91) (w 0x340898d8e8feb 0xcfc0b248238d42 0x2bd417148258b02 0x216c060885c9067))) (q (q (w 0x30e40ef483590c6 0xbc417782d8908b 0x1a742d38da285e3 0x251e06c8dc890a7) (w 0x17324b7cd6911e9 0xf4a505c4910b4a 0x172c6db84f9092a 0x12563458681081e)) (q (w 0x2c8253fc4432049 0x81a545c441087e 0xacc8a3896111fa 0x1dcc20648fd85ca) (w 0x8cc11d85f892c3 0x2e2e45c85d2967b 0x2b62603c08920ed 0xec47084c398d2e)))))))) (q (q (q (q (q (q (q (w 0x363e0db88ba9a2b 0x355c6584dab8c06 0x13042b58ab09aaf 0x38460b587ec9b93) (w 0x39ee07d85932239 0x86c57c8e570539 0xa761b38391071a 0x23b201bc035006d)) (q (w 0x3e12476c4c10ad6 0x2be61de85931a66 0xab407180d32025 0x12dc25c8f4a9a67) (w 0x381272bc4d509a2 0x2642702c10f0a2a 0x3b840074991855a 0x341628a8d051c0a))) (q (q (w 0x144408584c716dd 0x155c2af8c269d0b 0x47c63981249dc3 0x10345ee8ea898e7) (w 0x3aa67e885910b1a 0x19827bdc5931cd9 0x2caa3dbc5bd0f6e 0x3042595c5151c0a)) (q (w 0x6cc2fa4e0582da 0x2a8c16c4f7f8c76 0xf3c0478f749547 0x844df4f7589f6) (w 0x28227c2c68f1bfe 0x1e527d8c16d0ab6 0x19ec5fe4fd18aba 0x3a5e2ad8e969fcb)))) (q (q (q (w 0x17027fbc759234d 0x283c37e502588ce 0x186c7c750438c9e 0x3e6a834c7c9081a) (w 0x46c44fc50779e6a 0x183462b50ad8d62 0x19742348764a17b 0x14547ba50bf9f1e)) (q (w 0x424606e90909eeb 0x170a866c9290819 0x2a3c54b4e879d0e 0x8c42fc50e9844a) (w 0x2cf41c0911d845a 0x16f420e86caa2df 0x16d475f518f8aba 0x469e04e80b89d7f))) (q (q (w 0xa728d8c75920d1 0x17da14ec79b0502 0x12cc33c82db1956 0xd2c385479b8cfa) (w 0x182e309860aa377 0x389a541c6751505 0x326416e51bd8b1e 0xd340db86031f16)) (q (w 0x46fe02281ce9933 0x93a77ac0f71de9 0x104c65e424f8af6 0x355e2868d56997b) (w 0x1974330820f1845 0x3ec7b18e829847 0x47065e584d29ec7 0xb1a22dc45b1f4d))))) (q (q (q (q (w 0xe427d3c2b101a6 0x10025adc38d16b6 0x2112569c5dd15a6 0x16a45914845835e) (w 0x2c7e58f8f1a9647 0x36e230bc5a90c2d 0x203278dc56b0b46 0x110c2f94a6394c6)) (q (w 0x290e20f8a42a387 0xd340db8a9d0dd5 0x4716072881e953b 0x10528e3c0f319bd) (w 0xb326c0cd811cca 0x467a26dcb5109b6 0xc0c1034e658d0a 0x472e0b68382a393))) (q (q (w 0x385284fc2a9213d 0x1a643534e15855a 0x20647729064a39b 0xccc50f8392a0cb) (w 0x2c5c8328820a39f 0x144c8e78b5b068a 0x206c40986ad0a4a 0x16ac65e4b17901a)) (q (w 0x237e07588de96b7 0x20844548339103d 0xcd41a283631dca 0x1ab428983910726) (w 0xd848c18816a0cb 0xc941c64361868a 0x144c8328ca706c2 0x241426a43258d5a)))) (q (q (q (w 0x41964db881e86c3 0x35fa8c1c9a9148d 0xe9c4ce89bf0056 0xc9440d4d7f8a3e) (w 0x1052192c813162e 0xc943f84b178d82 0x11c7004325a216 0x375c25089891a02)) (q (w 0x26266b285250942 0x35942c588ab1029 0x2bb440b898901f6 0xc943f890311032) (w 0xc96409910b1036 0x38da455c247039d 0x27bc40a4989856e 0x213a4e1c9c31acb))) (q (q (w 0x2ec40b389c31186 0x144c40f881715b2 0x1a6440b46a58d4a 0x2b666b287689387) (w 0x1a146bf881f1386 0x262415b86a50d06 0x205a352c3251026 0xbdc334498995b2)) (q (w 0x33cc4c442f78ce2 0xfe416149899a9e 0x187c14a867105ee 0xc9436f8989103e) (w 0xb0e40986a50d5a 0x259c49381d71101 0x27bc44942f78d4e 0x207c5d1888b1102)))))) (q (q (q (q (q (w 0x259c6a78cf305ee 0x442c3f888130586 0x2024485881e8587 0x1ffc3fe91a111d2) (w 0x353c67986ad12ce 0x1da217bc6a30ff6 0x205440f81671216 0x3ec75646a599e6)) (q (w 0x1a94440889310ae 0x33cc273816705ee 0xbde5d889671746 0x15444408ab710f1) (w 0x1a0417b894103ae 0x33cc5d189670d4e 0xc944098167101a 0x21aa161c2c32216))) (q (q (w 0x353c40b42f7a39a 0x206c16182f7064b 0x3dc45f89248587 0x279485c835101e6) (w 0x3b0c11e42f7836e 0xd4c11a8643037a 0x23a68c48bd68d4b 0x190c0de8c010479)) (q (w 0x21ea4c4c353046a 0x241a4e1c0e503ae 0x51636085ab028a 0xd6c55bc3131169) (w 0xf0c8c787950ef6 0x13c427a86750976 0x3ec16d81bd1e9a 0xc4c60d44f58542)))) (q (q (q (w 0xbc4119910095b3 0x336260dc2db05b2 0x6c66c4d658842 0x35fe4928a5d09aa) (w 0x235416d82332169 0x3edc4984dd78542 0x340c0994e019312 0x16ac6fe4d03980e)) (q (w 0x15dc11c4dfd8d3a 0x38de1e683fa8473 0x2b7a756ce691109 0x290c66c4d6f9ade) (w 0x1b2c38484d50322 0x156c33e86751caa 0xa947b54cd999fa 0x14c02283fc9ed7))) (q (q (w 0x42d681a84d0a063 0x20528e7c5a71cb1 0xa3c83551d18182 0x222c0608880a0d7) (w 0x47568e88816a3a7 0x20328ebd1591035 0x10c1704b5f96be 0x3ff420a51d9808a)) (q (w 0x8e628c8238a3b7 0x20328eec1811ddd 0x12dc5244c319862 0x5928efc4d51486) (w 0x2f422a3c15b0a8e 0x30ac40651e19bf2 0x479610982c0a3c7 0x3a8f3c31b1f36))))) (q (q (q (q (w 0x24dc6308113114e 0x3ad430d51e9855a 0x1f62241c41d0906 0x170c0b383890532) (w 0x27e473182150906 0x202c367830d06ca 0x3ad62ca86b11036 0x44c26483f30a05)) (q (w 0x3c57a8f31098e 0x24dc19888a723d2 0x162c1568ee50d42 0x446436f88131d6a) (w 0x30ac40a44c9901a 0x207c40684c90ab6 0x22de45b880c8993 0x30ae454904d1355))) (q (q (w 0x13244068e750fe1 0x3562264d1d71032 0x2e0c5a0838b0896 0x1324198882106ce) (w 0x132640682ad1036 0x203426483331259 0x140a199c8131036 0x7c00744c99962)) (q (w 0x2e0e64188829683 0x3e8273ac3392261 0x25d44544eb58aba 0x46d4865917c9f43) (w 0x44c673c8816a09b 0x284a254c4530951 0x147c49c4a1384de 0x145e28b87f0a2fb)))) (q (q (q (w 0x47a640a81d71105 0x12a28b1cc9f22c5 0x251c007442d885a 0x12742ea44a99aea) (w 0x47b618c8758a3d7 0x3aa214ec1810539 0x29940b251ef98e6 0x35b64a98d6ca3e3)) (q (w 0x207a7f5c1d71fd5 0x47d60eb91f3946a 0xb2a8fbcc751261 0x455a8fcc2b101b6) (w 0x461a848c1332122 0x3b465751578b1a 0xd1c8334caf901a 0x3f565638fd4a30f))) (q (q (w 0x427e16c909f05b9 0x47ee0bd90330b9d 0x3e326b7cd6f1019 0x13048294f8d8636) (w 0xb1e163880ca0a7 0x47f62e0853b1e21 0x144e29585132341 0x23d28f5c17f23d5)) (q (w 0x75c42e51ff8d6e 0x31044e9520190b6 0x316c8da8bed18be 0x3ba43f449d3869a) (w 0x3ba676083208fd3 0x3efa901c63d1c4d 0x43242ea4fbf9882 0x481e6738414a40b))))))) (q (q (q (q (q (q (w 0x2352904c2c310b1 0x1a4607520b97ae 0x407a906c167024a 0xb4c366501fa3d6) (w 0x106c7cc42d38636 0x174a8f5c65f0cc6 0x15ec4a3520f82f6 0x484e07888d4a423)) (q (w 0x48564288df10fbd 0xcde1d38dc9066d 0x46ea718c1b71c61 0x1a7465e51bb868e) (w 0xcc6198880ca42f 0x16f290cc6111c1d 0x43c290dc46b0b22 0x1abc519521d8c46))) (q (q (w 0x379290fc6f30cda 0x2eaa6f2c17d0532 0x2f244064bab81c2 0x138634584e09793) (w 0x449a910c0630241 0x3cf2893c8a91c6a 0xd4c10b52238b32 0x2e846e08fed0b32)) (q (w 0x85e3588efd1642 0x19826f9c3cb1be5 0x47a77ec63f1842 0x25a7d4c1251f52) (w 0x3cfa912c0bb19c6 0x26c55480b3008e 0x31dc4fc4aa988b6 0x1ac42ad84eb0a4e)))) (q (q (q (w 0x3fca63bc5950b1e 0x3f2c7e75077a0ee 0x1c6c0394fcb8eb2 0x233e1a688ce8e37) (w 0x1bd2913c0ed1019 0x459a6e5c6491b96 0x164481251679d7a 0x16141d684e4a04b)) (q (w 0x27a4406522981c2 0x104c2d58b9893d3 0xac6158880c9733 0xb4a915c5550b7d) (w 0x3b48f842d38cfa 0x18fc60f866081db 0x48b61898f02a3e3 0xb42917cd930829))) (q (q (w 0x2dd2168c3bd0c02 0x82c82352318426 0xc5479a838319d6 0x48ce45c8cfea08f) (w 0x203219dc33b1019 0x66440641a38346 0xb16162880c8333 0x2032164c2c91019)) (q (w 0x229440642e985d2 0xcbe197880c914b 0x2032165c2cb1019 0x229c40642cd859a) (w 0x3a6074880c914f 0x203206bc0d71019 0x36c40640d381a6 0x38e071880c81b7))))) (q (q (q (q (w 0x2032077c0ef1019 0xab4406419d833a 0xabe157880c855b 0x2032194c3291019) (w 0x694406432b8656 0x6a60d4880c834b 0x20320d5c2b70355 0xcf4406433f867e)) (q (w 0x25964b2880c867b 0x2032525ca4b1019 0x299440649f593ea 0x277e4ef880c94cb) (w 0x20325a2cb451019 0x2bbc4064b4d969a 0x29be537880c95df 0x20324edc9db1019))) (q (q (w 0x2e1c4064b6596ca 0x2df65be880c970f 0x20325b6cb6d1019 0x2b544064b15962a) (w 0x2d465a8880c95ab 0x20325a9cb531019 0x2d2c4064bb7976e 0x1f463e8880c9697)) (q (w 0x2032630cc611019 0x31c44064c87990e 0x3196632880c98e3 0x203249ec93d1019) (w 0x26144064cc99992 0x2e465c8880c930b 0x20324f6c9ed1019 0x355440649419282)))) (q (q (q (w 0x237646e880c9aab 0x20326f4cde91019 0xadc6ff47138e26 0x2386470880c9bff) (w 0x20324a1c9431019 0x3d1c4064de79bce 0x40f681e880c9e8f 0x20324afc95f1019)) (q (w 0xaac406504ba096 0x4016802880c8557 0x20325aecb5d1019 0x1e0c40650e7a1ce) (w 0x3b26764880c8f07 0x203249fc93f1019 0x37c406491b9236 0x294e529880c81bf))) (q (q (w 0x2032599cb331019 0x456c406493b9276 0x1e863d0880ca2b7 0x20327d7cfaf1019) (w 0xea4406502ba056 0x2a7e54f880c8753 0x2032837d06f1019 0x25f440646958d2a)) (q (w 0x32e665c880c92fb 0x20321b2c3651019 0x2a6c406519fa33e 0xc0615b83009537) (w 0x203269bcd371019 0x29344065195a32a 0x34f669e880c949b 0x2032846d08d1019)))))) (q (q (q (q (q (w 0x209440648ed91da 0x26464c8880c904b 0x3e12654cca91019 0x34cc40642b7856e) (w 0x385670a880c9a67 0x2032682cd051019 0x136c4064e659cca 0x3e168fc880c89b7)) (q (w 0x20327d3cfa71019 0x3b44064aeb95d6 0x540098a6c81db 0x47e62888b98901b) (w 0x1bac454844911e9 0x29fc1f552358d62 0x2f5c09052379516 0x3de67bc82c0a473))) (q (q (w 0xb0291dc60716b1 0x3914524523d831e 0x454c65e4e4593f2 0x462c7d6523f8292) (w 0x17d27d6c2a105b6 0xd4445f52418cf2 0x19c421385e4917f 0xd447d644278c42)) (q (w 0x3eb60c8818f13ca 0x3f62719cf831c65 0x197c7e782ef183e 0x2c845d08f9b1e82) (w 0x344a7a0c6b11fda 0x351a870c91f21c2 0x229417188a70196 0x351e34f893f055a)))) (q (q (q (w 0xb2a5b4cb690c9d 0x42da921c2af0652 0x390a85bcf990322 0x169c2e98d67242e) (w 0x2a6c347899ca42f 0xfec2028047127a 0x2d4c2f043fb9972 0x2a6628e8a989537)) (q (w 0x3222922cf471325 0x164c8004c898d3a 0x47b618891eca003 0x433e3098b3b219d) (w 0x15c2923cd7511a5 0x2ffa924c5a30ade 0x34fa925c4bf0a0e 0x3242804cc19982))) (q (q (w 0x35342bb856b082a 0xff477d8b408193 0x169425f83a7133a 0x143420a8e431962) (w 0x3246a685770ad6 0x15de7b18f2a8193 0x1bca10bce79042d 0x2d0634e86c10b56)) (q (w 0xfbe1f783f709f1 0x317c16b83c91fc9 0x187c6ad4f2b836e 0x203c35f88109ab7) (w 0xd3c1a9881f1032 0x36447fe89989ec7 0x3f9625f85051de6 0x399668b81111cc9))))) (q (q (q (q (w 0x2e2a926c6870591 0x290c6bf4b8b8b4e 0x493e358855b09aa 0x35fe52e8be91afd) (w 0x12e416d8cdd1239 0x129c91252518cfa 0x420e0c79082a44b 0x169c67f84291b71)) (q (w 0x36e61d18efe99ff 0x206423f8acb0b85 0x43c0994eff9022 0x186a929c07d0a2a) (w 0x1b3c67592558846 0x31644985257862e 0x496e0e185e4a4b3 0x1012141c2830715))) (q (q (w 0x47c48de4c9b9936 0xcfc48c82c6a4bb 0x494633c9250a4bf 0x498611b823b13c9) (w 0x498e304825b0cc2 0x40a78ccf190b85 0x26d416e803d0552 0x1c840db86031866)) (q (w 0x3f4a932c34d0ea6 0xc292ac1fb24aa 0x89e0d385e3044e 0xe9c70188b111e1) (w 0x499e33b86cc91e3 0x64433d8f7f0f51 0x49a616082bd031e 0x2b4a382c25b0e09)))) (q (q (q (w 0x13043478521074e 0x2eac4788e031162 0x2b4e2bc8b8291e3 0x22c00f82b71339) (w 0x103c1eb42b7874e 0x1fc6d884149757 0x13046ff800f1b72 0x137455789470d1e)) (q (w 0x122c8044947874e 0x130c20a8dff001e 0x122c71b4aaf874e 0x234c4ce448b882a) (w 0x16142b9848b155e 0x326a6d8c3a7128e 0x251c2b98db1056e 0x1e8400742b7874e))) (q (q (w 0x2674829868f0916 0xadc65c92271336 0x2a4442642b7874e 0x5ac3ec448b9432) (w 0x251e25288f10fe2 0x12944a391690fe1 0x479c75a494791e2 0x3ecc40b8aad1cf2)) (q (w 0x63415b84650a0e 0x23e24cec9470386 0xd8c2254aad874e 0x2ab4160830d1022) (w 0x70c0c683a7165a 0x112e4ce8821128e 0x112c2f2866503ed 0xadc1d3894707f2)))))))))) (q (q (q (q (w 0x112e708880687f3 0x3943ff816b0fcd 0x6341ef444b8896 0x187c84a925b0bba) (w 0x170c2a8881f074e 0xfe4225894708ca 0x23c415b8507094a 0xfe615b85191032)) (q (w 0x112e15b85191031 0x3c332c07f1241 0x115c7a4902c9243 0x1996323866507fe) (w 0x323a4a3c295167d 0x10c175499d8b16 0x297a65cc3ff008a 0x6942f2405180a2))) (q (q (w 0x3d5c5104a5f8c46 0x3ec6d8c5931d06 0x2c341068ac29bff 0x164c6268ac3836e) (w 0x15547cd8e79215e 0x201c3f989f90aba 0x187c307844b1bfe 0x180c5614e0391e2)) (q (w 0x3caa561cc4d1642 0x317c1e48e170dce 0x32842db878f0c06 0x15547cd8ac30b2a) (w 0x222441489f90aba 0x23c41ec8e030ffe 0x183c22582b70a0e 0x3f4c7004ac38c3e)))) (q (w 0x157435882a103ce 0x2592700c9f90aaa 0x3e6c1868e01244e 0x141c44489f90aa2) (w 0x187c307844b056e 0x9659586 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(12,66527433515093),(14,66498889919009148279898245),(18,66498447197157976790220944),(19,8117549280517546090629),(20,116561655931021),(22,8117549285463603429509),(27,47832446869511),(40,9076694405056833142919),(55,257517825259743560169148317712),(56,21761550277852453192908804),(65,92918531629193),(96,123703179010133),(100,123709488275657),(103,968374535534575763),(105,84122639949876),(107,10000425012),(109,117107988783156),(111,95668518723636),(113,84122639835188),(114,139102516093015),(115,117108257234996),(116,10000310324),(118,8117526754821082808372),(119,117107988668468),(124,38085000673021548472754201),(127,391843407506776071),(128,468425493705203782),(140,963853893275656326),(145,40878264097695863098152565067800059912),(162,77077138554231571474866308),(165,1148557008301678808),(166,3173168776439746789401),(177,1819489987813892140),(185,69827377356839),(194,123705863905296),(197,4543804510728801145635251411878028),(204,95119098552372),(206,92919806599220),(207,85233956170207278378991634),(209,95118829854772),(210,11611185204),(212,11074052148),(213,774711505958502453),(216,237713202851774116047855476780),(225,11342749748),(235,16979255381),(243,572025875844210733),(244,1080969471806218304),(255,220455974060076),(267,314474553079809160783900344375),(274,1148557009710989532),(275,8338811121961370976389),(277,4362559541),(282,30239925592079),(284,1013427027905683604),(289,62871743399174749788635270),(295,8302034751048126169233),(296,16040190086),(306,1121520012542263444),(308,562985690569318417),(312,4169432557562143907857),(320,106115154313361),(321,1085473625820594351),(322,900767757921230873),(334,9408947495056700874935),(341,9372053975568166846516),(342,12282388532),(343,12550823988),(344,12013690932),(347,132505648406729),(348,1148555358832697527),(353,136902150586440),(354,103366039732276),(355,103366039601204),(356,97867541938228),(357,846774597487591476),(358,103365100077108),(360,4686017978110793146393),(361,563017029201076269),(367,74357129229051205103542439),(368,104465886920854),(372,11610923060),(376,33539064520726),(377,155037179813915),(379,571987392802922521),(381,571992890830880815),(383,12819341489),(384,5111711973284187454607561032073269),(387,1139534415212847257),(388,1148553159809392795),(400,4575067281746565644332),(401,1139531664957186100),(402,16711753814),(403,4649079440771954163756),(404,12685107252),(405,139100906020916),(406,16980091054),(407,106115557072948),(408,12953559092),(409,869295340913229876),(411,1013428677709996168),(413,12684992564),(414,139100905906228),(415,16980090932),(416,1148557009375174839),(417,4021678473083544305710),(428,1432213955031851062),(430,106115690905654),(431,900825486711398464),(432,13429734148748377497644),(433,140200686117036),(434,106115691372596),(450,1080947481573662744),(451,391853303916847126),(460,314474553005995153544509317164),(468,1139531663682084916),(479,4686035996358868467764),(483,33852062992223840661471248),(490,42373706442658588031062236888810274950),(495,9335115475618426691620),(503,4990057137300169658210826394566793),(506,77078356160949722348757182),(508,1085484622212046969),(509,7969952820925855989812),(517,1567320846489067599),(518,224306412503116),(531,132504909906084),(534,8855513638850856026253),(537,9408911456361728368806),(538,131957435981998),(540,139101979877521),(547,38387453479846891496267846),(549,132505446981728),(550,77077876437505318000713878),(554,7637744768020833730696),(557,13423403151),(559,9408807865323961368719),(560,1787969185918369801),(566,436900846203306001),(571,563003284902903825),(577,33853944704252141176717328),(580,1013428127551529143),(581,117659958190103),(586,75868397215571228063621325),(596,990910679573143686),(598,9335065929974877372620),(599,1080987069898621072),(600,391853304319385625),(612,609133602755144512689227243670),(621,977398229745565748),(624,1130522268021588116),(625,74355948493304302285168775),(628,9408852905719624179910),(629,4686036001855420047430),(633,67625804152854),(634,2555893124389851323875048970166297),(635,119310435016855),(637,999917878962077846),(640,1013428127551529110),(644,16711868629),(649,9335174016915488710680),(651,136903627563032),(659,563017030140862524),(662,77077323003650213278130359),(663,9187487472685860585624),(664,1315084628981489668),(671,1139516821348810801),(675,6936813529216345849996),(676,628947897159993720095716720790),(689,1567320846489067604),(690,68725852823612),(692,9371909829592087380065),(696,1085491220154384529),(699,38387232087375214584995862),(718,7600959387707968512150),(719,12913288357382778961998),(727,3173213809135472132100),(739,74357239909522245437104278),(749,990910679573217433),(755,544996034628599849),(756,9408979023552627572951),(773,4612194969170645196841),(778,9076811516241478590662),(779,9408924968811891384480),(780,4575296993365510701100),(792,139101979754670),(812,802219301633099083632540696625),(818,347129557522801271459393272891470270201992),(842,9408965501757622247476),(850,572014330972094511),(852,1139547610023633084),(863,139103321989303),(867,68727731888181),(880,572024230469156911),(882,609134509375722241865087606921),(892,140203706269886),(893,8322211925),(895,2804229396311381688324),(896,213856219611140),(897,216055242866692),(898,508963937866604585),(899,218254266122244),(900,50583239565348),(901,213858904293420),(902,222652312633348),(903,3318039),(904,224851335888900),(905,7748326147773932134452),(906,21762140573662811898560516),(908,3252489),(909,122406395747280599906304004),(910,3186967),(912,3252503),(913,3173083187703512612868),(914,51682885181459),(915,3350807),(916,57178832920623),(918,3318043),(919,3350811),(924,3318049),(925,3350817),(927,3219749),(928,3252517),(930,3350821),(932,17531416839961858464342022),(933,13422764137),(934,3350823),(935,216057927548972),(936,136346421878869),(937,217707194990636),(938,572024227247915055),(939,222105241501740),(940,224854020571180),(943,3285297),(945,3350833),(946,213861052039244),(947,216060075294796),(948,12953329760),(949,8855337975369738035254),(951,4575080794195117850668),(953,3350845),(954,3187007),(955,139103322095809),(956,50583239622709),(958,3350847),(959,121508719140917),(961,1148524019194265652),(962,3252549),(963,436895898267099168),(964,3318085),(967,3252551),(968,3318087),(970,222657145061452),(971,1139531664957341729),(972,217709342736460),(973,74357129228999521345134630),(974,3318097),(975,3318109),(976,124258303909940),(977,2662693),(978,3318111),(980,2213848004917117108228),(983,2213848004917117394950),(984,10773137257317104132100),(987,42374213577169033840686215347518963760),(988,1085491218744549509),(989,1842012383460196377),(992,140202833862860),(994,3285357),(998,3837138962656239099909),(1000,92918665863220),(1001,1148518522240204950),(1002,77078356160941473930887350),(1005,900812294114713622),(1006,1013428127551528985),(1012,8855337954478413062225),(1018,77078245453455434848886967),(1030,46732801024005),(1041,67103316034432799172124819),(1042,9335065899184054960180),(1043,1013428127551529120),(1045,1144024264971591785),(1046,17531453724441157293981700),(1047,1117024662406365289),(1048,1148557007831810236),(1049,9076667379610442629286),(1050,9150598488138068787264),(1051,900803496478842904),(1052,572019281593229374),(1053,84122639433780),(1054,27203967257159742553391108),(1055,508954592017981508),(1056,562985690569449504),(1057,1459209714809741316),(1058,3837170492802037260324),(1065,9408852906269715611783),(1103,51682885648457),(1104,53332153090127),(1105,1080963974248079414),(1106,1107989974219931700),(1107,103365435498548),(1108,69827377741886),(1109,105015575634054),(1110,563012081533165641),(1111,69825297276990),(1112,110511187443849),(1113,13825794191),(1114,4026982453),(1115,106114818711604),(1116,1148536666665394383),(1117,468412847844802582),(1118,51682885574678),(1119,314455812589526081664652034054),(1120,9335043396577671389278),(1121,47832447057945),(1122,69827176570942),(1123,140203706269907),(1124,139105000104156),(1125,139104395952347),(1126,8117549265121833009292),(1127,572017630178107414),(1128,51682885394454),(1129,117107988676740),(1130,34088551882774),(1131,140204713017564),(1132,6174728277),(1133,9408839395470833500310),(1134,84122639843380),(1135,972894631594893445),(1136,968391031362986036),(1137,1076464776828543126),(1138,1139547611097366728),(1139,977347095474798616),(1140,14646962521644095184919),(1141,140204712886460),(1142,1013430326977044532),(1143,140204713058524),(1144,14295834777),(1145,1787976884513071108),(1146,3542202753600629358668),(1147,106113677393944),(1148,107760528662581),(1149,139646366089276),(1150,9076883556241182630038),(1151,544997684701429808),(1152,977365238222078024),(1153,60451899335923152221380641),(1154,1639371844329447468),(1155,968384434159108228),(1156,8302034753247350694033),(1157,4686035998007800537120),(1158,4685981960860726591535),(1159,140204713017532),(1160,1013428127148482695),(1161,572024229194113079),(1162,10805780544),(1163,32989040255012),(1164,10268876852),(1165,135802303709236),(1166,3172948079714691497988),(1167,1148557008301646014),(1168,62871780477338521422676100),(1169,6382978816356022435886),(1170,3691421732),(1171,136905774579798),(1172,57180443779151),(1173,139104395952316),(1174,1139543210366345404),(1175,16980287540),(1176,3320765255823988736044),(1177,77078245457959033134047404),(1178,16711876823),(1179,968374537145360519),(1180,16711876791),(1181,12617670708),(1182,117107988676660),(1183,9408699765737355640884),(1184,1139548159443738676),(1185,990910129816936500),(1186,1148522370866495638),(1187,1085480223628599465),(1188,10773137257317372592132),(1189,14905478154053365456928),(1190,105007722922016),(1191,139102718173331),(1192,121510666346702),(1193,14832804046),(1194,15089679859869974413318),(1195,105015844151461),(1196,1139543211641512124),(1197,139104395829436),(1198,972894631259349139),(1199,139100503089204),(1200,174278633439308),(1201,140200551833772),(1202,596758735649583728032458915895),(1203,2089209),(1204,1319596477093814276),(1205,436900846270685201),(1206,10805780576),(1207,3542202751401538994252),(1208,1013427024415604872),(1209,4058752118410801831991),(1210,2361467000100808409132),(1211,139104396099792),(1212,7969961822626344386713),(1213,1139534415481462938),(1214,9408663729242681434164),(1215,139103053660364),(1216,5704810547),(1217,17114800344),(1218,139104999972916),(1219,139654017376430),(1220,69822679760943),(1221,136904231075936),(1222,554003234286133321),(1223,118207768879236),(1224,968374536339898420),(1225,100615582834820),(1226,1085473624411127944),(1227,139101174366361),(1228,119861063303365),(1229,972894631259349140),(1230,9408947495604309033055),(1231,117108257235078),(1232,64987179116064012466552977),(1233,508942496181854240),(1234,15167946861),(1235,6493974569610265034885),(1236,562979093835259945),(1237,69827377725500),(1238,1135039062661013700),(1239,15168315597),(1240,571992890495336480),(1241,1139529467276443853),(1242,571992890495352870),(1243,16980295765),(1244,84122639843460),(1245,10268876934),(1246,972865490711019653),(1247,124259109773476),(1248,117112150016204),(1249,1139542655241158743),(1250,139096341798996),(1251,1017930077441392789),(1252,4685909891719199383577),(1253,4685909891719199383593),(1254,1148557009711120606),(1255,900803498021822473),(1256,139102583201876),(1257,314474551308673998739841744921),(1258,4686036002406316826706),(1259,3320792278522472734724),(1260,1135039062660972740),(1261,139100905914420),(1262,6752183940748373983326),(1263,100616321007668),(1264,572010484829143110),(1265,3136270784692700471302),(1266,34088551882790),(1267,16980353230),(1268,1121500773102043188),(1269,1148557009375469774),(1270,10000318516),(1271,68725987008597),(1272,3320765255824928448516),(1273,9076667379610174193814),(1274,139100502925364),(1275,436899746289295377),(1276,69827377856604),(1277,571992890495377446),(1278,6644473924),(1279,139104127500494),(1280,132504104657056),(1281,40134322102289),(1282,869299193499615293),(1283,68725651284021),(1284,508960090381426720),(1285,68010194893611054184792209),(1286,4612122903329531928601),(1287,140204578291884),(1288,562985691106377760),(1289,37783101264002721608179737),(1290,4169401049959085973512),(1291,4169401049959085973529),(1292,100061396803607),(1293,423386198426705945),(1294,30240126844950),(1295,139104395731121),(1296,4685909891719534927897),(1297,563017031214440493),(1298,508960090515644448),(1299,97311141625888),(1300,4169292949822187552793),(1301,4686036006802416959543),(1302,83015275585544),(1303,508960090515578897),(1304,4685909891720541642777),(1305,130300517498972),(1306,68723839262773),(1307,7315431461),(1308,53330676228104),(1309,391858252256043033),(1310,391859901523484697),(1311,116556353568855),(1312,10133700633),(1313,68727664648261),(1314,1062957276078612647),(1315,4132561606655657492524),(1316,4132561614353581309996),(1317,103366375276596),(1318,103364026220596),(1319,79169199546393),(1320,1013422626838839429),(1321,1112505669616173108),(1322,105562780213273),(1323,8254881845),(1324,4169432588350818664516),(1325,495453137776599078),(1326,68726725247061),(1327,132504305901620),(1328,10804731912),(1329,106115557081140),(1330,12685000756),(1331,68725651431484),(1332,563003285440069692),(1333,954875284611965093),(1334,46733808017444),(1335,97868145918004),(1336,16979533911),(1337,1623493642813708484612),(1338,105559626096665),(1339,8707709976289488437393),(1340,900799097895395409),(1341,1139548159443697837),(1342,68010120926460533521105029),(1343,69827377619015),(1344,69825297104947),(1345,553996086185402441),(1346,14351814601070975533060),(1347,122606351818844),(1348,328793011515498503),(1349,69827377635407),(1350,1013431976647590081),(1351,1148557009375387855),(1352,117651435364375),(1353,123709622493304),(1354,1139532216055480524),(1355,139103053717710),(1356,123709353566356),(1357,107763146588212),(1358,572017630178107433),(1359,14295277620),(1360,4464440867097980248089),(1361,391851654649405462),(1362,391851654179528729),(1363,108312969494662),(1364,7379593942578301763729),(1365,68725651243061),(1366,959377229937647669),(1367,596752993251985636876719521845),(1368,1013430876733325513),(1369,139100905013300),(1370,9224480046622218576019),(1371,68723436609589),(1372,136905708183705),(1373,4868332964281059952614886513688712),(1374,936832844864536709),(1375,680113367083835445),(1376,1135039063399170237),(1378,999917329071923353),(1379,563017031214342189),(1380,4649007398023202455628),(1381,79171347292193),(1382,436884902009708561),(1383,1080917243191697440),(1384,508960090515800137),(1385,9335047914476721348704),(1386,97866468073524),(1387,1013431975908450337),(1388,68725651234869),(1389,140202699579488),(1390,1139543211641438261),(1391,972895731307806868),(1392,3837251556495415623705),(1393,60480119529542),(1394,495453139454443542),(1395,572019279982362641),(1396,1148524020469334161),(1397,1148524018590162996),(1398,16711950551),(1399,139100100599860),(1400,4169432575156477435921),(1401,69827176570974),(1402,106115691372716),(1403,117657945956485),(1404,6752080345311486861385),(1405,123708011692206),(1406,972895730301067411),(1407,118209782145156),(1408,9408965512753745420478),(1409,9408965501208202059959),(1410,16980385966),(1411,12953559214),(1412,123708011577518),(1413,1107994922022486151),(1414,4685972943763988234284),(1415,572017632795410470),(1416,495453138313469993),(1417,972869339471618183),(1418,7969795168547397214260),(1419,140204578554060),(1420,106115154444448),(1421,67627347935302),(1422,8302007727800557576352),(1423,9408979012007151345824),(1424,69827377872990),(1425,9408924968811622949024),(1426,8892344072205848141984),(1427,1013430327178879136),(1428,74355948493304304097362073),(1429,968384431541919880),(1430,132504305901737),(1431,1107986125593821207),(1432,972865490711134341),(1433,139099228020788),(1434,4169432575156343218193),(1435,572019282062852134),(1436,1139543209829392544),(1437,161082346160172),(1438,57179302780975),(1439,132504910110896),(1440,140203706245335),(1441,1148541614467752086),(1442,103363288014900),(1443,124255820685381),(1444,139105000104124),(1445,1139516819335446580),(1446,968391031027605556),(1447,69827377897566),(1448,124807187562548),(1449,124805576818740),(1450,563017027993190445),(1451,9335065929974206136480),(1452,508963937396793361),(1453,1148553161017614551),(1454,9408708772936543371316),(1455,1085473625350602804),(1456,47834259333142),(1457,495453139454468134),(1458,76775866208404961529856052),(1459,1085497267669508272),(1460,9076879079581133758642),(1461,1148557005482770607),(1462,1107986125392363572),(1463,9408852906269715611798),(1464,38387896246718663949074440),(1465,100615380787239),(1466,572023680713719856),(1467,1139534415481471191),(1468,1080943079768596521),(1469,508942495712141344),(1470,1148518521837371444),(1471,15053106167432971141196),(1472,3394583758416938008601),(1473,1139533865389334624),(1474,4685981949313774182441),(1475,1148557005885464628),(1476,9408947495607329104049),(1477,9408852906269715587232),(1478,6494006103054195196039),(1479,8855337954475728314409),(1480,1121500773101920308),(1481,8855337958878606925848),(1482,123709488275508),(1483,9408970003157085569184),(1484,9408947483511224983752),(1485,232759931426677612220204130308),(1486,1148553160883159219),(1487,1080969473349263401),(1488,69827377872958),(1489,16711950537),(1490,9408947495606255337644),(1491,309519165997544756919897989124),(1492,1080973869852729385),(1493,117661503119494),(1494,138004548583588),(1495,292764215503224854),(1496,2039991),(1497,508960088569397265),(1498,824242854582960260),(1499,824251650474549300),(1500,1148522370865455127),(1501,9408924968811891458255),(1502,999917878962077875),(1503,1148524019664150688),(1504,1139528367697477686),(1505,4462657519994195737160312458649670),(1506,131400163344446),(1507,4169401060404647960601),(1508,103366039478324),(1509,3136320334185749331972),(1510,4169432588350818648072),(1511,46733808074805),(1512,2140020493476518051844),(1513,7896071221203576725568),(1514,106115355779217),(1515,1787959290313760772),(1516,869298092913451057),(1517,69825498669118),(1518,1837530776884428881),(1519,123315119582654135588864081),(1520,257510570782376071020819980296),(1521,77078245480412153440157718),(1522,508942496047636512),(1523,4575283472122610548780),(1524,59929558425677),(1525,572025878461538351),(1526,34088551653395),(1527,4575283464424686731308),(1528,53332421550148),(1529,572010485097603104),(1530,1148557008100319422),(1531,1148540514956067020),(1532,572019281593294921),(1533,16107118697),(1534,468428242014363689),(1535,9408812373322977894601),(1536,69822679752751),(1537,562985691710398512),(1538,7674750854956036792453),(1539,7969898751338826875013),(1540,572024227046481959),(1541,508960090381459488),(1542,572019282331631696),(1543,12953329680),(1544,563003285440167968),(1545,2361457992901419450412),(1546,175375997321260),(1547,4648867771589467684908),(1548,4648867771589669011500),(1549,37479061866044756433608726),(1550,9408965508355497582782),(1551,69827176046639),(1552,69825296998447),(1553,2292184663456304618860934349520912),(1554,33852284393686771224117264),(1555,33853465129440271045066768),(1556,2576143337577404545406726624821264),(1557,58337164770965571198763100),(1558,9076798001594171465878),(1559,76471974546469242857127960),(1560,9408924967160811806772),(1561,468412848314703913),(1562,2271852728392916064217720206721040),(1563,279807093712953672398535082028),(1564,140204444491977),(1565,68725651152941),(1566,68725651284027),(1567,57181181501447),(1568,22542136057861),(1569,2292135137996567806704209902288928),(1570,3837305613436785328133),(1571,105007051849766),(1572,69825095983177),(1573,109962438058089),(1574,69825297080375),(1575,69825297129531),(1576,990910129817288852),(1577,103908211408928),(1578,6752080350259759005783),(1579,3837283095438648746009),(1580,572024229395554336),(1581,572025876515348512),(1582,40134926139417),(1583,247720521641435143),(1584,968378385771446324),(1585,122604070346814),(1586,990910129817288756),(1587,131954818097257),(1588,972895727079120967),(1589,972895723387936791),(1590,572024229395554366),(1591,69826370846779),(1592,1148557009375043636),(1593,1842020079102066713),(1594,68725181653069),(1595,2576175538527343797788370534998086),(1596,68725651497020),(1597,1819489987478298665),(1598,571992890025566240),(1599,4648863265240792809516),(1600,9408947493957323702462),(1601,1139533859148005463),(1602,7969961829224622252167),(1603,9408979020803646873652),(1604,9408839394920943370390),(1605,314465183056012789434441646124),(1606,1139540462862188716),(1607,9408947495606255362220),(1608,328793012119568409),(1609,562985691240636452),(1610,116004651442244),(1611,999917878961684551),(1612,549710667369640007403244544041),(1613,8892312547007516934280),(1614,139104395690171),(1615,1824027674583752780),(1616,1783495277937418316),(1617,1008854149649326105),(1618,563003286044188704),(1619,132504104681649),(1620,137999716352052),(1621,9076798001593969074199),(1622,9297978721614351212598),(1623,117110941712436),(1624,981902929958609095),(1625,140202699579596),(1626,8892303531561723240583),(1627,212949263467218826628199448582),(1628,4989987806310481871583679715098759),(1629,468404601037856804),(1630,1148553161017639131),(1631,9408979020253891322062),(1632,4990007617582904262690735348285575),(1633,8191327264457543311495),(1634,8117490733720645304465),(1635,1148557009375371469),(1636,117109935161396),(1637,3837359659931050475552),(1638,468428243692281929),(1639,549493036985049138),(1640,468428243826499616),(1641,98531513050716736928202824),(1642,4132561611055247695909),(1643,1643855650264489988),(1644,37783064370525570580521001),(1645,35737819299887),(1646,468428241007689735),(1647,143617669132005410184198504452),(1648,57181181976655),(1649,7674638256168252850309),(1650,51839470476738916504685416950760845239868972393072837232205021188),(1651,1148538315999994054),(1652,5172623582532897679568862473322534),(1653,563017030878896181),(1654,131405062922374),(1655,9076798001594171441305),(1656,16711868569),(1657,16711852233),(1658,436900845800652817),(1659,436900845800595473),(1660,3557064723),(1661,9408911458012673679558),(1662,68725986992210),(1663,77077323008161509956657305),(1664,122609909424262),(1665,65289410570967669760229522),(1666,968384431541919796),(1667,51133398310982),(1668,1135017065582633065),(1669,7969961814378463568020),(1670,508966138500735024),(1671,869299193969377430),(1672,441397847553171506),(1673,1148557009174143191),(1674,1013428127953748101),(1675,8191327264458147291289),(1676,140204444491929),(1677,4685756755037546512428),(1678,7933059328379182063750),(1679,62128984285257),(1680,69826572435518),(1681,1148524020469432480),(1682,9408307899786773061657),(1683,468396903651024903),(1684,563003285440143392),(1685,16577495204),(1686,40136536694801),(1687,990912328840544404),(1688,140204713058492),(1689,9076694401206528942132),(1690,55313042283380487353983049),(1691,132506319167540),(1692,553978492522766369),(1693,720660063086321797),(1694,117109934825524),(1695,9076770979996407218326),(1696,1013430876733251732),(1697,47830903496723),(1698,140204712829121),(1699,77075957800455975623360564),(1700,1842020078028251140),(1701,161084493905996),(1702,120960709206217),(1703,16711868617),(1704,689133216293068936),(1705,1148539963052540076),(1706,11946467380),(1707,68010268689594547875405984),(1708,97318054715526),(1709,1139543211977121980),(1710,563001636575420442),(1711,563003285842878496),(1712,4612194978516762697760),(1713,563000535318634528),(1714,4132561604457372418052),(1715,8892344075504382976160),(1716,6376087637),(1717,139104261497021),(1718,972894631594934405),(1719,65289927318511755197464628),(1720,53330676228118),(1721,8892344075504718635209),(1722,990910679573143685),(1723,139102986403949),(1724,7969961814378463568007),(1725,1148541613930717359),(1726,1148550411231813822),(1727,309518863138878033458666840108),(1728,74357239914028594649202823),(1729,495453138514796551),(1730,6174711827),(1731,1148557007630491841),(1732,2140029502325107499012),(1733,12483657775),(1734,129756667912356),(1735,468412847844827158),(1736,9076770979996205965462),(1737,139102986543292),(1738,972894631594926228),(1739,436884902143926289),(1740,77078097798420454123044934),(1741,572025878461554743),(1742,16711950489),(1743,1013431976714698945),(1744,1013428677710028948),(1745,9076798002144061571207),(1746,8302007728900203028615),(1747,139104396001444),(1748,436889297707253777),(1749,544974041510125590),(1750,4686035998007800373303),(1751,1139529467276443801),(1752,4685909891718528049174),(1753,66498963782546636447826065),(1754,140204712624221),(1755,1130525566757953671),(1756,132506319429833),(1757,38386973868998526354579500),(1758,138554573168781),(1759,69827377897534),(1760,69826370822199),(1761,1085497266528592041),(1762,4990022472863264961743147158880390),(1763,9408852908468806017232),(1764,123709756711113),(1765,77078245480487479987011759),(1766,972894630990479507),(1767,7969714099905612644361),(1768,571992890830938160),(1769,9408852908469007302810),(1770,7933059328923166031904),(1771,17531453764975202066907140),(1772,123709353918617),(1773,900819989153259574),(1774,1085491219684565152),(1775,4685864843627626668057),(1776,9076798003793396162695),(1777,4169459613797343305769),(1778,8892267504963391987848),(1779,139104395993140),(1780,140204713058356),(1781,1148557009374076981),(1782,1148550410023805104),(1783,6936696432327499325573),(1784,508942496047505425),(1785,65289927291497307480203399),(1786,1148550410090963120),(1787,609133602681357536394523246726),(1788,468412297619251205),(1789,9076622340864584368191),(1790,1148538315999994006),(1791,572010484828921881),(1794,4612122914325856264217),(1795,21442154643463),(1796,563017031214661709),(1797,91816201044038),(1798,1148524020133838998),(1799,97926828689898649003040838),(1801,21103786617748996451198218853327372320),(1802,959367336950964276),(1803,544996032749428777),(1804,139653010940109),(1805,572019281391706153),(1806,12012978229),(1807,4169459613796068098093),(1808,1139548160517439581),(1809,1143967637505196105),(1810,572025878663061566),(1811,37783101318059662709833774),(1812,563003286044188752),(1813,9187469457737461080260),(1814,1013422626436186257),(1815,4685909891720541560857),(1816,508942495712092196),(1817,269899643983874461590041829422),(1818,38386715538020300621275180),(1820,88859885105833825941127174),(1821,37783433377475084505653318),(1822,4169401061505099178009),(1823,83569393803297),(1824,110016271317448633482649637),(1825,123709689569481),(1826,2576175541549953472209375438929973),(1827,563009333156831302),(1828,5030592243528567605032049909596305),(1829,132504910110884),(1830,8302034750497363517593),(1831,1764713253186938012756388855562244),(1832,563000534983090213),(1833,16108085391),(1834,563000534513369133),(1835,414377900197355526),(1836,1148550411030290604),(1837,15838257189),(1838,1148524020133937302),(1839,9408852905718818726041),(1840,4169401060405856100425),(1841,53329065615377),(1842,549710667369932775469790429236),(1843,29140413915141),(1844,118211795820692),(1845,76473781971626089083576337),(1846,69827377741871),(1847,140195182403647),(1848,9261373532570748764310),(1849,631423777755100336306609701014),(1850,139101173841992),(1851,572025879736885335),(1852,572025879535558743),(1853,4685909891718528180249),(1854,9076798001593970114583),(1855,990909030104375444),(1856,140204444393673),(1857,423386197419933721),(1858,1148541614467260563),(1859,309514329667076999896604573728),(1860,436896996973273113),(1861,508960089911697440),(1862,139104999874748),(1863,9408979023553701093565),(1864,1013430876934627488),(1865,7969817682696907849860),(1866,4685909894469454929945),(1867,563003285574426692),(1868,4686036006805034360880),(1869,9372080965826292457557),(1870,1139543211977056432),(1871,131952670613609),(1872,1139534415213011092),(1873,139104395829441),(1874,1013428677710069913),(1875,1148555360644874430),(1876,15053106176229332672544),(1877,563012080190726176),(1878,8855396532612066312278),(1879,1837521980522930254),(1880,631424986976148915960292032700),(1881,7969817686545534091396),(1882,38388006958735794878496812),(1883,139101979844796),(1884,40134926082070),(1885,391853303446970393),(1886,47833654960147),(1887,2109610787862814789968349610188870),(1888,33539064520742),(1889,57178296033327),(1890,495453140192780361),(1891,47832447000584),(1892,1139516819939524660),(1893,6644531285),(1894,563003284903239712),(1895,3320805788221507256324),(1896,68726725025845),(1897,4649011904371877331020),(1898,1148538315932745878),(1899,47832447107091),(1900,563017029335531597),(1901,1148557009375428781),(1902,88255421988844984502124548),(1903,1747425245675167748),(1904,309518863286488021993932832784),(1905,8301994206003068993669),(1906,139652338819167),(1907,7637821338010592051336),(1908,37478951158557066876256294),(1909,309519165997522238921828179974),(1910,9408852905719624155286),(1911,1085491220154261664),(1912,508963937866604583),(1913,1139534415213011140),(1914,40135865606151),(1915,307043285955930541509908742220),(1916,563017029805154349),(1917,999917878961578119),(1918,4685981958661032509487),(1919,8265006115322755514385),(1920,38386900045993434027507756),(1921,4027015221),(1922,123709689569425),(1923,1022438075987951764),(1924,53332622811168),(1925,4612194960923569856553),(1926,7969957320676856627334),(1927,40878264097695863098152565068404097049),(1928,4575211414528975290444),(1929,8892344072205713907872),(1930,1144037465621504206),(1931,468428242215550983),(1932,64684910555972235048960032),(1933,77077323021672859131453593),(1934,4169459613798484222000),(1935,515043812096705396166329892889),(1936,572017632325853246),(1937,14905261978522136944672),(1938,3837359664329499680836),(1939,869299194305052817),(1940,60480119267366),(1942,495453137306722326),(1943,69822679785519),(1944,999917878961954963),(1945,1139543211977023664),(1946,59927746158624),(1947,105007051874326),(1948,8302025743298779947161),(1949,67103352950413652806238343),(1950,3542193746401240399948),(1951,114912388505734),(1952,4686036006805437251688),(1953,1783478785128718412),(1954,47834460659734),(1955,100615582687284),(1956,9408965508355497320620),(1957,27203967239142594794635270),(1958,391847256133115929),(1959,9371909829592087273534),(1960,9076766458802244731033),(1961,1085491218744737965),(1962,572010484829167689),(1964,34088551882793),(1965,8707818078075520057476),(1966,29017540449518823783596048),(1967,819724955532304406),(1968,544965794703155208),(1969,572025328839942191),(1970,7969952794534355206277),(1971,846764701010518156),(1972,119989724897865631441428550),(1973,549493036447866899),(1974,720660063086248069),(1975,51682885427219),(1976,7969961814378463568008),(1977,139104999915726),(1978,8191322753158113050769),(1979,1013431976244936864),(1980,46733271146501),(1981,572025878663061551),(1982,1139534415213011077),(1983,508963939074564137),(1984,4685941416916590977065),(1985,1842007985816510510),(1986,959370085729984564),(1987,563003285440045109),(1988,436884902143983641),(1989,4685941407570742140969),(1990,309503447969474753250602401796),(1991,68726725238869),(1992,1004372540053184550),(1993,34088551784470),(1994,3837251556495415607321),(1995,113263121064103),(1996,4169464109700120789036),(1997,69827377856572),(1998,1148557007093506231),(1999,572025879736623159),(2000,314474552378625695109095997484),(2001,972894630453649558),(2002,14160724053),(2003,103364361871412),(2004,1787969187931750425),(2005,124257968168997),(2006,38385424153325907137044505),(2007,959370086669557812),(2008,37783101264013718066831385),(2009,68723436593188),(2010,34088820334630),(2011,69827176439887),(2012,4648863265240792793127),(2013,831929559901807477600748306448),(2014,140204712886465),(2015,1787959291387576345),(2016,69826370871355),(2017,31434395815932269334568977),(2018,3837283095438514528281),(2019,8302034749398523125920),(2020,3837206520499544596488),(2021,309518863249585521697912897580),(2022,508942496182009897),(2023,68726725271643),(2024,14942425702990713929806),(2025,68726724976693),(2026,2535603291982183741980529763196974),(2027,38083524775852071021019158),(2028,27203708975711765798461486),(2029,2576175538829759688598221079699511),(2030,563012080190865453),(2031,391835709717291015),(2032,4169459613797343174701),(2033,508967238012370989),(2034,9335160510514854535318),(2035,138544975421525),(2036,15100813376),(2037,6510272597),(2038,4612235519711716900941),(2039,100063947268149),(2040,887266307572621385),(2041,1819524072808636460),(2042,572019282062917694),(2043,4132561602807366795308),(2044,9076667379610442629270),(2045,1459212464192790532),(2046,9076811514592278274198),(2047,67627347935270),(2048,4685981958661233893414),(2049,47832447131667),(2050,77077913330979720786182196),(2051,3837346153530214768681),(2053,57180443566087),(2054,57181181829167),(2055,7969952790685863182469),(2056,468428242215575559),(2057,9076694401208206639236),(2058,4169432579004164341805),(2059,10773146266165894774788),(2060,47831507476487),(2061,508963938873499696),(2062,9408695262138332397718),(2063,9408852908468805566609),(2064,4612194982365254754352),(2065,441403896880578610),(2066,436896997912944672),(2067,572025877991931983),(2068,100067437764742),(2069,9408978992213727191092),(2071,68725584339004),(2072,7969930299079092658311),(2073,15101305038),(2074,37782363340203724858834988),(2075,88859885087828774354337832),(2076,68724107780149),(2077,314474250848327227831791239244),(2078,9334872225705963733044),(2079,572024230267854903),(2080,342312608973602825),(2081,631423777828887307653108580524),(2082,563009333223759925),(2083,562985691106353184),(2084,68726725025851),(2085,1148518521434718260),(2086,14905541204447678767136),(2087,436899746759057433),(2088,4648867771589668995111),(2089,120411020501140),(2090,20937105661722705870220209271324483606),(2091,499938595462111254),(2092,27203967257159742351622150),(2093,4169450606598088564753),(2094,508960090381033489),(2095,83568722632727),(2096,9408924959465169879213),(2097,9187437903399185727636),(2098,14362312789),(2099,562985691710447648),(2100,123315045791160495952724012),(2101,1085480223628599469),(2102,936859236565573641),(2103,990910679572701236),(2104,3557171245),(2105,7969952822022145548340),(2106,4169401057655868694553),(2107,122106193817057960648998944),(2108,8264961068879980273717),(2109,7674777889197714972805),(2110,35737685041193),(2111,1783487578738401321),(2112,12064742643487639978060),(2113,4021858611570007154696),(2114,140200685994137),(2115,2039934),(2116,1639378441399410732),(2117,69825297096763),(2118,1139534963693428788),(2119,869299193499730080),(2120,65287897906426778783727761),(2121,1139532215182164040),(2122,139104395755684),(2123,3136315827283694764036),(2124,15101304956),(2125,30240126869509),(2126,563000536124137532),(2127,2287643987311497232388),(2128,68726725247027),(2129,47834460512281),(2130,1842034374364053553),(2131,1148557009375445188),(2132,140204444410057),(2133,11073413173),(2134,38388006873149258003284014),(2135,756688308402987032),(2136,139104395952321),(2137,9408979025751449460929),(2138,37782068178787746623897644),(2139,153824911800108382728458775752732230066194),(2140,30240126869526),(2141,3837350652731594301481),(2142,4464472393944773500953),(2143,7890166854986534314239635883655241),(2144,123616723807704897261240361),(2145,445895399463862294),(2146,4169450606598088564777),(2147,9408839333888450289705),(2148,139103322218702),(2149,1819489987679658030),(2150,15053011587992103034956),(2151,309519165997400627436425879556),(2152,138546988810332),(2153,9408979020254092648654),(2154,869299194304921649),(2155,563000534983155748),(2156,1085473625820594321),(2157,38387896246746154290192452),(2158,10805780496),(2159,725163660230271068),(2160,140204712927447),(2161,69826572410967),(2162,4169459613798484017169),(2163,103366375317556),(2164,77078356160951921304854741),(2165,37783101322570959925256240),(2166,51132995616845),(2167,572010485164662857),(2168,9408924967162288283820),(2169,10773191302162571132932),(2170,118209782268051),(2171,139104395952292),(2172,129756533653668),(2173,123709555384453),(2174,132506252427473),(2175,436889300391763993),(2176,4575080794195117850661),(2177,4575080795294830805029),(2178,10773344431147172823044),(2179,3837359658831538847752),(2180,222854899623056136559195734025),(2181,16711360584),(2182,16711360608),(2183,3579096243397382823961),(2184,140204712763580),(2185,72845455346594921403482248),(2186,1139531664957341856),(2187,14295408774),(2188,38388006895683750760710169),(2189,3837359656632179826705),(2190,57179302666287),(2191,51682885574707),(2192,391843407708102681),(2193,139101174472756),(2194,819702964494344217),(2195,314474552378742799696000426028),(2196,25692699257127271980384260),(2197,66526292647977),(2198,66528037494869),(2199,1315081331319046148),(2200,963840147635159137),(2201,292768064733552672),(2202,1085497266528706735),(2203,9408979023553633960110),(2204,97926828689894800309157892),(2205,571992890495377449),(2206,8301958167859664371848),(2207,1139543211104600252),(2208,900782054391398432),(2209,35736879570961),(2210,3837283095438648614929),(2211,124807321936022),(2212,4169401049959085973511),(2213,572019282331172905),(2214,4169459609948582707241),(2215,14905478154053499658272),(2216,8117549265121832960133),(2217,122608030015634),(2218,3837251556495415623687),(2219,53332421566486),(2220,132506252222647),(2221,16979746868),(2222,16711950549),(2223,131404123218092),(2224,572019281593294870),(2225,314470925711986937148620578848),(2226,106115624206369),(2227,27204041026120539168776201),(2229,7047507509406495703176),(2230,1139534415078695105),(2231,468412848515964960),(2232,35737685041184),(2233,4612194960922965811241),(2234,30240126607365),(2235,119860794851527),(2236,4464621033075992297545),(2237,436884902144081945),(2238,136903493492919),(2239,9224371956932157210771),(2240,1148557009375305911),(2241,2535578531971291479010751478612009),(2242,7674732831760427630725),(2243,562985691509088288),(2244,247727118711201797),(2245,571987392802971689),(2246,968374536339767428),(2247,563017030140936269),(2248,117655865196629),(2249,68725584355413),(2250,1139508573870653492),(2251,9335178530960543686844),(2252,105565935550637),(2253,572010484829044787),(2254,139104396009660),(2255,9076662876008936013876),(2256,1139528367697231896),(2257,16980295892),(2258,9408708775686329204896),(2259,7674768869354546274446),(2260,16711852185),(2261,9408947465916823994534),(2262,131954817966121),(2263,14905541203348301398060),(2264,309518862880592093428566048812),(2265,9335137974922383663249),(2266,571992889958408224),(2267,2515298598550982951010975776882732),(2268,11275280489),(2269,1751935993403334700),(2270,2576175538829759720132764454305838),(2271,100067236438153),(2272,3136297815087563980804),(2273,495453140192845903),(2274,117106310848599),(2275,143617669132005410184198545412),(2276,138001394286764),(2277,436884902009765913),(2278,2040023),(2279,9408924968811555643564),(2280,123709286195287),(2281,9371959417022582866041),(2282,123709421158521),(2283,123708011634800),(2284,104465886683271),(2285,74357239914028594380767382),(2286,1085491220154261697),(2287,2535603291679989189576067904028716),(2288,257512384281785959056710885394),(2289,117110941868084),(2290,59927410679853),(2291,69827377405997),(2292,1139533865390080096),(2293,279807093712967188693767290924),(2294,1842040971433844782),(2295,37783101264014815430705177),(2296,4686022496006152257583),(2297,138542827626549),(2298,391859901187940405),(2299,309512213788597724866498904108),(2300,77078097811947202098561177),(2301,1013431976446247065),(2302,307038449625372706996845379616),(2303,38387933104204405648506956),(2304,1139528367697559616),(2305,314474553079813667132507897902),(2306,9335065929974407610528),(2307,9408812373322709434566),(2308,1121506265894813760),(2309,14646994047942407692292),(2310,106113677205529),(2311,1013431976446263449),(2312,123709555384467),(2313,83017289097269),(2314,72542264440274665255387161),(2315,9408852906269715538080),(2316,6571810230749138825169523169632326),(2317,508960090381541455),(2318,9408924975409095434433),(2319,5172623588277066647075771267391580),(2320,40133852315653),(2321,314465787703457599178593173580),(2322,40047557410410626946114397745225777286),(2323,14295408692),(2324,118761551667353),(2325,563003286044237856),(2326,8389091381),(2327,1139531666635210940),(2328,4686017992402766503973),(2329,77077323008161510090875033),(2330,38388006891177951707627582),(2331,4686036001855554265096),(2332,1787959290313637892),(2333,544997682218082321),(2334,32988905971753),(2335,9408947495054083317906),(2336,60480119529510),(2337,102815344263220),(2338,100615582834740),(2339,8117540287063193198726),(2340,1148550411231912081),(2341,1148536116775346377),(2342,135800693096500),(2343,2576175538527085489315496675680300),(2344,257517523212801133245089644548),(2345,7933005263191407755399),(2346,13429792697192867651637),(2347,110016861820450413839032364),(2348,2576168106353119658521862110281760),(2349,129755526799412),(2350,172884214058004657791356654391719614857274),(2351,139100167544884),(2352,61026586763311),(2353,36574175367821401210085417),(2354,21103948817592915276193415527628349464),(2355,68726724984883),(2356,4169432568008511135750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613440 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25944788dff0fe1 0x249492d49658896 0xe9c4b285e5031a 0x259485585e49587) (w 0x41b42fb4dff874e 0x180c700c1b703c2 0x6dc2bb4e039052 0x202c2bbc0fb0c06)) (q (w 0x15449138f069c23 0x38444038dad077e 0x37fc70180e50b26 0x17942eb818d1586) (w 0x23c41d389650bba 0x112c1fc82b70a0e 0xfe41d38e00877f 0x28ea4b2d1b91016))) (q (q (w 0x19e433d80fb2186 0x15547608fd89587 0x1b2c36681df0aba 0x201c0db88a1108a) (w 0x183c56187f3215e 0x19cc33c85d70bba 0x112c1d389650cf6 0x19ba4b2c0e511e2)) (q (w 0xffc02a81e304aa 0x2ff42fa83b50c6a 0x1fce3f990af036e 0x428451d85b71e3d) (w 0x3ec74182db0cfa 0x2b0c0db880a9587 0x175c3f9881f0c1e 0x25940c689bf0bca)))) (q (q (q (w 0x112c1fc88f1074e 0x117454a47f381ca 0x331c85388ef0cce 0x320222ec3a70c3e) (w 0x1fcc40b49658d06 0x70a3f9c2b70a0e 0x205a54ac18d1926 0x1fc2640c2b70a0e)) (q (w 0xa540f84a919522 0x4846b8881100aa 0x1fc440f8ac3035a 0xfe42f2860f1522) (w 0x112c3f98c8101ca 0xe9c47882b70a0e 0x20444ce84f483e3 0x70c341881f152a))) (q (q (w 0x112c47881f10fe2 0x1fcc1d38b2d077e 0x20820f8cc8101ca 0x2aba0f8c1f1077e) (w 0x42ac0e143bf8982 0x7c60f887f3137e 0x44c2260c8f10fe1 0x27e4307866b0c6a)) (q (w 0x141c410881f052a 0x1fce22583f9056e 0x37b44cec5730829 0xa542a887f3128e) (w 0x1fcc30f8dc28fe7 0x261c1ff47f387f2 0x19c433381eb04fe 0x2154556884683d7))))) (q (q (q (q (w 0x261e52282e2928f 0x261c335864712a1 0x7ac4a389630ae6 0x17742f286830d22) (w 0xe9c59681f107f2 0x207a0f5c7f30b0e 0x1544335c6af0d96 0x2ad4490899c92a3)) (q (w 0x7c44a389510bb2 0x7ac30786210342 0xe9c1fc85870fe6 0x222474a88649243) (w 0x248434f882113f2 0x15440f88507128e 0x112c2c384c1056e 0x24860f5860f0fe6))) (q (q (w 0x3d242c58a550b7d 0x105433286470122 0x199634485510ae6 0x19947728a750b7d) (w 0x211a332c5510a0e 0x26fc3328855208a 0x7ac30786211242 0x2cb426087f30b0e)) (q (w 0x112c1fc82b7074e 0x1bd20f5c55103e2 0x258c2b984150c8e 0x15444fc88210d12) (w 0x183c311880f103e 0x392c84a89bf0bca 0x13060f883a71a56 0x1164333860f21a1)))) (q (q (q (w 0xe9c0d5802107fe 0x20842a881eb07f2 0xb92332c9530982 0x115c37e868d15ee) (w 0x1a7c2b9841508b2 0xffc5d5866512c6 0xe9c0d580090042 0xadc47883f90a0e)) (q (w 0x19c20f5c1eb0982 0x7ac31182198432 0x203c2c384c107f2 0x18d42b441eb83e2) (w 0x15444fc860f0cce 0x205a260c821103e 0x141c260856981ca 0x130615b844b07f2))) (q (q (w 0x135c2a8866b0d29 0x130422e81eb056e 0x207a26bc60f07f2 0x1764166830d0da2) (w 0xfe422e84d909ae 0xadc2a881eb0982 0x162c4b2445d8c1e 0x105471f86470b7e)) (q (w 0x154440885850ae6 0x297c4b1845d0bba 0x194c19988f1074e 0x130422581eb07b2) (w 0x203a0f5c1f1101e 0x191c4b241f183e2 0x8642f2445d9a02 0x8661fc83a70c46)))))) (q (q (q (q (q (w 0xffa260c0511971 0x71403f8253009a 0x81c0d5864904fe 0x130434882b3137e) (w 0x258c34f83f9074e 0x6aa026c1f10432 0x8644b1869f11fa 0x141c026811903e2)) (q (w 0xf5a129c8f1056e 0x451c4df445d88ba 0x23c4026811904a6 0x8644b182b70a0e) (w 0x11741ff404d83e2 0x24015801f137e 0xadc28383a7009a 0x7c410c896307f2))) (q (q (w 0x8668cd82be809b 0x94e4df802b11a5 0x2224556899510b9 0x1fc1ff83b50432) (w 0x188c0d582530392 0x63401588210c3e 0xfe41d389bf0bba 0x141c02681f10896)) (q (w 0xd147a741ab856e 0x222406c800f0982 0x1a4434181f107f2 0x112c41083df0056) (w 0x63415b8507009a 0x6ac2ec81eb074e 0xd1407891468057 0xac2c986ed11a2)))) (q (q (q (w 0x6ac0f882bf0cee 0x112c0268821031a 0x2bd47a788668057 0x13044694219868a) (w 0x3ac40f88f90432 0xac84a85e50c46 0x1340d586830d22 0xfe415b8507074e)) (q (w 0x4302015c1f10896 0x157418d840d1d6a 0x27e47cd86030aaa 0x278444488291fa6) (w 0x340422c8f491042 0x2401083ff076a 0x183c30f86230876 0x12cc4e083bf0342))) (q (q (w 0x26fc2ee8db90d16 0xe9c0158f071cfe 0x112c1fc82b70a0e 0x62a004c1f103d6) (w 0xf341ff80790146 0x1e8426189c1001e 0x3c1c73f8d2f1b72 0x7ac1fc851911e2)) (q (w 0x194c19983a714be 0xadc0f8800907b2 0x2074004c009244e 0x3a015c2b70a3e) (w 0x44d44ed404d81b6 0x36606c8dcc8147 0x1320c5caff18c1 0x2c6a026ce6911c2))))) (q (q (q (q (w 0x6ae36886cf0caa 0x18e41e18ae309dd 0x352c0ca41eb8b22 0x260048c4a83e3) (w 0x3a9210cd07706fd 0x68c1654253897e 0x11ec4b541a38676 0x83c62d9258856f)) (q (w 0x1d541c1855d0aaa 0xc5c4d58ceb02da 0x163c915420f8d62 0x327c5f58bda877f) (w 0x1efc3e38a490e16 0x854364861b21de 0xfe672185ca87bf 0xfea1ffc6970449))) (q (q (w 0x84c32f444b9c86 0xaee18a826b0576 0xdf201fc03f0e91 0x9ae135865f042a) (w 0x27e48c782ef07bd 0x1ac445485270ab6 0x24c481a8c7887bf 0x130681c8bce88bb)) (q (w 0x130e7cd861308b9 0x135e04c80e902c9 0x245a26cc4791c51 0x10fc83444ef8416) (w 0x199623c91788bb3 0x345a333c4690cb9 0x634536466b8a22 0x1a462ee85df072a)))) (q (q (q (w 0x1d603a810f0261 0x3ffa34acb4709a9 0x1bd631b91f11de2 0x1fce1cb846f07cd) (w 0x45da414d13306fd 0x1a2c27c85cb092a 0x31dc1e08e56892b 0x234e30085950ab6)) (q (w 0x1d3c339878d19a5 0x2872470cc6f0dd6 0x8b47ff48f9807a 0x3f8480d48fd983e) (w 0x2bfc2264921887e 0x6a40d291cf12c6 0x25460198e56928f 0x140a4b5c6431741))) (q (q (w 0x261e35084c70226 0x352a4cacd55001d 0x6c0ca84b7072e 0x267638484d109aa) (w 0xbc416e81bb1825 0xec46a41bb81ee 0x10645c042f193ca 0x143449a49bf89aa)) (q (w 0x256c6e5832c926b 0x384a24bc4970c4a 0x35ac36e495b8c6e 0x27062c08d13123e) (w 0x14342d3814b07f1 0x2916306915487f3 0x27124acc57d12b1 0x201252fc817136e))))))) (q (q (q (q (q (q (w 0x171427c4935926a 0x1b5c36e86810d16 0x12b628684ac8b8b 0x18ac2568181104d) (w 0xc3445a91229523 0xf2c41385c5152b 0x1b722e2ca910a1a 0x1714256857d152a)) (q (w 0x12b68b691a31522 0x15f62bc81811d21 0x15f428285691526 0x1fc41838a5e8afb) (w 0x468457688048b8b 0x468a2e2c5c50afa 0x17162be85c5060e 0x2052413caed1039))) (q (q (w 0x1a2c73e457d8afa 0x1a436c81210d02 0x113c15e87d9061a 0x42642d285d10922) (w 0x26dc2e282a10d8a 0x280c3ec457d8afa 0x17142be81670312 0x232a2bec4ad1026)) (q (w 0x3a8c2be84150ada 0x15f62be87768adb 0x61c4db883b1695 0x20722e2c57d060e) (w 0x448c40b80e50d52 0x3a354c8150afa 0x141475b906f1b02 0x1a2c3548ef31efa)))) (q (q (q (w 0x20542bc89410d02 0x12522bcc57d2246 0x48ba24ac6810b4a 0x12542be86a9a246) (w 0x12565bb857d1282 0x1fec4018b590fad 0x12562c084948db3 0x15f476485c90645)) (q (w 0x18d42314323892a 0x250435e86a8892b 0x1f6a2e4c57d0b02 0x124422786d91cfa) (w 0x12b42e281810ba2 0x16044a0868b0d02 0xc8c405860d0afa 0x24ac2e485a5104e))) (q (q (w 0x113e2be91230b02 0x11942488b8f0cc5 0x206c0c085a50ba2 0x187c3158415105e) (w 0x1b7435e860f089e 0xc8c40585811282 0x15f489184ad15da 0xc8c4db85788647)) (q (w 0x113e1de90c68647 0x12b61a98c0913c9 0x15e6620870d2099 0x1f4a041c0831015) (w 0x292c5e4819915fe 0xb8a2bec2ad2056 0x1696156869f127e 0x36fa2e2d16b05c5))))) (q (q (q (q (w 0x16643ca8a231fe6 0x1ac462a8fed0b2e 0xd3c78045c98c6e 0x36fc5a78fed1f82) (w 0x18ae3588a230c6e 0x1aa63cc8c271ed1 0x2a2c3208599088d 0x1b6600f8ade888f)) (q (w 0x3c0a3bbd0e71015 0x154490f47db8622 0x49a45e88f16905f 0x19ec15182a50322) (w 0x20ee30282bd0582 0x2972465ca0f0f6d 0x3cc54249418ab6 0xd4c0f391ae936f))) (q (q (w 0x2a16656884a94bb 0x2a2e44081d71115 0x213c42580c11099 0x2a4e28891fa9523) (w 0x202a54acd270af1 0x1afc42641c38386 0x11f482d4aad8646 0x2ad65e2866c955f)) (q (w 0x8648f68c1f18f9 0x11dc1df8795081a 0x3e8a10cc6b102de 0x7dc40543bf821e) (w 0x1f463e8880a83ef 0x62a561c3310599 0x3b648d8436586ca 0x10c421583fc95c7)))) (q (q (q (w 0x10ae0c682c487fb 0xb2258dc2af0589 0x2d1e0698b2d8562 0x1fa2561c9191585) (w 0x11e442847e994f2 0x60c09881111092 0xc3447d4a798fd2 0xe34157895691f7)) (q (w 0x5e456188b70726 0x2b0e48384fe916f 0x1bf2185c2af0615 0x3a5c37d4b4b99da) (w 0x2e0634682c696ef 0x20725c7c8f11025 0x30440e4baba3a2 0x2fae3048018978b))) (q (q (w 0x3a7a45bc331116d 0x1e0c5ae40098012 0x226c41580188f07 0x1ee03d880a96bb) (w 0x388a5cbcb971d4d 0x44344b3910b096a 0x302467888169813 0x15fc24d8f389813)) (q (w 0x31865fc88129897 0x302660491a91029 0x2a6263cc8f11091 0x7cc4054a9981c2) (w 0x204c67a87d883e7 0x320649e82ca98fb 0x1c52649c2ef18dd 0x47c09280f301ee)))))) (q (q (q (q (q (w 0xd241318758995b 0x46d47c1837f0706 0x33d614782289973 0x1b82680c5112465) (w 0x18446064d2f9ec6 0x276c0e285c4981b 0xab45db8bc9003e 0x71453245c5833a)) (q (w 0x48d26a5c2ad05c6 0x26ac6b5c5570abe 0x2064410881f0182 0x26404080b29b03) (w 0x4340848249001e 0x2df46a58b2905c6 0xab419d8a6512c6 0x1f6415682c70d3e))) (q (q (w 0x59c0b78e3f1232 0x2ca624e91a68103 0x1f040b0854d0df9 0x1274819864f082a) (w 0x2e3405a82910922 0xa4602580450136 0x12442538cbd0829 0x2e3689e80bb0f82)) (q (w 0x804122854d1e91 0x3b40ae88cd0f82 0x15ec00680b1093a 0x2c5c7a440b1a44e) (w 0x15c414d824508c6 0x2d404d809d0f82 0x1a7c2bd8b8d0162 0x26c7b385468163)))) (q (q (q (w 0x2eda076c2030676 0x1a7c8cf446381c6 0x118c007810901a6 0x118e3f8897d06e6) (w 0x14a42a3cbab102d 0x14c5898e5f0a3a 0x1a7c5b6904b039a 0x1d463a888148a9b)) (q (w 0x59c40c92450a99 0x118e23187f10102 0x168c2d48b290829 0xdb4124824b0df2) (w 0x59c17381cd1ab2 0x118c1568a4f0d3e 0x23364ab8a4a8a9b 0x105424880a50172))) (q (q (w 0x26c19d856f0afe 0x5242b88cbc92fb 0x26c4be816122a6 0x1a7c4b1836b0676) (w 0x2c0440b497d801a 0x20541488019141e 0x20740588a650c06 0x144022804b0396)) (q (w 0x15344be82eb13d2 0xdcc156880b149e 0x12e231869f02ce 0x72417480d7001d) (w 0x22941738b7d127e 0x206434f82ad0096 0x1742025c46302da 0x374c20a85a90922))))) (q (q (q (q (w 0x46406580cd1c5a 0x1d42065caf7001e 0x1240218b910162 0x1a7c15680cb00a2) (w 0x259c40e40b1902e 0x233405940cd8c06 0x258c1b5833b0136 0x32c05880490086)) (q (w 0x2052058c80b019a 0x32e2a8857b11b2 0x489c66481c50b49 0x259c40e80c1102a) (w 0xab440b80cb0162 0xca491f40b186e6 0x169c26b857102ba 0x178a065c09901d2))) (q (q (w 0x461405a89650042 0x258c2d380a70c9a 0x94414d8ce28043 0x283c0ad86fd1a8e) (w 0x35f4319802114ca 0x32c2b790331e0a 0x3b4528882512c6 0x45400780e90132)) (q (w 0x293c05885a70226 0x5b402588190d3e 0xdcc0b384630236 0x12e71f88188043) (w 0x1f9c3f580c10fc9 0x144428e85468163 0x24640b38265026a 0xab458a800e8197)))) (q (q (q (w 0x32c0868109025a 0x491409840cb82ce 0x32e48c81670196 0xaaa066cacb1031) (w 0x32c40c40ed8d36 0x38941bc81e48233 0x23440b880b0012 0x34d43f3412d80aa)) (q (w 0x4c40b7812d0fc6 0x1484285895f103e 0x6344108167026a 0x246401092451c2a) (w 0x2464076881d0232 0x2d9208cc021248a 0x3340768e490d42 0x840b389190232))) (q (q (w 0x32e92280cb06e6 0x4543508b6d0751 0xcfc525800f2346 0x42648ad89f5125e) (w 0x40d47d240ed903e 0x162c22486430a06 0x22a45d08b5505da 0x22945b6834506e2)) (q (w 0xdcc15681151616 0x1c4a08cc8210d62 0x229c00780d7098e 0x30440b8991039a) (w 0x3c0748dee825b 0xdc4182812d0226 0x205c527816706e6 0x16cc6c0830d0182)))))))) (q (q (q (q (q (q (q (w 0x1fc407683450d8a 0x2ca096c0210196 0x44c0078099168a 0x4b45b6824d0482) (w 0x59c1a28d81061a 0x4643628a4f0b66 0x1fc407680c1102e 0x2652096c0210196)) (q (w 0x46409688a50226 0x3b415680c1102e 0x489440d41198042 0x8fc6a080090b92) (w 0xb8c6a5804f0492 0x20840768a4f02ce 0xab41638cc90af6 0x841b9922716ca))) (q (q (w 0x46440a8b95102e 0x488a004c0cb0fe2 0xd14454812d8b2e 0x26ac7cd84230012) (w 0x2e541638817061a 0xab408c8815244e 0x8441080ed0b66 0x111c6838f3c8013)) (q (w 0x26ac7cd83bd0846 0x146418688130233 0x15ec91384df1236 0x1a8440b80c1102a) (w 0x208407680090d0a 0x32c02585b30042 0x32e5d8881c8013 0x10242cd40098012)))) (q (q (q (w 0x72e6b4859a82bb 0x24dc2e2915b001d 0x6b41a28b3683cb 0x208457f8991114a) (w 0x906350857d0b8a 0x2f241a28aff1149 0x2f94137830d1f12 0xab42fd82411016)) (q (w 0x206406586a10012 0x32a076c81f01da 0x207c076881714e2 0xbb48da83208197) (w 0xdc4410837f1052 0x22945b68de9068a 0x241b9811f01e2 0x29c440588170d42))) (q (q (w 0x32c40d8bb1103a 0xac40940cb903e 0x90625984c881db 0x205c35081e50195) (w 0x207c5d8881d14e2 0xfd448740cb855a 0x1a7c4b188eb190e 0x936250897683cb)) (q (w 0x94642680e51781 0x3ae2132c46107d5 0x347c4ce8e57187e 0x1c243bc8ecb0422) (w 0x30fc09042918c0e 0xe5c3cc8e5708c2 0x13546b48d1f0972 0xa6e3038ecb09a2))))) (q (q (q (q (w 0x406c224825f236d 0x5348b18ac9061e 0x11e40b685c122e2 0x1fda173c6070032) (w 0xbc472b42e9a09e 0xdc62b2922a86d7 0x37ea1d4c55b09a9 0x22dc3f843f58d42)) (q (w 0x124628f851288c7 0x34ea16fc68705bd 0x1a745ad44d782ee 0x148648586fa8a27) (w 0x37ca2a3c5191639 0x1a745cc454d8a2a 0x169624f8de48afb 0x33fa2e2c50d242d))) (q (q (w 0xda414145c98a22 0x178e65286fa8507 0x42ca140c17d0501 0xab4419464d8d76) (w 0x1d4626388228e27 0x47e23f2c5ff1efd 0xeac64d47eb8d3a 0x209645b8e649047)) (q (w 0x1bea382c5ff0e09 0x1a742f44833a326 0x229e30290068bd3 0x23f2466c17f203d) (w 0x18fc90148fd8462 0x2e005802c9217 0x1d52016c55b1dc1 0x5dc84847558d62)))) (q (q (q (w 0x28e36980a2921f 0x393a223c3c3088d 0x17ec62a46d38322 0x196630886589237) (w 0x2e021ccc6010731 0x24de3468a6f2392 0x202a143c2871015 0xa2c40542898512)) (q (w 0x6660cc880a8517 0x202a13dc27b1015 0xa5440542938526 0xa5e14b880a852b) (w 0x202a13fc27f1015 0x234405427d84fa 0x246048880a811b 0x202a049c0931015))) (q (q (w 0x1dc4054087810e 0x1fe03f880a80ef 0x202a0cec19d1015 0x71c40541c5838a) (w 0x66e0cd880a838f 0x202a0d0c1a11015 0x724405408b8116 0x7be0f7880a8393)) (q (w 0x202a0f6c1ed1015 0x7440e641f583ea 0x2560e88094839b 0x85a04bc1d1012d) (w 0xa9c93241d18032 0xc6c8418f9a842f 0x17860e185e09017 0x100249fc29503e9)))))) (q (q (q (q (q (w 0x403437549778126 0x23c442d497d8c86 0x724007499590b2 0x5e457a908e93d3) (w 0x1a7c5ce82e293eb 0x2bde14a908494a3 0x3eba580c47b07d5 0xf5430a4b0b855a)) (q (w 0x32425f869d0b4e 0xa541c843d58a0a 0x2ca68f38974963b 0x3a1a1e3cc1f078d) (w 0x2d6e2e1843f0aca 0x2d960908013057d 0x2e06145819b03d9 0x44a25c6c0872319))) (q (q (w 0x107c1ce4b918cfa 0x1a847a84b9989a6 0x2eae15290f2973b 0x43ca5dbc73f0e06) (w 0x26dc60d4b3b9676 0x1a3407481a298ab 0x68e6c2870c81d3 0x16542da91f11261)) (q (w 0x81a643c6b10aba 0x65264dc28b04fe 0x1c2c081873d0006 0x432c18783150e1e) (w 0xb640e082bd057e 0x41120e0c2a105ae 0x7244bc4cbd8ab6 0x4dc4bcc9bb079e)))) (q (q (q (w 0x332604985150222 0x338e31083ad0bc9 0x126c31082950ce1 0x34ee04b824299ff) (w 0x2e2333c6390ccd 0x2872020c0bd0082 0x19e407d8a3b0bde 0x7e00f80968bdf)) (q (w 0x3b8a04bc0d50269 0x42404b40d5810e 0x4ec0118992812f 0x61c6ec80e11f46) (w 0x18dc40d4d418a3a 0x3943fe4d479742 0x1ec0074d4b900e 0x35404b8d599d66))) (q (q (w 0x3560728868812f 0x17e46a380f116e5 0x207c40983bd15ca 0x17ec31b865314e2) (w 0x207c0e8880e96e7 0x2dcc2fd863714e2 0x2dce916874e83a3 0x342c5988d791371)) (q (w 0xb82685c11102f2 0x16726a3c1c9022a 0x1a8425f8d3f1b22 0x360635f87f68b3b) (w 0x370e01c803d0241 0x35d26e6c3670721 0x15cc0a24d7592a6 0x5169258d7519ce))))) (q (q (q (q (w 0x43d44a2836d0399 0x24c03e800f056a 0x339e08881370112 0x3796045807f001d) (w 0x30722cec1110b39 0x2ff431a867b188e 0x403a623c1b71622 0xec45a64def810e)) (q (w 0x49c3498ac29be7 0x3e9c16682c501c6 0x4340e48e0c9587 0x62e1b3818a821b) (w 0x37ee436802b1119 0x1aac1fd86831359 0x3c5426f43fb874e 0x7d41598c9a9bff))) (q (q (w 0x31a47fa41f5973a 0x3e4464c4b9d9a42 0x2b560718ad498d3 0x3e5a700cf651d65) (w 0x674166445788ae 0x161c6a64e0381c6 0x34fe0238d3e9a9b 0x34fa011c0230db1)) (q (w 0x91c0e646d98086 0xad408990f505ca 0x4e403d899e9a7f 0x1ec4dd4e0d826a) (w 0x7ca708c1350272 0x81a709c1f72052 0x258c15982e1038a 0x106c7694e238fa6)))) (q (q (q (w 0xe644b98ba08837 0x70c4ef4e29877a 0x38b613d820693bf 0x249271bc2b51cb9) (w 0xc4c3694e498036 0x6c2369c925116a 0x42471b4e4b9c76 0x393e34f91aa9c6f)) (q (w 0x98c63d81631f69 0x39f62118a469ccb 0x39fe17182ff03dd 0x1ea24b5c34f12d5) (w 0x3af42304005800a 0x3a56015886c9d23 0x37ee2fd86011bf5 0x3a3a4cbc295132d))) (q (q (w 0x13c0e64e978d3a 0x329c1478e4f13e6 0xd9c1c58283052a 0x298c0e2871293e7) (w 0x10a46e54713865e 0x189488886d513b6 0x15d411244298d76 0x23ba112c69d0b56)) (q (w 0x3b522baca8f13ce 0x13ea1f8cdfd07e2 0x18961e98c890a6e 0x487236ac19906c5) (w 0x351a477c4150b56 0xe6c5394a6386ce 0x1fc0e4893e94e7 0x81c0cc81f6994f))))))) (q (q (q (q (q (q (w 0x19ba6e5c1c7008a 0xb12337c6471172 0x43c4346832f0332 0x1a7432385ad0de6) (w 0x19240e28a509173 0x3a7e0158d0894a3 0x236e285898f11b5 0x3cc2095c12b1c45)) (q (w 0x2e340078afd08ae 0x4be03d8087025e 0x1b5a22bc02b10e9 0x27fc46b46d7a246) (w 0x361c3268a970b56 0x235e0db8a5a8c9b 0x29aa4f5ca8f13d5 0x326c2ee8da71d3a))) (q (q (w 0x24ac46483030d12 0x9b47b043038c3e 0x34cc41249ff80d6 0x296e33c8c3e904b) (w 0x29ae19186bf1091 0x216c19186bf1095 0xc341ca8bce95fb 0x369a5c6c92b15ba)) (q (w 0x70c0518d33a33a 0x134452d8e568147 0x180452dc06d0242 0x188c14586709d3b) (w 0x3a96247920e9d47 0x37da753c1c30bc9 0x37de34e85a710a6 0x40cc21d8e9d1339)))) (q (q (q (w 0x3a762a887790636 0x1ee63dc8911001d 0x1054658864719f5 0x169c6b9857f0ade) (w 0x26643108ea699f7 0x144c2e484148c43 0x69c1d78bac9ae7 0x34046b941a78c5e)) (q (w 0x35ec49b86f2875f 0x37dc4298459127a 0x1a7425f85050c2a 0x1fac20a462f8b4e) (w 0x11c5c049379a02 0x169c5468ed51e7e 0x2f3c1868cf4951b 0x188c2f283950052))) (q (q (w 0x24da5c0c84b0336 0x2c5c37b45c98b92 0x24de34e85a71afa 0x3bb258bc48f20c1) (w 0xed431a80f1118e 0x6dc86388d705ba 0x60484748c78b4e 0x35ce6e581ee9a03)) (q (w 0x61c7898f1b0829 0x168c2e84d7b8a3a 0x18a433645a38ad6 0x4540288eec8cdb) (w 0x61c04b4dcb801e 0x399c5cd40978a3a 0x227e44f867d0976 0x1052389c7130eed))))) (q (q (q (q (w 0x312c20a4b9b884e 0x2c960c38b25164e 0x174c2e7856b1c85 0x151e2a387c10a32) (w 0x2c0c37c868d16d1 0x15ae34e85a706ce 0x169c878906b11dd 0x174e14a8ded16ce)) (q (w 0x2ca477c02b1035 0x23fc12a80bb085a 0x8a2059c6351ca6 0x10b60cd809b0512) (w 0x3a593c1c31665 0x312e03d8b69810e 0x87610e822303ed 0x276c111c1991495))) (q (q (w 0x1a740888b6d16fa 0x424069919e9497 0xab458a8d5896db 0x412c07189e8962b) (w 0x38e34f8b6d233e 0x1fc24f4c70d229d 0xb9a5bece3f023e 0x1e1c40d8a251ad2)) (q (w 0x21bc735807285cf 0xd45db871705ce 0x2df43f88125101a 0x205471f86bb0d8a) (w 0x3c42173c81118ce 0x4544c847178202 0xcf411141158392 0x105421d859e8447)))) (q (q (q (w 0x453c31885c30f4a 0x1b7c40d8479144a 0xd14101851309ce 0x204c34e8201226e) (w 0x26c22a8414867b 0x334318808d0512 0xcf4101820102ce 0x203c0888e231022)) (q (w 0xcf68d188190a26 0x206c23c8fe70b85 0x3e1c40f44559026 0x264640888150c63) (w 0x216a19ec819067a 0x2e1c3bb4b7d97a6 0x2c9e19e8b26976f 0xcf4407811101c5))) (q (q (w 0x212c00c884c97a7 0x156c78c88849ab3 0x2440c88150032 0x2f4c5be8d591d67) (w 0x319c19e8b27103e 0x205471f8454867b 0xcf440c82e71022 0xcf6852840c85cf)) (q (w 0x115608a89ed13bd 0x2df2593c80f05ce 0x2edc593881f1d66 0xb9e633880f05ce) (w 0x24845f7830f1169 0x14ec62186390cce 0x1e1c23c8a250b86 0x206c593c2a119b6)))))) (q (q (q (q (q (w 0x7025dbcc671026 0x22d41508cdb06ee 0x1b142738bb717a7 0xa8466d81c0976f) (w 0x205408d8bb69887 0x38fe1069014976f 0x26441738bb71021 0x2f4c59349919032)) (q (w 0x647c3888510d6 0x2c9e6338b7d0236 0x2abc4fb8e330705 0x1bc0b78273056e) (w 0x21dc0f58cdb08f2 0x46c593886910f6 0x20646338b7d0542 0x7b215bc2e71322))) (q (q (w 0xd1c62949918386 0x19743078bef0dba 0x154456484491242 0x28945bd85c30a76) (w 0x248623c80190f0e 0x183c2a8833f0db9 0xd141bc86630f6e 0x2abe23c86bb0d3a)) (q (w 0x456c03a8e03001d 0x59c3ec8919067e 0x319c36f8e6b1242 0x1d640d881f0d76) (w 0x70c593cca90de5 0x1f6448c808d0166 0x13642e1858b02ce 0x156c4fb869d08f2)))) (q (q (q (w 0x6440b80751036 0xadc40a881318ce 0x1d640c881105ce 0x1cf215bcbed13d1) (w 0x207a4f4d12f18aa 0x319c17386df1242 0x2ede40d80750096 0x17625e9cfb10fe1)) (q (w 0x329470287871ac6 0x2f4c401816d0f76 0xb9c03a8bb70ab6 0x108c5f745d99026) (w 0x1bf431a865d1fc6 0x162c1a283470696 0x199c0808ac88f77 0x1b6c27d860f076a))) (q (q (w 0x45ec08f830d01e2 0x1b7c273869d0f76 0x14ec2c5855108f2 0x2ede35d816d144a) (w 0x21dc1de81eb0e2d 0x289429d887f176e 0x1e244a5471782da 0x110c33386590d92)) (q (w 0x15746928ac92036 0x5b4512853b0e2e 0x21a43fe887b178e 0xb9c63386df0bb2) (w 0x204435180750a6e 0x36dc67684f880eb 0x1a7437b86f90d16 0x1d603a881885cf))))) (q (q (q (q (w 0x16ac3ea832b1a61 0x2a3c5258429082a 0x2340fb45d98d3a 0x19663ef81c3052e) (w 0x94438bc3411a61 0x2d6c2df47d58aea 0x207c4a5c3170ab6 0x2e1c0f247d58faa)) (q (w 0x79663885d904a2 0x156c4fb87770cb1 0x16fc5ad830d1026 0x1f540f2881f0ab6) (w 0x20432c41e580ea 0x46044bf8eda8103 0x2a3c40781111c46 0x18c40404659902e))) (q (q (w 0x640f2816f0cb2 0x1c5c6ed408180ea 0x4a40938b1483cb 0x1a7c4ef80e316da) (w 0x7947c38d0881c7 0x1d40408ddb01c6 0x1d42ba88168103 0x176440b41298032)) (q (w 0x1766094863083cb 0x135430783951d4d 0x207c2ad86599282 0x792094c1290bb2) (w 0x19620f2c1d71bd6 0x794684855b1f0e 0x20603a80810252 0x2a3c2be84290829)))) (q (q (q (w 0x45c48e341e58d3a 0x5b400487f68bb3 0xe542eb85e08cb3 0x3dca38bcccb19a2) (w 0x1f562be86bb151e 0x1f544bfc60110d5 0x1f567c38d090df6 0x1ddc73f81c514c9)) (q (w 0xb2a525c1c3055a 0x13f4349868f138e 0xc343ac8baf01e2 0x162c21f8b5b20d2) (w 0x16fc6948d630b86 0x376c025855b187a 0x1a740f28d091496 0x14dc3ea81c30ca6))) (q (q (w 0x75c4bf41e58d46 0x2c5634f8a4a92ff 0x42841d483e30905 0xe0412e822d05ae) (w 0x10fc83487590696 0x16fc6948d630b86 0x240c12ec55b187a 0x25fc6848b151bb6)) (q (w 0x14dc09487d503ca 0x1d432986a30102 0x20629e902280eb 0x9fc6b98b6903ed) (w 0x2d1c48c80df2486 0x1d440a41298386 0x3c464b8b0080eb 0x33dc6d480690b16))))))))) (q (q (q (q (q (q (q (q (w 0x1d603a881083cb 0xea64a08a3709a9 0x120e2ad83e38e12 0x4e203ac0751031) (w 0x207a29ec11102f6 0x30440b87d5a1c2 0x3dc4407490380ea 0x3a14625851102f6)) (q (w 0x30440b497f946a 0x240c03a897f146f 0x14f6288853c92ff 0x6547cc90bf0e79) (w 0x24942ab86c91c92 0x2dbc25984d109a6 0xc4c18d88ad0a22 0x1c2c39e901696b7))) (q (q (w 0x235400782330022 0x2d6c078810f143a 0x211c45a831b0626 0x21847428c4b0a7a) (w 0x1a8c481897f106a 0x174229ecc6700ea 0x434c689858108a6 0x1f5403a497f8b4e)) (q (w 0x2c42c088cc96b7 0x14cc3ff881f1a5a 0x1d406086a316b6 0x347c92b40b18a7a) (w 0x1cf43a287650f92 0x157c109867b032a 0x3b4436382bd0582 0xc5c8178f79140e)))) (q (q (q (w 0x347c0f840b18162 0xb0433b867b158e 0x22b47bc902f057a 0xd5e60a835683e3) (w 0x347c33386c91d95 0xf6c4fe85f48a67 0x47ac32e822d223a 0x155c36490351f32)) (q (w 0x7c418d8533133a 0x438443288ad245a 0x1a8c058883510c2 0x17a2058cc6700ea) (w 0x21ac43985b32126 0xf142f9453d8182 0x2e9c33d89e31f32 0xaf4160855f0426))) (q (q (w 0x8ac5038bcf1da2 0xc5c817886f1ef2 0x2c442c853d18ce 0x1aec4c240b180ea) (w 0x2c403a881f078b 0x3cec5b4813a8a7b 0x3a14288891902f6 0x17a603a80b10b4e)) (q (w 0x2ec04e80a50829 0x1dc2898f050082 0xf4c8bf8dc4814b 0x104c20886c1098a) (w 0x12742e844118d3a 0x454407449d882a 0x277c40746c793da 0x5fc05246c78d8e))))) (q (q (q (q (w 0x114c05a474593da 0x30740a78e530c9e 0x29941038a0f0616 0x1dc3a2828904fa) (w 0x1f644f685a702fe 0xfb41cd8006829f 0xb640a0811d0e56 0x412415382fd0cb6)) (q (w 0x1e5f6902f0d6a 0x3b0c3a983b904c9 0x1c19e814188d2 0x3f741bf837d17da) (w 0x40bc77a814f068a 0x319c6f888ad0d8e 0x99613e8206829f 0x70c92180a50512))) (q (q (w 0x5fc3ec40a58fb2 0x1174234866084fb 0xa26456902f1f32 0x366432f85f105b5) (w 0xa2451186130cee 0xb661a58347068a 0x416217ecdf10fb1 0x3dc07986750cce)) (q (w 0xa2416c8a230c26 0xa261a58347205e 0x10ec81984110939 0x1a742d38289067a) (w 0xd1c45682cf205e 0x319c6f8827d05fa 0x37c413e814f014a 0x360a052c7f10d8e)))) (q (q (q (w 0x1e82480070cae 0x22b4003814108b9 0x97c5f6837f1fba 0x1fc436380a506fa) (w 0x133a003c81b18ce 0x197c33c83db0d92 0x18ec806916f0cc2 0xc641bb837518fe)) (q (w 0x1ddc40740a58622 0x3ea43a94141861a 0x4920a7c34b06ee 0x2dec144c75308c2) (w 0x395c7c791ea85fb 0xdec77a85331dd6 0xc440a78bed05fa 0x50663381410632))) (q (q (w 0x2fb41c08ec30511 0x1c0a0881a829f 0x2c403a85e90fe2 0x204403a8a370a7a) (w 0x1b72003c8151026 0x2c654786272192 0x1054103830512f5 0x2a3c4ac80b10c92)) (q (w 0x1302058c91f1a26 0x17820a0c903062e 0x1a3c24d8dc7085e 0x1fac7528df7082a) (w 0x169c0a080070a22 0x284114428980ea 0x66436084150c52 0x169c6be8ba50dee)))))) (q (q (q (q (q (w 0xc241b742fd8d3a 0x15bc5a08dd30c92 0xc1634e85a7098a 0x109c20a848f1be9) (w 0xcec17e43098386 0xcf60a086c68617 0xc22144c2890fe1 0xd14182837d04aa)) (q (w 0xc2634e85a7174a 0xc2414591990615 0xb3c03a8141000e 0x191c90f4309867a) (w 0x15c4185c4150aa2 0x293c77784a7052e 0xd14182814f02ce 0x53e167869d0b4e))) (q (q (w 0x53c5d2828b05f9 0x185a0a7c69d0b4e 0x10542478647105e 0xc64188814e8517) (w 0x1c1448309061a 0x2d6c19e814100ea 0x30440b874b1026 0x1d22003c81500ea)) (q (w 0x29545014075846e 0x50674e85710fc2 0x348a003c0071021 0xce40bc814f850e) (w 0x6b40f74237a10a 0x207c11b80068513 0x3c6258f6c846f 0x298c71b82978222)))) (q (q (q (w 0x232a17ec80f02f2 0xe2412a828704f6 0xd14299836a8613 0x11e445a830d0612) (w 0x206440d869d0ab6 0xbf463388b702f2 0x8de00382371026 0x1aec7ce83391d61)) (q (w 0xbf634e881f06ce 0x3dca184c69d0e25 0x15f440f86bb1b0e 0x1a8c11b8537000e) (w 0x156c14d84d8867b 0x2064409881b06df 0x8de19e82370fe2 0x8da19ec575103d))) (q (q (w 0x2c1a1c4c00715ee 0xd9c4f983db94a2 0x303c50044278fee 0x1804213880f03ca) (w 0x10ec5cd41e58d3a 0x3954492899d031a 0x156c2be82950542 0x1a8c29b833d03ca)) (q (w 0x79600382370712 0xa5445c81c31735 0x1a8c29b81e50afa 0x204c00382370712) (w 0x360440341e59032 0xd7448f881e846f 0x119432e43898dbe 0x155c3648d9f1f32))))) (q (q (q (q (w 0xc6c299899d0aa2 0x48b442888ad03e2 0xe242d3869d053a 0x53c1c941f198ce) (w 0x7c40a7c1810662 0x22d415089e883e3 0xc8c40f4389924a 0x1b0c1438e2c884f)) (q (w 0x267222ec6f7071e 0x206c0de8533206a 0x483422e834513ca 0x22d4186831b0626) (w 0x7c4213814f0fe2 0xebc63385a70d3a 0x7c6409800703ca 0x24da058ce970161))) (q (q (w 0x43c45c0836719fe 0x1c0f281f10b4e 0x6b4546828a893b 0xd1446a89e501e2) (w 0x201c0c091dd1a02 0x43c410082950d3a 0xa2e2e480b10b4e 0x337c00886231eb5)) (q (w 0x2fb44f281bd23ba 0x48b4906845d068a 0x2494186818d103e 0x1274150828b116a) (w 0x169c87882090d3a 0x1c0f281f10162 0x1e0a780068163 0x79400380b11025)))) (q (q (q (w 0x18d460e4007902a 0x39248ba8bcc8163 0x15743648c36829f 0x1a2c27c41e58aaa) (w 0xa2e0bc89bc83e3 0x647f5860110d9 0x475440a8007102e 0x290c8b34007800e)) (q (w 0x11e40f5883f07d6 0x125c20a445d877a 0x89635d8a8f044a 0x1c28a897919cd) (w 0x15d442a4497901e 0x211c42788a31f0e 0x10541fe86dc893b 0x37f448384fb0b5a))) (q (q (w 0x34406e815102a6 0x1702093c515024e 0x437477f847f0f76 0x49c09b80f111aa) (w 0x59c28a869d0d76 0x206c40f8b2b02ee 0x204459581671296 0x1c0498497024f)) (q (w 0x1a7411241539032 0xa8472a8d7e844b 0x18c4432855b07fb 0x89632983d9044a) (w 0x1a260c57510c9 0x20640a98497044a 0x54c1128bfa82a7 0x54e40c8007092e))))))) (q (q (q (q (q (q (w 0x45bc330843d13e1 0x453a112cc7f06ea 0x3e641128bb30e36 0x361415e84d30aa6) (w 0xd439182a50972 0x4948b88e8b101a 0x1fc440d822b023e 0x9cc87242258096)) (q (w 0xf6436f8224887b 0x54c003881109ce 0x189c72c42259032 0x279c20a86dd0b56) (w 0x125e8c08341151e 0x24ca299c7f7100e 0x16ac262854f028e 0x2a3c2a884151db6))) (q (q (w 0x207c6c291810d76 0x203401a8723101e 0x139c299811f024a 0x43ca0a3c04b1296) (w 0x3614269855912d2 0xd439182a50972 0x120c2604533901a 0x89440c81470907)) (q (w 0x125c40f414782a6 0x89624e8bfb1f0e 0x2064112848303d1 0xa848794147828e) (w 0x462408f89b70e7a 0x89640887f102da 0x2062241c8e9023d 0x51e0a98147044a)))) (q (q (q (w 0x6520a9c58107f1 0x157c109839d0f46 0x3b447bc82c1179e 0xf6440f8317140e) (w 0x2044003814702a6 0x291c7684147902a 0x9dc23b8153a45a 0xdfc1178b730eba)) (q (w 0x5b482391cb044b 0x3e1c37d43f9862e 0x46442fd888d110a 0xc5c698881e88ef) (w 0x10844f8449d861a 0x20cc5bb8cbd1142 0x3de440b86fb096a 0x11dc40c849d07b2))) (q (q (w 0x51c51b8147000e 0x18b421641479022 0x51e0a38814885b 0x48b415e872918fd) (w 0x7cc11f89da88ef 0x24c0e181f71586 0x127634e8d050a2a 0x91c1258cb31839)) (q (w 0x7b421c842d040e 0x7b604886bb0386 0xb8c5e481c513b5 0x88c3e9896315fe) (w 0x203c111c69d055a 0x1f7a123c81f028e 0x2a142e1847f02ee 0x13060b386c5109e))))) (q (q (q (q (w 0x130408a88dd19cd 0x26fa260c5151a0a 0x304429ecca5087e 0x213c542854f82da) (w 0x130422a86c50fee 0x91e0a38007048e 0x88e44b822310a1 0x51c1118de9103d)) (q (w 0x6740074223848e 0x91e087810b1c26 0x13061238919026d 0x14f22e4c0930a2a) (w 0x17243fb82e902da 0x292c362884f150a 0x1a740a380070446 0x127440f42239022))) (q (q (w 0x7b2174c147000e 0x7b619f842d04ca 0x134c20a85ad0481 0xf3c07880151daa) (w 0x27b4092811f195a 0x70c21c81ed2486 0xf643ec804b0fe2 0x1c35d8e6b0d3a)) (q (w 0x207c111814705d2 0x437c68241ed9032 0x35a449842418ab6 0x16fc75585c3087e) (w 0x156c61e8b7b1d16 0x7b440c82410096 0x7b61118147000e 0x90640f8de91035)))) (q (q (q (w 0x7dc0b3830d144d 0x24c28a8d051586 0x10fc6b48a4884cb 0x16fc2e18d631282) (w 0x91c09c81671a52 0x156c16780930a2a 0x14f470242478fe2 0x156c2a7824685d3)) (q (w 0x1c0f688190482 0x1fe20f6c223028e 0x7b440842238b92 0x209472f41eda322) (w 0x16cc4b68d048483 0x100c2b78d56848f 0x128c048890902fe 0x91c3f8442d8a1a))) (q (q (w 0x169c34e8240848f 0x122432789648483 0xb8c0e285a70f42 0x1a171c2ad0d3a) (w 0x91e0a381ed048e 0x1ddc17182ff03ed 0x3cc4007819d0116 0x14342d38855022a)) (q (w 0x1b248f5408b8ca6 0x47dc33142e38aae 0x1352244cf8f1a1a 0x122224ec5e5072a) (w 0x1274307865f0c76 0xc64188827305c6 0x115421692150fbe 0x22c2d381c30ca6)))))) (q (q (q (q (q (w 0x1156307849c8117 0x9a418882e30912 0x2dec3ec8df104e6 0x207c0e1842d149e) (w 0x1c2d382470116 0x20440a381ed21c2 0x22c67d881a8117 0x18ca045c1ed000e)) (q (w 0x177c1d183f7043a 0x46420f6c1c30bc2 0x994003408b8116 0x22c0e181e90d3a) (w 0x17ec04541e9828e 0x22c0f48384848f 0x145407184c083d3 0x12c12e42658126))) (q (q (w 0x200452582698fee 0x91c34e808b04ca 0x1c0f48de9103e 0x38c11141e9828e) (w 0x51c00381e90ff2 0x12c12e881881c7 0x292c40f880f0236 0x91c5fd869d1bd2)) (q (w 0x38e07181470116 0x7a62ad8a6719f9 0x2fea071c0e31021 0x38c003808b19f6) (w 0x7cc0e38e1281c7 0x2212111c09301be 0x88c1c285fb2146 0x1c58a81c31146)))) (q (q (q (w 0x88e071808b028e 0x194c09482691001 0x213c4f7884c848f 0x9760b6825c84cb) (w 0x99412e90a31105 0x7da123c653048e 0x2c54123425d84fe 0x22c0a38de9103e)) (q (w 0x28dc408822301c6 0x2692045c81501c6 0x14c70940e38bae 0x263c708405383e6) (w 0x145404981790516 0x215454283e2828f 0x361c4f38fbc8447 0x144c7b942238446))) (q (q (w 0x1052123c6bb1b0e 0x29e3608a0f014e 0x207c2ad83a91249 0x20640458223048e) (w 0x361c289883084cb 0x17ec132919084d3 0x44b444142659036 0xb8e0c085c484e7)) (q (w 0x1c13280c1102e 0x393c6c542658116 0x17940d6803f0336 0x3e6430785f50be6) (w 0x19e425b8a430d96 0xc4c18d83950cea 0xb3c0f484d519fa 0xa4c79343a98ab6))))) (q (q (q (q (w 0x206c1d482fc87c7 0x17ec04582651032 0xc3470e42fd9036 0x3e7489b8eb116d6) (w 0x10b61b3869f0d76 0xbf429683cb0ad5 0xbf6132808b000e 0x9941d4842d103d)) (q (w 0xbf4045881b04e6 0xbf451b881b0bf6 0x9a6891826884cb 0xe8c4838bff240d) (w 0x17843d081ed0d26 0xcc45a8893b058a 0x2440fb41ed8386 0x9a40f640918526))) (q (q (w 0x7b60458265000e 0x170c1988db5103d 0x1f9c0b5847f1822 0x17ec45b80190ffe) (w 0x9cc13281c30122 0x1c045881b03da 0x24640a81ed146e 0x7b615e8bb9023d)) (q (w 0x6041c8827b15f5 0x48b418d8d8884cb 0x1792139c8b5124a 0x66c31181f707de) (w 0x10542d584c521e2 0x1a7414a8ded167e 0xd1490983f085fb 0x1b0487886f71d46)))) (q (q (q (w 0x37b459f84150b56 0x1fc21d1c69d052a 0x22c0488295210a 0x88e111884e8753) (w 0x7dc0f7807f039d 0x88a141c2950506 0x22c04880070746 0x3fac8518a908447)) (q (w 0x88e1d48223102e 0x2a9c10f812b12ed 0x329c0498e3703ee 0x4ae14a83670722) (w 0x162c2328ea3191d 0x4ac40085e31822 0xbf440b83d7103e 0x3a3c0038ca71bda))) (q (q (w 0xe440b3869f13e6 0x88c048829506ce 0xc340b381ed0116 0x1a7c1b389f30722) (w 0x22c04882950446 0x4ac2e98a368257 0x20540458091000e 0xe2c36a82828257)) (q (w 0xf643298333052a 0x22c048812b0662 0x120c3a94007800e 0x2468d1881e8117) (w 0x411c12f922d0eb1 0xc5c0b691cb1d52 0x3b347a18a248257 0xdb44718f4883db)))))))) (q (q (q (q (q (q (w 0x10d416f421f8402 0x88e1708945183a 0x395a141c1b91489 0x1c1431c8f831d5e) (w 0x9bc8a684790506 0x1aec37e83451f9a 0xb7e137914d0c6a 0x156431c907d17cd)) (q (w 0x162c2de82e18aa6 0x11e48a6866305be 0x180c34e86c504de 0x1c40c881b1026) (w 0xc34013803085bf 0x16243fa83a5013e 0x241c45889bb0706 0x330c5bc8cb10796))) (q (q (w 0x1c7ba8f3109f6 0x44428a8dfd0d76 0x9e0888f75019a 0x154c2358be723d5) (w 0x16fc2e08315061e 0x182413786c517ca 0x27c21c8aca813f 0x162c2d68415082e)) (q (w 0x203c0888dfd004e 0x9e16f8515000e 0x12e480d8d691079 0x3a2c02b8723013e) (w 0x12c6208125023e 0x182413781d70fe2 0x88e10f8222813f 0xf640038027013d)))) (q (q (q (w 0x9e40c881b05be 0x453433182e10f6d 0x205a04fc26f08f2 0x206431881d7004e) (w 0x3d641a2809e804f 0x182435d86c51026 0x2f5c3f8409f8d3a 0x64402a8753024e)) (q (w 0x38c47b08347031e 0xa8466d8f592172 0x1824137802706e6 0x1c013809f000e) (w 0x27e40c881b2346 0x39c437b41278c62 0x431c1a280f1076a 0xb7e34e8f592172))) (q (q (w 0x27c0938a351121 0x396c26a4027804e 0xf048a4409f857e 0x9e0138810824f) (w 0x9c0eb8247102d 0x3b541f980ba848f 0x269a170cdfd07e2 0x394c1708aff010a)) (q (w 0x1b043fa86fd17aa 0xb860be83670d3a 0x2d472988b30865 0xfcc79842fd86ce) (w 0x21403c800f130e 0x27424c82fc80f3 0x2160be82e1082a 0x2d4349809b1ff1))))) (q (q (q (q (w 0xd9c34e845f0992 0x1234209840f02fa 0x394c0538f4885c3 0x26460280b5051a) (w 0x103c24682e115fe 0x1e60be8079010a 0x162c40f84d91025 0x39743468222810b)) (q (w 0x1b7c1ae880f0222 0x204c1b787f0814f 0x91c04280a7103e 0x342c40740a7804e) (w 0x12dc85b40b58a2a 0x361430986110cf2 0x25049168cfd0e12 0x88e3048a8510aa))) (q (q (w 0x1fc473180790fb1 0x2e9a03cc007016a 0x16f40c884b708d6 0x25043848cfd09aa) (w 0x1e42c5881f0ab6 0x91c05383d90446 0x2fac40b8027000e 0xed46234027800e)) (q (w 0x1a7427e84fb0d16 0x33f40c8925080f3 0x18245f581b7124a 0x135430886fe814f) (w 0x25041488e6701ee 0x156c85c8d85014e 0x1c01382a1103e 0x9e40c881b048e)))) (q (q (q (w 0x92c0e640a78faa 0x14602886fd203a 0x14440883451e15 0x19ac088868b0d26) (w 0x169c34e880f1cbe 0xebc00380a7004e 0x183c4e04051804e 0x1a744e686350cbe)) (q (w 0x180c137881f0b4e 0x29e0138811000e 0xc5c8b984771e15 0x180c05388110dbe) (w 0x48ec3eb40a7800e 0x2d64e781210ff6 0x7360c48bd514f9 0x394c0e682e30169))) (q (q (w 0x113437c80f115fe 0x169c58183670d86 0x14405380270a26 0x2042028c80f000e) (w 0x2d640f80a7946a 0x9c2d382df00a1 0x1e2028c0070c06 0x14440d41cd81e2)) (q (w 0x14451b802680a3 0x1465c590d2804f 0x3312111cd770cbd 0xeec1f5424782ee) (w 0x3062125c46900b6 0x1ad4293428d9c7e 0x1d4a170c3130523 0xb8e6c2870715b2)))))) (q (q (q (q (q (w 0x205a17ec04b1449 0x25344a2433397d6 0xdb615680090222 0x2abc1098ee91f99) (w 0x11e44908705218a 0x1b7c4098e31036e 0x9bc1b6880f0c12 0xdbe013881f000e)) (q (w 0xe416d82a900e1 0x6dc03c8c4701e2 0x16ac21c84148073 0x3d8400980390b5a) (w 0x1aec30487d91c62 0xdbc28a83d904de 0x9bc1b6880f0236 0x1aec00386091cd6))) (q (q (w 0xe640c8027103e 0xb7479683450161 0xe44084071836e 0x203a01cc027116e) (w 0xc845bd87f10196 0x307431a865f042a 0x2f941c0834505de 0xe4304826f0096)) (q (w 0x2c635d8027000e 0xc342df85511b25 0x3434240436d97ca 0x12c1b6881886df) (w 0xe4058858b1966 0x335c5f84039800e 0x11ac10a8be70c3a 0x2c647f8f1d0cbe)))) (q (q (q (w 0x204201cc039103d 0x207c01c802704d2 0xb6c15490968073 0x28a40308057023a) (w 0x2b22134c1b71ec2 0x16fc2e1843f1ad2 0x156c27386df1a52 0x6dc3cd8cfc86db)) (q (w 0x24304880f0723 0x12221d1c36d0d3a 0x18ec00983a5a19e 0x9bc46b8e311ec2) (w 0xe21d4c6091fba 0xe8e00380270746 0x23c48c92530485 0x12c066809d0932))) (q (q (w 0xe8c2d68cb3010a 0x1b14013836d02ce 0x22dc40840858072 0x90e3048390811f) (w 0x203c1568d550315 0x214408802706db 0xe434e80070486 0x33f432a92408487)) (q (w 0x16f41b681b71282 0x162c408855b0c12 0x1c01380850486 0x2440740398072) (w 0x156c34a8940810b 0xc6418883a48487 0x9bc3048be516f6 0x3f3418883a886db))))) (q (q (q (q (w 0xdb61b68e308747 0x9a201cc0391031 0x1b240d1426984de 0xc6418881630912) (w 0x9bc5bd8be50702 0xe963048c4118be 0xe42888241101d 0x1a2c27443a9804e)) (q (w 0x169c6d58071076a 0xebe2d3807901e2 0xe8c1b6837705b1 0x204c408860904de) (w 0x22dc34e807901e2 0x207c00386090752 0x3cec007801100a2 0x169c28880271232))) (q (q (w 0x13a2008c0391d0a 0xc41da8dbd21f2 0x6dc1d581a91176 0x340c04480f10c12) (w 0x246479d800f0022 0xea474285a7000e 0x9c01c851100a2 0x271a008c03902f6)) (q (w 0x2945f2403196a2 0x203c00488130702 0x207c01386df04de 0x1c01c860912fe) (w 0x203c3c1881080a3 0xe42e2802700a2 0x1b0c5ea87d680a3 0xd1437b838f16b2)))) (q (q (q (w 0x169c34e87fb118e 0x1fc203cc0070c12 0x1b47b040a58022 0x1e6c13442d990e6) (w 0x9bc16c83a5036e 0x182402885a70d3a 0x29401c897f000e 0x2f6451442699022)) (q (w 0x1e440981b7118e 0x4401382690662 0xe4003860900a2 0x9a628683ae80f3) (w 0xe4304805100f2 0x27b45264051800e 0x5fc4e7812480f3 0x4402887f102ce))) (q (w 0x2192008c0070072 0x31fa16cc8550196 0xc4418c827d1f86 0x59c36f8be50702) (w 0x2e7c16c8fe90c12 0x144013817f078a 0x9e0038039014a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2213848004917117214724),(3,140201960611880),(4,100609676443681),(5,990911778010693765),(8,631421963517775642724429340757),(12,66527433515093),(14,66498889919009148279898245),(15,7379382258549992243241),(16,1148518514655920161),(17,972895731307323525),(18,66498447197157976790220944),(19,5172608725137618029169728140517430),(20,116561655931021),(21,16174981321),(22,37783064352511172675223568),(24,7822320310543424069684),(27,47832446869511),(28,631421963849830553447153147989),(31,21460573363691889757585447),(32,7674638256168252833927),(37,123155503390753),(38,968391031362994228),(40,631421963517775620734196785237),(41,896316392411824168),(55,257517825259743560169148317712),(56,631424986090592554347194032150),(58,33549831559837081724575750),(59,79723788034088),(60,12617564212),(61,84121834545192),(63,110510113611816),(64,53882311630898),(65,80274080735272),(66,35737752207393),(67,84121834528808),(69,17531453764976303055044633),(70,84122371432488),(71,10268180532),(72,14363033724),(73,110511187370024),(74,7379346223155702169641),(75,8301994206005082398760),(79,1062900095299002418),(81,76473450416678704054173736),(83,105561505325109),(88,168800160858406388187343378112873033498628),(89,39881687924100338730787830122947682384),(90,138551350452277),(96,123703179010133),(100,123709488275657),(101,824226905892225049),(102,123154966519841),(103,968374535534575763),(105,84122639949876),(106,9334953287748799856712),(107,10000425012),(108,118761551634579),(109,117107988783156),(111,95668518723636),(113,11006746723),(114,139102516093015),(115,117108257234996),(116,138000320208948),(118,16174981192),(119,117107988668468),(124,38085000673021548472754201),(127,391843407506776071),(128,468425493705203782),(134,9408708772935536533544),(138,968374534258720808),(140,38388006891176302305943612),(145,40878264097695863098152565067800059912),(147,508960089106096135),(148,132501419229224),(149,37783101264014817041489945),(150,38386936975519726260879436),(151,64987142326163054724718632),(160,328069590752336468306771319148750207098905),(162,9408825884671951413449),(163,968384433756512296),(165,1148557008301678808),(166,3173168776439746789401),(167,34155991763769905492959237),(169,37783064275938982014337068),(174,12913153249393488019533),(177,1819489987813892140),(185,69827377356839),(194,123705863905296),(197,9408807857626910064692),(204,95118829191208),(205,11611185192),(206,90718635196456),(207,85233956170207278378991634),(208,11074052136),(209,1824008432324231172),(210,11611185204),(211,138002468020357),(212,11074052148),(213,37783101295542764286033980),(216,237713202851774116047855476780),(221,158475065629483205501621837831),(224,212945334089298137266373591064),(225,11073388584),(226,100617059360808),(227,96218475716648),(228,100616522227752),(229,12913153249393488076878),(230,631416523388494323058456469527),(232,900789752583561303),(235,16979255381),(242,2535581006340987696144941712883756),(243,572025875844210733),(244,68725986992188),(245,508963939007782991),(246,119688268336826805729697824),(247,96768164659240),(248,9261373532570816012486),(249,91270472073256),(250,72845713555983104425918504),(251,96768030212136),(255,220455974060076),(263,4686035998006323879961),(267,21103948817592915165494936686861557784),(268,4686035998007196393489),(270,130303738839080),(271,9408965499556786987158),(273,76472675504756587238326320),(274,20771459304194934380989985029928321056),(275,8338811121961370976389),(277,4362559541),(282,30239925592079),(283,8301904111468586385432),(284,1013427027905683604),(288,77077323008161508479934516),(289,1017903684128612437),(291,8117490733720175542417),(293,4169432578455213776903),(294,1139543212849635529),(295,8302034751048126169233),(296,1139528365683712054),(297,1013428677844312217),(302,1085463728470687784),(306,123708011692072),(308,631417430045902504837272494121),(309,4169459613796336648237),(312,4169432557562143907857),(313,4611933745547038752772),(317,106114751782952),(319,132503030849576),(320,12953510033),(321,544975690307805191),(322,900767757921230873),(323,106114751766568),(324,96768029425703),(325,972883632652877957),(326,311995045891603033039141576750),(328,563003285440004155),(329,106114751537192),(330,132504104607784),(331,64986515033277358654144552),(333,36574175435395738733453337),(334,9408947495056700874935),(341,9372053975568166846516),(342,12282388532),(343,12550823988),(344,12013690932),(347,2292073236158125441925010654543876),(348,1148555358832697527),(349,34156213156219589218418733),(353,136902150586440),(354,103366039732276),(355,103366039601204),(356,97867541938228),(357,846774597487591476),(358,103365100077108),(360,4686017978110793146393),(361,563017029201076269),(367,77077212323132435109158953),(368,563003285439995957),(369,309512818251381413798393987076),(371,9408839395470833418430),(372,37782510945685360687185945),(376,34088551882759),(377,155037179813915),(379,571987392802922521),(381,571992890830880815),(382,67705454217577732002881601),(383,12819341489),(384,5111711973284187454607561032073269),(385,76473450434699699970179112),(386,631422266118196961304408219830),(387,1139534415212847257),(388,9408807857626909409320),(389,42374132435160894232717825152115933309),(400,4575067281746565644332),(401,139103321989175),(402,16711753814),(403,4649079440771954163756),(404,12685107252),(405,139100906020916),(406,16980091054),(407,106115557072948),(408,12953559092),(409,963836848294764585),(411,1013428677709996168),(413,12684992564),(414,140203907539068),(415,16980090932),(416,1148557009375174839),(417,4021678473083544305710),(427,38083524784860919811653676),(428,1432213955031851062),(430,106115690905654),(431,900825486711398464),(432,13429734148748377497644),(433,140200686117036),(434,968380035038740532),(437,27808430148949908912529461),(439,55829868002678163399809617816247992336),(440,563003285842657312),(450,1080947481573662744),(451,391853303916847126),(452,37479061839022058486571012),(456,4990022472860128591865517821059113),(460,314474553374961560216091942956),(479,7969961830873352577159),(483,314473646348316744244521140240),(490,631417430045956587618441511046),(493,77077913200375332263616552),(495,38388006963239394573197385),(497,869299194304798760),(506,7932924208294592167999),(508,37783064370514574189068313),(509,76171514195253017483747380),(510,37783064348007572443684917),(511,1148557009912316124),(517,1567320846489067599),(518,224306412503116),(520,5172564160807619388041376944029830),(525,38084705520616069168504910),(531,123708011151415),(532,9408979023553701191732),(533,103366038814757),(537,9408911456361728368806),(542,4169459613798484156433),(547,69827377684559),(549,68010121106633659432599604),(550,77077876437505318000713878),(551,77077211823223531830173737),(554,90167269097557),(555,1144046810798473288),(557,13423403151),(558,2535603291982036199559735286505497),(560,1787969185918369801),(561,12952436760),(566,436900846203306001),(571,311998672668985313533373095980),(577,1787959292192882713),(580,2535581007550171734135710301929516),(581,117659958190103),(584,1139547609486663704),(586,8191291231262276173935),(587,1148557009375387831),(590,129753378685013),(596,990910679573143686),(598,572024226576769071),(599,1080987069898621072),(600,391853304319385625),(609,2576175538828874190838386907365422),(619,84122707042437),(620,4612194978517903646793),(621,977398229745565748),(624,1130522268021588116),(625,74355948493304302285168775),(629,4686036001855420047430),(631,270246217769164845),(633,67625804152854),(634,2555893124389851323875048970166297),(635,119310435016855),(637,999917878962077846),(640,1013428127551529110),(644,16711868629),(649,140203840463063),(651,136903627563032),(656,572010484829167648),(659,563017030140862524),(663,9187487472685860585624),(664,1315084628981489668),(665,16118633946589588744202783229368000521),(671,1139516821348810801),(675,1148541614333436064),(676,628947897159993720095716720790),(678,7933032307332046069895),(689,1567320846489067604),(690,68725852823612),(692,139102583955577),(694,9335137992515239993397),(696,1085491220154384529),(698,140204713058519),(699,4686017978109585072153),(700,314456416978594864540265103366),(702,1148538315999994056),(718,65289927318518355086205081),(719,12913288357382778961998),(721,9408852907918848819360),(722,1085480223091335304),(727,3173213809135472132100),(739,74357239909522245437104278),(748,10801153981698877697611335928499068932),(749,990910679573217433),(753,436900846740611104),(755,544996034628599849),(759,445904195556909081),(773,4612194969170645196841),(778,9076811516241478590662),(779,9408924968811891384480),(780,4575296993365510701100),(784,72845824371577529225871400),(786,42374172957890139978940767218468831366),(789,4686036006805034426433),(791,77077323003656810482114612),(806,1148557007630540993),(812,5608247083309310836769),(818,4464621033075992436809),(819,508966138500735049),(821,8302034750498168823961),(822,8892402614602286104749),(823,9408924963863753515184),(840,129757539377205),(850,572014330972094511),(852,18611301549299293467516058235602255888),(863,139103321989303),(873,37782141844153106822406162),(875,1139548160517480500),(876,9076770979996406718599),(880,572024230469156911),(882,609134509375722241865087606921),(890,572019282062999599),(892,140203706269886),(893,8322211925),(896,213856219611140),(897,216055242866692),(898,62127776063529),(899,218254266122244),(900,50583239565348),(901,213858904293420),(902,222652312633348),(903,3318039),(904,224851335888900),(906,21762140573662811898560516),(907,31435650334155164422045728),(908,3252489),(910,3186967),(912,3252503),(913,3173083187703512612868),(914,51682885181459),(915,3350807),(918,3318043),(919,3350811),(924,3318049),(925,3350817),(927,3219749),(928,3252517),(933,13422764137),(934,3350823),(935,216057927548972),(936,8191322755910046507155),(937,217707194990636),(938,572025876515356719),(939,222105241501740),(940,224854020571180),(943,3285297),(945,3350833),(947,216060075294796),(948,12953329760),(949,8855337975369738035254),(951,4575080794195117850668),(953,3350845),(954,3187007),(955,103366374359080),(956,50583239622709),(958,3350847),(959,121508719140917),(962,3252549),(963,436895898267099168),(964,3318085),(967,3252551),(968,3318087),(970,222657145061452),(971,1139531664957341729),(972,217709342736460),(974,3318097),(975,3318109),(977,2662693),(978,3318111),(980,2213848004917117108228),(983,2213848004917117394950),(984,10773137257317104132100),(988,8892344071655152361618),(992,140202833862860),(994,3285357),(998,3837138962656239099909),(1000,81373725884456),(1001,1148518522240204950),(1005,68723839295541),(1006,1013428127551528985),(1010,62128984023081),(1012,1080973871396167761),(1017,3837359663229853835334),(1029,38388006927186405009727496),(1030,46732801024005),(1041,8892312547007516442757),(1043,15101255800),(1044,35738289020960),(1045,1144024264971591785),(1046,17531453724441157293981700),(1050,9150598488138068787264),(1051,900803496478842904),(1052,572019281593229374),(1053,4169292956420062674985),(1055,508954592017981508),(1056,562985690569449504),(1057,1459209714809741316),(1058,3837170492802037260324),(1065,9408852906269715611783),(1103,232759024400262499071686942745),(1105,1080963974248079414),(1106,1107989974219931700),(1107,423386198628032553),(1108,69827377741886),(1109,105015575634054),(1110,563012081533165641),(1111,69825297276990),(1112,110511187443849),(1114,4026982453),(1115,12953264180),(1118,51682885574678),(1119,314455812589526081664652034054),(1120,9335043396577671389278),(1121,47832447057945),(1122,69827176570942),(1123,77077323003596877836247081),(1124,139105000104156),(1126,1148541614803320977),(1127,572017630178107414),(1128,51682885394454),(1129,314474553374966069314754093129),(1130,34088551882774),(1131,495453137776599081),(1132,6174728277),(1133,77077212323192368895565956),(1135,972894631594893445),(1136,2576138397907649428783172820516908),(1138,1139547611097366728),(1139,977347095474798616),(1141,140204712886460),(1142,1013430326977044532),(1143,14295834736),(1144,14295834777),(1145,1787976884513071108),(1146,3542202753600629358668),(1147,106113677393944),(1148,319785813670150151),(1149,139650661326940),(1150,69825968087087),(1151,544997684701429808),(1152,977365238222078024),(1154,1639371844329447468),(1155,968384434159108228),(1157,38388006967750691788636218),(1158,4685981960860726591535),(1159,7969682573058819375249),(1160,1013428127148482695),(1161,572024229194113079),(1162,10805780544),(1163,32989040255012),(1164,10268876852),(1165,6752080354658409496663),(1166,3172948079714691497988),(1167,1148557008301646014),(1169,6382978816356022435886),(1170,3691421732),(1171,136905774579798),(1172,57180443779151),(1173,139104395952316),(1174,1139543210366345404),(1175,16980287540),(1176,3320765255823988736044),(1178,8302003217600303005720),(1179,9408924968811555815614),(1180,16711876791),(1181,12617670708),(1182,117107988676660),(1183,1085473624209555496),(1184,68726725288021),(1185,990910129816936500),(1187,77077323035183106244255796),(1188,10773137257317372592132),(1191,139102718173331),(1192,608036532934787145),(1193,14832804046),(1194,15089679859869974413318),(1195,105015844151461),(1197,2576145825548327948498682289651744),(1198,972894631259349139),(1199,139100503089204),(1200,174278633439308),(1201,140200551833772),(1203,2089209),(1205,69827377504303),(1206,10805780576),(1207,3542202751401538994252),(1208,1013427024415604872),(1209,4058752118410801831991),(1210,2361467000100808409132),(1214,572024229865472047),(1216,5704810547),(1217,17114800344),(1219,999917328065290387),(1220,69822679760943),(1221,136904231075936),(1222,554003234286133321),(1223,118207768879236),(1224,792724803009544232),(1225,100615582834820),(1226,864775246732394560),(1227,1139543209829146664),(1228,119861063303365),(1229,972894631259349140),(1230,27808430148949908308459560),(1231,117108257235078),(1232,64987179116064012466552977),(1233,508942496181854240),(1236,562979093835259945),(1237,69827377725500),(1238,1135039062661013700),(1239,15168315597),(1240,571992890495336480),(1241,1139529467276443853),(1242,571992890495352870),(1243,1751930493294796804),(1244,84122639843460),(1245,10268876934),(1247,3394583760066339667993),(1249,1139542655241158743),(1250,139096341798996),(1251,1017930077441392789),(1252,4685909891719199383577),(1253,4685909891719199383593),(1254,1148557009711120606),(1255,900803498021822473),(1256,139102583201876),(1257,314474551308673998739841744921),(1258,4686036002406316826706),(1259,3320792278522472734724),(1260,1135039062660972740),(1261,139100905914420),(1262,6752183940748373983326),(1263,100615246479400),(1264,572010484829143110),(1266,34088551882790),(1269,1148557009375469783),(1270,10000318516),(1272,3320765255824928448516),(1274,7121267467952397320345),(1275,436899746289295377),(1276,69827377856604),(1277,571992890495377446),(1279,4464440864348328763409),(1280,132504104657056),(1282,869299193499615293),(1283,68725651284021),(1284,508960090381426720),(1285,68010194893611054184792209),(1286,4612122903329531928601),(1288,562985691106377760),(1289,37783101264002721608179737),(1290,4169401049959085973512),(1291,4169401049959085973529),(1292,100061396803607),(1293,423386198426705945),(1294,30240126844950),(1295,139104395731121),(1296,4685909891719534927897),(1297,563017031214440493),(1298,508960090515644448),(1301,4686036006802416959543),(1302,83015275585544),(1303,508960090515578897),(1304,4685909891720541642777),(1305,130300517498972),(1306,68723839262773),(1307,123709420413013),(1308,53330676228104),(1309,391858252256043033),(1310,391859901523484697),(1311,116556353568855),(1312,10133700633),(1313,68727664648261),(1314,4464440855001540378631),(1315,4132561606655657492524),(1316,4132561614353581309996),(1321,1112505669616173108),(1323,8254881845),(1324,4169432588350818664516),(1325,31435465893738775279116313),(1326,14905541237433698803765),(1327,16980295801),(1328,10804731912),(1329,9408807857626910089256),(1330,12685000756),(1332,563003285440069692),(1333,1139534414206214216),(1334,46733808017444),(1335,97868145918004),(1336,16979533911),(1337,210471872120571476263527661574),(1338,105559626096665),(1339,8707709976289488437393),(1340,39881201086846613326574170358040633398),(1341,1139548159443697837),(1343,69827377619015),(1344,69825297104947),(1345,553996086185402441),(1346,9298113876332685008950),(1347,122606351818844),(1348,328793011515498503),(1349,1144053407936053374),(1351,1148557009375387855),(1352,7896161326732369723446),(1353,1013431976379138201),(1354,2576123530838933611215395311788050),(1355,139103053717710),(1356,15101239449),(1357,107763146588212),(1358,572017630178107433),(1359,14295277620),(1360,4464440867097980248089),(1361,391851654649405462),(1362,391851654179528729),(1363,108312969494662),(1364,7379593942578301763729),(1365,68725651243061),(1366,1139534415145738326),(1368,1013430876733325513),(1369,139100905013300),(1370,72846488431829686724542526),(1371,68723436609589),(1372,136905708183705),(1373,4868332964281059952614886513688712),(1374,936832844864536709),(1375,680113367083835445),(1376,1135039063399170237),(1378,999917329071923353),(1379,563017031214342189),(1380,4649007398023202455628),(1381,79171347292193),(1382,436884902009708561),(1383,1080917243191697440),(1384,508960090515800137),(1385,9335047914476721348704),(1386,97866803617844),(1387,1013431975908450337),(1388,68725651234869),(1389,140202699579488),(1390,1139543211641438261),(1391,972895731307806868),(1392,3837251556495415623705),(1393,2535603291679103700820683603165228),(1394,495453139454443542),(1395,572019279982362641),(1396,1148524020469334161),(1397,1148524018590162996),(1398,16711950551),(1399,139100100599860),(1400,4169432575156477435921),(1401,69827176570974),(1402,106115691372716),(1403,1148550409083887656),(1404,6752080345311486861385),(1406,1139534415010627648),(1407,118209782145156),(1408,3837359656632313847816),(1410,16980385966),(1411,12953559214),(1412,123708011577518),(1413,959370087005102132),(1414,4685972943763988234284),(1415,572017632795410470),(1416,495453138313469993),(1417,972869339471618183),(1419,9408924968811018715309),(1420,106115154444448),(1421,103366643712052),(1422,1085473625820364840),(1423,9408979012007151345824),(1424,69827377872990),(1425,9408924968811622949024),(1426,8892344072205848027289),(1427,77078097870495643098841140),(1428,314474551271816547086895587374),(1430,90169886793780),(1431,1107986125593821207),(1432,972865490711134341),(1433,139099228020788),(1434,4169432575156343218193),(1435,572019282062852134),(1436,1139543209829392544),(1437,160949736487063924946220941316),(1438,57179302780975),(1441,1148541614467752086),(1442,103363288014900),(1443,90170222338100),(1444,139105000104124),(1445,631424986976067847868867133574),(1446,968391031027605556),(1447,69827377897566),(1448,124807187562548),(1449,124805576818740),(1450,563017027993190445),(1451,9335065929974206136480),(1452,508963937396793361),(1454,9372062992111659311189),(1455,1085473625350602804),(1456,47834259333142),(1457,495453139454468134),(1458,238718269719232517),(1459,1085497267669508272),(1462,9076662876009137332276),(1464,38387896246718663949074440),(1466,572023680713719856),(1469,508942495712141344),(1470,7896161332229927927872),(1471,15053106167432971141196),(1473,1139533865389334624),(1474,4685981949313774182441),(1476,9408947495607329104049),(1478,1139543211640528949),(1479,14295441480),(1480,3136270780844275187716),(1481,8855337958878606925848),(1482,123709488275508),(1483,9408960995957830828192),(1484,11953909041263882600452),(1486,65289927034751441219420222),(1488,69827377872958),(1489,16711950537),(1490,9408947495606255337644),(1492,1080973869852729385),(1493,10773191302161899872260),(1494,138004548583588),(1496,2039991),(1498,824242854582960260),(1501,9408924968811891458255),(1502,999917878962077875),(1503,1148524019664150688),(1504,1139528367697477686),(1505,4462657519994195737160312458649670),(1506,136354542051413),(1507,4169401060404647960601),(1509,3136320334185749331972),(1510,4169432588350818648072),(1511,46733808074805),(1512,2140020493476518051844),(1514,106115355779217),(1515,1787959290313760772),(1517,69825498669118),(1518,1837530776884428881),(1519,123315119582654135588864081),(1520,257510570782376071020819980296),(1521,77078245480412153440157718),(1522,508942496047636512),(1523,4575283472122610548780),(1524,59929558425677),(1525,544997683157966889),(1526,34088551653395),(1527,4575283464424686731308),(1528,53332421550148),(1529,572010485097603104),(1530,1148557008100319422),(1531,1148540514956067020),(1532,572019281593294921),(1534,468428242014363689),(1536,69822679752751),(1537,562985691710398512),(1539,7969898751338826875013),(1540,2039961),(1541,508960090381459488),(1542,4686036006805034369101),(1543,12953329680),(1545,2361457992901419450412),(1547,4648867771589467684908),(1548,4648867771589669011500),(1549,37479061866044756433608726),(1550,9408965508355497582782),(1551,69827176046639),(1552,69825296998447),(1553,2292184663456304618860934349520912),(1554,33852284393686771224117264),(1555,33853465129440271045066768),(1556,2576143337577404545406726624821264),(1557,58337164770965571198763100),(1558,9076798001594171465878),(1559,76471974546469242857127960),(1560,9408924967160811806772),(1561,468412848314703913),(1562,2271852728392916064217720206721040),(1564,140204444491977),(1565,68725651152941),(1566,68725651284027),(1567,57181181501447),(1568,22542136057861),(1569,25994303477697526521724952),(1570,3837305613436785328133),(1571,631424986090592554348200779817),(1572,69825095983177),(1573,84122438541352),(1574,69825297080375),(1575,69825297129531),(1576,990910129817288852),(1579,3837283095438648746009),(1580,572024229395554336),(1581,572025876515348512),(1582,40134926139417),(1583,247720521641435143),(1584,900789752046559319),(1585,122604070346814),(1586,990910129817288756),(1587,131954818097257),(1588,4381532826993512702689191240474662),(1589,972895723387936791),(1590,572024229395554366),(1591,69826370846779),(1592,1148557009375043636),(1593,1842020079102066713),(1594,68725181653069),(1595,2576175538527343797788370534998086),(1596,959366786456289334),(1597,1819489987478298665),(1598,900799096821628960),(1599,4648863265240792809516),(1600,7859159749997756465204),(1601,1139533859148005463),(1602,7969961829224622252167),(1603,21104030014091880470053096371689832492),(1604,9408839394920943370390),(1605,314465183056012789434441646124),(1606,1139540462862188716),(1607,9408947495606255362220),(1608,328793012119568409),(1609,69826370838587),(1610,116004651442244),(1612,549710667369640007403244544041),(1613,132503634845736),(1614,139104395690171),(1615,1824027674583752780),(1616,1783495277937418316),(1617,1008854149649326105),(1620,137999716352052),(1621,9076798001593969074199),(1623,117110941712436),(1624,981902929958609095),(1625,140202699579596),(1626,8892303531561723240583),(1627,212949263467218826628199448582),(1628,15090008645184774283296),(1629,468404601037856804),(1630,4612172460519162650677),(1631,9408979020253891322062),(1632,4990007617582904262690735348285575),(1633,8191327264457543311495),(1635,1148557009375371469),(1636,968384433085423656),(1638,468428243692281929),(1639,549493036985049138),(1641,98531513050716736928202824),(1642,4132561611055247695909),(1644,37783064370525570580521001),(1645,35737819299887),(1646,468428241007689735),(1647,143617669132005410184198504452),(1648,57181181976655),(1649,132505447014564),(1650,51839470476738916504685416950760845239868972393072837232205021188),(1652,5172623582532897679568862473322534),(1653,563017030878896181),(1655,9076798001594171441305),(1656,16711868569),(1657,16711852233),(1658,72846488364282292471103628),(1659,436900845800595473),(1660,3557064723),(1661,1148550411231879369),(1662,68725986992210),(1667,51133398310982),(1669,972895729965523097),(1670,508966138500735024),(1671,869299193969377430),(1672,441397847553171506),(1674,1013428127953748101),(1675,8191327264458147291289),(1676,140204444491929),(1677,4685756755037546512428),(1678,7933059328379182063750),(1679,62128984285257),(1680,69826572435518),(1683,468396903651024903),(1684,563003285440143392),(1685,16577495204),(1686,40136536694801),(1687,4686031508153813434415),(1688,140204713058492),(1689,139104395690148),(1690,55313042283380487353983049),(1691,132506319167540),(1692,553978492522766369),(1693,34564106562010543295006309156171841577),(1694,117109934825524),(1695,9076766458800164093993),(1696,1013427027100229785),(1697,47830903496723),(1698,140204712829121),(1699,968378385771323432),(1700,1842020078028251140),(1701,5608368711287790272536),(1702,139102651064521),(1703,16711868617),(1704,689133216293068936),(1705,1148539963052540076),(1706,11946467380),(1708,7896161326732369788982),(1709,1139543211977121980),(1710,563001636575420442),(1711,563003285842878496),(1712,4612194978516762697760),(1713,563000535318634528),(1714,4132561604457372418052),(1715,8892344075504382976160),(1716,6376087637),(1717,38388006891179600975142974),(1718,972894631594934405),(1719,65289927318511755197464628),(1720,53330676228118),(1721,6862981519123384008744),(1722,972894631326457989),(1724,7969961814378463568007),(1725,77077913344503165864124569),(1726,1148550411231813822),(1729,495453138514796551),(1730,6174711827),(1731,1148557007630491841),(1732,2140029502325107499012),(1734,129756667912356),(1735,468412847844827158),(1736,9076770979996205965462),(1738,972894631594926228),(1739,436884902143926289),(1741,572025878461554743),(1742,16711950489),(1744,1013428677710028948),(1745,9076798002144061571207),(1746,8302007728900203028615),(1747,139104396001444),(1748,436889297707253777),(1749,544974041510125590),(1750,4686035998007800373303),(1751,1139529467276443801),(1752,4685909891718528049174),(1753,66498963782546636447826065),(1756,132506319429833),(1757,38386973868998526354579500),(1759,69827377897534),(1760,69826370822199),(1761,4764934151),(1762,4990022472863264961743147158880390),(1764,123709756711113),(1765,42374132395544696949446846597471289476),(1766,1148524020133920928),(1767,7969714099905612644361),(1768,571992890830938160),(1770,7933059328923166031904),(1771,17531453764975202066907140),(1772,123709353918617),(1773,900819989153259574),(1774,1085491219684565152),(1775,4685864843627626668057),(1776,9076798003793396162695),(1777,4169459613797343305769),(1778,110510717607976),(1779,139104395993140),(1780,140204713058356),(1783,7969952790685863157800),(1785,968391028141760564),(1787,77077323008161510292308168),(1788,468412297619251205),(1789,1008923422640382048),(1791,628941248031092350388593606804),(1792,7969952807179208827016),(1795,21442154643463),(1796,563017031214661709),(1797,91816201044038),(1798,7969952794534355320872),(1799,97926828689898649003040838),(1800,972865490711134248),(1801,819745301262811176),(1802,959367336950964276),(1803,544996032749428777),(1804,139653010940109),(1805,572019281391706153),(1807,4169459613796068098093),(1808,1139548160517439581),(1809,1148518521837371432),(1810,572025878663061566),(1811,37783101318059662709833774),(1812,314474553374930035018700349484),(1813,9187469457737461080260),(1814,869296994543566888),(1815,4685909891720541560857),(1816,508942495712092196),(1818,38386715538020300621275180),(1819,1148524020133732499),(1820,88859885105833825941127174),(1821,37783433377475084505653318),(1822,4169401061505099178009),(1823,508963937866719277),(1824,110016271317448633482649637),(1825,123709689569481),(1826,2576175541549953472209375438929973),(1827,563009333156831302),(1828,37936842579973),(1829,11419342040929701176033868587937209849138725183532),(1830,8302034750497363517593),(1832,563000534983090213),(1834,563000534513369133),(1835,414377900197355526),(1836,1148550411030290604),(1838,1148524020133937302),(1840,4169401060405856100425),(1841,53329065615377),(1842,14905261975772955222054),(1843,29140413915141),(1844,118211795820692),(1846,69827377741871),(1847,140195182403647),(1849,631423777755100336306609701014),(1850,139101173841992),(1851,572025879736885335),(1852,572025879535558743),(1853,4685909891718528180249),(1854,4132561616001506328620),(1855,74355911599816155940028456),(1856,140204444393673),(1857,423386197419933721),(1858,1148541614467260563),(1859,309514329667076999896604573728),(1860,436896996973273113),(1861,508960089911697440),(1862,139104999874748),(1864,1787976885721047049),(1865,7969817682696907849860),(1866,1085490669793574984),(1868,4686036006805034360880),(1869,9372080965826292457557),(1871,9298244497766121152617),(1872,1139534415213011092),(1873,132505111207976),(1874,8892344075504450134169),(1876,15053106176229332672544),(1878,8855396532612066312278),(1879,1837521980522930254),(1882,38388006958735794878496812),(1884,40134926082070),(1885,391853303446970393),(1886,47833654960147),(1887,2109610787862814789968349610188870),(1888,33539064520742),(1889,57178296033327),(1890,495453140192780361),(1891,47832447000584),(1893,6644531285),(1894,563003284903239712),(1895,3320805788221507256324),(1896,68726725025845),(1897,4649011904371877331020),(1899,47832447107091),(1900,563017029335531597),(1902,88255421988844984502124548),(1903,1747425245675167748),(1906,139652338819167),(1907,7637821338010592051336),(1911,1085491220154261664),(1912,508963937866604583),(1914,40135865606151),(1915,307043285955930541509908742220),(1916,563017029805154349),(1917,999917878961578119),(1918,4685981958661032509487),(1921,4027015221),(1922,123709689569425),(1924,53332622811168),(1925,4612194960923569856553),(1926,7969957320676856627334),(1927,40878264097695863098152565068404097049),(1928,4575211414528975290444),(1929,8892344072205713907872),(1930,1144037465621504206),(1934,4169459613798484222000),(1936,572017632325853246),(1937,14905261978522136944672),(1938,3837359664329499680836),(1940,60480119267366),(1942,495453137306722326),(1943,69822679785519),(1945,1139543211977023664),(1946,59927746158624),(1947,105007051874326),(1949,67103352950413652806238343),(1950,3542193746401240399948),(1951,114912388505734),(1952,4686036006805437251688),(1953,1783478785128718412),(1954,47834460659734),(1955,100615582687284),(1957,27203967239142594794635270),(1958,391847256133115929),(1961,1085491218744737965),(1962,572010484829167689),(1964,34088551882793),(1966,29017540449518823783596048),(1967,819724955532304406),(1968,544965794703155208),(1969,572025328839942191),(1973,549493036447866899),(1975,51682885427219),(1976,7969961814378463568008),(1979,1013431976244936864),(1980,46733271146501),(1981,572025878663061551),(1982,1139534415213011077),(1984,4685941416916590977065),(1985,1842007985816510510),(1986,959370085729984564),(1987,563003285440045109),(1988,436884902143983641),(1989,4685941407570742140969),(1990,309503447969474753250602401796),(1991,68726725238869),(1993,34088551784470),(1994,3837251556495415607321),(1995,113263121064103),(1997,69827377856572),(1999,572025879736623159),(2000,314474552378625695109095997484),(2002,14160724053),(2005,124257968168997),(2006,38385424153325907137044505),(2008,37783101264013718066831385),(2009,68723436593188),(2010,34088820334630),(2011,69827176439887),(2012,4648863265240792793127),(2013,831929559901807477600748306448),(2015,1787959291387576345),(2016,69826370871355),(2018,3837283095438514528281),(2019,8302034749398523125920),(2020,3837206520499544596488),(2021,309518863249585521697912897580),(2023,68726725271643),(2024,14942425702990713929806),(2025,68726724976693),(2026,2535603291982183741980529763196974),(2027,38083524775852071021019158),(2029,2576175538829759688598221079699511),(2031,391835709717291015),(2033,508967238012370989),(2034,9335160510514854535318),(2035,138544975421525),(2036,15100813376),(2037,6510272597),(2038,4612235519711716900941),(2039,100063947268149),(2040,887266307572621385),(2041,1819524072808636460),(2042,572019282062917694),(2043,4132561602807366795308),(2045,1459212464192790532),(2046,9076811514592278274198),(2047,67627347935270),(2048,4685981958661233893414),(2049,47832447131667),(2050,77077913330979720786182196),(2053,57180443566087),(2054,57181181829167),(2056,468428242215575559),(2057,9076694401208206639236),(2060,47831507476487),(2061,508963938873499696),(2062,9408695262138332397718),(2064,4612194982365254754352),(2066,436896997912944672),(2067,572025877991931983),(2072,7969930299079092658311),(2073,15101305038),(2074,37782363340203724858834988),(2075,88859885087828774354337832),(2077,314474250848327227831791239244),(2078,9334872225705963733044),(2079,572024230267854903),(2080,342312608973602825),(2081,631423777828887307653108580524),(2083,562985691106353184),(2088,4648867771589668995111),(2089,120411020501140),(2090,20937105661722705870220209271324483606),(2091,499938595462111254),(2094,508960090381033489),(2095,83568722632727),(2097,9187437903399185727636),(2098,14362312789),(2099,562985691710447648),(2100,123315045791160495952724012),(2104,3557171245),(2105,7969952822022145548340),(2106,4169401057655868694553),(2108,8264961068879980273717),(2109,7674777889197714972805),(2110,35737685041193),(2111,1783487578738401321),(2112,12064742643487639978060),(2114,140200685994137),(2115,2039934),(2116,1639378441399410732),(2117,69825297096763),(2118,1139534963693428788),(2122,139104395755684),(2125,30240126869509),(2126,563000536124137532),(2127,2287643987311497232388),(2128,68726725247027),(2132,140204444410057),(2133,11073413173),(2134,38388006873149258003284014),(2136,139104395952321),(2138,37782068178787746623897644),(2140,30240126869526),(2141,3837350652731594301481),(2142,4464472393944773500953),(2146,4169450606598088564777),(2147,9408839333888450289705),(2148,139103322218702),(2149,1819489987679658030),(2150,15053011587992103034956),(2151,309519165997400627436425879556),(2154,869299194304921649),(2155,563000534983155748),(2156,1085473625820594321),(2157,38387896246746154290192452),(2158,10805780496),(2161,69826572410967),(2164,77078356160951921304854741),(2165,37783101322570959925256240),(2166,51132995616845),(2167,572010485164662857),(2168,9408924967162288283820),(2169,10773191302162571132932),(2171,139104395952292),(2173,123709555384453),(2174,132506252427473),(2175,436889300391763993),(2176,4575080794195117850661),(2177,4575080795294830805029),(2178,10773344431147172823044),(2179,3837359658831538847752),(2180,222854899623056136559195734025),(2183,3579096243397382823961),(2185,72845455346594921403482248),(2186,1139531664957341856),(2187,14295408774),(2188,38388006895683750760710169),(2189,3837359656632179826705),(2191,51682885574707),(2192,391843407708102681),(2193,139101174472756),(2194,819702964494344217),(2195,314474552378742799696000426028),(2197,66526292647977),(2198,66528037494869),(2204,97926828689894800309157892),(2205,571992890495377449),(2207,1139543211104600252),(2208,900782054391398432),(2209,35736879570961),(2210,3837283095438648614929),(2211,124807321936022),(2213,572019282331172905),(2214,4169459609948582707241),(2216,8117549265121832960133),(2217,122608030015634),(2219,53332421566486),(2220,132506252222647),(2221,16979746868),(2222,16711950549),(2223,131404123218092),(2224,572019281593294870),(2225,314470925711986937148620578848),(2226,106115624206369),(2232,35737685041184),(2233,4612194960922965811241),(2235,119860794851527),(2237,436884902144081945),(2238,136903493492919),(2241,2535578531971291479010751478612009),(2243,562985691509088288),(2244,247727118711201797),(2245,571987392802971689),(2247,563017030140936269),(2248,117655865196629),(2250,1139508573870653492),(2251,9335178530960543686844),(2255,9076662876008936013876),(2256,1139528367697231896),(2257,16980295892),(2258,9408708775686329204896),(2262,131954817966121),(2265,9335137974922383663249),(2266,571992889958408224),(2269,1751935993403334700),(2270,2576175538829759720132764454305838),(2271,100067236438153),(2272,3136297815087563980804),(2273,495453140192845903),(2274,117106310848599),(2277,436884902009765913),(2278,2040023),(2279,9408924968811555643564),(2280,123709286195287),(2281,9371959417022582866041),(2282,123709421158521),(2283,123708011634800),(2284,104465886683271),(2285,74357239914028594380767382),(2286,1085491220154261697),(2287,2535603291679989189576067904028716),(2288,257512384281785959056710885394),(2289,117110941868084),(2290,59927410679853),(2291,69827377405997),(2292,1139533865390080096),(2293,279807093712967188693767290924),(2294,1842040971433844782),(2295,37783101264014815430705177),(2296,4686022496006152257583),(2297,138542827626549),(2298,391859901187940405),(2301,1013431976446247065),(2302,307038449625372706996845379616),(2303,38387933104204405648506956),(2304,1139528367697559616),(2306,9335065929974407610528),(2308,1121506265894813760),(2309,14646994047942407692292),(2312,123709555384467),(2316,6571810230749138825169523169632326),(2317,508960090381541455),(2319,5172623588277066647075771267391580),(2320,40133852315653),(2323,14295408692),(2324,118761551667353),(2325,563003286044237856),(2326,8389091381),(2328,4686017992402766503973),(2330,38388006891177951707627582),(2331,4686036001855554265096),(2332,1787959290313637892),(2333,544997682218082321),(2334,32988905971753),(2337,102815344263220),(2339,8117540287063193198726),(2340,1148550411231912081),(2341,1148536116775346377),(2342,135800693096500),(2343,2576175538527085489315496675680300),(2346,13429792697192867651637),(2347,110016861820450413839032364),(2350,172884214058004657791356654391719614857274),(2351,139100167544884),(2352,61026586763311),(2353,36574175367821401210085417),(2354,21103948817592915276193415527628349464),(2355,68726724984883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613440 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182401c82690021 0x1440c08027000e 0x1c2008c81b0072 0x7c2013c603039a) (w 0x1a748638027076a 0x144412040278c06 0x14619880788073 0x1c600380110665)) (q (w 0x44038912b1109 0x302a008c815000e 0x2c1c8d240718aba 0x1a34159821f17aa) (w 0x47ba03cc1831cba 0x16dc70440a582da 0x18408f8ecf0cee 0x2a947418ed705b6))) (q (q (w 0x3ec8ab81b71ec2 0xb6c1538c1682ff 0x106c278418385ba 0x1acc8628d0d0da2) (w 0xc6451186130cea 0x1f340f141cd84de 0x87e0308ec683e3 0x1c32120c06d17c1)) (q (w 0x6dc76b81e3006e 0x87c07d81cd02c6 0x87c84f860904de 0xde07d8609039a) (w 0x45cc18c800917c9 0x3c2c0048380839b 0x9a61ce84d2843f 0x361426985590739)))) (q (q (q (w 0x29b213ec0030972 0x203a159c1911bf2 0x4440b881f092e 0x1bec19e881685b3) (w 0x268440942db8022 0xb6a199c167019a 0x35921b6c8191f0e 0x2fc47c7801307ca)) (q (w 0x8cc56481df03c6 0x34a42df8c7f087e 0x203c00485c31ac6 0x4432986df187a) (w 0xdb4273855b000e 0xdb6003860305b6 0x46441cec603000d 0xd5a1b6c81906da))) (q (q (w 0x435c339818f201a 0x19e467e43a38d9e 0xc6c1ab900d074b 0xe8e2ad82e10746) (w 0xea642388b70fed 0x446188a8716bd 0xeee08888a4875f 0x1c36f836d0745)) (q (w 0xe8e003860305b6 0xf1640783af1021 0xb6c2ad836d0746 0xe8e895881686db) (w 0x17021b6c36d1031 0x3abc1f283dd2176 0x36141bb827d09a6 0x24743d487810972))))) (q (q (q (q (w 0x77c0c791bb0eb2 0x3d8485c81b7006a 0x1c84d834b068e 0x22a13ec4e706da) (w 0x1c13e816d20fa 0x22e1b6834b068e 0x2fd4547842917ed 0x22c13ec81f0d3a)) (q (w 0x22e1a28011073a 0x32f453489a91fed 0x3b7a1e5c3170542 0xc6472843d7a376) (w 0x6dc0ef801307ae 0x241436843dd9ec2 0xf721f7c55b14d2 0xd2c04583cb0ab6))) (q (q (w 0x44329836d068e 0x46440038603000e 0xff2045c0070c06 0x426c01a891d00da) (w 0x18341fe43cb9b0a 0x20b450e83cb03c6 0xa841708d851352 0x25021e5c55b2136)) (q (w 0xc721b0c55b06c2 0x77c0cb87410eda 0xc760f482ef20a2 0xc721eecdf909a9) (w 0xc762ad83dd0796 0x6d41ad81a30ef5 0xf74368821303be 0x84e0fc81fb0ab6)))) (q (q (q (w 0x84c1adc2151281 0x359426a4213863a 0x84c306855b1282 0x6c00a81dc8427) (w 0x84c60981af09aa 0xf2c2ad81e905de 0x7741ad81e883bb 0x4432986df09ce)) (q (w 0xb6c045836d000e 0x291a045c0070746 0x77636786cd0abe 0x4072045c08b1031) (w 0x21cc57f8ae1035a 0x1a343448db9034e 0x1b043358415100e 0x1bdc42a8e590d16))) (q (q (w 0x1c34e891f0b4e 0x22c1a280111afa 0x69e04580c1102e 0x7a61c18ad70d9d) (w 0x31fc119842b03bd 0x7a418683170622 0x1a340d380070dbe 0x1b0420a849b0d5e)) (q (w 0x35f42d3869d0dee 0x69e008808b068a 0x69e0d38a370115 0x194c42a91d710c9) (w 0x47743fc42138022 0x1efc3ba8358863b 0x105c32986cd0c36 0x2eb40148cf486b3)))))) (q (q (q (q (q (w 0x18a434488471b72 0xd6e18e80108053 0x1b48eb8db910b1 0x634014866b06b6) (w 0xd5c11981df03c6 0x1b7c1ac830d05de 0x1054357868b0d12 0x84c6be86f70d82)) (q (w 0x247c34e85a7174a 0x443298817068a 0x1c04581a70182 0x69e0d282c48053) (w 0x126c0f4830d062e 0x1abc3608415103e 0x169c5d286f70d1a 0x446be869d123e))) (q (q (w 0xc720f4c345102e 0x1f0c28881671f7e 0x154430d85cb0ba2 0x105c32986cf0d9a) (w 0xb7c0d3431d8936 0x1a34003831d061a 0x1bdc36084150d5e 0x169c34e8ba51afa)) (q (w 0x69e00880c1102e 0x7a440b891f103e 0xd1404580c10052 0x1a742d38ba48053) (w 0xa4104881703d3 0xd1404580c1073a 0xc5c04240298022 0xe041be82d9010b)))) (q (q (q (w 0x17da045c0190052 0x19d433c8a432082 0x2f440f184d109aa 0x156c6c282b305c2) (w 0x22e04588108567 0x203a159c2b3000d 0x20642ad82b3075e 0x2912045c2db0116)) (q (w 0x3c473942b3835a 0x30cc16e8635076a 0x1c34e81b711ae 0x250218ec08b0052) (w 0xccc6ae84671492 0x427c0ad80f1027a 0xf742de8919013a 0xc5c18681670ab6))) (q (q (w 0xe0402580cd06fa 0x3d6400340cd882e 0x339209ec01104fa 0x30cc22085eb07c2) (w 0x647b081b711ae 0x1b7c2ad83dd0b7a 0x1c01480110ca6 0x16b420a84170b16)) (q (w 0x4f418e88190b56 0x42045c0290116 0xdf4186813d9a62 0x21920adc81f0052) (w 0x15d418ec85506ce 0xcce045815b0022 0x2161c0808506f9 0x21436f835d1021))))) (q (q (q (q (w 0x21604580290666 0x207c199c69d0721 0x1c1be830d027a 0x33420a43578052) (w 0xd5c2c585ad0b56 0x44329813d103e 0xa4003837d061a 0x42066c819010a)) (q (w 0x1c199833d867a 0x2e24232866c8667 0x20442de841506c6 0x162c2d685ab0de2) (w 0x4419e855b0666 0x334042808b0d3a 0x21600c88171032 0xc3418c813d103d))) (q (q (w 0x22e042802906fa 0xb6c2ad831b21ad 0xf12066c007031e 0x206416d80cd0ab6) (w 0x205a045c0850116 0x26a2066c019067a 0x854365413d8542 0x6dc16b42158d9e)) (q (w 0x3342ad82150cee 0x22c00380850052 0x255c16240859032 0x154434686c3243e) (w 0x123c32386170de6 0x3bbc49b8305082a 0xdf40b38009061a 0x1a741b980110702)))) (q (q (q (w 0x2140ad8c030b4e 0x84a045d1910052 0x27ac18e85a717ea 0x169c549415b8022) (w 0x33ec0a088588427 0xd6c8ee85a70283 0x24dc6be815b0426 0x372a109c0110b4e)) (q (w 0x35f467d80e90ea2 0x1bdc346868b03d2 0x84c423869d0b4e 0x22c0088019102e) (w 0x169c49b91dd010a 0x440428019102e 0x144475291fa81d3 0x5043fc41e98b4e))) (q (q (w 0xa3c58441418b4e 0x7a40a0836306d2 0x20420a0c15b0022 0x3a436f835d0116) (w 0x22c46380068117 0x21400c88170052 0x291a014c0070c06 0xb62042d0a11db2)) (q (w 0x19cc808408b8032 0x95c3ed81dd0f52 0x3a618b8f7904c6 0x194c503855f02a5) (w 0x44045826304ae 0x9f4045c0070052 0x40f442a415b8022 0x207a0eec6530dbe))))))) (q (q (q (q (q (q (w 0x56c0ee896318e2 0x41a2045c08b0022 0x34a42e18fbb08ce 0x1e743df83ef06f6) (w 0x30f43ab870b0eb2 0x98c40c815b8ab6 0x9b4008865304ae 0x22e0458029000e)) (q (w 0x194c38587bf06c1 0x2b640148c3b0022 0xe942fa41dd8ab6 0xa40ee8231045a) (w 0x22c16d855b078a 0x180c00c88171032 0x3cc6b8408b800e 0x95c0ad41dd8e1a))) (q (q (w 0x56e2ad8c3b04da 0x1c00886530052 0x19f4153808483d3 0x306414840858cee) (w 0x3b0c04282d7182e 0x7a42ad8c3b036e 0xa400886530dbe 0x22c0668819000e)) (q (w 0x48e43a94085873a 0x3a467d88488117 0xb6c01480110ca6 0x15c2066c007010a) (w 0x9543f18b172066 0x2142d380110052 0x4432980e903d3 0xb6c003802904da)))) (q (q (q (w 0x95406691cf1ea6 0x33604280110052 0x15c4924857f0615 0x169c34e87df094e) (w 0x26c62e87d681d3 0x8401c833b0452 0x473c31185a7128e 0xb6c13680cd01d2)) (q (w 0x214008802904aa 0x9b40f44021800e 0x2d9c0108029000e 0x9b407491cf0c46) (w 0x95404282db000e 0x1c30180110052 0xee481a8ce88043 0x431c1a2834706ea))) (q (q (w 0x98c12b81b7118e 0x8416d85a70d3a 0x204c0428029000e 0x180c042801119f6) (w 0x860428a37000e 0x204201cc1410425 0xe42d3880f1862 0x21401080c1102e)) (q (w 0x9c00340398022 0x21406088170b4e 0x8241a281a6804f 0x1fe4066d0f1118e) (w 0x9c28885a705b6 0x8440b80070072 0x9e04280c10022 0x32441a2820b034d))))) (q (q (q (q (w 0x205c16d8029118e 0x1c04280c10042 0x2162013c039004e 0x205c2d382db019a) (w 0x21406080110042 0x33ec0138039000e 0x2140608011102e 0x8640a80070c06)) (q (w 0x1a746778da31695 0x465a013c50b097e 0x137421888b5061a 0x3c479b40298b06) (w 0x32cc27e80270073 0x142c25f869d0052 0x13f2014c6bb0042 0x12fc34e82e70072))) (q (q (w 0xa48f940398042 0x2c9a014c80f1022 0x33bc6d18459154e 0x10bc3e88cb3082a) (w 0xa45a6894301ce 0x142c25f869d0afa 0xa601088f10042 0x4041da8a411911)) (q (w 0x1f1484440858042 0x159c33387ad1e6a 0x21629d80851e22 0x2f1c0b68a250b16) (w 0x213c42388490fee 0x319c01084cb10a2 0x17646b840cd8d8a 0x46240b682a119b6)))) (q (q (q (w 0x3a645a816d061e 0xed41f08a2d1911 0xa601487f08283 0xdd40b180050e19) (w 0x1be431a8f1d0576 0xa8415b8b7b068a 0x160b68a250b16 0x2b243c483b91c1d)) (q (w 0x19747f1842302c6 0x1b7c1a286f90c6a 0x159a0d3c58b0a76 0x1d4c2cf8311080e) (w 0x118412f87ab0f6a 0x2fb48bd8f891052 0x14ec01084cb0dbe 0x383a0f4c16d144a))) (q (q (w 0x69c0f442138f12 0x28942c58123101e 0x139c2658bc708f2 0x319c01084bf0d3a) (w 0x204c40d802902da 0x1372014c8111032 0xe8428384bf12a6 0x48e9258513082a)) (q (w 0x1fc2014c0210052 0x7a601081a7958a 0x1fea114c50b0b39 0xa2118c80305fa) (w 0x38409b427d83d2 0x347428581110db2 0x8c4147c69d0042 0x2004014827d0b16)))))) (q (q (q (q (q (w 0x2822118c029051e 0x132c4098a25010a 0x1b14633816d0042 0x532042c2311036) (w 0x5b4273881f062e 0x24f4537427d9026 0x9f415681151aa6 0x8c401480850042)) (q (w 0x5b42c591408053 0x8c401480859036 0x2bfa014c8111032 0x48c01442319aea) (w 0x1a7487440298042 0x24c41a3880e8247 0xdc4409822f1d9a 0xc5c508904706fe))) (q (q (w 0x9f455e8aca84fb 0xf4c007843b103e 0x368c22d8f3f0216 0x1a742858cef09fa) (w 0x201a13ec021097e 0x48c13e87f7146a 0x4ea13ec0210052 0x35bc00781570046)) (q (w 0x250c0738da30fa2 0x8e25f869d0a16 0x4ee010827d0fe2 0x9c0abc3b109c1) (w 0x3c46a899f068a 0x13f46d180f10216 0x211c3fc850b0046 0x9e01084bf0d3a)))) (q (q (q (w 0x9e013813b1031 0x194c1fc80e910a9 0xa401081231032 0x48c010413b804e) (w 0x140a13ec029103e 0x31f2147cf97009e 0x264429c80771592 0x490c6718c9b082a)) (q (w 0x180436f81c30e2e 0xa3c01092271026 0x139c20a85730822 0x8467184bf0d3a) (w 0x10c4c840778386 0xf44281804f0523 0x2ec0aa8c80856f 0x124c1009005016e))) (q (q (w 0x1f640e788ab0492 0x49402a80691322 0x490c64d8077056e 0x204c76692270386) (w 0x8408d84bf0d3a 0xa413e807782da 0x9e40c813b004e 0x3a144cf8d15001d)) (q (w 0x141425f88530fee 0x207c0108317116a 0x8430a8459139a 0x2de01081a70d3a) (w 0x23541a281571839 0x3a144cf800f108e 0x214c05b87f91a3a 0x37dc22c8b4301e2))))) (q (q (q (q (w 0x8430a8505097e 0xc340d540b78d3a 0x3c7428f851006 0x154456f81c30762) (w 0x1414429893d09be 0x3a143fd40bb897e 0xec405d800f07ce 0x214c49e8adf072a)) (q (w 0x319c01084bf0a0a 0xed44e680b7103e 0x14146fb861508b2 0x8425f869d0052) (w 0x236c043828a816f 0x48b40f240bb8a16 0xa2c0074155916a 0x12fc05d41579896))) (q (q (w 0x2de05b87f10042 0x2cc58381c50865 0x2bfc07584e08167 0xe5434682e509ee) (w 0xed422c8a59183a 0xd8c82140bb8d3a 0x2642075c28704f6 0x6ae1e98f97008e)) (q (w 0x6ac281828f0521 0x3c742578494839f 0x10c4c882550526 0xf44281804f0092) (w 0x319c01084bf0d3a 0x22d418b90508087 0xd1460e86af158e 0x1b7c40788d5143a)))) (q (q (q (w 0x273440f8b4301e2 0x37dc34e861508b2 0x840148505097e 0x141487d40499036) (w 0x845a1804915fe 0x840148b950052 0x303c55d87d88093 0x206423c83eb00d2)) (q (w 0xf4c02383b518ce 0x1a4580404788b6 0x11e414682bc8493 0x319c50e82330542) (w 0xdcc36f88190467 0x140c078880f11aa 0x12fc02480eb008e 0x204c05b869d0042))) (q (q (w 0x361c40f40479036 0x2822023c049008e 0x198c08e907102aa 0x1e041da921907d6) (w 0x1a7407889b70a06 0x11e401084bf0996 0x8cc46a4155829e 0x2dc1b986df02aa)) (q (w 0x203c40c804918ce 0x11e409881b008e 0x1414173803906b9 0x12401086df008e) (w 0xe4c04180b2808f 0x11e46d48c0f0fb2 0x3ac31280f11032 0x46c34e86a30ea2)))))))) (q (q (q (q (q (q (q (w 0x11c5318367016e 0x26477340b38092 0x36a43ec82930106 0x261c281800f01e2) (w 0x8425f869d0176 0x298c1b38c67016e 0x206405980470092 0x44c1ea88131036)) (q (w 0x11c1b38a63089a 0x12405b811b0042 0x20e06d87d0808f 0x3ac0d581cf1b89) (w 0x2ce01084bf0d3a 0x116419783631839 0x67428182cd1952 0x10c007811701de))) (q (q (w 0x12fc34e80830166 0x11c31780b70236 0x18bc40c80210092 0x206c0108049008e) (w 0x204c02480470612 0x45c4ae84148087 0x492c2838147028a 0x141c6d18c2d0042)) (q (w 0x32401484bf0d3a 0x30b411880430042 0x10c283924b0d3a 0x6840fb40438042) (w 0x5b45448004808f 0x47f42e14005829e 0x2ce7f88ac88093 0x32c2013c0271021)))) (q (q (q (w 0x35d40a2890712ba 0x9a05bd24b0a0e 0x9e01080430056 0x9243ec8c0f1551) (w 0xed414a90850fe2 0x2848558cf48177 0x1b0432384150c52 0x23541a286f70df2)) (q (w 0x204c05d850301e2 0x8425f8335101e 0xac021869d191e 0x8402180271032) (w 0x323c0cc8cae8177 0x2ec021869d004e 0x4ec1af40278042 0x84021802b004e))) (q (q (w 0x12ac5838a768177 0x3a8c3348ce30c8e 0xa5401086230336 0x10c34e8c8f0402) (w 0x10c01080bb0056 0xcbc5a88d368177 0x70c03b835f191e 0x2ec0158023106e)) (q (w 0x10c0918e9f0d3a 0x8e01080271bf6 0x207a013c02b0041 0x8402180778246) (w 0xc5c11283828177 0x10c329804b208e 0x8c05d8021158a 0x7ec5248fd28177))))) (q (q (q (q (w 0xd9c19a838a81d7 0x2ec4088295191e 0x206401180430d3a 0x141c05b84f88177) (w 0xb240ce8afe81df 0x454156893d233e 0x8401180bb1862 0x19ba011c0430d3a)) (q (w 0x191c37986c31936 0x141406484bf1bee 0x8402180230d3a 0x142c01c880e8047) (w 0xe601088f10042 0x1a7485c8cab188d 0x12fc35d80cd0087 0xe401186030042))) (q (q (w 0x21cc00288648177 0x2ec4038855112e 0x1601186030072 0x224442786bb0085) (w 0x2ee6c38cbe8087 0x21cc85c8cab142d 0x2ec4038855112e 0x12fc34e8043000a)) (q (w 0x8c30180390042 0x10e16f87f6800b 0xb7c4288a13108d 0x10e01186030086) (w 0xe402182df109d 0x10e00280230c06 0xed428180f10241 0x33650b806d0177)))) (q (q (q (w 0x12fc42888490fee 0x498c14687ae8227 0x1fec7ac812708f2 0x45e301813d1006) (w 0x180c85c81551025 0x495456c41238046 0x2f5c7618cdf0f86 0x42e403681e301e6)) (q (w 0x399c091886f036e 0x44c150813d022e 0x180c34e80210dbe 0x10c40c83730046) (w 0x1a740778039000a 0x285a002c021097e 0x12fc06640398176 0x140f4869d1026))) (q (q (w 0x3bc40d80230042 0x206401084bf0d3a 0x10e0108077000b 0xdc423389d71541) (w 0x310478781411d9a 0x132c34e831702da 0x8c3068021097e 0xb7c40740779022)) (q (w 0x2ee011860d0046 0x84002802b1026 0x10c03b87f0819b 0x204c01080cd158a) (w 0x28453081608087 0x80c0a483350b0a 0x204c01087f100da 0x1b0432384150ea2)))))) (q (q (q (q (q (w 0x323c1b382b90df2 0x14011869d0086 0xac0668021158a 0x1640c8021000a) (w 0x8a021cc5d0045 0x2462e4077a1fe 0x141c6d1804c8143 0xe5452c881a819b)) (q (w 0x846778b4d076a 0x2ea400287f10d3a 0x2042077c8130046 0x1a7401c407780ee) (w 0x8c0368021097e 0xe640980ef1036 0x1f7c6b6846520f5 0x27dc085800f07ce))) (q (q (w 0x13f46d183b5072a 0x142c6778b4d20e6 0x3be25f87f70752 0x13f41da80f11b55) (w 0x12fc34e850b19de 0x3bc3f880230042 0x183400280210d3a 0x26c3ec40ef8046)) (q (w 0x188c67a804302d6 0x1dc647832f034a 0xe4002869d01de 0x1a7406640399026) (w 0x69c01c4043897e 0x1de01080050086 0x8a04dcd3d0315 0x1dc04d88110142)))) (q (q (q (w 0x840218039055a 0x840218813000a 0x2e52002c819000a 0xe601080050176) (w 0x2122021c6030045 0x32401180391b1e 0x18541da8b4301e2 0x10c01080050d3a)) (q (w 0x3c40118eb903d2 0x204c00280211686 0x1601080050192 0x8e010850b0fe1) (w 0x12fc40f89b30041 0x16b42d584150042 0x193440f4039800a 0x8e01180388087))) (q (q (w 0x46c40c804b159d 0x142d3858b1022 0xe4663881e8073 0x8c2d685ab082a) (w 0x840218021000a 0xe64cc8c508047 0x10e0118fef1021 0x142c1df899f1b29)) (q (w 0x16ac20a8021097e 0x10c3f880050b5a 0x48b418d81e480ef 0x206c23c85bd116a) (w 0x203c01183d918ce 0x169c40c80050b16 0x2efc054409b800a 0x12054c0410172))))) (q (q (q (q (w 0x27405440b995b6 0x1f6424f8295181e 0x26c05c807719ee 0x16ac20a858b0086) (w 0xa2021c0050b5a 0xe2014c0050b4e 0x1fc201cc953222e 0x8401483670452)) (q (w 0x2042014c04307b2 0x1401483d9010a 0x16b42d580388053 0xa45318021000a) (w 0x142d388190086 0x1fc428585da8053 0x16ac20a8585097e 0xe601080050b5a))) (q (q (w 0x48ac11784671869 0x45ec1c190470b82 0x169c40883170096 0x16b42d58415082e) (w 0x46c01486530046 0xe4002858b19ee 0x8e00285a71032 0xd9c14a83db0715)) (q (w 0x8e02180290046 0x12fc28580e71b29 0x16ac20a87f10053 0x8401180050b5a) (w 0x489c4a98db28087 0x59c0b580830fb2 0x162c021881b144a 0x142d685ab082a)))) (q (q (q (w 0x105431080230042 0x8400285ad0b56 0x142d388190046 0x8428592288047) (w 0x142d685ab082a 0x1fc453a8ace8087 0x10e002858b0086 0x11e430581e51075)) (q (w 0x351440f4077a45a 0x1dc2de40838042 0x162c041881b08f2 0x10c011860d000a) (w 0x26644a98c648087 0x16b42d580210086 0x7c8a84043800a 0x2742c280411a76))) (q (q (w 0x1f6424f82990b4a 0x46c20a816714ea 0x10c01c8cf718ba 0x16ac2d6858b0042) (w 0x206401183d9000a 0x204c00fc0050b4e 0x8c2c58dd48047 0x3302011c021000a)) (q (w 0x2dc4cd92470932 0x1f6428383a10b0a 0x105434e816b1026 0xe401185ad0b56) (w 0x206400f80050042 0x2084002c0050b4e 0xfac1da8986803f 0x40ea011c0551896))))))) (q (q (q (q (q (q (w 0x28942ac855b0a76 0x3e0a01cc4790b86 0x3fcc1bf838111fa 0x14c467c4041a2e2) (w 0x2034650874108c2 0x119c1f291c08087 0x10c0a640778b82 0x28942ca80388087)) (q (w 0x204c40d8815003e 0x2fcc020840c8073 0x265c40f40418f0e 0x104042c8110107) (w 0x156c2ca8787193e 0x65438440418b86 0x444098409ba2e2 0x2a61a6836a813b))) (q (q (w 0x395c00087410135 0x16d42ca87871942 0x3914041409b8082 0x165432984d10cea) (w 0x1e1c5f9809b1022 0xe43f880410b6a 0x30841c04041803e 0x45c43ca8c8b1fe6)) (q (w 0x1e1c5f985c108ce 0x249488088b48107 0x4c40ac83928137 0x2348898099131e) (w 0xa540bc89970fda 0x17042328811016f 0x1fe485888068173 0xb404180b90177)))) (q (q (q (w 0x16fc23d84670aa2 0xe432980410b82 0x8641e3402d803e 0xb440a403998b6) (w 0x1e1c2738042805b 0x16400f8077024a 0x20543c3812500c6 0x26ea016c813005a)) (q (w 0x2644c7404192a2 0x4444ee40438262 0x1de2db881b101e 0x23426b89b90139) (w 0x2e61a68c428133 0x44404c81c903e9 0x3363ec880f011a 0x351c17282b5052d))) (q (q (w 0x33403b40ef8d42 0x5bc0b384e70172 0x4444a8809880ef 0x59c05487d9101e) (w 0x12c03b90ef02de 0x1de016801f0b66 0x20e431f892315e9 0x1bbc35c881b1022)) (q (w 0x44407783450dda 0x15642a98167101e 0x198204cc02d0b6e 0x1dc04c40b9a1aa) (w 0x84418f4099803e 0x3363b988b5124a 0xd14330853f103d 0x204440d88390c7a))))) (q (q (q (q (w 0x31340668eaf02ce 0x2642dd855b0b6e 0x266016801f00ee 0x26403b855b0109) (w 0x203c011809c8133 0x8e0b3858b0b72 0x1fa4430808d14f1 0xa5461580b6813b)) (q (w 0x11ec23c809d1022 0x10401185bd08ca 0x8e00f90ef02ce 0x38d405683971799) (w 0xd4c7f186611846 0xdac373881b06a2 0x27687785b90b1e 0x23414980430179))) (q (q (w 0x119423c87e910c2 0x8c0b3809d0b7a 0x10600f90ef0082 0x10e32988d30109) (w 0x204439c8a5d016d 0x119423d836b02e2 0x43bc02080430b7a 0xb404c8023003e)) (q (w 0x8e40987f100ee 0x1061a286e70171 0xaf2021d08b1e05 0x24c41aa8e3f1502) (w 0x15642a98eaf0efa 0x18f403bcefd0086 0x2160218efd1846 0x2152046c2111339)))) (q (q (q (w 0x2ce440f4099971a 0x156c042881b0132 0x20842a885bb0b6e 0x59c011816d02d6) (w 0x1de2042c005005a 0x2148778709011a 0xb4002882114ea 0xe6c1c440858046)) (q (w 0x156c60d811d07da 0x22d4150816d0b76 0x29cc26a408d924a 0x3bd4108808d1b0a) (w 0xb404288b5124a 0x7da011c8130046 0x8c40a402d8336 0x21631b8dc08047))) (q (q (w 0x2363748d390ddd 0x4702011c74b0045 0xfb420b83b900ca 0xbc1ca83b307ce) (w 0x150a017c5df0bba 0x31bc17c858f0aa6 0x2fbc5f38bcb0d72 0x7641f683970736)) (q (w 0xbc2eb8d1f0bea 0x45343328fe30c1e 0x11e409386370e0a 0x204c00f881b0046) (w 0x11e492e84d8805f 0x43bc40d80998d62 0x204c2ad82e113f2 0x1dba017c01f005e)))))) (q (q (q (q (q (w 0xc9c785409d9926 0xfd454040ad9bc6 0x3ae43f840b7853e 0x1b9c21e40b981e2) (w 0x3a05eca2f1b2e 0x32e475740cd9a7e 0x2c32077c5950b6e 0x2342ac855320fa)) (q (w 0x3be0778083189e 0x1de472b837b0505 0x32e420641138b86 0x45e2c7846f0b72) (w 0x48e1f3910907d5 0x44a093cf4b1929 0x395a089d0ef022e 0x1e5463d81178506))) (q (q (w 0x2f6c1bc81168263 0x313c2de846f0262 0x3bc87781130106 0x1fb2041c01f0046) (w 0xc7a089c7e11672 0x19cc2f34117831e 0x4c67db86410772 0x44e3f081790225)) (q (w 0x16e02d81b903c1 0xa9406382f30579 0x13341e08711020a 0x1ac88d83eb0736) (w 0x11ec393872f0aa6 0x3de414187a8820b 0x7ec0fe908b04f2 0x207c8d988108277)))) (q (q (q (w 0x156c75781050226 0x203c08d802f09ce 0x8c00f81310106 0xf040938502820b) (w 0x23f413c4113876a 0x395c141805b0416 0x48c64f847b0ec2 0x162c2c781130fe6)) (q (w 0xd5202dcd850262 0x2f6c09d83c1167a 0x1d9c3ba875f1cae 0x5c439987310e6e) (w 0x16f42df847b08de 0x8c098810500b6 0x1a8400f802f0ca6 0x20c40781110236))) (q (q (w 0xaf408b82be80b7 0xf041528f4a8107 0x4ec62b8fc50106 0x317473185bb0b6e) (w 0x3abc3b987630176 0x154432980ef0262 0x1fc2041c5530ab6 0x3e9427e40bba1fe)) (q (w 0x2e6350858b0172 0xec33a8b712201 0x10c26887791cae 0x1fc40368eb90e12) (w 0x43bc05d80b907be 0x203c02d85370106 0x8c2d986a3003e 0xbe409802f0ca6))))) (q (q (q (q (w 0x10e01180ef003d 0x4534331844517cd 0x3b040ea81d3142a 0x22d4492809b1c7e) (w 0x3d6202dc47924c6 0x462c2ad809b06a2 0x10c0178023003e 0x7c87780a88087)) (q (w 0x35a41cb805a8107 0x16e23c85bd09aa 0x16c4fc8ad90131 0x6d4760405ba1de) (w 0x26645a809b1cae 0x20c00f805b1035 0xb8c7c688f880b7 0x26ac0f383df18ee))) (q (q (w 0x462c87780988153 0x361484d80a9003e 0x16c329801f2316 0xbc01180430106) (w 0x440c15f402f9026 0xe7c86d4043857a 0x1f1c0c88a490f12 0x7ec7e992551f66)) (q (w 0x16e2aa855d0d62 0x2082041c1110fe1 0x260c410409987fe 0x165423585c08153) (w 0x2ee61f81068173 0x1052077d1cd1039 0x19a4344864b135e 0x43fc40941058ce2)))) (q (q (q (w 0xd3455f8b9c8227 0x356c0a88ddc822f 0x41f492b41239d42 0x217c2ad8864824f) (w 0x4120a0c85b0277 0x21ea082c8c90c3e 0x48f20a2c8970ab6 0x98433041478636)) (q (w 0x55674d88808293 0xe7a082c6bd0209 0x166a0acc2bf0036 0xa1c57a416f8772) (w 0x1444592418b9632 0xc4c18d87528333 0x12dc1cb8a488337 0x67626884d50d96))) (q (q (w 0x476a0d0c3391259 0xc0a0d3c50d0a02 0x45320d5c5810246 0x14446d241b58c6e) (w 0x74e1898e26839f 0x337a0ecc51104a5 0x7a61508bed0456 0x78a0fac58f17cd)) (q (w 0x9920fdc1b311fa 0x3642100c1810316 0x3032112c00f021e 0x8a62c78c9f17ba) (w 0x7da118c0c91031 0x3f52119c1ef237e 0x166457942498d62 0x7e412d91ea84a7))))))))) (q (q (q (q (q (q (q (q (w 0x7e62ff824903fa 0xb0415281910e0d 0x40640fc86c9057a 0x7e62af85570f32) (w 0x31ca124d0190f5d 0x39b44ba426182ea 0x415213cc5971152 0x28e213ec0fb0542)) (q (w 0x337a143cf4308c2 0xd04475428b9ed6 0x62e0c5838c851b 0x312a147c8f3213d) (w 0x484448741098212 0x5ec209800b1326 0x2e0708dd90a3a 0xa464308bf910b1))) (q (q (w 0x1a5c5f1429790ce 0x17f41de82998d76 0xade0778816856b 0x1fc215ccc790fed) (w 0x149449c42bb9812 0xb6e1de8a3c85b3 0xce42c387692229 0xb7e40b8bf9103e)) (q (w 0x164c19c85871181 0x205c16f886d10e6 0xa5c42f42df9042 0x20744b3881705be) (w 0x205440e8cf301de 0x206c07788170df6 0xb7e6308818852f 0xb7c07d82b51041)))) (q (q (q (w 0xb8640e80ef102e 0xb8442b848b0569 0x3bc40e881705be 0x207c40e8bb11026) (w 0x208450c9160856b 0x206428f898322fa 0xb8640e80ef102e 0x1014715868f1359)) (q (w 0xad2171c51f074e 0x161c04c42b585c2 0x2fe414c88208133 0x418a14cc3bd0bfa) (w 0x17040b3804b01c2 0x11e45fc80990b16 0x2ae2025c29901e2 0x239c3f88daf0d0a))) (q (q (w 0x207440b86fb0096 0xa5c07782b51032 0x3bc048404b903e 0x20748ae881b0096) (w 0x3bc40b86fb102a 0x3f540e988b48097 0x17f4606858f0b2a 0x2d3c3588f2f08f2)) (q (w 0x2d948ab8ece8133 0x1c9415080fb1442 0xb7c15b41d38b26 0x38ac2c289d8852f) (w 0x1a0c34286c5074e 0x12c14b851f0d56 0xda45834297903a 0x3b943ec8b9715d2))))) (q (q (q (q (w 0x17f48a28c0f0b16 0x20444098479077a 0xa6615b881d01de 0x1f6215ac3bd1435) (w 0x28940b5880f0502 0xa6615b8299056a 0xa5c14c896710e9 0x254a14cc811103a)) (q (w 0xb8c2008f0d079a 0x147c1d380d91bca 0x1b14077829901b3 0xa5c4c5881d0096) (w 0x3d41434297903a 0x5b40258d611ae2 0x450414b82b71026 0x3bc06c829702da))) (q (q (w 0x206402586c5103a 0x2b1c3d740d99036 0xf0423c87050d62 0xadc83a8812850f) (w 0x3a0442b429781b2 0xa66890851f1272 0xad640e82b70b26 0xa5c15a8b4f0531)) (q (w 0x207402580d9056e 0x207206cc81b1032 0x36606c82978576 0x1fea14cc195122d) (w 0x457406c42b59812 0x23343ec40d9903a 0xb8654c87f085bf 0xb8e4408feb1125)))) (q (q (q (w 0x2052172c0d91029 0x36615b80d91fd6 0x1ac412981f909a1 0x36440c41f9896a) (w 0xadc16d880e81b3 0x804408425385ca 0x94e14b80d904a6 0x8041a28f4d1091)) (q (w 0x94c15a885904ca 0x2e8c06c881d056e 0x3d12100c81d01b2 0x94e17280ef0916) (w 0xadc12991211091 0x2b9c3ec42538402 0xa04687825506ba 0x3fa440882cf1632))) (q (q (w 0x21d2140cf4501e2 0xa0442c829d03f2 0x207415b82530d36 0x80417280d90096) (w 0x4492025c81d0576 0x2074025820105b2 0x207415d82b701b2 0x3668fa880e8097)) (q (w 0x12c40e82e51762 0x30e4410404b856e 0x12e025881a83f3 0x4592100c02b10b5) (w 0x203c7a688c3068a 0x2ec415b804b052a 0xada129c811103a 0x2322140c2531946)))))) (q (q (q (q (q (w 0xa044074105820a 0x260c6ef88208503 0x94c40e82b70a36 0x2ec44078281102a) (w 0x36415b4281903a 0x20745d8828104a6 0xadc75d880e81b3 0x3fac10040d981b2)) (q (w 0x207406c82c310b2 0x80615b804b0ca6 0xb0c42c8ba310bd 0x194c40e820101b2) (w 0xac42542018096 0x164c4e485e31092 0x36415b804b02da 0x33cc43642538402))) (q (q (w 0x2e8c4344281a2ba 0x1bec40f828123d2 0x2e8c6ef88488503 0x80406c82531d2a) (w 0xa5e40e804b056e 0x2e8c42491f510d1 0xa0414b907905b3 0x3bc10080d904a6)) (q (w 0x115a077c2b7103a 0x12c06c80ef12ce 0x259c171404b903a 0x12c40e80ef056e) (w 0x364100804b05b2 0x20745d882b7103a 0x3663aa87ae8097 0x5b47ef8d430af1)))) (q (q (q (w 0x207402582ba81df 0x806356881c8097 0x1dba093c6b1024d 0x26423c80851c7e) (w 0x12c15086010d4a 0x3c72042c8b51036 0x12c30092611d86 0x3a404288208133)) (q (w 0x1804352809a810b 0x12c31b8dc10542 0x2cd414d815884a7 0x3d040ba8fed0d92) (w 0x120c12986b1169e 0x1ce43a98785116a 0x1a9431b8dc10eae 0x56602582a10c02))) (q (q (w 0x14da129c20d1c3d 0x45c44886af1d1a 0x94c0ac8f9f207e 0xb4444188b5061a) (w 0x21444688930c6e 0x12c30083d90d46 0x45e1148b4e810b 0x1d040a7876f0531)) (q (w 0x370423c8fe30ea6 0x1d643a0811721e6 0x3f8c6e087530eae 0x11e40a786370132) (w 0x21440188011012 0x21602582a10c02 0x4841f58dc3020d 0xa9454084610b26))))) (q (q (q (q (w 0x25d43908479057a 0x165437440998ea6 0x370c1f542298c7a 0x3c0c04c428180b2) (w 0x11e431b8fe30dea 0x36fa04cc04b0c02 0x264649876f12ea 0x11e431b86f51fc6)) (q (w 0x26640d804b0c02 0x2894332842322c5 0x5b40258637178e 0x21441080991036) (w 0x1dba042c7f11032 0xbc40a4099a116 0x1dc35b8f10805f 0xee423c8af315a2))) (q (q (w 0xbdc62e816d142e 0x2f3431b86650842 0x7d4025806d0c1a 0x18dc3328fe30842) (w 0x18340368479179a 0x20840258a170772 0x25d4177828680ef 0x285c17b820f1b7e)) (q (w 0x208423c860b0e0a 0x206440d808500ee 0x2b8401d87ae80ef 0x96c7e486e0810b) (w 0x1de03b87f083eb 0x122143c005102d 0x18041de81eb0202 0x205c0258a0908f2)))) (q (q (q (w 0x1dc00280110996 0x351442e40498096 0x1240b691c51112 0x12c03b80050022) (w 0x221407288968093 0x1dc00280110092 0x305c90540498096 0xa8456c8e550ea6)) (q (w 0x7b408e84f2852f 0xfac2c68e9108ba 0x12c30084791c7a 0x12440b881b077a) (w 0x1260258077000a 0x1de00181072441 0x42f2024c0491031 0x392a0f6c3b708d2))) (q (q (w 0x13cc68f84bb158e 0x3d342f78a3b117a 0xef4025860701f6 0x12602487f08533) (w 0x275a15bc5551cc1 0xb661f58015802a 0x22a172caad10b9 0xc5c042408ba45a)) (q (w 0x1d5c39c817504de 0x12c303922d0242 0x2eac230408580da 0x324c3a9876f0e82) (w 0x18dc092814d00c6 0xb9c129814c85cf 0x11c48ff8d2085cf 0x1bd47b18d2f08d2))))))) (q (q (q (q (q (q (w 0x16cc17382ef8c0e 0xb9e31b804b0c0e 0x49402c80630f51 0x41c491882c085e7) (w 0x12217cc2530096 0x2bf443f42e785ce 0x3c0c6c482c085fb 0xa8c4ba86ea8607)) (q (w 0x56404e82bd0cee 0x1adc0b743058c6e 0x18dc1a6903f1fea 0x17cc01f85f482df) (w 0xaf41bb88c4807f 0x5bc01f867b0ce6 0x2343ab87a502df 0x18dc30383051f82))) (q (q (w 0xbe402585b305de 0xc1631b804b0c0e 0x1e94303816f0119 0x18dc0258fc10eae) (w 0xb9c182804882df 0x19ec151803e85cf 0x2222182c09d057a 0x1afc42b42e585ca)) (q (w 0xb9c41043098646 0x1bd41f08b3c85cf 0x53418b815912ea 0x36fc303922d024a) (w 0x53602586b1158e 0x1c74185c0770329 0xafc39987310e7e 0x11f433d83c102ea)))) (q (q (q (w 0x25d437a900d167a 0x1ac45638dbf02b2 0x12c9168607029a 0x2b1c4b5816e82b3) (w 0x20840ac814d0d62 0x295c563414d8b66 0x53417341598636 0x6e42fc414d8092)) (q (w 0x2743d7416f8782 0xb9e31b82f88373 0xbbc31b816f0371 0x12c30382e70b66) (w 0x2dd42388e4085f3 0x33e417c826f1bc6 0x1d6438787c9020e 0xb9c3d78c930eae))) (q (q (w 0x5bc17b806d0242 0x16cc17786070c6e 0x53402488210096 0x2140b4897482df) (w 0x2b1c0fa8c5d245a 0x181c6df82f70d62 0x5bc410804b00da 0x21602485b3029a)) (q (w 0x300c12f8657007d 0xa720a6c67b08ee 0xa1c042416f8d3e 0x74441040858096) (w 0x25d20e8c3d90096 0x48b46df91e7167a 0x7460e8808484bf 0x2140e891c50021))))) (q (q (q (q (w 0x499c15e40118096 0xa760b787de850f 0x2140088299101d 0xa4c6e680490b66) (w 0xa640e8829d0312 0x2bc402485b30022 0x12c3038085077a 0x19ec68f8f3c8313)) (q (w 0x281c15e86111a0e 0xef430380191da2 0x16cc40883170096 0x4404280490312) (w 0x2b648f08b628313 0x341c56386550cb6 0x227c76986b31c8e 0x12c40f690bd08e2))) (q (q (w 0x441de8ebd0312 0x181c04281d10dbe 0x206c02580490b66 0x24c459e8ba08023) (w 0x312427591e7161a 0x48b41de8601088e 0xc8c40340498096 0x443f84085846e)) (q (w 0x3df457f8fe48023 0x92c3d741898d42 0x22b43588ac70986 0x5ac09241d1a45a) (w 0x15b440f406980d2 0x8de00f804a83db 0x7c40b424b902e 0x213400288568527)))) (q (q (q (w 0x227400288888533 0x307c0b981e2853b 0x1da46ee41738d62 0x291a177c5b31022) (w 0x33ac211875523ce 0xbe618b89ab0d62 0x217218ec20f1031 0x224a193c867000a)) (q (w 0x1942197c883000a 0x19c42298a97020a 0xa22082c61f0cd2 0xbb4760818d1936) (w 0xa8404d82bd124a 0xa5408280228137 0x207c40888171032 0x1b7c025801107b2))) (q (q (w 0xbf42c08b8c820b 0x2152144c0110246 0x440f6828922b2 0x92c4088105102e) (w 0x1a949108272820b 0x7b602582a10c02 0x11bc2dd8a4713f1 0x2f5c08e8e4907da)) (q (w 0x1a943a9848303da 0x2adc0f382a10c02 0x17ac04042898096 0x291c7e789f91642) (w 0xfb41dc84730f2a 0x4740ba8e4907d2 0x7b439c848317ae 0x1a9491687570ea6)))))) (q (q (q (q (q (w 0x12c0f382a10c02 0xc2a0f6c2890103 0x22a464f846f0502 0x1d4c4ba870f0e82) (w 0x479c91686010eae 0x2ec09042818096 0x1d5c3a9870f08c2 0x33e415f867b12fa)) (q (w 0xaf205dc04b0c02 0x2e8433d8345140a 0x2ec140864312fa 0xa543588601181e) (w 0x1a4008865303da 0x12c08291e7245a 0x194c04040bb9032 0x43f455a40818b66))) (q (q (w 0x166c29c8fcf0c1e 0x2e8445487a50c82 0x16cc35889750eae 0xaf43b48a0483db) (w 0x2e841a2900d0cf6 0x48b42d981ed0c86 0xa54025860123ce 0x41400880bb0102)) (q (w 0x1e9432081ca8103 0x25d43ab8ba11152 0x92c04088108177 0x12140ae808c8103) (w 0xfb41f483b90be2 0x1e9424184611c92 0x3a43a98cdf0f3a 0x2fb4108830f2196)))) (q (q (q (w 0xd3449288b513f6 0x34b430082a10d4a 0xd3c7c441058096 0xa9459d415d91fa) (w 0x4141798723061e 0x18c02c9171023e 0x18040ae816d024a 0x441461f415d8096)) (q (w 0x118409081070002 0x72e3a0804b0c02 0x1d040e580031755 0x2043ab87530e1e) (w 0x1c9c03b90f28397 0x6fc3d987bd0e7e 0x1adc7ff8ccd0b36 0x1bbc37586770ce6))) (q (q (w 0x41430086431ec6 0x204008865302ba 0x194c08281cb0096 0x1de040822b0022) (w 0x207a082c123103d 0x13441ca855115ba 0x20640828815179e 0x205c15e867d0022)) (q (w 0x2040ae8077062a 0xbe203bc0110ca6 0x20403b8105a45a 0x1de12580110ca6) (w 0x207a040cc831121 0x16489c415d938a 0x1cf43a187010f12 0x2d8401d807480b3))))) (q (q (q (q (w 0x19ec33e8ec50bee 0xef43008195057e 0x8446eb403b8096 0x3ec49288b52442) (w 0x17da0dfd22d1d7a 0xc6c33d8ec500ea 0xfa400d82c1057e 0xef4300800100c6)) (q (w 0xa1a031c04b245a 0xec03ac31b23ca 0x48b40df806300b2 0x3af43008019077a) (w 0x180400c815d0096 0x1dba01dc0770096 0xb0415188fd20e2 0x18040c88e671f2a))) (q (q (w 0x1660258c5d02da 0x2743b785eb1a21 0x31415e818f00c7 0x16439182a519f2) (w 0x1b40fd82f70242 0x12c62e816d0c02 0x17c45d040598782 0x51c612897503c6)) (q (w 0x7ec17b8059245a 0x5b4034860100da 0xaf202cc04b18ba 0x30fc612867b2116) (w 0x1de02586010506 0x1de03b80990f5d 0x2660c790711f29 0x16e403b922d1f41)))) (q (q (q (w 0x1a40b68059217a 0xbdc04c812118ba 0x12c300806d03f6 0x1de35b859a80b3) (w 0xa8c73385af00c5 0xf043d781210ede 0xbdc03681fb0132 0x1baa031c04b0c02)) (q (w 0x2b842f8808d00ee 0x432c1bb837b0f4a 0xf041dc87af00c6 0x1b40fd809918ba) (w 0x18e02c804b0c02 0x1ebc15e867b187d 0x5d405781e280ef 0x1e2c33f873b0bda))) (q (q (w 0x25bc47a8ffb0a82 0xa8c17a908b1cce 0x317404e876f0c82 0x2640fd807700b2) (w 0x1064300806d0242 0x12c0318aa1217a 0x12142058d84811b 0xa0c6fc87072272)) (q (w 0x1d4c3c4879d0f3e 0x34b411590cb06f6 0x42f45508419011a 0x1dc02c8c5d00c6) (w 0x1b4090809903f6 0x3f2a031c04b0c02 0x1e94320859b0812 0x1d5c4ba86ed0dd6)))))))) (q (q (q (q (q (w 0x18c18b83130d62 0xbdc0fd805900ee 0x180404c806d0242 0x12c32982930096) (w 0xbf202cc03b0022 0x2040b381691eee 0x10340248c2718e6 0x643298c490b26)) (q (w 0x106444f858b08ca 0x180485e89290962 0xbf2024c04b077a 0x982031c081238a) (w 0x48b4523873b04b2 0x241466a87c91f2a 0x6432980631c8e 0x18e04c84190096))) (q (q (w 0x20644e28f7710fd 0x3b4c6838063140e 0x6462e81670b72 0x106444f858b08ca) (w 0x180485e89290962 0x1640258049077a 0x2492008c0110076 0x1fc201dc8b50422)) (q (w 0x13bc6e840118022 0x18047144049862a 0x3afc88f40598096 0x641de8aab057a) (w 0xf9a031c04b0c02 0x1de237855d213a 0x20635882d313c1 0x12c30080190231)))) (q (q (q (w 0x16c56c408d862e 0x1d5c02dc04b0c1a 0x12c30680191ef6 0x1ac0fd89308133) (w 0x183427586a901d6 0x13ac3ca80990096 0x183400c8c49088e 0x433204cc3bd0096)) (q (w 0x645238e0f1c8e 0x1d643c583bd0096 0x1f1c494821281d7 0x40468392551492) (w 0x183400c8ad91fa6 0x1aa208cc3bd0096 0x264405808100d6 0x64624844709d6))) (q (q (w 0x2061de804b0c1a 0x26612b8b3d06f9 0x1f3c36786451319 0x3ac3ac84070202) (w 0xef4025860d0232 0xdbc33140818102 0x41c5b240eb97de 0x4665ee86628203)) (q (w 0x57608f80350249 0x21e20dfc2e51105 0x11fc0a441cb85fa 0x7b600181068293) (w 0x19dc3b8831f0579 0x20e43708bdb0f2a 0x57403941fd83fa 0x32842dc8719024a))))) (q (q (q (q (w 0x14184889280e7 0x1972109c29d037e 0x1d645f7916317be 0xc080424b9f82) (w 0x24c464f846c8203 0x1444c4259a196 0x32443d4261910a 0x39d442d428190de)) (q (w 0x10e33b80428507 0x5b408f85330249 0x6ac4374289902a 0xc7c11489608357) (w 0x624424429d8aa6 0xa8c20f829c8313 0x1c2453682c10cee 0x94c04e429d857e))) (q (q (w 0xa843528637116a 0x446a6881284a7 0xb4e73a88108547 0x94e02585fb04a5) (w 0x2624129809b1035 0x26e02582930542 0x12c2fd82e70609 0x370c1e442538c6e)) (q (w 0x11ac0fe9081167a 0xb9c12986f508ea 0x7f6008804b0bf6 0xaf404f830d1c41) (w 0x3de204fc6910d12 0x154c4f886db061a 0x134c268841f0aa2 0x27c33b867d1f6e)))) (q (q (q (w 0x206c30f86910d12 0x440fe82d285cb 0x29c402582930136 0xa8c40b409b8096) (w 0x20540fec04b01ca 0x76c05882bc85db 0x256c74581250cf6 0x64431b804b0c06)) (q (w 0x1bd423a80b085e7 0x18dc301809d04b6 0x19dc2db8af28163 0xbcc05882bd0ef2) (w 0x2c6173829d0322 0x139c025860305da 0xa0a14ec0110136 0x440fe829d05ca))) (q (q (w 0x180c05888768507 0x6cc02140b18096 0x164c8008f2115e6 0x18dc02586030162) (w 0x139c14182928087 0x10c73a40b18096 0x840588b7d1516 0x12c04d860303fa)) (w 0xa8c14440438022 0x4402180e909ce 0x137 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,17114521721),(3,140201960611880),(4,100609676443681),(5,68010194880095855645499537),(8,10201145397),(10,3320792278522472734729),(12,66527433515093),(14,66498889919009148279898245),(15,14429438073),(16,17114497145),(17,64987585124560023427915816),(18,66498447197157976790220944),(19,140203907424377),(20,968391031631585332),(21,16174981321),(22,96768634191912),(23,64987585124560023898038325),(24,7822320310543424069684),(27,20937876534428526660670805463234060313),(28,172884214058002178283541249954970136281120),(29,3691421741),(31,272378244329916717751710613544),(32,3914970567321262461349009656774719),(33,76470166459323387407147033),(35,96766151139368),(36,571992890495377453),(37,983093),(38,968391031362994228),(40,12953108532),(41,896316392411824168),(44,38388006850636207131893804),(45,2576175538527085484812447072559145),(49,37782510923162415285108789),(52,53331213099025),(55,257517825259743560169148317712),(56,563012082338471968),(57,21103462062050184710677888805879545860),(58,8389042221),(59,37782769222615993248432188),(60,77077212224096680593768593),(61,84121834545192),(63,110510113611816),(64,2535578525322088799673047746707497),(65,118209782145048),(66,1013416029232005144),(67,84121834528808),(69,309501634506926831462938378244),(70,38388006891176301567680565),(71,10268180532),(72,14363033724),(73,110511187370024),(74,7379346223155702169641),(75,8301994206005082398760),(76,3837238055043657490473),(77,626462645249575403508465991705),(78,38387970060725903742582828),(79,1139540453801500722),(80,6751837129488111837209),(81,76473450416678704054173736),(82,37783101264014817041391641),(83,105561505325109),(84,16711876734),(86,171523084407756925817779771394780966518825),(89,487786460479108347909240356937),(90,138551350452277),(91,64986515060297305875529779),(92,572019281593229344),(93,21104029971996478525300412592486203436),(94,38387564205352826578477073),(96,123703179010133),(100,123709488275657),(101,824226905892225049),(102,9076766458799291662377),(103,968374535534575763),(105,84122639949876),(106,9334953287748799856712),(107,10000425012),(108,314474551308696521685982322694),(109,117107988783156),(111,95668518723636),(113,11006746723),(114,139102516093015),(115,117108257234996),(116,436884901674262553),(117,3746693992184592522024054772058648649511829520),(118,16174981192),(119,38386973832963681216176153),(124,38085000673021548472754201),(127,391843407506776071),(128,688320655740280225601519927301),(130,572025879669514293),(132,824242854582886440),(134,9408708772935536533544),(137,900773256150458393),(138,968374534258720808),(139,123325376035417760293781601),(140,123314603051298775049650224),(145,1139543211977138389),(147,110016935620937507559350313),(148,132501419229224),(149,37783101264014817041489945),(150,38386936975519726260879436),(151,64987142326163054724718632),(152,4686017983608754085929),(157,9298167925025503092800),(158,562980193548214313),(160,9298167936027263213632),(162,9298239993615932465245),(163,68723033874473),(164,4169459613798484008977),(165,1148557008301678808),(166,11510719344381511334038668125154589514499451355176),(167,34155991763769905492959237),(169,37783064275938982014337068),(170,9372081013107238641757),(171,7969862718693047320616),(172,68727060471853),(173,37783064370525570110726185),(174,2147688455),(177,1819489987813892140),(183,1148549861475885239),(185,4686036001853406519304),(191,2535600816101699329326913209835545),(193,38083524748825525051768854),(194,123705863905296),(196,76472860093849495893770294),(197,869298094457749544),(204,1085491219684401305),(205,1783494176009527342),(206,309521886191328365325746511916),(207,85233956170207278378991634),(208,139104395796673),(209,1824008432324231172),(210,11611185204),(211,9076811512392449597590),(212,11074052148),(213,76472860093842343162609704),(216,237713202851774116047855476780),(218,4685981954811332263977),(220,2576173062041326379509284994359302),(221,158475065629483205501621837831),(223,963838496421363776),(224,212945334089298137266373591064),(225,11073388584),(226,100617059360808),(227,96218475716648),(228,100616522227752),(229,954831297166606400),(230,6752071343057886617641),(231,1013428127551135879),(232,21104030014091880027232141266433458217),(233,38386973832969728664444953),(235,16979255381),(236,123709488275609),(238,122407318197095717618630660),(242,2535581006340987696144941712883756),(243,572025875844210733),(244,160950945486684026669115842564),(245,508963939007782991),(246,10256777044238822064133),(247,96768164659240),(248,468400752277372933),(249,91270472073256),(250,38387896287282397079478280),(251,96768030212136),(252,136904298799230),(253,572014330435149832),(255,220455974060076),(256,1769592),(263,4686035998006323879961),(265,58335319934425313177157696),(266,68727664771117),(267,21103948817592915165494936686861557784),(268,4686035998007196393489),(270,130303738839080),(271,55312968442330208312623145),(273,76472675504756587238326320),(274,609131789255712106652380577924),(275,8338811121961370976389),(276,572024230469443663),(277,4362559541),(280,118211795820640),(281,819751900882960424),(282,30239925592079),(283,14429438005),(284,1013427027905683604),(288,257513593392104541819395899417),(289,1017903684128612437),(291,8117490733720175542417),(292,26296350424623101667254297),(293,1416266118938264118004581759313980293044863008),(294,1139543212849635529),(295,8302034751048126169233),(296,1139528365683712054),(297,314474250848147064053674917928),(300,1416229364620416470272166362690491355026948113),(302,1085463728470687784),(303,314474553079782120492894699573),(304,1080933187922559062),(306,123708011692072),(308,11953873010817193541636),(309,4169459613796336648237),(312,4169432557562143907857),(313,4611933745547038752772),(316,314474552268048816757071593516),(317,106114751782952),(318,311987186397950438711348264985),(319,132503030849576),(320,8855450583501760004168),(322,900767757921230873),(323,68726724984885),(325,166074079865079588576507910836727935344644),(326,1148557009375428791),(327,119989097609474187471429636),(328,72542928739268188256788544),(329,8456708182),(330,132504104607784),(331,2555893122877587100591103934668804),(332,819724409534857270),(333,36574175435395738733453337),(337,1139528917520154677),(341,9372053975568166846516),(342,12282388532),(343,12550823988),(344,12013690932),(345,6161757496309298044935),(346,136902620020760),(347,4612194978517702336585),(348,959366781020323864),(349,2039832),(353,136902150586440),(354,103366039732276),(355,103366039601204),(356,97867541938228),(357,846774597487591476),(358,103365100077108),(360,4686017978110793146393),(361,139095737696320),(364,2109593453377239134821559449468997),(365,391859901724811289),(367,1148541614803320848),(368,15101239320),(369,1144037464882528343),(371,572019282062778413),(372,37782510945685360687185945),(375,1085491219684565056),(376,34088551882759),(379,571987392802922521),(381,571992890830880815),(382,1013426472713093184),(383,12819341489),(384,5111711973284187454607561032073269),(385,2213848004917117386756),(387,1139534415212847257),(398,8264713370898394423321),(400,4575067281746565644332),(401,139103321989175),(402,16711753814),(403,864760405808562240),(404,12685107252),(405,139100906020916),(406,16980091054),(407,1008875593884500054),(408,12953559092),(411,1013428677709996168),(415,16980090932),(417,4021678473083544305710),(430,106115690905654),(434,968380035038740532),(440,563003285842657312),(450,1080947481573662744),(451,391853303916847126),(460,314474553374961560216091942956),(477,9076766462650870865972),(479,7969961830873352577159),(483,314473646348316744244521140240),(491,19647369106217581253271556),(494,3837337145229770563589),(497,869299194304798760),(508,37783064370514574189068313),(509,76171514195253017483747380),(510,37783064348007572443684917),(517,1567320846489067599),(518,224306412503116),(531,123708011151415),(537,9408911456361728368806),(547,69827377684559),(549,68010121106633659432599604),(551,77077211823223531830173737),(554,90167269097557),(555,1144046810798473288),(560,1787969185918369801),(561,12952436760),(577,1787959292192882713),(580,2535581007550171734135710301929516),(584,1139547609486663704),(590,129753378685013),(596,990910679573143686),(598,572024226576769071),(621,977398229745565748),(625,74355948493304302285168775),(629,4686036001855420047430),(633,67625804152854),(634,2555893124389851323875048970166297),(637,999917878962077846),(644,16711868629),(651,136903627563032),(656,572010484829167648),(659,563017030140862524),(663,9187487472685860585624),(675,1148541614333436064),(676,628947897159993720095716720790),(678,7933032307332046069895),(689,1567320846489067604),(690,68725852823612),(692,139102583955577),(698,140204713058519),(699,4686017978109585072153),(721,9408852907918848819360),(739,74357239909522245437104278),(759,445904195556909081),(773,4612194969170645196841),(780,4575296993365510701100),(789,4686036006805034426433),(812,5608247083309310836769),(840,129757539377205),(850,572014330972094511),(873,37782141844153106822406162),(875,1139548160517480500),(882,609134509375722241865087606921),(890,572019282062999599),(893,8322211925),(896,213856219611140),(897,216055242866692),(898,62127776063529),(899,218254266122244),(901,213858904293420),(902,222652312633348),(903,3318039),(904,224851335888900),(906,21762140573662811898560516),(912,3252503),(913,3173083187703512612868),(914,51682885181459),(915,3350807),(918,3318043),(919,3350811),(927,3219749),(928,3252517),(933,13422764137),(934,3350823),(935,216057927548972),(937,217707194990636),(938,572025876515356719),(939,222105241501740),(940,224854020571180),(947,216060075294796),(948,12953329760),(949,8855337975369738035254),(955,103366374359080),(956,50583239622709),(959,121508719140917),(962,3252549),(964,3318085),(967,3252551),(968,3318087),(970,222657145061452),(971,1139531664957341729),(972,217709342736460),(974,3318097),(975,3318109),(977,2662693),(978,3318111),(983,2213848004917117394950),(984,10773137257317104132100),(988,8892344071655152361618),(992,140202833862860),(1000,81373725884456),(1001,1148518522240204950),(1006,1013428127551528985),(1010,62128984023081),(1030,46732801024005),(1041,8892312547007516442757),(1043,15101255800),(1045,1144024264971591785),(1050,9150598488138068787264),(1052,572019281593229374),(1055,508954592017981508),(1056,562985690569449504),(1057,1459209714809741316),(1058,3837170492802037260324),(1105,1080963974248079414),(1107,423386198628032553),(1108,69827377741886),(1111,69825297276990),(1112,110511187443849),(1114,4026982453),(1115,12953264180),(1118,51682885574678),(1119,314455812589526081664652034054),(1121,47832447057945),(1122,69827176570942),(1124,139105000104156),(1127,572017630178107414),(1128,51682885394454),(1130,34088551882774),(1132,6174728277),(1135,972894631594893445),(1136,2576138397907649428783172820516908),(1138,1139547611097366728),(1139,977347095474798616),(1141,140204712886460),(1142,1013430326977044532),(1143,14295834736),(1144,14295834777),(1145,1787976884513071108),(1146,3542202753600629358668),(1147,106113677393944),(1149,139650661326940),(1150,69825968087087),(1151,544997684701429808),(1152,977365238222078024),(1155,968384434159108228),(1157,38388006967750691788636218),(1158,4685981960860726591535),(1160,1013428127148482695),(1161,572024229194113079),(1162,10805780544),(1164,10268876852),(1165,6752080354658409496663),(1170,3691421732),(1171,136905774579798),(1172,57180443779151),(1173,139104395952316),(1174,1139543210366345404),(1175,16980287540),(1176,3320765255823988736044),(1178,8302003217600303005720),(1180,16711876791),(1181,12617670708),(1182,117107988676660),(1183,1085473624209555496),(1184,68726725288021),(1185,990910129816936500),(1188,10773137257317372592132),(1191,139102718173331),(1194,15089679859869974413318),(1199,139100503089204),(1203,2089209),(1205,69827377504303),(1206,10805780576),(1207,3542202751401538994252),(1208,1013427024415604872),(1209,4058752118410801831991),(1210,2361467000100808409132),(1216,5704810547),(1220,69822679760943),(1223,118207768879236),(1224,792724803009544232),(1225,100615582834820),(1226,864775246732394560),(1228,119861063303365),(1231,117108257235078),(1233,508942496181854240),(1236,562979093835259945),(1237,69827377725500),(1240,571992890495336480),(1242,571992890495352870),(1247,3394583760066339667993),(1249,1139542655241158743),(1250,139096341798996),(1251,1017930077441392789),(1252,4685909891719199383577),(1253,4685909891719199383593),(1255,900803498021822473),(1256,139102583201876),(1257,314474551308673998739841744921),(1258,4686036002406316826706),(1259,3320792278522472734724),(1261,139100905914420),(1263,100615246479400),(1264,572010484829143110),(1266,34088551882790),(1269,1148557009375469783),(1270,10000318516),(1274,7121267467952397320345),(1276,69827377856604),(1277,571992890495377446),(1279,4464440864348328763409),(1280,132504104657056),(1283,68725651284021),(1285,68010194893611054184792209),(1286,4612122903329531928601),(1291,4169401049959085973529),(1294,30240126844950),(1295,139104395731121),(1298,508960090515644448),(1301,4686036006802416959543),(1304,4685909891720541642777),(1305,130300517498972),(1306,68723839262773),(1307,123709420413013),(1311,116556353568855),(1313,68727664648261),(1315,4132561606655657492524),(1316,4132561614353581309996),(1321,1112505669616173108),(1324,4169432588350818664516),(1325,31435465893738775279116313),(1326,14905541237433698803765),(1327,16980295801),(1330,12685000756),(1333,1139534414206214216),(1341,1139548159443697837),(1343,69827377619015),(1345,553996086185402441),(1346,9298113876332685008950),(1349,1144053407936053374),(1352,7896161326732369723446),(1354,2576123530838933611215395311788050),(1356,15101239449),(1357,107763146588212),(1358,572017630178107433),(1359,14295277620),(1361,391851654649405462),(1362,391851654179528729),(1365,68725651243061),(1368,1013430876733325513),(1369,139100905013300),(1370,72846488431829686724542526),(1371,68723436609589),(1376,1135039063399170237),(1378,999917329071923353),(1379,563017031214342189),(1380,4649007398023202455628),(1382,436884902009708561),(1384,508960090515800137),(1385,9335047914476721348704),(1386,97866803617844),(1390,1139543211641438261),(1391,972895731307806868),(1393,2535603291679103700820683603165228),(1394,495453139454443542),(1397,1148524018590162996),(1398,16711950551),(1399,139100100599860),(1403,1148550409083887656),(1404,6752080345311486861385),(1410,16980385966),(1413,959370087005102132),(1414,4685972943763988234284),(1415,572017632795410470),(1416,495453138313469993),(1417,972869339471618183),(1421,103366643712052),(1422,1085473625820364840),(1423,9408979012007151345824),(1424,69827377872990),(1425,9408924968811622949024),(1428,314474551271816547086895587374),(1430,90169886793780),(1431,1107986125593821207),(1432,972865490711134341),(1433,139099228020788),(1435,572019282062852134),(1438,57179302780975),(1442,103363288014900),(1443,90170222338100),(1444,139105000104124),(1447,69827377897566),(1448,124807187562548),(1449,124805576818740),(1450,563017027993190445),(1451,9335065929974206136480),(1452,508963937396793361),(1454,9372062992111659311189),(1456,47834259333142),(1457,495453139454468134),(1458,238718269719232517),(1462,9076662876009137332276),(1470,7896161332229927927872),(1471,15053106167432971141196),(1473,1139533865389334624),(1474,4685981949313774182441),(1478,1139543211640528949),(1479,14295441480),(1480,3136270780844275187716),(1481,8855337958878606925848),(1482,123709488275508),(1484,11953909041263882600452),(1486,65289927034751441219420222),(1488,69827377872958),(1489,16711950537),(1492,1080973869852729385),(1496,2039991),(1498,824242854582960260),(1501,9408924968811891458255),(1502,999917878962077875),(1504,1139528367697477686),(1505,4462657519994195737160312458649670),(1506,136354542051413),(1507,4169401060404647960601),(1510,4169432588350818648072),(1511,46733808074805),(1512,2140020493476518051844),(1517,69825498669118),(1518,1837530776884428881),(1522,508942496047636512),(1524,59929558425677),(1525,544997683157966889),(1526,34088551653395),(1529,572010485097603104),(1534,468428242014363689),(1536,69822679752751),(1539,7969898751338826875013),(1542,4686036006805034369101),(1543,12953329680),(1553,2292184663456304618860934349520912),(1556,2576143337577404545406726624821264),(1559,76471974546469242857127960),(1561,468412848314703913),(1566,68725651284027),(1567,57181181501447),(1568,22542136057861),(1570,3837305613436785328133),(1572,69825095983177),(1573,84122438541352),(1574,69825297080375),(1575,69825297129531),(1580,572024229395554336),(1581,572025876515348512),(1582,40134926139417),(1583,247720521641435143),(1585,122604070346814),(1586,990910129817288756),(1587,131954818097257),(1588,4381532826993512702689191240474662),(1589,972895723387936791),(1590,572024229395554366),(1591,69826370846779),(1594,68725181653069),(1599,4648863265240792809516),(1602,7969961829224622252167),(1603,21104030014091880470053096371689832492),(1606,1139540462862188716),(1608,328793012119568409),(1612,549710667369640007403244544041),(1613,132503634845736),(1614,139104395690171),(1615,1824027674583752780),(1616,1783495277937418316),(1623,117110941712436),(1626,8892303531561723240583),(1627,212949263467218826628199448582),(1629,468404601037856804),(1633,8191327264457543311495),(1636,968384433085423656),(1639,549493036985049138),(1641,98531513050716736928202824),(1644,37783064370525570580521001),(1646,468428241007689735),(1648,57181181976655),(1656,16711868569),(1660,3557064723),(1662,68725986992210),(1669,972895729965523097),(1675,8191327264458147291289),(1676,140204444491929),(1677,4685756755037546512428),(1680,69826572435518),(1683,468396903651024903),(1685,16577495204),(1687,4686031508153813434415),(1689,139104395690148),(1690,55313042283380487353983049),(1696,1013427027100229785),(1700,1842020078028251140),(1701,5608368711287790272536),(1703,16711868617),(1704,689133216293068936),(1706,11946467380),(1708,7896161326732369788982),(1710,563001636575420442),(1711,563003285842878496),(1715,8892344075504382976160),(1716,6376087637),(1717,38388006891179600975142974),(1721,6862981519123384008744),(1724,7969961814378463568007),(1725,77077913344503165864124569),(1729,495453138514796551),(1734,129756667912356),(1735,468412847844827158),(1736,9076770979996205965462),(1741,572025878461554743),(1742,16711950489),(1744,1013428677710028948),(1747,139104396001444),(1750,4686035998007800373303),(1751,1139529467276443801),(1752,4685909891718528049174),(1757,38386973868998526354579500),(1759,69827377897534),(1760,69826370822199),(1761,4764934151),(1764,123709756711113),(1767,7969714099905612644361),(1772,123709353918617),(1773,900819989153259574),(1774,1085491219684565152),(1776,9076798003793396162695),(1778,110510717607976),(1779,139104395993140),(1780,140204713058356),(1783,7969952790685863157800),(1785,968391028141760564),(1788,468412297619251205),(1789,1008923422640382048),(1791,628941248031092350388593606804),(1792,7969952807179208827016),(1795,21442154643463),(1797,91816201044038),(1798,7969952794534355320872),(1800,972865490711134248),(1801,819745301262811176),(1802,959367336950964276),(1803,544996032749428777),(1804,139653010940109),(1805,572019281391706153),(1808,1139548160517439581),(1809,1148518521837371432),(1810,572025878663061566),(1811,37783101318059662709833774),(1814,869296994543566888),(1815,4685909891720541560857),(1816,508942495712092196),(1818,38386715538020300621275180),(1819,1148524020133732499),(1820,88859885105833825941127174),(1821,37783433377475084505653318),(1825,123709689569481),(1828,37936842579973),(1830,8302034750497363517593),(1835,414377900197355526),(1842,14905261975772955222054),(1843,29140413915141),(1844,118211795820692),(1846,69827377741871),(1847,140195182403647),(1850,139101173841992),(1851,572025879736885335),(1852,572025879535558743),(1853,4685909891718528180249),(1854,4132561616001506328620),(1855,74355911599816155940028456),(1857,423386197419933721),(1859,309514329667076999896604573728),(1860,436896996973273113),(1865,7969817682696907849860),(1868,4686036006805034360880),(1876,15053106176229332672544),(1878,8855396532612066312278),(1879,1837521980522930254),(1882,38388006958735794878496812),(1885,391853303446970393),(1888,33539064520742),(1889,57178296033327),(1893,6644531285),(1894,563003284903239712),(1896,68726725025845),(1899,47832447107091),(1900,563017029335531597),(1902,88255421988844984502124548),(1912,508963937866604583),(1915,307043285955930541509908742220),(1916,563017029805154349),(1917,999917878961578119),(1921,4027015221),(1922,123709689569425),(1924,53332622811168),(1925,4612194960923569856553),(1929,8892344072205713907872),(1930,1144037465621504206),(1937,14905261978522136944672),(1938,3837359664329499680836),(1940,60480119267366),(1942,495453137306722326),(1943,69822679785519),(1945,1139543211977023664),(1949,67103352950413652806238343),(1950,3542193746401240399948),(1952,4686036006805437251688),(1955,100615582687284),(1958,391847256133115929),(1962,572010484829167689),(1964,34088551882793),(1966,29017540449518823783596048),(1967,819724955532304406),(1968,544965794703155208),(1969,572025328839942191),(1975,51682885427219),(1976,7969961814378463568008),(1980,46733271146501),(1981,572025878663061551),(1984,4685941416916590977065),(1985,1842007985816510510),(1987,563003285440045109),(1988,436884902143983641),(1989,4685941407570742140969),(1993,34088551784470),(1997,69827377856572),(1999,572025879736623159),(2005,124257968168997),(2006,38385424153325907137044505),(2008,37783101264013718066831385),(2009,68723436593188),(2010,34088820334630),(2011,69827176439887),(2012,4648863265240792793127),(2015,1787959291387576345),(2018,3837283095438514528281),(2019,8302034749398523125920),(2024,14942425702990713929806),(2025,68726724976693),(2027,38083524775852071021019158),(2029,2576175538829759688598221079699511),(2035,138544975421525),(2036,15100813376),(2037,6510272597),(2038,4612235519711716900941),(2041,1819524072808636460),(2042,572019282062917694),(2046,9076811514592278274198),(2047,67627347935270),(2049,47832447131667),(2053,57180443566087),(2054,57181181829167),(2057,9076694401208206639236),(2060,47831507476487),(2061,508963938873499696),(2064,4612194982365254754352),(2066,436896997912944672),(2067,572025877991931983),(2072,7969930299079092658311),(2074,37782363340203724858834988),(2075,88859885087828774354337832),(2079,572024230267854903),(2083,562985691106353184),(2089,120411020501140),(2091,499938595462111254),(2094,508960090381033489),(2095,83568722632727),(2098,14362312789),(2099,562985691710447648),(2110,35737685041193),(2111,1783487578738401321),(2115,2039934),(2116,1639378441399410732),(2118,1139534963693428788),(2122,139104395755684),(2125,30240126869509),(2132,140204444410057),(2134,38388006873149258003284014),(2138,37782068178787746623897644),(2140,30240126869526),(2146,4169450606598088564777),(2148,139103322218702),(2149,1819489987679658030),(2151,309519165997400627436425879556),(2156,1085473625820594321),(2158,10805780496),(2161,69826572410967),(2165,37783101322570959925256240),(2166,51132995616845),(2169,10773191302162571132932),(2171,139104395952292),(2179,3837359658831538847752),(2183,3579096243397382823961),(2188,38388006895683750760710169),(2192,391843407708102681),(2193,139101174472756),(2195,314474552378742799696000426028),(2197,66526292647977),(2198,66528037494869),(2205,571992890495377449),(2207,1139543211104600252),(2209,35736879570961),(2211,124807321936022),(2213,572019282331172905),(2217,122608030015634),(2219,53332421566486),(2221,16979746868),(2222,16711950549),(2223,131404123218092),(2232,35737685041184),(2235,119860794851527),(2241,2535578531971291479010751478612009),(2243,562985691509088288),(2244,247727118711201797),(2245,571987392802971689),(2247,563017030140936269),(2250,1139508573870653492),(2255,9076662876008936013876),(2256,1139528367697231896),(2257,16980295892),(2262,131954817966121),(2266,571992889958408224),(2270,2576175538829759720132764454305838),(2273,495453140192845903),(2274,117106310848599),(2277,436884902009765913),(2280,123709286195287),(2281,9371959417022582866041),(2282,123709421158521),(2283,123708011634800),(2284,104465886683271),(2287,2535603291679989189576067904028716),(2289,117110941868084),(2291,69827377405997),(2294,1842040971433844782),(2295,37783101264014815430705177),(2296,4686022496006152257583),(2304,1139528367697559616),(2306,9335065929974407610528),(2308,1121506265894813760),(2312,123709555384467),(2317,508960090381541455),(2323,14295408692),(2326,8389091381),(2330,38388006891177951707627582),(2331,4686036001855554265096),(2333,544997682218082321),(2342,135800693096500),(2343,2576175538527085489315496675680300),(2351,139100167544884),(2352,61026586763311),(2354,21103948817592915276193415527628349464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613440 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a2058c5690095 0x468a0fec86b0df6 0x2a2a04dc09b0162 0x11d412540b18042) (w 0x18dc5f288ff062a 0x92e025860304de 0x12c3018cf91529 0x5745c8809e8507)) (q (w 0xa2642588510c3e 0xd148a38da71035 0x49407881db0702 0xa240c6816d023e) (w 0x4412582830546 0x44ec0b691b51882 0x27a144c09b0086 0x187c43b83951302))) (q (q (w 0x22140c6802b212a 0x3bc125828310d6 0x44144816d236a 0x88a04fc09b0086) (w 0xc541878c7f0476 0x9bc5f28381061a 0xa64445828d110a 0x2c407480e50b0e)) (q (w 0x12c301816d046e 0x10e021809b013e 0x8c442c8a6b10d9 0x18dc699881a8137) (w 0x2624186818d013a 0xa8445a89250076 0x2e443d882be813f 0x2d243bf88c881df)))) (q (q (q (w 0x206c30f86910d12 0x2e62111c04b0bf6 0x1c043c481a3018a 0x316077873d0e86) (w 0x19cc670841d12dd 0x34bc37a890d0dde 0x18dc12988fd1ec6 0x27c11184e705a6)) (q (w 0xbf204fc09b0396 0x2e0c0df80c101ca 0x27e025809f01df 0x25d43c4884311c1) (w 0x3ffc69741bf8eae 0x7ec0dc42238366 0xb9c31b800100c2 0x2f3a0dcc04b0c06))) (q (q (w 0x88a0dfc09d037e 0x6fa111c6370c06 0x6e4111809d1e06 0xbdc169863705ce) (w 0x27c04d81cb0c06 0x26e02580ef09ce 0x190c0d98f63161d 0x84c193409d8c06)) (q (w 0x12c07784e70136 0x1adc66789128137 0x17b42438425081a 0x27e4fd82a10c82) (w 0x238437786732385 0x4622077c34d207e 0x18dc30c809f02d2 0x392400b856301de))))) (q (q (q (q (w 0x3e0c386879d0f3e 0x2fb4178822b2196 0x12449288b50d4a 0x26c27382a1069a) (w 0x38e432083c8802f 0x41c5b2867b007e 0x1e4438780030002 0x8ac3a787470eae)) (q (w 0x30fc70385f68007 0xa94386803f9b86 0x1cf400190f30cf6 0xe11587570e16) (w 0xfc39187150241 0xb0433d82a50326 0x45c418a8169057a 0x139c00b80038006))) (q (q (w 0x5e00880430136 0x334c2cd878f0f69 0x19cc35b85f30886 0x190c1a786eb0dde) (w 0x12dc2cd88ae807f 0x6c32087a509a6 0x24940f480ef0eae 0x8ac01f834d0092)) (q (w 0xfc00b80030093 0x44021809b09ce 0x379428c8336802f 0x21ac43b8519129e) (w 0x12c4e2804b1706 0x12401f8002813f 0x5c5c1809f0182 0x44021809b0096)))) (q (q (q (w 0x5e6fd88788007 0xfe799827f1609 0x5c140812310d2 0xc2fd80110086) (w 0xd406240178096 0xd608f8125101a 0x206c25087dd2409 0x59c40c81ab0a1a)) (q (w 0x440218017006a 0x5e02580030bf6 0x3944e1803f03f9 0x17ec00b8b83102e) (w 0x44021804b0006 0x321446f80cc8007 0x213c28384bf0d42 0x21a200bc86d10f2))) (q (q (w 0x32440a403f8312 0x44ec00b803f0093 0x107407540178136 0x9bc31b914b11fe) (w 0x43245c6403f8c06 0x204c01f881b0fba 0x41f440c87570f3a 0x27400b91430456)) (q (w 0x21aa00bc04b0136 0x5c4e8403f81aa 0x5c5c18a370096 0x4402580430006) (w 0x224c06488808007 0x8e200bc00510ea 0x390c2e587c102a2 0x222c475814b163e)))))) (q (q (q (q (q (w 0xfc0728ad30a32 0x12c00b80b11706 0x12c37d8292802f 0x440218003002e) (w 0x3ffc3744003903e 0x27e200bc6430366 0x22a45ed890b190e 0x1c840f6403f9742)) (q (w 0x3284039815d023e 0x3fb459081490b72 0xfc4ba863f23e2 0x10e8f3922d0d62) (w 0x21d2039d22d1651 0x220204dc86b000a 0x4ac1fc409d8042 0x12c2fd8116813f))) (q (q (w 0x493c01588148163 0x1d643ab80b11036 0x2adc0f382a11312 0x2c602582931026) (w 0x205a062c60f1b19 0x17ec02140d59cd2 0x23bc021c0b10096 0x2c600880031026)) (q (w 0x33f42ad91df1281 0x448f38043102a 0x2c400186b11f6e 0x312021c04b0526) (w 0x2747d98fd3031a 0x83c04d8c7f0096 0x472c82380e9045e 0xc5c0b68f87141a)))) (q (q (q (w 0x12c00180110086 0x463c0e980728087 0x3dec2c9820f1152 0x443c14b40b18d62) (w 0x6f41508b6509ea 0x31605880fb143a 0x17d42df822d21d5 0x1d6471c863b09da)) (q (w 0xb0415f831b0cf6 0x5743a68d490026 0x17ec754811f024a 0x2dfa074c04b245a) (w 0x1c9409f40eb8aba 0x163425d86b30a86 0x41c7138118820f 0x1cb43ad827501d6))) (q (q (w 0x45e3ac87570e16 0x7947788f290579 0x12c91685fb0b76 0xf8c3ec41198c76) (w 0x2c40b5881106ba 0x45c08c8aab061a 0x17ec0f5922d02d6 0x10c02580c501d2)) (q (w 0x31600181590006 0x3a62c889290b81 0x27208bc0ed1035 0x12c7f580b101da) (w 0x4400180c51036 0xc021809f0086 0x27e17788688087 0xf22062c049102d))))) (q (q (q (q (w 0x1e4416a85f914fe 0x9cc52e800116ca 0x652000c2a11312 0xafc39f87270202) (w 0xf2433d878d0f26 0x1cc53f8dc3201a 0x36fc03a800104be 0xa4c02585fb0c6e)) (q (w 0x12404f40018096 0xa541c740499032 0x48d40b383451022 0xc342ab855f0906) (w 0x262445a83fd0ea6 0x12491680750542 0x27e000881b102e 0x59c40c8d671025))) (q (q (w 0x190c590858b006a 0x48b4024809f0176 0x440d881700ea 0xc021804b0526) (w 0x151c41040018022 0x212201ac8110ed2 0x203a024c85923ae 0xa2a04fc81123ae)) (q (w 0x3cbc0f3835116ca 0xa847a680fb0bde 0x2d944a441018d62 0x97c80684ed0cf6) (w 0x103491687410eb2 0x2d3c5638fed0f32 0x17ec6df90e30c6e 0x40402584470d62)))) (q (q (q (w 0x216c8eb8a908247 0x304024812b8056 0x40402584e71032 0x22d2080c1231036) (w 0x2122091c07504fa 0xd442c887502de 0x194c896809d1032 0xd608081230096)) (q (w 0x2c72024c04910d9 0x52642f835d0ed2 0x1240a480c10255 0x139c02580351036) (w 0x4400081010246 0x31a000c0430006 0x17ec31540358972 0x53415e40498096))) (q (q (w 0xc5c768822b00ea 0x28d4024804b0bf6 0x224c013888c8093 0x124082402790da) (w 0x30408b809c8203 0x12408080270096 0x4021804b0022 0x31440940278006)) (q (w 0x31606488168093 0x3de403a87550605 0x440138049062e 0x10c40c80030002) (w 0x12601088208003 0x404d832f018a 0x12c0088043004e 0x4406288128003))))))) (q (q (q (q (q (q (w 0x18241378e98804f 0x8ac3aa8153206a 0x12c503855f00ea 0x406a021c815062e) (w 0x2ec7f6896f04b6 0x1d43588637169e 0x27c0258609245a 0x9c40a80430b66)) (q (w 0x3eb2013c0030002 0x10e492808b03aa 0x1d4013909b095a 0x9e00180010d62) (w 0x1d484d918b0085 0x1e3c1e4825e8087 0x15c5908fed1942 0xfc4ba81730c7e))) (q (q (w 0x8a4304922d00ea 0x206402bc04b0d62 0x22e021831d11de 0x83c02b8cd91029) (w 0x44000808b1032 0x402180270006 0x9e00888130006 0x54a021c31701b1)) (q (w 0x1cc6df405780ea 0x1ac456390190086 0x19c7f68f5c80e7 0x7d431f91f10b32) (w 0x10c13c80731cda 0x2b1c3049019245a 0x16cc47786b10096 0x47440254067a242)))) (q (q (q (w 0x4013881300ce 0x2062033c0110006 0xc01380670162 0x19e0258293004f) (w 0x1ce4d48677158d 0x1d61608fab050d 0x3f1c2c58b2f09e1 0x203c03a83171fd2)) (q (w 0x12cc34790312242 0x2ac425486850d26 0xe9c6e48e430af6 0x30404e80010a32) (w 0xc025802700ce 0xb8a03ac0111026 0x45a045c04b0042 0x19c03a808b0022))) (q (q (w 0x4641244011804e 0x20648f780731556 0x403380750022 0x41c71340278006) (w 0x7fc075872b0d96 0x19dc33d87e50eb2 0x12c30481eb00e6 0x2f4483f81e28117)) (q (w 0x182409080f50e0e 0x408204fc04b2032 0x31a058c40d17ba 0x1cbc3888143097a) (w 0x76c08e91570162 0x22c73382bf013e 0x1cc304901903d6 0x9c189804b23de))))) (q (q (q (q (w 0x19c03a80111032 0x2c32000c0030002 0x1d5c64f8b211aba 0x600087f08007) (w 0x64008c4b513a9 0x352a033c6fb004f 0x31ac58840758df6 0x3772045ce1b2172)) (q (w 0x43c0ab409f830e 0x2c60008e110216 0x203c00080971021 0x31670680008177) (w 0xe32063c18b10ad 0x22d40bc8345061a 0x32600085931152 0x8f2058c1790161))) (q (q (w 0x8d47619261167a 0x2d206cc2a1037a 0x206a05ac04b01ca 0x3f5c479814f15ee) (w 0x66c1b982a10002 0x36401d88b51042 0x204c0258601077a 0x2d402580e5103e)) (q (w 0x23541a2826481b3 0x61c28e80c501e2 0x2d406c88190002 0x2d600088f1102e) (w 0x470081090189 0xef403b806281b3 0x1d2c18b881300c7 0x36207ac8110096)))) (q (q (q (w 0x147440780d982f6 0x2d407a88190002 0x23c402580e5103e 0x2d440740f58002) (w 0x208457b80008203 0x382c219410581ea 0x2b942c586790c6a 0x41e1de88bd16c2)) (q (w 0x4261b380f11026 0x388c8a383b1044d 0x267c625800f0212 0x40868e3706ce) (w 0x59c18680c68213 0x296416c8ecd00ee 0xef415b847903d6 0x41408488751132))) (q (q (w 0x25c40c80b50996 0x25e00080f50202 0x38dc6258047001d 0x319c4158295021a) (w 0x3d40258101012e 0x12c072881f0002 0x11e40b800111e2 0x211c42c81e70731)) (q (w 0x212204bc04b1cf2 0x36b418b8ddb00c6 0x18e023804b012e 0x216401dc03b00b1) (w 0x108c0964059908e 0xc5c7cd89ab1152 0x25e02c84cb069a 0x16404b808d1091)))))) (q (q (q (q (q (w 0x39440f804700c6 0x31243b340598096 0x190427590370e8e 0x376c4248b21077a) (w 0x18e02585930192 0x206405d803b1025 0x1641b9804700c6 0x16602580e5103e)) (q (w 0x3ad4893872d033d 0x22d46268a5d1f6e 0x1bb473c81e71ede 0x162031c5930d62) (w 0x204a02cc00111e2 0x362046c04b1a6a 0x23440c80010a3a 0x44788059008e))) (q (q (w 0x205c02580e5103e 0x1665ae8880808f 0x12c02380071041 0x19c031884a811b) (w 0x12c0238593231e 0x2062031c08d0d62 0x11c0318067a3a2 0x18e02380910096)) (q (w 0xb60e2802d13e9 0x3e1c433893f052a 0x44b440c80931132 0x22048e980590df6) (w 0x12c02380070d46 0x2df2003c00100c6 0x164c025885b0022 0xc5c29388148023)))) (q (q (q (w 0x1c35880470022 0x46023804b00ce 0x24202cc60115f1 0x24fa008c0470022) (w 0x11c4348093005a 0x164c48d881b052a 0x12c00080631a6a 0x164c0138011000e)) (q (w 0x12c03380070096 0x16473a4027808e 0x1bec0e585931236 0x441b98027103e) (w 0x12c0238063000e 0x12c00f8007902e 0x9e47888748023 0x408d89890381))) (q (q (w 0x1c273834d0542 0x460088811101e 0x1c00085150161 0x1c0588000805b) (w 0xb4011850b008f 0x4400080070096 0x18e2888818805b 0xb40038001008e)) (q (w 0x466480118022 0x384749402d800e 0x142c0628def025e 0x44088804b0046) (w 0x312a011c0070002 0x4408886a10dca 0x2062023c0070002 0x3dc2033c02d0046))))) (q (q (q (q (w 0x44033804712da 0xb401180070002 0x4016802300c6 0x203c89d8007800e) (w 0x12c27382931022 0x142c28a802e8023 0x16c407090528047 0x364402580050002)) (q (w 0x2b143508111097e 0x267c6ff402d8002 0xb60168010808f 0xf3c2a484510805) (w 0x12c002807d1986 0x18e00081110d42 0x2b34784831504b1 0x19e00391b50fb2))) (q (q (w 0x19c046c0ab21b9 0x3c044813302ce 0x313c29c854b019e 0x345c6c8858b0b62) (w 0x408886a1000a 0x19e00880630096 0x1f6405e88231035 0x3c099808d000e)) (q (w 0x19c26284c71162 0x44000811100c6 0xe54269881480c7 0x13fc2a484b30a9a) (w 0x34406e8907001e 0x18c02580050002 0x4400081110d42 0xb40178811005a)))) (q (q (q (w 0xbea008c8190096 0x8da016c00704ae 0x8c00040118022 0x4640c804b0022) (w 0x1c83e802d0f5d 0x3c47af82928047 0x144402584e7026a 0x18e000801102f6)) (q (w 0x1052033c1d90001 0x5ec2888a0b048e 0x10dc64640898002 0x454c20a8203040a) (w 0x25400681cf1e76 0x740b2815f0112 0x15fc2ea400d8b02 0x14447fe81a71c86))) (q (q (w 0x1a84000811102f6 0x207a00ec01100c6 0x1c186800d062e 0x44409986a11ffa) (w 0x36000817b0a22 0x205440f81d1024d 0xb438587bf1026 0x226003822b20fa)) (q (w 0x206c05b826f0565 0xe5c2058add12de 0x20545e78779072a 0x22436285811026) (w 0xaf401181ff0f5a 0x4442d9822b20fa 0x1c01684e70002 0x19c00e800d0096)))))))) (q (q (q (q (q (q (q (w 0x3611b801100c6 0x168420a8b57103d 0x5ec28881391df6 0x8c186810f039e) (w 0x41f400780330086 0x406880dd000e 0x139c1498011001a 0x12a006c8110096)) (q (w 0x3600680070c06 0x9430782210bbd 0x3ad418689f902c2 0x2c8491681470f5e) (w 0x68440f4011800e 0xcc00681790022 0x162c0038017196a 0x14541e7810f09f6))) (q (q (w 0x3c5470c801f0002 0x16c42a585490d06 0x1403e840308a2 0xf3c08784fb0096) (w 0x203a008c0010a2a 0x43c27d858b1c36 0x1c0008515079e 0x12c27382931036)) (q (w 0xa008c8190022 0x3abc40f85bd18ea 0x4fc7db8da70dce 0x1cac33985d71622) (w 0x1d6440a8cdd007a 0x6340c788bf03fe 0x6dc7ac81e106a2 0x1c0fd82a12172)))) (q (q (q (w 0xc0688dce8007 0x3c4603800f017e 0x340bc880f2172 0x447880070a2a) (w 0x18dc04580068007 0xc40d880f002f 0x139c14980010a2a 0x66440c80110096)) (q (w 0x5a001c001001a 0x4001881b0a2a 0x12c2738293101e 0x3428a8d0a8007) (w 0x1c30180030002 0x12fc6d740038096 0xbc02540118002 0x142c008401d8006))) (q (q (w 0x207c1838819003a 0x291a008c00d0002 0x27e402a8395220e 0x3c4075813315be) (w 0x4c402d90b90eb2 0x40bc881301c2 0x462c09e8003001a 0x8e265804b000e)) (q (w 0x4011809f1031 0x460088653001a 0x400e81991031 0x142c0084023801a) (w 0x139c14980010046 0x5c40d40118096 0x7440c40118022 0x4008850b0a22))))) (q (q (q (q (w 0x203c02584e70526 0xefc6c880468023 0x1a8428584bf158a 0x42d9802f0222) (w 0xc006804b000a 0x33200bc8190022 0x61c2888b311af2 0x1a840068007002e)) (q (w 0x3600080110222 0x3430680031025 0x205a001c04b000e 0x36001804b238a) (w 0x25540754011814e 0x23444f09027007a 0x242c8c1867d054a 0x3e6c8c783490aaa))) (q (q (w 0x389473c85931356 0x408d8f7b0d62 0x203a00bc317000e 0xc40b40118022) (w 0x164c7b786d28007 0x200ec0072316 0x3f43694023971e 0x1c09e82a11fae)) (q (w 0x103200ec01d116a 0x5c476690251abe 0x8bc39881e300d6 0x27940c887110e02) (w 0x740d788451dae 0xa8407f80010236 0xdcc0018023000e 0xc01d8022803b)))) (q (q (q (w 0x20845918d7a804b 0x206c000851d030e 0x44012801d1032 0x15ec16f402d801a) (w 0x428e800716b2 0x940008b8f1042 0x4400e8819005a 0x1d9a008c80f001a)) (q (w 0x15740b8873303d6 0x408d8ad1144a 0x28fc001401d856e 0x2662008c04b0022) (w 0x15ec0054025a0a6 0x26403b80568017 0x1c0018317077a 0xb640c800d0046))) (q (q (w 0x8c23c822b0159 0x1cc00882cf002e 0x1c0018819005a 0x2043f14017801a) (w 0xd141be826d04ae 0xc04022820905d6 0x2c342869312e2 0x266426f8993001e)) (q (w 0x15ec90890530762 0x44070817b1bb2 0xc072800706e6 0x147400683170096) (w 0xb600088f1002e 0x2c8c78985a30829 0x1a4c2718970805f 0x137c4c9800f0d0a)))))) (q (q (q (q (q (w 0x38428e83b12422 0xce2bd80011bb2 0x3c2c1a280170022 0x5e003800d005a) (w 0x11ec03583bd07d5 0x1f82016c003000e 0x2454008802d1402 0x5c011881b0002)) (q (w 0x2804408402d9032 0xb440d800102ee 0x1f62016c0170022 0xee003802316b2) (w 0xd7403c80f1020d 0x742c588211022 0x2ac011800d1cee 0x44167802d0076))) (q (q (w 0x40018819002e 0x350400c8994801b 0x5c00680110002 0x173200ec04b0006) (w 0x2eec247886718c6 0x14740198025068a 0x15ec6ec80e102f6 0x440008d4110ca)) (q (w 0xc0728017001a 0x48ec3f040238096 0x94011800b10c2 0x3846ec8d41003a) (w 0x14740258011000e 0x205400b8001001a 0x2e02580030032 0x4006c60d171d)))) (q (q (q (w 0x600580070096 0x1e0018feb102a 0x1c40c91d10005 0x31a2000c04b0002) (w 0x892001c34d036e 0x39c0e187d1249a 0x46f984bf0a16 0x2e08882aa800f)) (q (w 0x1c7c13181f10e05 0xa9c061810324ca 0x190c4da82dd0782 0x183454e81b71f16) (w 0x18dc4674011869a 0x2cb4007401781f6 0x7dc0228019927a 0x70c14a8a9f03de))) (q (q (w 0xf3c03f8400803b 0x41d3804d0a0e 0x233c0788b9c8047 0x207a016c637069a) (w 0x277a019c001125e 0x204201dc115127a 0x401d403d8646 0xe9c6958e7e8077)) (q (w 0x43bb82ad0386 0x40e190f68087 0x41958c9c808b 0x3c2a28de0808f) (w 0x37cc9268b47082a 0x1c28589430097 0xa4025404d81ce 0x39c003850b1286))))) (q (q (q (q (w 0x1e00081c30fe2 0xa400081c30099 0x1c40b40298002 0x12e0008128800f) (w 0x23c40258dad0521 0x36b43fc404d8066 0x1e0038033009a 0x1e00382e11031)) (q (w 0x118a026cb510bbd 0x146422540578002 0x16e00083a71b92 0x3262003c057000d) (w 0x20741a688a90b16 0x1c40b80330a16 0x347c040639022 0x1c0318811103a))) (q (q (w 0x72003c0570fe2 0x12c40d400d8002 0xfac02f89d6803b 0x7ac41f806f00ee) (w 0x7415b8479077a 0x23c42658c67171e 0x2a6440c830d102e 0xb34019804b0052)) (q (w 0x207400080e70386 0x433c1eb8fb4803b 0x38c43828f610026 0x4e000826f036e) (w 0x1f3c3b391ed00ed 0x30cc1a586450f96 0xef45b185910b1a 0xa4c30681b7114e)))) (q (q (q (w 0x1b2a02bc6530066 0x1d9c2ae80770686 0x2cf433986450f96 0x16442c68c3317fa) (w 0x6dc45383bd16c6 0x194c02b80010c1a 0xa3a02bc0330526 0x1e643ca806502c6)) (q (w 0x2f0a02fcf25179a 0x164490d83b70aa2 0x184402f8df913ae 0x11e415b860b218a) (w 0x39c265881b04de 0xa4c5c7860d00ae 0x40198007003a 0x17e000808e80af))) (q (q (w 0xbc410405780ae 0x123c28e89ff030a 0x39c28e8da1082a 0x113a017c00111da) (w 0x22dc01788670b52 0x39c28e8da1082a 0xbe000860d11da 0x2d643ec8f05049d)) (q (w 0x105441085a91036 0x23b4073851d1b42 0x20645c7802f0c1a 0x1c00e829300ae) (w 0x1e3f8881d0002 0x2d5410c9067078d 0x1ac41a68f8902da 0x2214011886e803b))))))) (q (q (q (q (q (q (w 0x8a48de402381da 0xbe358886d1e82 0xbc6c6860f1e81 0x18dc5a7835106a6) (w 0x40e180331b7e 0xa4c01185fb0046 0xcc00e88108047 0x36c164401d800e)) (q (w 0x71c00c402f8562 0xa5454f81ef0466 0x40e182cf003a 0xcc3588fb71036) (w 0xe47c440199032 0xd340b68b5518da 0x64149401d8d62 0xd440348c228033))) (q (q (w 0x47c46df8637069a 0xcc358860708f2 0x1c00c80231032 0x15540598c648073) (w 0x2f1c5128ecd0aa2 0x15e000860702da 0x92031c001195d 0x14d42728ac90876)) (q (w 0x289476685510aaa 0xc9c0b68bc700ae 0xe4197922700c6 0x46c01183d90032) (w 0x401980070386 0x3a2403188108033 0x400380190386 0x2e5443540199032)))) (q (q (q (w 0x45ca88168047 0x415c55140258032 0x3ec358834d207e 0x3b402d886e8073) (w 0x19630080f880af 0x942d9805705a2 0xca012c019000e 0x217202bc2931f3e)) (q (w 0x15c0008b9500c6 0x204a033c0010386 0xcc02d803900ca 0x216201cc5b300ce) (w 0x3cf410a406380c6 0x38ec25d86390362 0xe1c5b0897309e6 0x132c30383bd117a))) (q (q (w 0x19c07d803900c6 0x642d9802500b6 0x40e180070066 0x40174019903a) (w 0x316c53f8cb6804b 0x180c04d8f8b236a 0xbe62f884118ba 0xba01cc0330056)) (q (w 0xe444292271cd2 0x1b32017c0010066 0x19dc15386cf1cfa 0x95c1bc837b05ae) (w 0x6dc6488f610416 0xcc015881300da 0x22145ca888c8073 0x4017816d0072))))) (q (q (q (q (w 0x4011886c805f 0x6402b802e8047 0x400c383402f800e 0x206c00b80368073) (w 0x230c0b6803301da 0x64003802f1d76 0xbe20e8a48802f 0x3d840fd820b1851)) (q (w 0x1b430681b71922 0x3b743d1839e806f 0x2bc7e2801b1486 0x6dc6488f61006e) (w 0x4358806d0c1a 0xcc08b801b98ba 0x204a01bc2930996 0x205c00092271cd2))) (q (q (w 0x3d0407185f480af 0x6dc6488637031a 0x15c01980370c12 0xa4c0038019002e) (w 0xdc2bb8018806f 0x39bc7414057800e 0x180c0db8f931e5a 0x3aec07d881b08ae)) (q (w 0x1c01b801900ae 0x5fc133818280c7 0x3ec0db8f2d0c76 0x1c01b80190c12) (w 0x5c02b80630066 0x5d401c873480af 0x9c4461812100c2 0x182407d81b72016)))) (q (q (q (w 0x1c01b801700ae 0x1e40e801900c6 0x5e01d80290fed 0x1fec49e81c90085) (w 0x70c15c8e1513be 0x1dc00a40198002 0xadc1de83eb107e 0x21443b5847903d6)) (q (w 0xb3440c830d0096 0x132c0738a991c2a 0x41ec81c30066 0x5c40b80190fe2) (w 0x1a84073800a802b 0x1440787f10002 0x203a002c007102e 0x3f44743400b800e))) (q (q (w 0xdc41bf80271fe6 0x1f4c186884101d2 0x2c2c30181a50012 0x38544ca8f471326) (w 0xcc15684cb116e 0x5600a87f10002 0x1a7c3e98b6d1769 0x3d1c0d280591042)) (q (w 0x415688b71c2a 0x2c40c80150fe2 0x161708005000e 0x7bc0f982ff23b1) (w 0x489c4ef40158392 0x3ab443740178002 0x7340388dba8033 0x217432c8dbf169e)))))) (q (q (q (q (q (w 0xcc02d8e691106 0x9e000922723c6 0x7347f98fed193d 0x21646df8637169e) (w 0xcc35880270046 0x26a011c00123c6 0x3b400c802301aa 0x491380170236)) (q (w 0x8e00080a08033 0x6400b91e31022 0x14003800b0002 0x3b4052881a8033) (w 0x2c00b80190066 0x39f47cd4027800a 0x18ac40d40299356 0x21bc02d888c806f))) (q (q (w 0x6347dc81de8073 0x87c18683110596 0xdc01c826f17ca 0x24420802701da) (w 0x1c0058017055a 0x491380330032 0x400591e31022 0x48f18810800f)) (q (w 0x2c00b80070046 0x2c00b8603000a 0x1e15d8005903a 0x4932005c5090009) (w 0x140e186ab244e 0x2c40b40178002 0xeb456085de8017 0xcc3628a9b16a6)))) (q (q (q (w 0x35ca00cd2270002 0x4532832904fe 0x94007801709b6 0x640008a9f0386) (w 0x40e1801709b6 0x9635680048047 0x2062013c0fb1f25 0x14012851b1396)) (q (w 0x12012c0230016 0xef46c740378152 0x9601280368073 0x239c302905f0071) (w 0x1a8c26580250a46 0xde01180050016 0x8c01b802b0509 0x47b41c140398016))) (q (q (w 0x47b45ee403b81d6 0x389c01d86d10b86 0x461c4d18d5f0696 0x2a94137816d0786) (w 0x146c28f886f10da 0x140198ebb004a 0xe400580370046 0x36c44334023901e)) (q (w 0x3ec011800d12ce 0x36002800b000e 0xac0068ebb2411 0x1c01180050ca6) (w 0x6426d400d8016 0x400681c3002e 0x1b1428f83fa802f 0x204c00080050066))))) (q (q (q (q (w 0x3400580071d76 0x457440c4007802e 0x2ec44078007000a 0x388424e4005800a) (w 0x187c6d38689067e 0x2e22a89f8800f 0x3600780871c25 0x18dc4628a831ded)) (q (w 0x207a00bc4791072 0x6600081c31666 0x1ec0f981c701bd 0x40e18b47001a) (w 0x2a1451581448047 0x1fc2012c6c51356 0x2c14940238046 0xce3018cba8057))) (q (q (w 0xde440801110d1 0x1ac44b58ef924c9 0xdc2ad8293187a 0x207201bc005103e) (w 0x63401940398042 0x207c2ad815b0056 0xae00288150ca6 0x3c483810f09fd)) (q (w 0x4254341868f0756 0x428a8b471b4e 0x34c48384028077 0x1543f78137094a) (w 0xcc0f0898f04da 0x145430181b70006 0xec0c681a90002 0x400280210056)))) (q (q (q (w 0x8401b402b901e 0x2cca015c0050056 0x35443f740378002 0xa7c00789b5021e) (w 0x448c925f22b6 0xcc0f0826d00aa 0x6a43018021036e 0x140158037031a)) (q (w 0x8c40e880f0002 0xa015c7f1102e 0x8c3f882930a2a 0x6744374033902e) (w 0xc4401f887b028a 0x1ac40128c6d16aa 0x145d4881f069a 0x43143058012804b))) (q (q (w 0x9444c809b08f2 0x145d48021103e 0x9600288148027 0x2f6c40980171035) (w 0x945d486c5069a 0x8c01580330026 0x4e40e880f0526 0x1442d81410015)) (q (w 0x1b8c16b40178b66 0x17a011c6771ffe 0x71c0f940138026 0x4e00987f08057) (w 0x386c2ca85b51ded 0x3b2c2fa40338c6e 0xee3048637036e 0xfe40288b710c5))))))))) (q (q (q (q (q (q (q (w 0x2d4403d825d13b5 0x70c5a38da7001a 0x180c7c040438002 0x94454288d880af) (w 0x139c00280571096 0x15c895888080af 0x4c00280210096 0x36b44518d588097)) (q (w 0x6627380050032 0x64440912d1131 0x3e0200cc0050042 0x36b440f89c30c12) (w 0x212c5f5885080af 0x22045f5889880b3 0x12c00c805900ae 0x6600280210026))) (q (q (w 0x1fdc4048dad00e9 0x4c00280210032 0x86c10e804c8033 0x12e00081c303ee) (w 0x5a00cc0191039 0x219c27392010386 0x22dc42d86fb0042 0x2df43018001000a)) (q (w 0x400284e7116e 0xfc00c80130fe2 0x492009c0010032 0x3b040d6899100aa) (w 0x3004106801d0642 0xd344d8837f04aa 0x5e000865302da 0x1e00081c3000d)))) (q (q (q (w 0x1c44e815505d1 0x140108025002e 0x1c542401782da 0x215200cc0051096) (w 0xa6400c800b000e 0x4c00280171096 0x2202003c0010386 0x55200bc0211392)) (q (w 0x5c0eb88d91c5e 0x28c442b40178042 0x5e01080171096 0x5b44d881b71cc9) (w 0x31040ee82930033 0x5c003816d18be 0x1e4078013000a 0x49402e863704ed))) (q (q (w 0x328464f87070ec2 0x15641908c4d1b82 0x76000820d0ab6 0x16fc2e18595137d) (w 0x2fb460080f7003a 0xd344d8811f06fe 0x76012829302da 0x3e240b182111c61)) (q (w 0x3c8c00c889904de 0x7462f8c4103ba 0x203c0b680050042 0x140098017000e) (w 0x170c2c7802e800f 0x24aa00bcc590b7e 0x942a88fe71566 0x292200cc001000e))))) (q (q (q (q (w 0x346c5ed8c6d17d2 0x1ac4293821513f2 0x640128653103e 0x1c408401d8002) (w 0x170c62c89be805f 0x127c8bb84f8807f 0x2ad48d187d90b16 0x5ac1c783450dda)) (q (w 0x1a2c340912302ce 0x436b86bd0d5e 0x1b5c29b86af007e 0xbc8918a1f125a) (w 0x16cc00c801d0c3e 0x1400980250236 0x2d4412140198002 0x12200ec0010386))) (q (q (w 0x6600c802f800a 0xcc449d8b45001d 0x64407403f8002 0x184c68d8dbe8033) (w 0x219443089ab13f2 0x842d988670276 0x207a024c001000a 0x1240008331003a)) (q (w 0x760038019004a 0x6ec383865707b9 0x346c6508bed1742 0x182410a86112232) (w 0x206c35889ab13f2 0x747f38001103e 0x4c0038019004a 0x4e00280211042)))) (q (q (q (w 0x27b400081c31ae5 0x29ec00ec20704f6 0xb34162868d055e 0x70c2a88ab31022) (w 0x423400e40498002 0x2d4415784d5072a 0x204489182cd058a 0x7600081c30092)) (q (w 0xca024cfbf0f31 0x154c36285590c12 0xec40d40339036 0x94009801d0066) (w 0x8441080070032 0x12c7164007800a 0xb1403f82af03ee 0x40e1833100a2))) (q (q (w 0x1e003880e8027 0x1ac40e18a330939 0x1fc4e340198002 0xb345a881f7007e) (w 0x70c0028331052a 0xc644e9401d8002 0x2072019c16d1356 0x12443564007800e)) (q (w 0xcfc89f403b903e 0x207c40d8001000a 0xb1a01dc0070076 0x156c000891911f6) (w 0x14ac4b386ab0d0e 0x1fc4003803b004a 0x20847aa82b48077 0x205c01d802512ce)))))) (q (q (q (q (q (w 0xee3f8800719e2 0x37a440b89c91515 0x1442d887f1a9e 0xfe00083d90586) (w 0xfe01f86fb0649 0xfc42a8d4f1781 0xfe01d8007000a 0x13600083291635)) (q (w 0x207a018c0310599 0x1c01f800511ca 0x662ad8018807f 0x353c00c88d91115) (w 0x66012855b12ce 0x64410855b0065 0x42a440b4019804a 0xb0c4088e890032))) (q (q (w 0x1c01f880f07b2 0x1a6429740198076 0x16cc003811b0d4e 0x206c01d8019000a) (w 0x400280308033 0x207c0e1833f0063 0x27b454d40338002 0x40e1807f07ee)) (q (w 0x40e180308077 0x14615d8006807f 0x156000817d15d5 0x12c0f9823f040d) (w 0x70c026803b03ee 0x205a01dc6ab0002 0x1c0288d4f1d12 0xcc7d888128097)))) (q (q (q (w 0x9402580510032 0x5b412089a28067 0xcc8d6881304de 0x14402580190ca6) (w 0x4c42e4033901e 0x12e6a790651cee 0x4c01d869710cd 0x9402580070066)) (q (w 0xee00380190066 0x401f83311021 0x12201dc0330076 0xfe05c85590aa6) (w 0x1268438e7b0649 0x156471a8c6f1261 0x99c72b804b8aa6 0x1c140da83b90782))) (q (q (w 0x18dc42c8479142e 0xcc43cb803e809b 0x12a01fc0010aa2 0x1c140da83b904ce) (w 0xfc4398479142e 0x9541c9403f8c6e 0x41746078813036a 0x1240268331007e)) (q (w 0x3f6a01fc001004a 0x2d3c606865d0b1e 0x1ac431b84791f6e 0xfc35886eb1026) (w 0x194c02491ad0c6e 0x285c1dc8a5a807f 0x1bec49386a68097 0x41743f1404d8ab6))))) (q (q (q (q (w 0x134025887500aa 0x1248d680251022 0x1c01d803f0ca6 0x203c01980510032) (w 0x432424780a2800f 0x1c0218801008a 0x416440198002 0xee00082cc8067)) (q (w 0xac201fc00101a5 0x415640438002 0x12600082ae808b 0x2bba025c001032d) (w 0x46aa404d8002 0x1560008de680a3 0x257a02bc0011e8d 0x452940598002))) (q (q (w 0x1760008c2e80b7 0x467a030c0011a35 0x48ca40638002 0x19e00090ac80cb) (w 0x2462034c00101ad 0x4198406b8002 0x1c600081c280df 0x32a039c001116d)) (q (w 0x400440758002 0x1de0008b468013 0x277a03cc0010eed 0x41b2407d8002) (w 0x2060008b6c80ff 0xeea043c00115a9 0x244400640018002 0xaa044c07100ee)))) (q (q (q (w 0xc4006832d00f6 0x200a015c07100ee 0x207c0388019006e 0xc6001888e8033) (w 0x10c01f8065040d 0x9343dc8047048a 0x33c428a80311e66 0x223c008886c8063)) (q (w 0x1444001881c806f 0x205c6788031006e 0x207c00380250df6 0xc603988110032) (w 0xc28680110ff5 0x21457687f9100a 0x1401888012342 0x9437d881f000e))) (q (q (w 0x2bb444a40118032 0xc8c28888610006 0x444468803110a 0x1bec40f80070032) (w 0xa4c44d4011804a 0x1bec40b8cf10aea 0x46844f588088033 0x1c00280191002)) (q (w 0x660088025103e 0x200c44c8d191129 0x4400c888d04c2 0x4601280070df6) (w 0x16c4e3868f0b8d 0x1428880891626 0x1ec0f9804f00a6 0x660388077001a))))))) (q (q (q (q (q (q (w 0x367400c8bc5102d 0x326c02480331032 0x1dc006807b03ee 0x943f88071000e) (w 0x660038818801b 0x17c2888003003d 0x85a001ccf1103a 0x2a7432189b516aa)) (q (w 0x474c41a86b1069a 0x6dc35180210182 0x804294881c8063 0xc00280730062) (w 0x94008800d0032 0x19f41538ae28007 0x26d44b58a7f16aa 0x1ac40db8f8b069a))) (q (q (w 0x9540f1400d8c06 0x1bc86c838f139e 0xc3f840118302 0x43b426840039036) (w 0xd4403080288063 0x19f415390b48053 0x15440f403385ae 0x2a01fc019006f)) (q (w 0x1c00288151ad6 0x1c401f8043869a 0x1184622403f89ce 0x1d5c3a983b90e1a) (w 0x7c40e4049a06a 0xfe00c8aed007e 0x934799804d22bd 0x3440a4047808e)))) (q (q (q (w 0x6401f8037000a 0x207400f8019104e 0xca006c01915da 0x1ac45aa81b712d6) (w 0xd345d08d9b0892 0xde76c896e803f 0x304021801f00e1 0x474c52f881f102a)) (q (w 0x3400c80050042 0x865d1881c803f 0x1401fc05b0d4d 0xb6c438404d80e2) (w 0x84026887d110e 0x3400f8021800a 0x205a027c0030032 0xc006834d004e))) (q (q (w 0x7e440e4027809e 0x221c75d8870809f 0x13c142881680a7 0x3400f80270042) (w 0x2042006c0190006 0x30ca00ec00d003a 0x8c37682dd18d6 0xf440f401f836e)) (q (w 0x109c02388648043 0x15443b485d48047 0x204428684a100ce 0x1434301801f06a6) (w 0x6400380230526 0x7e00e84e7001a 0x34011c0210031 0x1400d8868804f))))) (q (q (q (q (w 0x82c01480328037 0x324491b8f6103f6 0xa60db860300da 0xb5c320867d006d) (w 0x6dc3588ba11152 0xcc1a280108067 0x180c00d802910b2 0x3400c8007036e)) (q (w 0x7408d801f09ce 0x139c14980270006 0x4600c8aed103a 0x13200dc00523a9) (w 0x207200ec81d1746 0x7e00d83d90586 0x14c1618ebb102d 0x6c408801d003e))) (q (q (w 0xc00c800d0022 0x23d2001c80f1036 0x35a422186790062 0x18dc70d8e170bea) (w 0xb2006c1b70c12 0x1444329808918ce 0x33c443e80030032 0x143fe82fd000a)) (q (w 0xe1401640118032 0x194c02e80890a1a 0x7600c83230006 0x1fec42c89010059) (w 0x4224267401f89ce 0x11c41cb87bf0cba 0xee40de89310e16 0x3fd459b86750d6e)))) (q (q (q (w 0x37041a6826b118a 0x7c01080278c6e 0x7463380190646 0x440018653103e) (w 0x21c0074011800e 0xed427d8bbd021e 0x1bac2c586730be6 0x24d200ec6371a42)) (q (w 0x2bb4402802b0112 0x4600c881f0022 0x7e00c80890fe1 0x28ac186806b0075) (w 0x1cc40880710006 0xf8c5c980408053 0x23dc1a2865300de 0x3e7c59087f91b7e))) (q (q (w 0x1c63380290c6e 0x7c00180110ca6 0xd342fe801c8023 0x33c403b886310e2) (w 0x201403880730a22 0x2bb4001801f0022 0x17ec01640118032 0xc00c80210a1a)) (q (w 0x15447f485ce803b 0x4c002885b0016 0xc31b8b210b16 0x7402180190a1a) (w 0x62005c4e700e2 0x2e0058013904e 0x20540de802701dd 0xd347cf8b3704d6)))))) (q (q (q (q (q (w 0x760018637000a 0xc3298c670046 0x158200fc4e70016 0x18403387a70aca) (w 0x1c7a086130e16 0x1ac47f68b211b82 0xc6df83530c6e 0x3cc15480348043)) (q (w 0x35a414d80490286 0x204c0ff872b1b06 0x2c846e08f410c26 0x846df83530c6e) (w 0x319c273801d003e 0x4400580030ca6 0x3440a400b8026 0x2c2738007000a))) (q (q (w 0x64576881d0006 0x1c00d8018800f 0x645d1800b903a 0xfc005400d9026) (w 0x341ec800500e2 0x2c5c288168017 0xe0018007001a 0xba003c09d10f9)) (q (w 0xc843881d0006 0x1a40074003901e 0xc03e804500a2 0xc03c8071002a) (w 0x1fc402c80028017 0x360018075103e 0x1ac42ad801713f1 0x20040358062801f)))) (q (q (q (w 0x1a841b98083001e 0xc00480251082 0x2fcc400400f8016 0x12241a28e270002) (w 0x9bc304821f1d32 0x316c42086a1001e 0xc0048025236a 0x157c134400f8016)) (q (w 0x1c340d18c5d0972 0x2c30180119a4e 0x1e140078c410096 0x46d43a987570e82) (w 0x94004884118b6 0x3932007c00b0006 0x1a8402280572026 0x2041a28c630006))) (q (q (w 0x1fc400186a10002 0x1d5a000c00f06e6 0x1d0402587850022 0x316c4208c410ea6) (w 0x240128001236a 0x2c301800b0006 0x640e800d005e 0x2062006c0030a2e)) (q (w 0x353c005800d0226 0x143c49c400d8002 0x60018001001a 0x1c005912b1135) (w 0x440b4007800a 0x14845e288188003 0x1a004c0030012 0x1401280090072))))) (q (w 0x20440018bb10002 0x4028807e8003 0x60018045102e 0x2074005912b0049) (w 0x18bb10002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h51 h58 h59 h64 h79 h92 h114 h116 h122 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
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
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3931,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),(R Z1868 u116 116),(R u51 Z2655 51)⟩,⟨⟨Z178,Z4123,Z178,Z178⟩,Z1216,Z2033,(R u121 Z2935 121)⟩,⟨(R Z533 u15 15),(R u85 Z1481 85),Z2221,Z3318⟩,⟨(R u78 Z819 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u78 Z2371 78),Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3980 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),(R u37 Z1911 37),(R u114 Z2791 114)⟩,⟨(R u78 Z293 78),(R u57 Z1239 57),Z2054,(R u121 Z3041 121)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1525 u14 14),Z2264,Z3425⟩,⟨(R u114 Z925 114),Z1749,Z2409,Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4047,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1157 85),(R u37 Z1961 37),(R u51 Z2823 51)⟩,⟨(R u1 Z417 1),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1546 78),(R u37 Z2287 37),Z3491⟩,⟨(R u51 Z956 51),(R u51 Z1775 51),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3811⟩⟩,⟨⟨⟨Z155,Z4075,Z155,Z155⟩,Z1192,(R u101 Z2000 101),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u78 Z498 78),(R Z1388 u92 92),(R Z2167 u122 122),Z3225⟩,⟨(R u78 Z721 78),Z1580,(R Z2351 u14 14),Z3550⟩,⟨(R (R Z1013 u28 28) u148 148),Z1825,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3939,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R u37 Z1875 37),Z2665⟩,⟨⟨Z182,Z4131,Z182,Z182⟩,Z1220,Z2042,(R u121 Z2939 121)⟩,⟨Z541,(R u85 Z1493 85),Z2252,Z3322⟩,⟨Z823,(R Z1653 u92 92),(R u78 Z2375 78),Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,(R u101 Z1933 101),Z2795⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 Z1251 57),Z2058,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨Z595,(R u78 Z1532 78),Z2268,Z3441⟩,⟨(R u114 Z929 114),Z1753,Z2416,Z3743⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4053,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1167 85),(R u37 Z1972 37),Z2841⟩,⟨(R u65 Z434 65),(R (R Z1338 u92 92) u122 122),(R u121 Z2109 121),Z3178⟩,⟨(R (R Z670 u69 69) u79 79),Z1557,(R u101 Z2313 101),Z3501⟩,⟨Z970,(R Z1787 u33 33),Z2474,Z3817⟩⟩,⟨⟨⟨Z159,Z4103,Z159,Z159⟩,Z1196,Z2017,(R (R Z2907 u116 116) u128 128)⟩,⟨(R u78 Z502 78),(R Z1392 u92 92),Z2181,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z794,Z1588,(R Z2355 u14 14),Z3560⟩,⟨Z1018,(R (R Z1842 u44 44) u164 164),(R u51 Z2604 51),Z3914⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3966 u15 15) u79 79),Z35,Z35⟩,(R u21 Z1081 21),(R u101 Z1891 101),Z2767⟩,⟨⟨Z186,Z4139,Z186,Z186⟩,Z1224,Z2046,(R u121 Z2943 121)⟩,⟨Z548,Z1504,Z2256,Z3327⟩,⟨Z897,(R (R Z1657 u92 92) u128 128),Z2387,Z3649⟩⟩,⟨⟨⟨Z87,Z4032,Z87,Z87⟩,(R u21 Z1133 21),(R u101 Z1937 101),Z2799⟩,⟨Z395,(R u121 Z1271 121),Z2063,(R u57 Z3106 57)⟩,⟨(R Z612 u92 92),(R u78 Z1538 78),Z2272,Z3469⟩,⟨Z942,(R u114 Z1758 114),(R Z2432 u79 79),Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),(R u101 Z1986 101),(R (R Z2858 u115 115) u117 117)⟩,⟨(R u78 Z486 78),Z1352,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z709 78),Z1566,Z2329,Z3519⟩,⟨Z989,Z1809,(R Z2485 u128 128),Z3854⟩⟩,⟨⟨⟨Z163,Z4111,Z163,Z163⟩,Z1201,Z2023,(R (R Z2911 u116 116) u128 128)⟩,⟨Z512,(R u21 Z1452 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3257⟩,⟨(R (R Z798 u14 14) u15 15),(R Z1603 u79 79),Z2361,Z3603⟩,⟨(R Z1038 u116 116),Z1849,(R u51 Z2613 51),(R (R Z3919 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z3972 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1103 85),(R u37 Z1906 37),(R (R Z2775 u50 50) u53 53)⟩,⟨⟨(R u78 Z284 78),Z4164,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1228,Z2050,(R u121 Z3028 121)⟩,⟨(R Z560 u79 79),Z1515,Z2260,Z3353⟩,⟨Z920,Z1725,Z2399,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4038,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1143 21),Z1957,(R u51 Z2812 51)⟩,⟨Z403,Z1293,(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨(R Z616 u92 92),(R u78 Z1542 78),Z2276,Z3473⟩,⟨(R u51 Z946 51),(R u51 Z1771 51),Z2444,Z3755⟩⟩,⟨⟨⟨Z150,Z4067,Z150,Z150⟩,Z1188,(R u101 Z1996 101),Z2872⟩,⟨(R u78 Z492 78),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2156,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u78 Z714 78),(R Z1576 u15 15),Z2340,Z3525⟩,⟨Z995,Z1818,(R u114 Z2574 114),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z174,Z4115,Z174,Z174⟩,Z1206,Z2028,(R u57 Z2926 57)⟩,⟨Z521,(R u21 Z1461 21),Z2217,(R Z3261 u128 128)⟩,⟨(R u78 Z815 78),Z1614,Z2367,Z3610⟩,⟨(R u21 Z1044 21),Z1862,(R (R (R u51 Z2619 51) u59 59) u179 179),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3936,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),(R Z1869 u116 116),(R u51 Z2656 51)⟩,⟨⟨Z179,Z4124,Z179,Z179⟩,Z1217,Z2034,(R u121 Z2936 121)⟩,⟨(R Z534 u15 15),(R u85 Z1482 85),Z2222,Z3319⟩,⟨Z820,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2372,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4018,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R u114 Z2792 114)⟩,⟨(R Z296 u69 69),(R u57 Z1242 57),Z2055,Z3052⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1527,Z2265,Z3427⟩,⟨Z926,(R u114 Z1750 114),Z2411,Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1158 85),(R u37 Z1969 37),(R u51 Z2824 51)⟩,⟨(R u1 Z420 1),Z1331,(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1548,(R Z2299 u173 173),Z3495⟩,⟨(R Z957 u17 17),(R u51 Z1782 51),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3813⟩⟩,⟨⟨⟨Z156,Z4076,Z156,Z156⟩,Z1193,Z2009,(R (R Z2885 u64 64) u184 184)⟩,⟨Z499,(R Z1389 u92 92),(R Z2168 u122 122),Z3226⟩,⟨(R u78 Z722 78),Z1583,(R Z2352 u14 14),Z3551⟩,⟨(R (R Z1014 u28 28) u148 148),Z1830,(R (R u114 Z2592 114) u122 122),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3963 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),(R u37 Z1879 37),Z2666⟩,⟨⟨Z183,Z4132,Z183,Z183⟩,Z1221,Z2043,(R u121 Z2940 121)⟩,⟨Z542,Z1496,Z2253,Z3323⟩,⟨(R Z828 u79 79),(R (R Z1654 u92 92) u128 128),Z2382,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4025,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,(R u101 Z1934 101),(R u114 Z2796 114)⟩,⟨Z353,(R Z1256 u17 17),Z2059,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨Z598,Z1533,Z2269,Z3446⟩,⟨(R Z930 u81 81),(R u114 Z1754 114),Z2420,Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),(R u37 Z1974 37),Z2842⟩,⟨(R u65 Z443 65),(R Z1339 u122 122),Z2117,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z698 78),Z1558,(R u101 Z2317 101),Z3503⟩,⟨Z979,Z1796,(R Z2482 u128 128),Z3820⟩⟩,⟨⟨⟨Z160,Z4104,Z160,Z160⟩,Z1197,Z2019,(R Z2908 u116 116)⟩,⟨(R u78 Z503 78),Z1393,Z2183,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z795,Z1592,Z2356,Z3598⟩,⟨Z1027,(R (R Z1843 u44 44) u164 164),(R u51 Z2606 51),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3969 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),(R u101 Z1895 101),Z2768⟩,⟨⟨Z187,Z4140,Z187,Z187⟩,Z1225,Z2047,(R u121 Z2944 121)⟩,⟨Z554,Z1507,Z2257,Z3328⟩,⟨Z900,(R (R Z1658 u92 92) u128 128),Z2388,Z3651⟩⟩,⟨⟨⟨Z88,Z4033,Z88,Z88⟩,(R u21 Z1140 21),(R u101 Z1938 101),(R Z2803 u117 117)⟩,⟨Z400,(R u121 Z1274 121),Z2064,(R u57 Z3111 57)⟩,⟨Z613,Z1539,Z2273,Z3470⟩,⟨(R u51 Z943 51),(R Z1760 u97 97),Z2435,Z3752⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,(R u101 Z1987 101),Z2859⟩,⟨Z488,Z1355,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3204⟩,⟨(R u78 Z710 78),Z1571,Z2330,Z3521⟩,⟨Z990,(R (R Z1814 u97 97) u115 115),(R Z2486 u128 128),Z3866⟩⟩,⟨⟨⟨Z164,Z4112,Z164,Z164⟩,Z1202,Z2024,(R u57 Z2923 57)⟩,⟨Z515,(R u21 Z1455 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3258 u128 128)⟩,⟨(R (R Z799 u14 14) u15 15),Z1606,(R u78 Z2362 78),Z3604⟩,⟨(R (R Z1039 u92 92) u116 116),Z1853,(R (R (R u51 Z2615 51) u59 59) u179 179),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3977 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),(R u37 Z1907 37),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R u78 Z287 78),Z4166,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1230,Z2051,(R u121 Z3029 121)⟩,⟨Z565,Z1518,Z2261,Z3357⟩,⟨(R u114 Z922 114),Z1727,(R Z2404 u15 15),Z3666⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1144 21),Z1958,(R u51 Z2813 51)⟩,⟨Z404,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨(R Z617 u92 92),(R u78 Z1543 78),(R u37 Z2278 37),Z3475⟩,⟨Z953,Z1772,Z2450,Z3756⟩⟩,⟨⟨⟨Z151,Z4068,Z151,Z151⟩,Z1189,(R u101 Z1997 101),Z2875⟩,⟨Z495,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2158,(R Z3209 u122 122)⟩,⟨(R u78 Z718 78),(R Z1577 u15 15),Z2341,Z3545⟩,⟨Z1001,Z1819,(R u114 Z2586 114),Z3900⟩⟩,⟨⟨⟨Z175,Z4120,Z175,Z175⟩,Z1213,Z2029,(R u57 Z2927 57)⟩,⟨Z522,(R u21 Z1462 21),Z2218,(R Z3262 u128 128)⟩,⟨(R u78 Z816 78),Z1620,(R u78 Z2368 78),Z3611⟩,⟨(R u21 Z1046 21),(R Z1865 u116 116),(R u51 Z2652 51),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3937,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),(R Z1870 u116 116),(R u51 Z2657 51)⟩,⟨⟨Z180,Z4129,Z180,Z180⟩,Z1218,Z2035,(R u121 Z2937 121)⟩,⟨(R Z537 u15 15),(R u85 Z1487 85),Z2250,Z3320⟩,⟨Z821,Z1634,(R u78 Z2373 78),Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4019,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1111 85),(R Z1931 u166 166),Z2793⟩,⟨Z333,(R u57 Z1245 57),Z2056,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u78 Z1529 78),Z2266,Z3428⟩,⟨(R u114 Z927 114),Z1751,Z2413,Z3694⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R u37 Z1970 37),(R Z2830 u53 53)⟩,⟨(R u1 Z421 1),(R (R Z1336 u92 92) u122 122),(R u121 Z2102 121),Z3158⟩,⟨(R u78 Z651 78),Z1553,(R u101 Z2304 101),Z3496⟩,⟨Z967,(R u51 Z1784 51),Z2465,Z3814⟩⟩,⟨⟨⟨Z157,Z4077,Z157,Z157⟩,Z1194,Z2011,Z2901⟩,⟨Z500,(R Z1390 u92 92),(R Z2169 u122 122),Z3227⟩,⟨(R u78 Z723 78),Z1584,(R Z2353 u14 14),Z3553⟩,⟨(R (R Z1015 u28 28) u148 148),Z1831,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3964 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2667⟩,⟨⟨Z184,Z4137,Z184,Z184⟩,Z1222,Z2044,(R u121 Z2941 121)⟩,⟨Z546,Z1500,Z2254,Z3325⟩,⟨Z883,(R (R Z1655 u92 92) u128 128),Z2383,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4030,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1130 21),(R u101 Z1935 101),(R u114 Z2797 114)⟩,⟨Z370,(R u121 Z1265 121),Z2060,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨Z600,(R u78 Z1536 78),Z2270,Z3447⟩,⟨Z936,(R u114 Z1755 114),Z2425,Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1169 85),(R Z1983 u167 167),Z2852⟩,⟨(R u65 Z447 65),(R (R Z1340 u92 92) u122 122),Z2122,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z700 78),Z1560,(R u101 Z2322 101),Z3506⟩,⟨(R (R Z985 u81 81) u115 115),Z1798,Z2483,Z3823⟩⟩,⟨⟨⟨Z161,Z4105,Z161,Z161⟩,Z1199,Z2020,(R Z2909 u128 128)⟩,⟨(R u78 Z504 78),Z1447,Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z796,Z1597,Z2358,Z3601⟩,⟨(R Z1036 u92 92),(R (R Z1844 u44 44) u164 164),(R u51 Z2607 51),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3970 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1085 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2769⟩,⟨⟨Z190,Z4162,Z190,Z190⟩,Z1226,Z2048,(R (R u121 Z2945 121) u122 122)⟩,⟨Z558,Z1511,Z2258,Z3351⟩,⟨(R (R Z906 u17 17) u50 50),Z1712,Z2390,Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4034,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1141 21),(R u101 Z1939 101),Z2806⟩,⟨Z401,(R u121 Z1277 121),(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨(R Z614 u92 92),(R u78 Z1540 78),Z2274,Z3471⟩,⟨Z944,Z1765,Z2437,Z3753⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,Z1182,(R u101 Z1988 101),Z2862⟩,⟨Z489,Z1358,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u78 Z711 78),(R Z1574 u15 15),Z2332,Z3522⟩,⟨Z992,(R (R Z1815 u97 97) u115 115),(R Z2487 u128 128),Z3868⟩⟩,⟨⟨⟨Z172,Z4113,Z172,Z172⟩,Z1203,Z2025,(R u57 Z2924 57)⟩,⟨Z516,(R u21 Z1456 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3259 u128 128)⟩,⟨(R (R Z801 u14 14) u15 15),Z1608,(R u78 Z2365 78),Z3606⟩,⟨(R (R Z1040 u92 92) u116 116),Z1855,(R (R (R u51 Z2616 51) u59 59) u179 179),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z3978 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1106 85),(R u37 Z1908 37),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨(R u78 Z288 78),Z4167,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1231,Z2052,(R u121 Z3037 121)⟩,⟨Z570,(R Z1521 u14 14),Z2262,Z3422⟩,⟨Z923,(R (R Z1735 u33 33) u50 50),(R Z2406 u15 15),Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4041,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1154 u151 151),(R u37 Z1959 37),Z2814⟩,⟨Z405,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨Z618,Z1544,(R u37 Z2281 37),Z3488⟩,⟨(R u51 Z954 51),(R u51 Z1773 51),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757⟩⟩,⟨⟨⟨Z152,Z4069,Z152,Z152⟩,Z1190,(R u101 Z1998 101),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u78 Z496 78),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2164 u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u78 Z719 78),(R Z1578 u15 15),Z2343,Z3546⟩,⟨(R (R Z1010 u28 28) u148 148),Z1822,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3901⟩⟩,⟨⟨⟨Z176,Z4121,Z176,Z176⟩,Z1214,Z2030,(R u57 Z2928 57)⟩,⟨Z528,(R Z1470 u157 157),Z2219,Z3263⟩,⟨(R u78 Z817 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2369,Z3612⟩,⟨(R u21 Z1050 21),Z1866,(R u51 Z2653 51),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3938,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1873 37),Z2664⟩,⟨⟨Z181,Z4130,Z181,Z181⟩,Z1219,Z2036,(R u121 Z2938 121)⟩,⟨(R Z538 u15 15),(R u85 Z1488 85),Z2251,Z3321⟩,⟨Z822,Z1635,(R u78 Z2374 78),Z3637⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4022,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R u101 Z1932 101),Z2794⟩,⟨Z336,(R u57 Z1248 57),Z2057,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨Z592,Z1530,Z2267,Z3430⟩,⟨(R u114 Z928 114),(R u114 Z1752 114),Z2414,Z3742⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4050,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R u37 Z1971 37),Z2840⟩,⟨(R (R Z429 u10 10) u137 137),(R (R Z1337 u92 92) u122 122),(R u121 Z2106 121),Z3168⟩,⟨(R u78 Z654 78),Z1554,(R u101 Z2311 101),Z3500⟩,⟨Z968,(R u51 Z1785 51),Z2468,Z3816⟩⟩,⟨⟨⟨Z158,Z4078,Z158,Z158⟩,Z1195,Z2016,(R (R Z2906 u116 116) u128 128)⟩,⟨Z501,(R Z1391 u92 92),Z2170,Z3231⟩,⟨Z777,Z1586,(R Z2354 u14 14),Z3557⟩,⟨Z1016,(R (R Z1839 u44 44) u164 164),(R u51 Z2600 51),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3965 u15 15) u79 79),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1080 21),(R u101 Z1889 101),Z2753⟩,⟨⟨Z185,Z4138,Z185,Z185⟩,Z1223,Z2045,(R u121 Z2942 121)⟩,⟨Z547,Z1501,Z2255,Z3326⟩,⟨Z894,(R Z1656 u128 128),Z2385,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4031,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R u114 Z2798 114)⟩,⟨Z373,(R u121 Z1268 121),Z2062,Z3105⟩,⟨Z609,Z1537,Z2271,Z3449⟩,⟨Z941,(R u114 Z1757 114),(R Z2430 u79 79),Z3747⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4056,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R (R Z2855 u115 115) u117 117)⟩,⟨Z455,Z1341,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z702 78),Z1562,Z2325,Z3517⟩,⟨(R (R Z988 u81 81) u115 115),Z1800,(R Z2484 u128 128),Z3825⟩⟩,⟨⟨⟨Z162,Z4110,Z162,Z162⟩,Z1200,Z2022,(R (R Z2910 u116 116) u128 128)⟩,⟨Z505,(R u21 Z1449 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z797,(R Z1600 u79 79),(R u78 Z2359 78),Z3602⟩,⟨(R (R Z1037 u92 92) u116 116),Z1848,(R u51 Z2610 51),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z3971 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1102 u150 150),Z1905,(R (R Z2774 u50 50) u53 53)⟩,⟨⟨Z191,Z4163,Z191,Z191⟩,Z1227,Z2049,(R u121 Z3026 121)⟩,⟨(R Z559 u79 79),Z1513,Z2259,Z3352⟩,⟨(R (R Z908 u17 17) u50 50),Z1723,Z2394,Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4035,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R u51 Z2811 51)⟩,⟨Z402,Z1288,(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨(R Z615 u92 92),Z1541,Z2275,Z3472⟩,⟨(R u51 Z945 51),Z1770,Z2439,Z3754⟩⟩,⟨⟨⟨Z149,Z4064,Z149,Z149⟩,Z1187,(R u101 Z1995 101),Z2863⟩,⟨(R u78 Z491 78),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2144,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u78 Z713 78),Z1575,Z2335,Z3524⟩,⟨Z993,(R (R Z1817 u97 97) u115 115),Z2488,Z3895⟩⟩,⟨⟨⟨Z173,Z4114,Z173,Z173⟩,Z1205,Z2026,(R u57 Z2925 57)⟩,⟨Z520,(R u21 Z1458 21),Z2205,(R Z3260 u128 128)⟩,⟨(R u78 Z814 78),Z1609,Z2366,Z3608⟩,⟨(R (R Z1041 u92 92) u116 116),Z1859,(R (R (R u51 Z2618 51) u59 59) u179 179),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z3979 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),(R u37 Z1910 37),(R u114 Z2790 114)⟩,⟨(R u78 Z291 78),Z1235,Z2053,(R u121 Z3038 121)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1524 u14 14),Z2263,Z3424⟩,⟨(R u114 Z924 114),(R (R Z1737 u33 33) u50 50),(R Z2408 u15 15),Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),(R u37 Z1960 37),Z2815⟩,⟨Z406,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u121 Z2093 121),(R u121 Z3138 121)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z1545 78),(R u37 Z2284 37),Z3489⟩,⟨(R u51 Z955 51),Z1774,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3810⟩⟩,⟨⟨⟨Z154,Z4070,Z154,Z154⟩,Z1191,(R u101 Z1999 101),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u78 Z497 78),Z1381,(R Z2166 u122 122),Z3211⟩,⟨(R u78 Z720 78),(R Z1579 u15 15),Z2346,Z3548⟩,⟨(R (R Z1011 u28 28) u148 148),Z1824,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3902⟩⟩,⟨⟨⟨Z177,Z4122,Z177,Z177⟩,Z1215,Z2031,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z532,(R u85 Z1475 85),Z2220,Z3317⟩,⟨(R u78 Z818 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u78 Z2370 78),Z3613⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1867 u116 116),(R u51 Z2654 51),Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
