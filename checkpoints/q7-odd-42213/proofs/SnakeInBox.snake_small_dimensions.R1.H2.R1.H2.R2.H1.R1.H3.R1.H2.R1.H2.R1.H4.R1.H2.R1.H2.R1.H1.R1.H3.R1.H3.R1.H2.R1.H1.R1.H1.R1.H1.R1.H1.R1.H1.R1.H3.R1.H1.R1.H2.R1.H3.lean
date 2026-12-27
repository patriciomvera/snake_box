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
private def s2613440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139649252048936) (lf 57349) (lf 57349)) (lf 12684992677) (lf 13758931085) (lf 8523735087)) (node (lf 84122371432581) (lf 3557187603) (lf 5704933395) (lf 17114816731)) (node (lf 10256777044238822162438) (lf 16980091067) (lf 6241869851) (lf 3244321)) (node (lf 99517145063557) (lf 13490495621) (lf 53332555735073) (lf 3293535))) (node (node (node (lf 11074084997) (lf 139650191573046) (lf 11074084997) (lf 11074084997)) (lf 11879702671) (lf 16040730831) (lf 508967238012370992)) (node (lf 13758734477) (lf 12148162724) (lf 118761551708356) (lf 69827243663423)) (node (lf 119307280507017) (lf 69823350956087) (lf 68725987057749) (lf 3260715)) (node (lf 3154436103) (lf 113812943986823) (lf 15168209060) (lf 3277179))) (node (node (node (lf 13355786375) (lf 117661971955796) (lf 13355786375) (lf 13355786375)) (lf 26941055115281) (lf 53331750395921) (lf 2023651)) (node (lf 7674638247921714299016) (lf 1107989974220062870) (lf 9076770979996205891734) (lf 3219847)) (node (lf 120957017735308) (lf 140200551833775) (lf 15101305045) (lf 3211583)) (node (lf 468396903785332744) (lf 468418346611146760) (lf 7584161833) (lf 92369177608216))) (node (node (node (lf 40133852209157) (lf 138554572243056) (lf 40133852209157) (lf 40133852209157)) (lf 132503030849681) (lf 114912724066449) (lf 2039929)) (node (lf 5704458245) (lf 35738222026805) (lf 136903762026697) (lf 3195157)) (node (lf 15100813465) (lf 106115624304816) (lf 12913153249393756520526) (lf 3260747)) (node (lf 1532077) (lf 1679437) (lf 16175177901) (lf 1638472)))) (node (node (node (node (lf 1106053) (lf 123157382692916) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 1695823) (lf 132507191861423)) (node (lf 110512261111941) (lf 12282405043) (lf 14430150867) (lf 68727664902236)) (node (lf 118207768879239) (lf 12953559213) (lf 4501428942933745877018) (lf 3178789)) (node (lf 12148121765) (lf 954875284611965060) (lf 53332488618016) (lf 3195245))) (node (node (node (lf 13221798021) (lf 123158187999296) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 13893165199) (lf 1085498367919390896)) (node (lf 113811198713999) (lf 34638307680295) (lf 52232641470535) (lf 69827176546366)) (node (lf 118757994471574) (lf 11732417495893935570990) (lf 12839492374438441861204) (lf 3211569)) (node (lf 96218610196615) (lf 117661167575174) (lf 7047012391) (lf 1179664))) (node (node (node (lf 11208417415) (lf 138552693194836) (lf 11208417415) (lf 11208417415)) (lf 35737416572945) (lf 62128917192721) (lf 2056403)) (node (lf 1204243) (lf 4094124083) (lf 119311441764553) (lf 3293443)) (node (lf 120958896832652) (lf 35738356260913) (lf 139103053717709) (lf 3350935)) (node (lf 92919941079177) (lf 936859236700815496) (lf 66528037642313) (lf 109961363914776))) (node (node (lf 40134926016521) (lf 106114751766673) (lf 132506252353737) (lf 16712122584)) (node (lf 1243039678253383684) (lf 68723839311925) (lf 123709622395033) (lf 3326229)) (node (lf 106113677861009) (lf 106115489988768) (lf 140202833862875) (lf 3211601)) (node (lf 3288703013) (lf 6241755205) (lf 16980484301) (lf 1966192)))) (node (node (node (node (lf 1089541) (lf 105565330604086) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 6375989319) (lf 1974385)) (node (lf 110512261243017) (lf 12282388627) (lf 14430134419) (lf 68726725247036)) (node (lf 819738705199775878) (lf 139100905971885) (lf 14967070875) (lf 3309861)) (node (lf 1368103) (lf 5839069255) (lf 1013431976714698912) (lf 3342701))) (node (node (node (lf 2617319431) (lf 139650862661696) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 1712209) (lf 1007715)) (node (lf 44533509398537) (lf 30239925518358) (lf 51682885648454) (lf 1148555360443678910)) (node (lf 155035032051730) (lf 11732696719620923899950) (lf 123709890978005) (lf 3326257)) (node (lf 100067236438150) (lf 40136939708425) (lf 7449665575) (lf 105562780467216))) (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (lf 91880723694654925561987088) (lf 101553901350691461298487312) (lf 1728691)) (node (lf 3422740499) (lf 8254906427) (lf 136904298930391) (lf 3178761)) (node (lf 53330676293657) (lf 292768064666468384) (lf 1826911) (lf 3293509)) (node (lf 92919873962120) (lf 647245) (lf 1941613) (lf 131951596797976))) (node (node (lf 79791760605864921497911300) (lf 132504104607913) (lf 8855446076609906966728) (lf 8389615707)) (node (lf 47830433718291) (lf 11658900736126696767532) (lf 8265118743802991411352) (lf 3293463)) (node (lf 1351717) (lf 46734143692805) (lf 140202699612375) (lf 3178845)) (node (lf 4094009381) (lf 6241755149) (lf 1135039063399170220) (lf 98967321215016)))) (node (node (node (node (lf 303109) (lf 123157516910646) (lf 303109) (lf 303109)) (lf 7449600047) (lf 7449731087) (lf 62129722695729)) (node (lf 9731940485) (lf 4094074917) (lf 50583239802948) (lf 139104999932092)) (node (lf 1677910025) (lf 1564735) (lf 53332555817045) (lf 3260711)) (node (lf 3691323431) (lf 5302181895) (lf 15906660517) (lf 3342703))) (node (node (node (lf 4765048839) (lf 131954818023496) (lf 4765048839) (lf 4765048839)) (lf 35737416622097) (lf 53331750412305) (lf 811059)) (node (lf 2951695242168969052172) (lf 855784546461073558) (lf 119311441649815) (lf 9408965512754617893054)) (node (lf 12684894363) (lf 106115691372719) (lf 14832853205) (lf 3277117)) (node (lf 26940786663433) (lf 44535120437257) (lf 60480119423014) (lf 131951059927056))) (node (node (node (lf 40133852209159) (lf 136354475212896) (lf 40133852209159) (lf 40133852209159)) (lf 97318524493969) (lf 123709085573265) (lf 16712130743)) (node (lf 3556974611) (lf 16845873339) (lf 136903762043033) (lf 3244301)) (node (lf 1297089473536073752) (lf 35738154827808) (lf 69825498701911) (lf 3342663)) (node (lf 483373) (lf 1695949) (lf 1639371844329504812) (lf 1376296))) (node (node (lf 110510650499207) (lf 8855234388183685070992) (lf 8855446076609772716176) (lf 13946306041455445753914)) (node (lf 47832446984211) (lf 12953559227) (lf 1794139) (lf 3277083)) (node (lf 1315075283132653572) (lf 13758963909) (lf 1843297) (lf 3293533)) (node (lf 7315365933) (lf 15906513101) (lf 7584210991) (lf 117659019165736))))) (node (node (node (node (node (lf 155653) (lf 100067638165556) (lf 155653) (lf 155653)) (lf 15906218149) (lf 15906611405) (lf 13503584177088541343790)) (node (lf 92918464454789) (lf 3959873587) (lf 6107619411) (lf 17114816699)) (node (lf 100615582834835) (lf 106115557138605) (lf 6376087635) (lf 3277089)) (node (lf 12148088997) (lf 14295867589) (lf 53332622934096) (lf 3318163))) (node (node (node (lf 13221568645) (lf 109964048269376) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 14027448463) (lf 508966138500743216)) (node (lf 918828891648401540) (lf 103366241173668) (lf 120960574963908) (lf 69827243532351)) (node (lf 119307817394313) (lf 69823350956079) (lf 68725987057741) (lf 3309867)) (node (lf 3691307015) (lf 118210990497927) (lf 129757540286628) (lf 3309947))) (node (node (node (lf 10134610055) (lf 123159530176596) (lf 10134610055) (lf 10134610055)) (lf 62125695672361) (lf 62128917192777) (lf 2023635)) (node (lf 7674638256168252850316) (lf 9076653868811560468630) (lf 9076798002144061472918) (lf 3227907)) (node (lf 120958896832666) (lf 864796144299327662) (lf 139103322218701) (lf 3277119)) (node (lf 468400752277372936) (lf 119310502109321) (lf 8121032777) (lf 98966247473176))) (node (node (node (lf 40134925950981) (lf 139654083887216) (lf 40134925950981) (lf 40134925950981)) (lf 106114751766697) (lf 132506252353741) (lf 16712122584)) (node (lf 5704687641) (lf 68723839311931) (lf 119311307448473) (lf 3227925)) (node (lf 12953329809) (lf 106115624304800) (lf 12913288357932669026382) (lf 3293515)) (node (lf 1532079) (lf 5436448837) (lf 139104396091597) (lf 1736788)))) (node (node (node (node (lf 1204357) (lf 131953475846196) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 5436465223) (lf 140203773255855)) (node (lf 92919001391241) (lf 12550840499) (lf 14698586323) (lf 68727664902204)) (node (lf 118209782161559) (lf 139101174472877) (lf 14967087323) (lf 3195173)) (node (lf 11611185285) (lf 1630279) (lf 1013431976714764496) (lf 3244397))) (node (node (node (lf 882795696314450053) (lf 131954281152576) (lf 882795696314450053) (lf 882795696314450053)) (lf 12819226767) (lf 16040845519) (lf 1085498367919390896)) (node (lf 113261375774854) (lf 34638307581975) (lf 52232641470487) (lf 69827176415294)) (node (lf 118757524684936) (lf 96114251527134608856891438) (lf 12839492374438441861196) (lf 3244337)) (node (lf 100616656707719) (lf 117661570228358) (lf 7449894983) (lf 92368640737296))) (node (node (node (lf 13355901063) (lf 139652204838996) (lf 13355901063) (lf 13355901063)) (lf 62126769446953) (lf 101553901350691461298487368) (lf 2056371)) (node (lf 188435) (lf 8254890043) (lf 136903762043093) (lf 3318163)) (node (lf 1318945) (lf 35738356260897) (lf 14832804045) (lf 3178821)) (node (lf 97318121808009) (lf 972888033719779464) (lf 66528037642281) (lf 116558433779736))) (node (node (lf 40134926082057) (lf 132504104607917) (lf 123709085524113) (lf 2040024)) (node (lf 1243039680132431876) (lf 68723839311917) (lf 136904298930329) (lf 3211543)) (node (lf 123705863905425) (lf 1613893) (lf 123710025162959) (lf 3293521)) (node (lf 4094042157) (lf 7315497029) (lf 16980484269) (lf 2031736)))) (node (node (node (node (lf 73733) (lf 109963377180726) (lf 73733) (lf 73733)) (lf 3154436111) (lf 7449731143) (lf 62129856946257)) (node (lf 7379454313395251101828) (lf 1482805) (lf 14698569875) (lf 139104127525053)) (node (lf 963853893275631750) (lf 16980091061) (lf 16846119067) (lf 3326245)) (node (lf 30239724216359) (lf 47833655336967) (lf 1013431976446263456) (lf 3211631))) (node (node (node (lf 4764803079) (lf 116561655005256) (lf 4764803079) (lf 4764803079)) (lf 35737416622121) (lf 53331750412361) (lf 1007699)) (node (lf 44533509529617) (lf 34088551759894) (lf 51682885648406) (lf 1148555360443547838)) (node (lf 155037179535378) (lf 11732696719070832541742) (lf 139103322218715) (lf 3309875)) (node (lf 1384489) (lf 57729796874311) (lf 60480119652422) (lf 109960827043856))) (node (node (node (lf 22541129293831) (lf 138552827412566) (lf 22541129293831) (lf 22541129293831)) (lf 91882494582086001678942224) (lf 123709085573321) (lf 1126035161941164210)) (node (lf 10403111059) (lf 4501284810151336230938) (lf 123709622509721) (lf 3211529)) (node (lf 53330676293649) (lf 35738289143856) (lf 53332690034775) (lf 3342661)) (node (lf 96768366002312) (lf 745549) (lf 68727060930637) (lf 136349643374616))) (node (node (lf 79791760605869319544422404) (lf 132503030800529) (lf 8265082710607389065360) (lf 8389615675)) (node (lf 30238247673863) (lf 11658900734477227950124) (lf 9150562459341049888920) (lf 3326231)) (node (lf 29140078370853) (lf 1459208065542299652) (lf 140202699579599) (lf 3195229)) (node (lf 3020201997) (lf 3984911095072614285324) (lf 1957999) (lf 100066832859176)))) (node (node (node (node (lf 565253) (lf 131953610063926) (lf 565253) (lf 565253)) (lf 4058562945784431820814) (lf 4058707078566841466894) (lf 62129722499121)) (node (lf 11611021453) (lf 32988906012708) (lf 121510599237843) (lf 1139548160517701820)) (node (lf 18143619768329) (lf 35738356244535) (lf 68725987057755) (lf 3162411)) (node (lf 2751782919) (lf 5839052807) (lf 15906414757) (lf 3252619))) (node (node (node (lf 9597689991) (lf 136352864600136) (lf 9597689991) (lf 9597689991)) (lf 62126769446959) (lf 53331750395977) (lf 679987)) (node (lf 114910844559501) (lf 1107989974220161190) (lf 9076798002144061571270) (lf 3162371)) (node (lf 12684894349) (lf 140200686117047) (lf 16980353243) (lf 3309885)) (node (lf 26940786647049) (lf 468418346611163204) (lf 60479716769830) (lf 138548129792016))) (node (node (node (lf 40134925950983) (lf 138553498501216) (lf 40134925950983) (lf 40134925950983)) (lf 132503030849705) (lf 132505178595473) (lf 17114783959)) (node (lf 5704458259) (lf 12819325083) (lf 123709622493385) (lf 3211535)) (node (lf 1297089473536073744) (lf 106115691421873) (lf 69825498701903) (lf 3162443)) (node (lf 483375) (lf 1794253) (lf 1639378441399271468) (lf 1474612))) (node (node (lf 92919001325703) (lf 1466419) (lf 1728595) (lf 17114833147)) (node (lf 47832446984199) (lf 139101174472891) (lf 6376104027) (lf 3293467)) (node (lf 1315079681447600132) (lf 112713432342661) (lf 53332690051153) (lf 3342685)) (node (lf 11879686309) (lf 14027432077) (lf 69826572574799) (lf 123156577386536))))) (node (node (node (node (node (lf 155655) (lf 105565196386356) (lf 155655) (lf 155655)) (lf 15906349229) (lf 15906480269) (lf 140203907735759)) (node (lf 92919001325701) (lf 3691405331) (lf 5839151123) (lf 2072701)) (node (lf 118207768879251) (lf 12953559221) (lf 8255168603) (lf 3293473)) (node (lf 11342749829) (lf 13758931077) (lf 53332622934048) (lf 3342687))) (node (node (node (lf 11074117765) (lf 116561118134336) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 14966972615) (lf 132507124990160)) (node (lf 1216014783430647814) (lf 12617949348) (lf 120960776315076) (lf 69826438225983)) (node (lf 87971199107208) (lf 69823216705591) (lf 68725718556749) (lf 3326251)) (node (lf 10846928735012546469894) (lf 118211393151111) (lf 15839297700) (lf 3342715))) (node (node (node (lf 11208351879) (lf 131955623329876) (lf 11208351879) (lf 11208351879)) (lf 35737416605713) (lf 53331750363153) (lf 2023603)) (node (lf 7674638256168252850312) (lf 1531963) (lf 9076798001593970114710) (lf 3252619)) (node (lf 990895282853200012) (lf 1144019871287689390) (lf 15101305037) (lf 3309887)) (node (lf 468400752277356552) (lf 972891882211819716) (lf 8121032745) (lf 100065759117336))) (node (node (node (lf 22541666230281) (lf 139654620758136) (lf 22541666230281) (lf 22541666230281)) (lf 97318390276241) (lf 123709085556881) (lf 2040054)) (node (lf 5704687621) (lf 68723570860085) (lf 136903762026649) (lf 3277077)) (node (lf 15100813457) (lf 869299194305052832) (lf 12913288357382577635406) (lf 3342667)) (node (lf 12483674284) (lf 6241787981) (lf 139104396091565) (lf 1753174)))) (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 6376005711) (lf 131957436039342)) (node (lf 110511187435657) (lf 12148170899) (lf 14295916691) (lf 68727664771132)) (node (lf 118209782145171) (lf 16980123837) (lf 14832853147) (lf 3227941)) (node (lf 12148056197) (lf 47834058006599) (lf 8302034753247350751392) (lf 3260781))) (node (node (node (lf 1105927) (lf 136352327729216) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 16040714383) (lf 132507124760752)) (node (lf 1187857) (lf 34088551858214) (lf 47834326425623) (lf 69826371108926)) (node (lf 972865490711134344) (lf 11732696719620923932726) (lf 12839492372788973043788) (lf 3260721)) (node (lf 100617059360903) (lf 1646665) (lf 7449894951) (lf 98965710602256))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 62125695639569) (lf 101553310987325458780586000) (lf 1859795)) (node (lf 417811) (lf 4228341811) (lf 119311441764505) (lf 3326211)) (node (lf 35736342700049) (lf 35738356162593) (lf 16980353237) (lf 3195205)) (node (lf 792726454291169416) (lf 972891882211819656) (lf 62129453998121) (lf 117657945423896))) (node (node (lf 79790579942186610048679940) (lf 132503030833297) (lf 132505178546321) (lf 2056315)) (node (lf 1237015) (lf 68723570810925) (lf 136903761928345) (lf 3227927)) (node (lf 123708011454617) (lf 46734412161093) (lf 140202833862871) (lf 3342673)) (node (lf 3288702989) (lf 5167947789) (lf 15906480301) (lf 2064508)))) (node (node (node (node (lf 2483101701) (lf 116560447045686) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 5302181903) (lf 62129856946225)) (node (lf 7379454317793297612932) (lf 4094074931) (lf 1744981) (lf 139105000063196)) (node (lf 1253401) (lf 16980091053) (lf 9224371956933029675162) (lf 3211559)) (node (lf 3154452519) (lf 4899528711) (lf 1013430876934635680) (lf 3244399))) (node (node (node (lf 2617434119) (lf 117661166649416) (lf 2617434119) (lf 2617434119)) (lf 26941189333009) (lf 62127843434569) (lf 1007667)) (node (lf 2951623176328392572936) (lf 100617327796375) (lf 47834259308566) (lf 1148555359906676926)) (node (lf 14698111123) (lf 106115691405495) (lf 15101305051) (lf 3178813)) (node (lf 26940786663461) (lf 44535120453641) (lf 60480119652390) (lf 117657408552976))) (node (node (node (lf 40133315338247) (lf 139652339056726) (lf 40133315338247) (lf 40133315338247)) (lf 91882494649641645491191824) (lf 132505178595529) (lf 17114800375)) (node (lf 14161207443) (lf 12819341499) (lf 136903762043081) (lf 3293449)) (node (lf 1297071879269580816) (lf 35738289143840) (lf 69825498701915) (lf 3211591)) (node (lf 96768365985928) (lf 745551) (lf 68727060930605) (lf 138548666662936))) (node (node (lf 84122371432583) (lf 132504104607889) (lf 8855378520966094717072) (lf 8523833435)) (node (lf 47830433718279) (lf 11658900736126696718380) (lf 9150593986187843141784) (lf 3195163)) (node (lf 29139809902597) (lf 1459212463857246212) (lf 1008928926708973774) (lf 3244381)) (node (lf 7315234853) (lf 14027432133) (lf 8523751535) (lf 105564391079976)))) (node (node (node (node (lf 4630814725) (lf 136351656640566) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 14027448519) (lf 508967238281003088)) (node (lf 13758505101) (lf 103366241173668) (lf 990910679573217476) (lf 139104060407996)) (node (lf 2214797321) (lf 69823350956091) (lf 68725718605909) (lf 3195179)) (node (lf 30239724199943) (lf 12027664488512367419398) (lf 15839543492) (lf 3187075))) (node (node (node (lf 10134560903) (lf 138551887888456) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 62127843418185) (lf 67076786634802)) (node (lf 6493974569610265067656) (lf 1107989974220161174) (lf 8191327264458147414166) (lf 3187075)) (node (lf 14832607393) (lf 140200686117039) (lf 123709890928845) (lf 3326269)) (node (lf 216195324652584968) (lf 468414498119122952) (lf 8121098345) (lf 139647641436176))) (node (node (node (lf 13745036271621) (lf 139653010145376) (lf 13745036271621) (lf 13745036271621)) (lf 106114751783057) (lf 123709085556937) (lf 17114783927)) (node (lf 5704687635) (lf 16845856923) (lf 136904298930389) (lf 3244303)) (node (lf 10805780625) (lf 106115691421857) (lf 69825364451415) (lf 3195211)) (node (lf 163831125229612) (lf 1794255) (lf 16980517101) (lf 1490998))) (node (node (lf 110511187370119) (lf 3691421747) (lf 5839167571) (lf 16980599003)) (node (lf 10256632912558071889926) (lf 12685107381) (lf 6241869907) (lf 3178785)) (node (lf 99517413531813) (lf 14295834821) (lf 53332690051105) (lf 3211615)) (node (lf 12685025453) (lf 14832738501) (lf 69826572574767) (lf 131952670539816))))) (node (node (node (node (node (lf 141838207991812) (lf 109963242962996) (lf 141838207991812) (lf 141838207991812)) (lf 15906218125) (lf 8707854109071898083468) (lf 140203907735727)) (node (lf 110511187370117) (lf 11289668611578937106450) (lf 12470404365078758055954) (lf 68726792364093)) (node (lf 100615582834823) (lf 139101174472885) (lf 6376087579) (lf 3326241)) (node (lf 99517413499013) (lf 14295801989) (lf 53332622835744) (lf 3178861))) (node (node (node (lf 13221601413) (lf 117660629778496) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 16040714439) (lf 132507124990128)) (node (lf 113809185431687) (lf 1499191) (lf 1761367) (lf 69827176546398)) (node (lf 972865490711134344) (lf 69823216672815) (lf 12839366271999406669900) (lf 3178801)) (node (lf 100617059377319) (lf 113263121064070) (lf 7449944135) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 136353669906516) (lf 13355835527) (lf 13355835527)) (lf 62126769446957) (lf 62127843385361) (lf 2056419)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 123709622509781) (lf 3260675)) (node (lf 120958896783500) (lf 1581121) (lf 16980386013) (lf 3326271)) (node (lf 97318121824421) (lf 7969930299079227113608) (lf 7047028777) (lf 105563317338136))) (node (node (node (lf 40133852274697) (lf 139654889193596) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833321) (lf 132505178579089) (lf 16712122584)) (node (lf 1243022086067339268) (lf 35738221977645) (lf 136904298930377) (lf 3293461)) (node (lf 15101075617) (lf 106115624206496) (lf 123710025195735) (lf 3178833)) (node (lf 1417261) (lf 7315529805) (lf 132507057627309) (lf 1835104)))) (node (node (node (node (lf 9798992004) (lf 139650057355316) (lf 9798992004) (lf 9798992004)) (lf 7449485359) (lf 7449747535) (lf 139654017433774)) (node (lf 110512261177481) (lf 12550856883) (lf 14698602707) (lf 563017030879117372)) (node (lf 118209782145159) (lf 12685058221) (lf 14967070931) (lf 3260709)) (node (lf 810742502202318980) (lf 5302198343) (lf 1013431976714764448) (lf 3309933))) (node (node (node (lf 1543577607) (lf 138551351017536) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 8781650092566125265038) (lf 132506990543024)) (node (lf 26940249612297) (lf 34088551858198) (lf 52232641372183) (lf 1148555360443678942)) (node (lf 118757994471560) (lf 11732696719620923932718) (lf 12839492374438441812044) (lf 3309873)) (node (lf 95668787273862) (lf 44535120453701) (lf 6644359207) (lf 100065222246416))) (node (node (node (lf 7305658333200028598407) (lf 131955757547606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446929) (lf 101553901283135817486237712) (lf 1859763)) (node (lf 679955) (lf 4228341787) (lf 123709622509769) (lf 3350935)) (node (lf 53328528744465) (lf 35738221944865) (lf 16980353229) (lf 3227973)) (node (lf 96768366002340) (lf 972891882211803272) (lf 66527500509225) (lf 123155503644696))) (node (node (lf 79791760533807327459983364) (lf 106114751733905) (lf 132506252353681) (lf 8523849851)) (node (lf 30238247673875) (lf 11658630518499585720364) (lf 9150593986187843240136) (lf 3277079)) (node (lf 1008911880453030032) (lf 42336097181701) (lf 140202833862863) (lf 3277139)) (node (lf 7315267629) (lf 7315628109) (lf 139104127393965) (lf 2080894)))) (node (node (node (node (lf 4630585349) (lf 117659958689846) (lf 4630585349) (lf 4630585349)) (lf 4228243471) (lf 7449862223) (lf 62129856716849)) (node (lf 1207006484530044932) (lf 3557187621) (lf 6241820741) (lf 139105000063164)) (node (lf 2214797335) (lf 9298023808194401697964) (lf 1810525) (lf 3227943)) (node (lf 30239321546759) (lf 5839118407) (lf 1859683) (lf 3285391))) (node (node (node (lf 4764917767) (lf 123158724870216) (lf 4764917767) (lf 4764917767)) (lf 62125695688745) (lf 62128917192783) (lf 811091)) (node (lf 2951695233922430500872) (lf 105015642742935) (lf 51682885550102) (lf 1148553160883421374)) (node (lf 119859250946194) (lf 140200686117051) (lf 139103053766869) (lf 3244349)) (node (lf 22542605918217) (lf 57729796874309) (lf 57181181886502) (lf 123154966773776))) (node (node (node (lf 22541666164743) (lf 131956428636256) (lf 22541666164743) (lf 22541666164743)) (lf 106114751783081) (lf 132506252353743) (lf 16712130775)) (node (lf 945853788618670227) (lf 12685107355) (lf 119311441666201) (lf 3326217)) (node (lf 1297089471455625232) (lf 35738289045536) (lf 53332690001999) (lf 3227975)) (node (lf 385069) (lf 181425459019852) (lf 62129722466349) (lf 139648178307096))) (node (node (lf 92918464454791) (lf 8855301943827497320616) (lf 8855446076609906933904) (lf 8523833403)) (node (lf 47832447000599) (lf 106115557187765) (lf 9150593986187708924056) (lf 3244315)) (node (lf 29140078338053) (lf 117111747322053) (lf 1144037465621479630) (lf 3277149)) (node (lf 4094009357) (lf 14832771277) (lf 7584211023) (lf 109962437656616)))) (node (node (node (node (lf 9463472261) (lf 138550679928886) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 14966989007) (lf 508967238281003056)) (node (lf 13758472325) (lf 12617949362) (lf 120960776315090) (lf 2089087)) (node (lf 17593863946248) (lf 35738356211759) (lf 53332555767885) (lf 3244331)) (node (lf 3691372583) (lf 118211393167559) (lf 15839543460) (lf 3219847))) (node (node (node (lf 11208302727) (lf 139651399532616) (lf 11208302727) (lf 11208302727)) (lf 35737416605737) (lf 62128917192781) (lf 2056439)) (node (lf 7674566190327676371080) (lf 1107986125593821334) (lf 9076798002144061571222) (lf 3195139)) (node (lf 103364831690892) (lf 140200551866551) (lf 139103322218709) (lf 3162431)) (node (lf 468400752277372964) (lf 468418346611163144) (lf 7584161865) (lf 1245208))) (node (node (node (lf 40133315338245) (lf 136355548954736) (lf 40133315338245) (lf 40133315338245)) (lf 132504104607919) (lf 132505178579145) (lf 16577650871)) (node (lf 3556974597) (lf 1548349) (lf 123709622493337) (lf 3178773)) (node (lf 12953329817) (lf 869299194305052832) (lf 69825364418639) (lf 3244363)) (node (lf 1433773) (lf 14631420108) (lf 16175177933) (lf 1572928))) (node (node (lf 110512261111943) (lf 3959857203) (lf 6107603027) (lf 16980598971)) (node (lf 10256777027746147745798) (lf 139100906021045) (lf 8255152219) (lf 3211553)) (node (lf 11611218085) (lf 117111478853765) (lf 53332689952801) (lf 3244383)) (node (lf 15906250925) (lf 15906480325) (lf 8523735119) (lf 138549740404776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12c2434c3910961 0x206a435c3970aae 0x1914160486d8b7a 0xa2415e42b98572) (w 0x21be0c082a48583 0x12ca438c66f0d55 0x18cc24c487388fa 0xcf40f248758d12)) (q (w 0x18cc3554337866e 0x1f4043800e90ef 0x21ee20080a290f3 0x12ea43ec305053d) (w 0xac243fc65b0ae6 0x12da440c5b70c72 0x64c15648838722 0x1c7c0bc81dd064e))) (q (q (w 0x1b0c35e86c50e12 0xf7a442c0070d76 0x17d435448878a16 0x222e0c182a29113) (w 0x223632186490d5d 0x19f4447c5dd0d29 0x52416b81369123 0x18d415748938282)) (q (w 0x225e31d84b2912b 0x1a5244cc27d055d 0x196c25f489b8cf6 0x12f432184c2913b) (w 0x130e2b5839f097b 0x203238cc7970e31 0x1a5244fc80b0bba 0x13b441948a18c7e)))) (q (q (q (w 0x138c42348a389ca 0x1f2a451c8a31076 0x228c3e987c909c2 0x13b427588369147) (w 0x2164274883a914b 0x139c3e748a5914a 0x229645287d30f92 0x226a453c67b0d31)) (q (w 0x20c441588a98bba 0x22a43ff48ab905e 0x1d72456c7fd1002 0x1e5c3c648af8f3e) (w 0x22c60b687e68f1b 0x1a62459c307114d 0x188245ac67b0622 0x135c42648b78b7a))) (q (q (w 0x13a441a48b9906e 0x13a45cc8b909a6 0x138c412404f8746 0x18cc35348bb9046) (w 0x127245fc4b1117b 0x13a441448c186ee 0x13a43f348c39046 0x19ec34b48c58fc2)) (q (w 0x23261d184bc918f 0x1bd2465c3210d55 0x23363be86f58f3e 0x3f2467c15f0fbd) (w 0x191414f48d18dd6 0x235637580fe91a7 0xab246bc26303c9 0x1292109c2170426))))) (q (q (q (q (w 0x9c41b448d986ee 0x2376234859491b7 0x237e32a865710a9 0x1bc2470c5dd0d39) (w 0x1e0c3b146cb8d96 0x1bc60ee83d70e46 0x199a471c60703c9 0x196433348e58cae)) (q (w 0x23a6146829e91cf 0x105620a8419117d 0xa9220cc3a3001d 0xc1c34c48bf82fa) (w 0x774367872491d7 0x23b6244849e8e4b 0x1a62477c65d0579 0x19fc0f248f18626))) (q (q (w 0x23d618c835691e7 0x127a376c79b0dd9 0x152c1ef48f78a9a 0x1bca47dc53911f3) (w 0x792379c0fd0d9e 0x178c34e48fd83f6 0x1292480c54f11ff 0xa7a481c3770a96)) (q (w 0xcfc0f249058626 0xa8c32884a2920f 0x1992484c18306fa 0x57c414490b8caa) (w 0x5843f3490d82c2 0x23262b388c8921f 0x1aaa488c161024d 0x177431249138cea)))) (q (q (q (w 0x245e33e8514922b 0xf7a48cc65d057d 0x1c8c0ee491b8a76 0x247632a86668e47) (w 0x183a478c54711e1 0xff41ef491f884e 0x164c2ca84250a16 0x124c09a85149243)) (q (w 0x124e43b84b2826b 0x248e0848105001d 0xafa492c15f025d 0xa2448249278cbe) (w 0x41c081800e920b 0x57c18683689253 0x24b61c183de9257 0x49a497c37d0941))) (q (q (w 0x92c1ab4931811a 0x24d62e8859e9267 0x167249bc66f0d19 0x24ee1fa893987f2) (w 0xab249ec32106ad 0xdf42d0493f8642 0x250e24583de9283 0x24fc4a2c6351195)) (q (w 0x19ec35749478ab2 0x252e03487a69293 0x1c7c4a6c79b0d85 0xdac2ce494f800e) (w 0x1af43a5837492a3 0x17c24a9c3d70eb6 0x25562ce85a10406 0x255e17f831103c9)))))) (q (q (q (q (q (w 0xf5c003894d0ebd 0x1afc36088d0929b 0x9f414d46c1800e 0x256614482a091a3) (w 0x16724adc5590961 0x9f4156495d8bd2 0xc0418a81e492bf 0x258e2a7891a92c3)) (q (w 0x35a366c6cf0d99 0x254424c46cf851a 0x1af43a5837292a3 0x259e1eb875b12cb) (w 0x12c24b4c28f03c9 0x19bc344496b88fa 0x25be190895e92db 0xf7a4b8c1710b41))) (q (q (w 0xcd41b149738bd2 0x25de0a8858492eb 0x16224bcc2e90d19 0x7fc312497b8886) (w 0xba41aa497d8c5a 0x260634181e492ff 0xefa4c1c2e906b1 0x1ac4c2c5cd0886)) (q (w 0x262607b84b6930f 0x26224c5c27d0561 0x175434549898ab2 0x263e2218586931b) (w 0x70a4c8c23106b1 0x185434549938b9a 0x265e076811e932b 0x16224ccc4490b0d)))) (q (q (q (w 0x1744344499b8862 0x1b143618006933b 0x1b160b885a48d87 0x3dc25a499f8ba2) (w 0x63a4d1c47d1343 0xfac34449a58052 0x26a60e385a4934f 0x1af44d5c7870bb1)) (q (w 0xa724d6c3d70eb6 0xa3400749af8512 0x26ce137835e9363 0x26c24a7c94f03b9) (w 0x26c6152829f031a 0x16224dac189135d 0x110c1dd49b7888a 0x1c7e38f81dc9373))) (q (q (w 0xef24ddc6390559 0x1d7c1eb49bd80d6 0xbde17b81e48ebf 0x26fe18782fd03c9) (w 0x12644e0c6330d19 0x271601483889387 0x5e24e3c201053d 0x1aec35e89c98e12)) (q (w 0x5443ef49cb800e 0x273e04d8208939b 0x274622184490f65 0x167a4e9c27b0545) (w 0x18d435549d58bd6 0x276628f849893af 0x1af635e86bb000d 0x259435d49db81e6))))) (q (q (q (q (w 0x15442c246bb800e 0x2776079811e92cb 0x12d24efc7410651 0x19ec35849e188fa) (w 0x27962ac886293c7 0xf7a4f3c517093d 0x27ae2a489e98a6e 0x3a4f6c48d001d)) (q (w 0x18ec15849ef831a 0xe1c2d049f1896a 0x12d24fac00f13e7 0x3dc4f849f78c76) (w 0x27ee265866893f3 0x30a4fec029001d 0x15642c149ff8136 0x280e1c384a49403))) (q (q (w 0x2002502c37d0939 0x194a503c7f90ab2 0x1612504c48d0522 0x20405f4a0b8ab2) (w 0x283e4d2859c941b 0x12fa508c2050be1 0xbb43454a138912 0x22bc3be4a158baa)) (q (w 0x285e2b288af87ae 0xc5a506c0991419 0x24409742d785ae 0x28660a987a8862f) (w 0x160a50dc24906b1 0x15643f74a1d8886 0xbde18182f6943f 0x1642510c18d0541)))) (q (q (q (w 0x198a511c5170296 0x12242504a2589ce 0x264e0358992944f 0x16ca514c06b0385) (w 0x28b625a8a2b8c6e 0xd8c1b48269066d 0x13444724a2f860a 0x192c0fd829c9463)) (q (w 0x1a9a519c1ff0d2e 0x13743334a358bea 0xcd419c81e4946f 0x2c00481129473) (w 0x88c0fe82788227 0x79251dc36706c6 0xd9c1b181fd05f2 0x28fe144829e947b))) (q (q (w 0x290624785670975 0x197c08684910981 0x2916086800e9487 0x291e1b481fb0549) (w 0x292603580650f65 0x292e17c830903c9 0xda23a6c79f0e99 0x13415f4a4d82ce)) (q (w 0x18043784a4f8096 0x18dc2db4a518bfe 0x29560cc85b894a7 0xa8252bc03f0259) (w 0xd9a52cc12f0042 0xce45254a5b84be 0x25d252ec36706d2 0x9ac12f81e51496))))))) (q (q (q (q (q (q (w 0x18c42d9497594ba 0x298622e859494bf 0x19bc3534a638a86 0x299e22b859294cb) (w 0x29a622b856b0b25 0x29ae2b385350b1d 0xaf410e8107035d 0x21c0974a6d8576)) (q (w 0x29c610e836694df 0x792539c64b053d 0xda419a833904d6 0x294c25a4a7586c6) (w 0x29e6234862c94ef 0x79253dc5470d31 0x131c5094a7d866a 0x2a0601082a494ff))) (q (q (w 0x1a5a541c5d10b45 0x87c47e4a858bba 0x2a1e2fa8a6491fb 0xf02544c64f0539) (w 0x193c1504a8b86d6 0xd9c11186b0951b 0xfe42ca4a8f866e 0x1b3636680069523)) (q (w 0xbda549c0690781 0x29c415d4a9584be 0xce417b4a718672 0x12d254bc36906ce) (w 0xe442dc4a998722 0x2a7616a83449537 0x241a54fc4690c5d 0x8a415d49078682)))) (q (q (q (w 0x19ec1a086b11543 0x89415f4aa38cba 0x2a74552c2890582 0x271c1504a9d8582) (w 0x2a9e2b6889c938f 0x644554c3190571 0x2ab62fa861e9557 0x1ee2557c5f30d71)) (q (w 0xae2558c24b0492 0x241c1604ab3843a 0xa2454e829e956b 0x2ad632e8ab4953b) (w 0x255a55bc5f51535 0xf32551c2891546 0x11405e4ab988d2 0x12415d4abb807e))) (q (q (w 0x2afe2fa85b8957b 0x127a560c4470f4d 0x15442c74ac38a7e 0xc2c17d81e4958b) (w 0x2b1c11189e2958f 0xce455983669593 0x1ec4126882a9567 0x2b3633786a89597)) (q (w 0x2602567c4e70cd5 0x2b4635b86b30c0e 0x20e2569c5d312cd 0x29d256ac5cf0b96) (w 0xda254bca97152a 0x168a56bc30304d6 0x2b6e34a8ad98c8e 0x1ad635a863f0d6d))))) (q (q (q (q (w 0x130a35bc02710f5 0x196416044c3899e 0x2b7632c866490f7 0x289a4fdc65713f5) (w 0x5745064adf899a 0x28ce1888a32941b 0x2ada20ac55f0829 0x1b240034ab78b7e)) (q (w 0x1afe35f80068d93 0x772003c6c7000d 0x1c740ee46c78e36 0x77639081dc8e37) (w 0xf5a143c733050d 0x1d741eb471d8eb6 0x1cce3b083d68e43 0xf5a3adc76307ad))) (q (q (w 0x1dbc24343d78eca 0x1d763d08678890f 0x19e23b0c7a50cf1 0x1e7439f46798f46) (w 0x1b1e3ce86c68e7f 0x1b8238ec79d0e39 0x1e7c38546e18f3e 0x1d8e3cf87728e17)) (q (w 0x1afa3b2c79f0f11 0x1e7c38d46bf8f3e 0x1c863cf87208e37 0x1c32371c79b0dc5) (w 0x1e6c38b470d8f36 0x1d3e3cd874e8e2f 0x1c3a3abc79b0ead 0x1e5c396470f8f2e)))) (q (q (q (w 0x1e3cb80068e5b 0x1cca0eec79703b9 0x1e0c36a47338f2e 0x1b9e3c186e68dab) (w 0x1c1237dc7830df5 0x1e0c3a847058f06 0x1dae3c1876a8ea3 0x1e023b7c7830ef1)) (q (w 0x1e0c36447738f06 0x1d6e3c1875a8d93 0x1c4a3a3c7490e8d 0x1d2436b47138e92) (w 0x1ba63a486e88daf 0x1c1a39ec7490e79 0x1d2439847078e92 0xd6e1ad8ac88e63))) (q (q (w 0x145c3268a830d21 0xf3a3a4c4a50942 0xf7a3bcc4690702 0x1e0e2b487818ade) (w 0xa823c4c2050d31 0x23ba3cbc183051a 0x8b41a1479b920e 0x1e7633d89490d66)) (q (w 0x12143cfc3930d85 0xd5a3d0c4b3096e 0x41c00747a3849e 0xa240c082a08f4b) (w 0x15bc22b858a9593 0x1724223862295c3 0x2b9619e836695c7 0x29f21adcac706b6)))))) (q (q (q (q (q (w 0xda41b1825d04d2 0x2b9e19c836694fb 0xd8a574c36b0945 0x17cc354435b86b6) (w 0x2bb60a8897a95d7 0x2bbe240847f1299 0x23ca578c4430781 0x23ce34e869903fe)) (q (w 0x2bce0ca819b129d 0x79257ac67b0d65 0x1b0a134c26904ba 0xc641af4af781de) (w 0x244e2aa891295f3 0x2bee21b843f07ad 0x2bf608f82ab0385 0xd6257fc6a50b0d))) (q (q (w 0x1c3774b018496 0xaba582c1011607 0x1e3c2ed4b07822e 0xa141574b098eb6) (w 0x1262586c0ef1617 0x15542c24b0f8a32 0x196c57a4b118a32 0xcb40ed83309627)) (q (w 0x1f7419d87ee865b 0x2c562b883de8663 0x1ce258bc63b055d 0x2c66179873983ba) (w 0x16da58dc0070dc9 0xe7c43f4b1d8332 0x23062a488c0963f 0xac2590c6350559)))) (q (q (q (w 0x10fc2c44b23832e 0x2bde0798af6964b 0x1872593c06b023d 0x58c3d44b298bea) (w 0x2cb629085889657 0x2cbe363873505dd 0x7743a14b318596 0xb1c59ac32f1667)) (q (w 0x1a445988688966f 0x2ce6264849e9663 0x1ae259dc6730d19 0x43c5224b3d8cb6) (w 0x83410786a8948b 0x83410786ac967f 0x82c5908b3e9683 0x1b1c3934b21841a))) (q (q (w 0x1d9a5a2c2551687 0xc9415647678e3a 0x5c44e94b478506 0xd841818ad093a7) (w 0x18e42db4b498676 0x83410582b29697 0x2d3e10682ac969b 0x2cea5a8c1eb0d21)) (q (w 0x1d443974b5385c6 0x2c6e58d80ea96ab 0x16ca5abc0370b6d 0x2d6e2088b59882e) (w 0x2d5a5aec307147d 0x1b0c3954b57806a 0x2d8618c82ac96bf 0x1b0c3bb80db0a59))))) (q (q (q (q (w 0x1aa25b1c75f0e66 0x122459c4b658652 0xa8c32586989673 0x1aaa5b4c30716cf) (w 0x2db618e8b6b8cee 0xd525b7c4890945 0x174434a4b7185be 0x2dd603583be96e7)) (q (w 0x156c2c3840f0d4d 0x2de618e835496ef 0xf025bdc0cb1635 0x15c4ee4b7d888a) (w 0x2e0600c81c096ff 0xb025a8c1ef16a1 0x15444384b838cbe 0x2e1e18c86aa970b))) (q (q (w 0x2e261c585510979 0x156c3554b8b81da 0x2e3e33b86a8971b 0x2e4618885e5118d) (w 0x2e4e07681910585 0x2e561f183e710e9 0x253a5cbc1f91359 0x19c43464b9985d6)) (q (w 0x2de61718b789737 0x2e76119823f0e45 0x2b425cfc32306ad 0x197419d8b4904d6) (w 0x2e863a183329693 0x1aca5d1c6470d71 0x2e9633d8b91120e 0x1bc25d3c4890989)))) (q (q (q (w 0x11fc24c4ba996da 0x2eb633f869a9757 0x2b424a2c945055d 0xc1451f4baf866e) (w 0x2ece0cc81c09763 0x12625dac67d07bd 0xe2c25e4bb788f6 0x117c1ef4bb981da)) (q (w 0x19fc34b4bbb88aa 0x156c2aa875a977b 0x156c2aa875e977f 0x2f0e27d85649783) (w 0x1612587c47f161d 0x11042c44bc58a42 0x9ac12f81e4978f 0x2f2e32582a09793))) (q (q (w 0x2f36076838b0989 0xa925e7c521103d 0xe7c1ef4bd1860a 0x2f56175835897a7) (w 0xf124a2c3211289 0x6fa5ebc3cd0046 0x8b43064bd98332 0x2f76589894917b7)) (q (w 0x2f7e1d1810f0979 0x226a5f0c09d0291 0xa7a2a4c5e30a92 0x19c5be4be3937e) (w 0xeec208858696fb 0xed408f4be58866 0x2d661c78b5897cf 0xe725adcb5b0b0d)))))))) (q (q (q (q (q (q (q (w 0x1d443c74be98072 0x6c5f5c5d906e6 0x67c1564bed83f2 0x68c1584bef863e) (w 0x1c7c3648af717e3 0x102c2d94bf38e46 0x2d6e5ad8bf5881e 0x20e03b8083001d)) (q (w 0x2fde062801f0185 0xaea122c24506b1 0x15c425d4bf9834e 0x1ae42f985b497f7) (w 0x2ff6346866d0c62 0xe9a5ffc2e90d15 0x34c09b4c01884e 0x195c26c86669807))) (q (q (w 0x199e36389aa89b3 0x161a4d5c4e10cd5 0x177434d4c05888a 0x30261908354980f) (w 0xeaa605c4530b25 0x1f40074c0d884a 0xcdc1818a46981f 0x304632e89e2948f)) (q (w 0x1292473c4eb11cd 0x19741ad4c138a7e 0x2f24573435b8676 0x29d653a82fb158e) (w 0x28f260ac10b0251 0xe9a559c33b1566 0x13042b58c178082 0x17442d24c19897e)))) (q (q (q (w 0x30762ef862e9837 0x12fa60fc4eb1239 0x2a3c5254c218216 0x10941d34a8f8612) (w 0x17dc1c785b29847 0x309e2fa86ac984b 0x2b5c614c33706c5 0x30b62e187f69857)) (q (w 0x30be094803d025d 0x1682618ca8d0b41 0x122c2514c338c82 0x294e5298868986b) (w 0xc6407682b90322 0x170c4388c379106 0x6242cf4c398722 0x17243fe4c3b8bc2))) (q (q (w 0x166e2cd84a2987b 0x1302550c22d1541 0xdf42524c3f8912 0x196455e887a9883) (w 0x1240d74abd8512 0xc342a688a69887 0x311e024800e988b 0x1b32624c4410bb1)) (q (w 0x1e84625c0f101ea 0x106a3d0c75f07ae 0x17ec1c6841b882a 0x17744508664989b) (w 0x313e26a86689143 0x1ad43598aa11301 0x136c5024aa1920e 0x310626d8c40940b))))) (q (q (q (q (w 0x6ba628c4c711d9 0xc3c4da4c53843a 0x146c2a9858498ab 0xbac5a8835898af) (w 0x316e234859298b3 0xb6c47e4c5d899e 0x27f262fc36906c6 0x3186152829f051a)) (q (w 0x127a4cac9950d51 0x133c2c54c6389be 0xdfc2524c6588d2 0x1d760ee875c98cf) (w 0x224a634c1830549 0x15bc35a4c6b813e 0xf1a637c60518db 0x80c0c74c718702))) (q (q (w 0x31d6186869c98e7 0x9c44954c778bba 0x31ee186869898f3 0x1a5a62fcc5f0549) (w 0x31f62f5867b0616 0x23c263fc70d02f1 0xdf42d24c818cf6 0x52400f81269907)) (q (w 0x321622c8592803f 0x321e25f84250981 0x322624f83fd0941 0x16ca645c24906ad) (w 0xb6c3594c8d8be6 0x19bc46542dd85ba 0x3246275866a991f 0x1292649c1670b21)))) (q (q (q (w 0x12c25f4c958a7a 0xe9425e4c978976 0x326e2ee859e9933 0x1aca64ec067023d) (w 0x251a5edc6af17b6 0x9cc31649478332 0x32862ac8c8e993f 0x328e24484cd11ed)) (q (w 0x31a2652c455079d 0x145c4534ca7860e 0x18fc3248c969953 0x2a46548869c9957) (w 0x3102656c16d0b1d 0x11742c64caf8a82 0x11741bc83c69963 0x32ce2fa8acc878f))) (q (q (w 0x18ba65ac30518d1 0x88c3124cb784e2 0x130c46483de9973 0x32ee2b6858a9193) (w 0x2ef265ec48d093d 0x87c3154bbd8bba 0x15ac0848c98997f 0x1de604387789933)) (q (w 0x4241d183c71191 0x81c2f843c780fa 0x3306246892e9193 0x49a48bc567122d) (w 0xc841a94cc380a2 0x15a43408514998b 0x107c21086b48a2b 0x33261be83c4998f)))))) (q (q (q (q (q (w 0x1a52638c08718e1 0xfd41fc849d0c92 0x2636175898c9997 0x9f4666c321055d) (w 0x325a668c0f7199f 0x195c6274cd3891e 0x33561258620989f 0x2a1266bc31311c1)) (q (w 0x18b266cc67b0626 0x26409f4cdb88aa 0x337e304862699bb 0x12ea670c6050c59) (w 0x331c3154ce3874e 0x33960af8142998f 0x23b2673c5210931 0x123c25f48ed899a))) (q (q (w 0x33ae326859c99d3 0x19342d08c730b39 0x33b623483ce98e7 0x188a677c07d0259) (w 0xd4a678c69b0ba2 0x6442db4cf38632 0x33de19d82b899eb 0x127267cc091079d)) (q (w 0x14fc44d4cfb8a7e 0x33fe32782be99fb 0x4b2509c65f1425 0x2562680c4e90122) (w 0x225c1584d038306 0x151404e81409a0b 0xc6c065894e9a0f 0x34261568bef0562)))) (q (q (q (w 0x342e0c1828b0539 0xeaa46bc25711ad 0xf141e784270082 0xfbc27d83d69a1b) (w 0xc9419386f09a1f 0x167410089a49a23 0x8540d249a58b3e 0xeea689c5b30b6e)) (q (w 0x174c21e868907d2 0xefc08d85869a2b 0x30962df8c249a2f 0x2eb268cc1510f7d) (w 0x1b325d6c1e512c2 0x270a68dc0dd01ca 0x123c48b4d1d8a42 0x11741ef49178a66))) (q (q (w 0x241c608445d88a6 0x81416a81e49823 0x211268fc6990d2a 0x343a690c0e30a9a) (w 0x1a3434580190d9a 0x123c5fd4d238536 0xbb43464bfb8cb6 0x244271812e9a4b)) (q (w 0x4a404684ee9a4f 0x134c25e4d29824a 0xc3434b4d2b8216 0x7d43334d2d8c8e) (w 0x34be346868b07de 0x1c3407d8b2302f1 0x34c6391871f0d92 0x21cc68d85050ec1))))) (q (q (q (q (w 0x34ce23e85af0c7a 0x149469ac1f50d21 0x346c36483d70e46 0x34cc14d80e501ba) (w 0x16bc31e85050822 0x34ce439847d13c2 0x34cc17382e90eb9 0x11f42d7863d0a0a)) (q (w 0x18323aec87313c2 0xa6a699c22f085a 0x29c269bc2ed1a6a 0x292c5478d398c96) (w 0x2a3e32e833b06c6 0x3ec15880390969 0xc842ac84929a77 0x34f62b68d2a8927))) (q (q (w 0x222a45ec8bd0965 0x1324497488b860e 0xb7c34d4d3f8912 0x188c1ac85170ba2) (w 0x93c22481530b12 0x350e1f583ba9a83 0x17cc6a2c5510d69 0x352632484c49a8f)) (q (w 0xc0c19b4d4b8d72 0x19bc2ac8a349a9b 0x19bc2ac86a69a9f 0x354e2ec868a9aa3) (w 0x296a4b2c14b12c9 0x30ac56b82f7066e 0x2b5e271892e94b7 0x30ae083807b0249)))) (q (q (q (w 0x128a6aac5f30c39 0x181466d4d5786fa 0x356607b8d0499b7 0x23726adc28f0575) (w 0xc341b148dd89d2 0xc5e27483169abb 0x4a4092809109dd 0x126428b8c069abf)) (q (w 0x358628f8b24980f 0x2b1a6b1c6490945 0x107c2ca4d658c0e 0x35a61f2852c9acf) (w 0x256a4bbc55912ed 0x35ae5bb840b0c66 0x4ba6b6c4310b0d 0x150c5484d6f810a))) (q (q (w 0x35c61868a849523 0x35ce24484c71585 0x127a6bac30d1201 0x10144644d778a82) (w 0x33062718cc09193 0x1de2665c3f71995 0xc14672477989d2 0x341e0b28d0699cb)) (q (w 0xf1a6bcc5371121 0x19745d243c789ae 0x2f7632d8bdc974b 0x2f52547c15f151d) (w 0x59c5594d7b848e 0x31362af8c4c9567 0x11da550c65d1541 0x2e5223bc47907b2))))))) (q (q (q (q (q (q (w 0x156443444798a4a 0x313621a8c4c972b 0x35f628c851f07ad 0x166a66bc54719ad) (w 0x1a6434e8b670c92 0x2d9e189854d0b37 0x1f22616c5c51859 0x21a24a5ca491296)) (q (w 0x15c0e04a4988fa 0x3dc4394d7f8336 0x360e3b5878e9b03 0x27121ffc3ff0d39) (w 0x22842ce859f07fa 0x3c425a48a18bba 0xab26c2c391090a 0x16d26c3c2c70592))) (q (q (w 0x83c10689bb9376 0x362e1c885b29b13 0x12c41dd847b15d1 0x194e32e865295d3) (w 0xd42dc4d8d8cf6 0xe4c2fa84b51b1f 0x18dc62683d70d9a 0x364e01881a49b23)) (q (w 0x25326cac0f10965 0x1df42b14d97872e 0x123c2624d998e42 0x147424c4d9b8cb6) (w 0x1b3435d8d9d87ae 0x3e414282b09b3f 0x14944d384989b43 0x1a3400d8b989b47)))) (q (q (q (w 0x1b7c0734b998932 0x10341df4da58d7a 0x5ea6d3c38d12d6 0x1c240bd4da983d2) (w 0x36b608281289b57 0x36be26f816d025d 0x3a6d8ca1f0fc9 0x111441c4db38f2e)) (q (w 0x359c2c74db58892 0x3e407d8da49acf 0x15b42624db781ee 0x15142c84db98cb6) (w 0x8543104dbb88c6 0x7bc5844dbd8416 0x121a6dfc61d0c42 0xbac34644878a06))) (q (q (w 0x9160a682448a07 0xabc156803501fd 0x12402684bc9b83 0xf402084bc9b87) (w 0x19d42ae86a69b8b 0x372644a86a89b8f 0x372e2ae855f0de1 0x3736232845907bd)) (q (w 0x16126e7c64d0945 0x18a26e8c58707ca 0x3b42594dd38bba 0x375e39987769bab) (w 0x142c2bb4dd99ad2 0x37761ca85b69bb7 0x7926efc4431069 0x192c33f82bf034e))))) (q (q (q (q (w 0x4dc0a34de18c7e 0x1b42012c00b004a 0x1c60388de38d7a 0x1c5e38f87170349) (w 0x2e726f2c4430c41 0x379e1aa83590636 0x37a6219838d0775 0x259a526ca4b1499)) (q (w 0x58c1b24deb8886 0x37be31c85b49bdb 0x37ce0cc8df18562 0x257a6facc7d066d) (w 0x12fa6fbc19f064e 0x37e6248865f021a 0xffa6fdc5dd0c5d 0x35944f143ff87fa))) (q (q (w 0x2a0e3278a829acb 0x1a526fec089001d 0x2b043e44dff8c96 0x134c2ca4ac18fa2) (w 0x8140a44e0182da 0x37140934205840e 0x37140274e038212 0x284a027c1091b86)) (q (w 0x1dc42934a138216 0x14062808dc38e3a 0x272e14d80191395 0x257a6e2c41d074d) (w 0x34443788acd042a 0xbb417285250a3a 0x1a9c206861c9c0b 0x7745d04e078bf6)))) (q (q (q (w 0x38260658da49743 0x382e2ab85530ebd 0xae43cd81a712d1 0x383648386b892d3) (w 0x1292707c36d1299 0xaba1bfc37f09c6 0xab2708c27d01ee 0x15645244e138b5a)) (q (w 0x385e0cc895e9c2b 0x70a70cc5d50de1 0xb943914e1b8332 0xaec62182bc9c3b) (w 0x387e35282b29887 0x70a710c3910775 0x18ec4d0406580ca 0x283c2cf4e238562))) (q (q (w 0x3896242863c941f 0x295a713c0f90965 0x42c0964a578092 0x156407b89449c53) (w 0x38ae0ae8126928b 0xab2716c5410b21 0x2c5c4d04e2f93ae 0x12bc1594e3181ee)) (q (w 0x38d604881249c67 0x38de17082e70e49 0x2f0271cc87710d1 0x5441ab4e3b8d86) (w 0x6645a5893e9c7b 0xe7436687589c7f 0x235635f88d48eb3 0x1ba529c39114a5)))))) (q (q (q (q (q (w 0x3ec53b4de39bc6 0x7c41ac4a778736 0x390e386871e9c83 0x3916338851d0d11) (w 0x2d2e0cc8b4b0559 0x2aa60768aa910ed 0xaca723c5511c5d 0x1ac0e24e498332)) (q (w 0x130460b81269c97 0x393606e86c0982f 0xc8471f8e331c5d 0x1341d34e338332) (w 0x39460b8829a9c9f 0xd62729c5f90de1 0x19bc3454e558532 0x16fc68b84b69caf))) (q (q (w 0x1ab268bc4430722 0xc846594e598642 0x397628d8a509cb7 0x362a55bc199156d) (w 0xe9a72fc8690c6e 0x3645f94047808e 0x30e2731c0df1cc3 0x3644a64c398ab2)) (q (w 0x399e13f829a9ccb 0x2d12734c2830559 0x17fc3534b47968e 0x6c5bd4e6b8ab6) (w 0x1b343a983749cdb 0x39c628e8baa9cdf 0x16223b3c76708a1 0x39ce21d83c107d2)))) (q (q (q (w 0x94c030805916bd 0x39d618e8b8e96bf 0xf02032c21100c9 0x11ac2c64e7780d6) (w 0x1c7c0cb86c29cf3 0x39f612583529cf7 0x39fe33884fb0d11 0x16142c3851b15f5)) (q (w 0x19cc172868a9d03 0x3a161f385da9d07 0x3442743c1eb0de1 0x91c1a94e898baa) (w 0x1872746c2eb1d17 0x3a463108e8f83de 0x1622749c15112fd 0xc47114e958a3e))) (q (q (w 0x188a711c0f70066 0xf9430e4e9787ca 0xeea74cc5d30d12 0xdac74dc40d0822) (w 0x2bec2e9861c9d3b 0xc8c18e87229d3f 0x3a8e52f88889d43 0x3a82752c47d1b45)) (q (w 0x1a41a981c502e6 0x151c63a4ea78492 0x3aae31885b49d53 0x3682756c5f5146a) (w 0x6645294eaf8332 0x2f1e2918bc69d63 0x1b0a759c2190c41 0xc6c38f4eb581f6))))) (q (q (q (q (w 0x3ae663f871e9d6f 0x16d275dc1a314ed 0x377275ec2110432 0x6d414d4ddd8336) (w 0x37020dac35312be 0x7e43114b039606 0x3afe0af81289b83 0x1b0a645c1531915)) (q (w 0xe40e14ec181ca 0x105c20686209d87 0x3b1e01b8e089d8b 0x3b2623e88730962) (w 0x12d2765c01d0389 0x3b3e4398ecd8822 0x84416381f10e45 0xd640e181c50d92))) (q (q (w 0x45c08c80f506ae 0x474720817a9da3 0x1262720c1c3037e 0xf9c6878ed38d76) (w 0x39042d888b70c3e 0xe6c36486cd0e22 0x3b4443984b51d8a 0x92c06d80e108fa)) (q (w 0x1b341cd84b49dab 0x174c3114ed79896 0x13ec5d54ed988f2 0x3b6e3a983d706e6) (w 0xe6c0e1802f13c1 0xb241a94edd8336 0x3b3a143c287059a 0xb343af8355022e)))) (q (q (q (w 0x2d4c171863d0a3a 0x1b2436187230ce6 0xb3606d80e108fa 0x36763a983731b39) (w 0x2992767c4ff0c79 0x157c2588edf8826 0x1ccc3bb852a9dc3 0x3b8e1ea852a8e67)) (q (w 0x3b0a772c211037d 0x312c36684b500ae 0x3b9e28e8b9a9d87 0x161420585190ebd) (w 0x11f42c384b11ba2 0x3bae2a283de9dd3 0x320440c4eed8a6a 0xc4c51f88211ddf))) (q (q (w 0x702778c5530aba 0x15c25a8ef38072 0x1d041974ef581ea 0x3be63b8852a9def) (w 0x229c42e8cd710c5 0x206c66c88209df7 0x3bfe1898efa9dfb 0x1e1c6a9c6731aa5)) (q (w 0x147438e86f11e03 0x3c16339868a9e07 0x1b245b68b9d1da1 0xd42783c0f101ea) (w 0x7640eb81f10666 0x1f9a1a8cda902f6 0x3bee1898efb0a8e 0xb8c33985250d19))))))))) (q (q (q (q (q (q (q (q (w 0x2e7477d87ed059a 0x7140ca85af047e 0x3b5478383510382 0x1c441c887df1dd2) (w 0x1afc36486c30e82 0xa4c07081170232 0x21cc07a80f101ee 0xd7a166c47d0962)) (q (w 0x1f72774c331060a 0x5c41524efb96ba 0x2d4595835e9e0f 0x7141058231014a) (w 0xcc41828f070382 0xf8c1f583ed12da 0x1fb46cf85250932 0x1b6c1c883971df6))) (q (q (w 0x38408b81190d7e 0x3dc07880f5059a 0xb3623e88730962 0x1aec5ba840d07ad) (w 0x1b6e25780f11896 0xb245c785ad0c79 0x1c747818ef88b5b 0x3c0e2fa8dbe9df3)) (q (w 0x8fc6a9c2e31aa5 0x1f7c76a8ed1173a 0x1e3c3618e0b0a56 0x36c36486bd0ee2) (w 0x13ec14980f501c2 0x12bc08c8497077a 0x19dc2d683549dab 0x36a45ce81c1063a)))) (q (q (q (w 0x16b62b187df1da2 0x13ec76a83d10a3e 0x11f43be8117059a 0x36c35f86c90e22) (w 0xa4c07a80e10232 0x92412584509da3 0x2dd43ef8351038a 0x382c35d83d50aba)) (q (w 0x1d0436184af0db6 0x1afc36487110ed2 0xd4614980f701ea 0x1c443be81170b59) (w 0x3d408c86bf0d92 0xf4c1f185890526 0x3b4424c835107a2 0x36c07082cd08fa))) (q (q (w 0x1f9a1a8c119022e 0x3c1c0e245ad82ce 0xc142d68ee90462 0x3b4627d83d70abe) (w 0x5ec0fa81f10d1d 0x16b47748231038a 0x14142ae8ef10fda 0x382c76884990db6)) (q (w 0x3d407b829308fa 0x3b4677d87ec8db7 0x14944b683eb0931 0xf4423e85631da2) (w 0xf8c2c44ed187a6 0xf447688d7d0932 0x1df438883510db6 0x1afc36486cd0d86))))) (q (q (q (q (w 0x36c07082cd08fa 0x46408b80f501ee 0x1b346d48ef486a3 0x1aa236dc7131d86) (w 0xd340e086770b62 0x3b0e3888da9173a 0x18f40f886a306a5 0x71414385af02f6)) (q (w 0x1b243888ec30386 0x3b0e25a811f0736 0xd542d582c90c79 0x2e747508677171e) (w 0x16bc31e4ed1847e 0xa1c774c6a31dab 0x1c4476883571c82 0x3b0c02b811d0d92))) (q (q (w 0x1e142b187df050f 0xa4c07080db0db6 0x11f41a884b50822 0x10446be82cd09f6) (w 0xd4436d82cd096a 0x11f414980e101b6 0x390471987de9c83 0x12d420884fb0ac6)) (q (w 0xd4436d8785059a 0x11f414980e101b6 0x3b0e19086a89c83 0x36c36d8d7d1c81) (w 0x12d4208829301c2 0x3906166847d06a2 0x3b6a768c6790c79 0x3bc62b183d30722)))) (q (q (q (w 0x38406d82870969 0x12d42088ef108fa 0x38406d86db0f0a 0x38cc778428788fa) (w 0x12d420887df050e 0xd4436d8785059a 0x11f414980e101b6 0x7c40f581c4850f)) (q (w 0x1af2778c67305de 0xdca39ac7350736 0x16240358efb87c6 0xa1c3ef8151023e) (w 0x36c1a886db0ea6 0x390424c829301c2 0x28fc3ee428788fa 0x274c77a4e41860a))) (q (q (w 0x1a946f749d39a76 0x39040cc82b30562 0x104427d8def8ac6 0xa4c36d8785096a) (w 0x3bd607080db08fa 0x10441b983d31bdd 0x1b6c3c28753096a 0xe4423e84990526)) (q (w 0x38406d84b51dea 0x36a40e14def88fa 0x355435a4ef58382 0x28fc410881f1dfa) (w 0xcba6aac3050662 0x18e414185b50432 0x1d040cc82b30562 0xc146aa89d30d7e)))))) (q (q (q (q (q (w 0x47477849d3868e 0x274c2c486890d22 0xdcc39a83e307d6 0xa4c36d8753096a) (w 0xdb41eb4735868e 0x154c6be84990e6a 0x1b6c1438def0ab2 0x36c1a884b50822)) (q (w 0x11f4166855101c2 0xec435d42878526 0xa1c3ec42cd802e 0xd462d882b2850f) (w 0x158c19086db9b92 0x1cd620886bf0efa 0x368a4e9c24f0c45 0x75c1974d558c6a))) (q (q (w 0x1b243a0873b05de 0x1ce41784def8d7e 0x3bc607187da8e73 0x3a941eb4287850e) (w 0x3c1e2ae855f0cde 0x19f4279845307bd 0x1a642c8858f0bd2 0x59c2a38ea9061a)) (q (w 0x3c261f186ba89e7 0x11d2785c1510b11 0x1f5223aca910bba 0x1f0c3e787d71902) (w 0x13a423483c49903 0x3c3e2b483de9e1b 0x6fa365c6cb01f9 0x3be2788c21102f6)))) (q (q (q (w 0x3be628e86f105c6 0x1c6a782c2e31e09 0x3be23b2c7651aa6 0xe344a64d53872e) (w 0x9342264f1386e2 0x90c2ed861c889b 0x3c5e18383689e2b 0x2434672830518bd)) (q (w 0x2acc4014c5f868e 0x2ace62f8809101e 0x317e1b48d4d06cd 0x339641789051021) (w 0x3b2a6a6c9051041 0xcec15e4ecb802e 0x3ab45558c269e33 0x19b45c382bc9e37))) (q (q (w 0x28e415e4b878c7e 0x104c78a86209e3b 0x2e060098b809e2b 0x3c7e00980190389) (w 0x32c78f86cb1739 0x2db471986c1006e 0xdc06582870fbe 0x1b2e439847d0962)) (q (w 0x3bbc790c2891231 0x3c844334eef9a9a 0x14946a94f23903e 0x8fc0c88eef1e46) (w 0x3c7c0e082330496 0x3b476480130032 0x354e23e84b110e6 0x3bbe00980191765))))) (q (q (q (q (w 0x3c9e6a98f259d92 0x1f7a794c16b0f51 0x1b2e14386cb1e4e 0x3b46a68f211df9) (w 0x3c8e0768f230496 0x2d740cc892b0f89 0xc1451f881e96bb 0x3c9c2d88a649e4f)) (q (w 0x3b2400980190382 0xa1c23e84b10526 0x3cb643887ec9e57 0x8c45ae8f2b0556) (w 0x4c00c8f1f0382 0x1b2c43982871d92 0x8d438f46cb8526 0x2d7614387be846b))) (q (q (w 0x3b1a78bc16d1e2d 0x21cc24c84b10036 0xa4c795c28708fa 0x39472646cb8d96) (w 0x2e741738cc49e5f 0x3cc636186c90e3e 0xf5a365c6cb0fb5 0x1ab435584130cea)) (q (w 0x3cd60f781c49e67 0x11f425880371c99 0x230a726c0e510e6 0x230e48681290722) (w 0x2db44b781931e61 0x12c401b80ed1186 0x374072887308fa 0x2d743658f2f0d96)))) (q (q (q (w 0x11f42588037050e 0x2e46f148c390e6 0x7ac0fb81c5121b 0x1c7c05281730536) (w 0xf8c70b8327064a 0x1d4c1c8837307a2 0x39436186dd1a36 0x2daa798c27d01ba)) (q (w 0x5cc4424b6b864a 0x19b434c488584fa 0xbc40f58bd89e6f 0x9f45b588850536) (w 0x37436187371c9a 0x12c401b828701ca 0xd1c342887308fa 0x1c7a461c6cb1186))) (q (q (w 0x3ce643882ed064e 0x2dac442829b0fda 0x9f407c80e50d86 0xdc46186cb1c9a) (w 0xa1c23e88730962 0x230e67288048d97 0x3f4375886b0e41 0x6c24c8b0f0a3e)) (q (w 0x11f425880371d92 0xa1c79288730196 0xb1c35546cb8d96 0x7ac0df4ce58cee) (w 0x385c19082ab05e2 0x2dac442829b1e72 0x3e407286c30e6e 0xa1c3658e4d04fa))))))) (q (q (q (q (q (q (w 0x21cc23e84b1006e 0x3c96793880c8d97 0x3c9e41088a91035 0x2e278cc65d1e31) (w 0x70c30f806f0896 0x23760b088dc8173 0x204279cc65d0585 0x8dc38f4f3b861a)) (q (w 0xfbc2ed4f3d8486 0x149428e875e9e7f 0x8d612082349e83 0x1692120c547106d) (w 0x151c4144f438bba 0x82c6f181c09e8b 0x3d1e361871f046a 0xae2733c2e51ccd))) (q (q (w 0x2acc3df4f49920e 0x3b8e1e88ee29567 0x112e22580b504a9 0x112e225844d0c39) (w 0x6fa226c90d0385 0x6fa486caf31e8e 0x1d840f5863d0b5e 0x1cdc48682ed05e2)) (q (w 0xa1c72642f18d86 0x393606586c08ec3 0x21cc23e84b1006e 0x13a40b589309e97) (w 0x20243e188070f5a 0x3c7c24c82491aa6 0xa1c1c88f4b0036 0x11f425880ed0d96)))) (q (q (q (w 0x9520b5c76110e6 0x1f7a498c0b50c3a 0x6c24c85171566 0x3b436582871e96) (w 0x5ac3b0887308fa 0x1d860db83c082d7 0x2ace0df81930e3d 0x3b4a6a9c1991a11)) (q (w 0x6fa769c3d11dc6 0x1fb279ecd871e7a 0x64c0df4f4b8a8e 0xb845ce8ab29e9b) (w 0x2ace13e829b05ce 0x3b4e366877b1da5 0x113205cc0970171 0x2e47a7c3f107ca))) (q (q (w 0x1b343b682130432 0x1afc36986c30db2 0x18f42d580b89ea3 0x34c405282d11e9e) (w 0x1b64366876d1ea2 0x1afc36986c30dba 0x25c22540b98332 0xfc41f28930812f)) (q (w 0xb4431e85ab012e 0x36240dd8d31014a 0x1e443b68f3f0172 0x1cac36e86d90d9a) (w 0x1b0c38081590332 0x29610b80a4812f 0x95431e85ab0c39 0x6ec69880b505a2))))) (q (q (q (q (w 0xfac1f6844d1b12 0x25c24c86bb07c6 0x9f40b98d5302b2 0x2940cc872b0e02) (w 0x1b7423e8ed31c2e 0x361c7a340978d86 0x25c0df829b03d6 0x354a04bc27d0332)) (q (w 0x1a42052cab302e6 0x367c24c80b587d6 0xe5c05cc6c31e82 0x243210bc47d0532) (w 0x85c14d82e505da 0x3941c8809704fa 0x25e07d80f9050e 0x1fb410bc8a90fd1))) (q (q (w 0xab4168863c8897 0x12c404b8ec8889b 0x5ac439828708fa 0x1b6631a8688812f) (w 0x25e0b58eef012d 0xdc68d886b1af9 0x5ae439847d0962 0x39435d83e30b05)) (q (w 0xdc0b584990196 0x2924439847d0962 0x22a440546dd812e 0x3c8a395c80f101a) (w 0x92c0c8872b0332 0x4c00c81c50382 0x1b2c14388731d92 0x1b7404b85210a2e)))) (q (q (q (w 0x1db64598d4c8e57 0x203c4018c7d1e91 0x6644618f250eda 0x4c00c81c10322) (w 0xa1c4398ec901da 0x148428b872b0dba 0x3caa04bc6cb012e 0x202a04bc0970dba)) (q (w 0x2a1440d46cb9ae2 0x57c4ba46dd860e 0x1cae3eb882110c6 0x17ac32e890715e9) (w 0x19ec44786951036 0x230e1df83728edb 0x24362a885170ed9 0x24c61b683931e25))) (q (q (w 0x2b444a482d511c5 0x3d0c2ce82010c82 0x2ace33d8a850bba 0x12643f4836b0aa2) (w 0x243623e890d18fb 0x1fb26a6c4e918b5 0x354e04b890d921a 0x1a546b8c4571769)) (q (w 0x151c0b08dbb0b22 0x3b246d8885c9d93 0x1f5c43388630bba 0x154414384a71aa6) (w 0x151c46e4d53812e 0x3b260198ef291bb 0x12d401a802f0381 0x3a9c2284ec99d92)))))) (q (q (q (q (q (w 0x16c76483bf0532 0x259c68d87691262 0x11f41eb875b0e42 0x55a228c0dd01ca) (w 0x3a841a983550492 0x16423b4c1730532 0x9046b8c88f1ae2 0x1efc3f381611a9a)) (q (w 0x3b4e1f0836d1d4f 0x3ca46b8445188a2 0x35c45498ea69ae3 0x145c04b8551050e) (w 0x1efc3f3847d0932 0x126439983e107ca 0x15742af855108a2 0xa1c6a980970ab2))) (q (q (w 0x11463f687e908fa 0x1cae486872b1061 0x168a486cc770fbd 0x346c76481711a5a) (w 0x24347a285dd07ae 0x1264769836b08fa 0x1fa423e890d0a2e 0x15642ae855f0fda)) (q (w 0xa1c22885510e56 0xfac3114451812e 0x1ccc1f78e968e57 0x1acc16f8cf2921b) (w 0x1f7433d88a70cba 0x1f9c7a5824b0fde 0x13ec4864cf38aa2 0x33cc3f6490d9d8a)))) (q (q (q (w 0x2bec39583d699e7 0x188c1f58b088e57 0x5cc14c83590afe 0x3b143958d1b1d92) (w 0x34b62a9847d0496 0x346c1ac82991d91 0x34b424c8d7d0afa 0x34b623e824b1d8a)) (q (w 0xfac58482e706a5 0x3b1466a86230d4a 0x1da47644d538496 0xf5c3ad87071a36) (w 0x12642ae8d5307c6 0x3b14696890d19e6 0x25c143847d0496 0xcec57a476988a2))) (q (q (w 0x151c4534cf38cba 0x34b657a865d1e76 0x34b43eb816d1ab9 0x34b63ef87e70662) (w 0x207a6a9c5470b1d 0x219c41787d5151e 0x1f72696c5511a5a 0xcc457a8d5d8cba)) (q (w 0x1440e14d718fbe 0x15446b88db09d2f 0xa1c2538d2d0fda 0x372a696c769012e) (w 0x70c31e82370cee 0x16c01a8173052e 0x24c468d84b51d92 0x11f44b38d9107ae))))) (q (q (q (q (w 0x374072855f0aba 0x3a9e27987ce9ae3 0x188c769c2311255 0x35c66b883e307d6) (w 0x35c424c8ed31219 0x125433087df1d4e 0x1544143847d094e 0x34b404b85590ed2)) (q (w 0x12d2228c7ed08a2 0x34b61c8876981f2 0x37436186c90149 0x39423e827d1a76) (w 0x35c60cc82b0814b 0x385c2dc82190c05 0xf4c76d83910332 0x2952753c79907aa))) (q (q (w 0x158c769c411082e 0x25c414d4ef38f0a 0x16e42fc832f1b0e 0xe442cb81991c2e) (w 0x14147538edb0c7a 0x346c77983d507a6 0xdac06e80070e86 0x16e24b8c47d04fa)) (q (w 0x3c4e0cc8e170d4a 0x1bf40ac89711e62 0x3bca0acc0dd0d7a 0x12bc78949719a36) (w 0x126427d89711ae2 0x39404b80a502b2 0x114423e827d1a76 0x12bc6b84159850e)))) (q (q (q (w 0x188c126815492e3 0x16e410c86031ac2 0x2944b881991c2e 0x35f424c83e307d6) (w 0x5642ab85591c16 0x1af436187990dfa 0x25c14380dd1a36 0x11f413e8d3b01ca)) (q (w 0x3b142ec40a588a2 0x6542dc415987ae 0x105c6c744518e4a 0x1b0454c4971896a) (w 0x1a3c1f586bb1b1f 0x3b2414a8635092e 0x374072847d052e 0x3d043608ecc8d1f))) (q (q (w 0x39423e8ec90d86 0x1a3c24c8ecd81ba 0x56214bc47d052e 0x3b9c69b869107d6) (w 0x1e441748b53173a 0x3740728d8e82b3 0x1aca779c47d0d1f 0xbc2791c65d0676)) (q (w 0x2e425a829905ca 0xdcc1e883d30d82 0x1d4c78381591de6 0x3740728d1b0d92) (w 0x2e624b847d052e 0x366414bc41112e1 0x24dc77380b508fa 0x125c05c8ec90532)))))))) (q (q (q (q (q (q (q (w 0xa1c04b80a508fa 0x1e3c4c285d885e3 0x259c3ad839300b6 0x155c2a9869107d6) (w 0x3b240b9829905e2 0x29407284970172 0x2e623e8287012e 0x1bbc20880fd0969)) (q (w 0x11f468d800707ae 0xef2178c0dd01ca 0x2afa377c39300b6 0x1a2c2ec819b0736) (w 0x1e3c3be85630cde 0x13ec290875b0e42 0xa6417882970a4a 0x13ec2928ecd02e6))) (q (q (w 0x25c14380b90932 0x3d0205cc47d014a 0x34ec06e86c31da6 0xa5e072847d04fa) (w 0x3b9c0cc82991e79 0x39406e86c31d4e 0x9f469d8d1b1e0e 0x3d34391497188fa)) (q (w 0x55414c82e5046a 0xfac2c48d370d22 0x9f41eb856307c6 0x5644b88ed30f0a) (w 0x3c1c37e82970932 0x346c35e86c90d86 0x29404b828701ba 0x11f413e8d3b01ca)))) (q (q (q (w 0x1d4438840a58172 0xefc77a83730173 0x103425a802f006a 0x12d20acc0010822) (w 0xe4c02d8ef5006a 0x5643ad89670e22 0x24a455a42358002 0x2a6214bca21138e)) (q (w 0x11f46c749718196 0xdb411a89710036 0x6c4b3823588fa 0x2afe323859c92e3) (w 0x1fb43ed89050fb9 0x2c2a753c0a51b1f 0x5c0e04b0b81f2 0x6646d086cd003a))) (q (q (w 0x5b452383629d9b 0x3c960198ef49de7 0x3c9425a4f2b832e 0x1c2c35f80fb032e) (w 0x3cc62f5818e9e4b 0x188a79dc0a50fb5 0x3cac7664f3d8496 0x2a641e98edb0e26)) (q (w 0x3b3600d847d095e 0x17cc31c8b610d69 0x3cae0cc8a550b6e 0x11f425a80a51b6d) (w 0x29404b8ecd0036 0x1df47578f249d9b 0x25c23e8ecd0ac6 0xf7a766c01b014a))))) (q (q (q (q (w 0x3b32792c5430a66 0x3b3604b8ea71da6 0x145c77f824b1219 0x25c766847d0932) (w 0x3a9c71987ed1e76 0x3b4e6db84b49d9b 0x369277fc2830c79 0xa0c2264f3b9702)) (q (w 0x3d1600d8da4889b 0x3d1e6d08b8101cd 0x5ea154c2a90c79 0xbc77a4f4983ea) (w 0x1c3c20884b5006a 0x39c36f86e50e3a 0x1fb27a6c0050002 0x88c17b4f4f92da))) (q (q (w 0x3bce0b68ef306ce 0x36a277fc6731dfd 0x1b947648edd0e1e 0x29423e80e71b4a) (w 0x3b9a372c1b3050e 0x22c43df470f85be 0x56472684b49163 0x310a0acc3d10822)) (q (w 0xa2432e833b14e2 0x291c77986b494e3 0x1f6c72087de948f 0x3cea6d4c1b3014a) (w 0x29dc0d980a5050e 0x29de6d481991b42 0x23126d4c23106bd 0x4940948051077e)))) (q (q (q (w 0x1b4c0ca871a918b 0x3b240df81c500de 0x1bc0ca81c29c83 0x1b5437380e7000a) (w 0x5ec38487110d8e 0x54c175834f1c82 0xf8c1f585890d22 0x2941438971046a)) (q (w 0x2d4c04b85530aae 0x6c53b81b30a42 0x1b92002c47d19ce 0x65c7a242359d5e) (w 0x1a4236acb0b0566 0xec417581c51e92 0x259c378870d173a 0x154c2ab8e0b0eb6))) (q (q (w 0xd2c3484e4196a6 0x39041f183eb0b12 0x36dc25a86d5063e 0x1484673801b000a) (w 0xa1c052809708fa 0x6fa002ca770366 0xbac38d817b032a 0xfac3858b9d0d22)) (q (w 0x158c6cc877d0ee6 0x2d4c00280a5012e 0x6cc53b84990036 0x8cc0df46d588fa) (w 0x16bc38987251e92 0x12d454c863d1db6 0x39fc06580cd0a06 0x1b5437283d30a0a)))))) (q (q (q (q (q (w 0x6c5a980a5012e 0x11f40d98a770932 0x11f424c801b02b2 0x6cc0528097050e) (w 0x12d42088d9882b3 0x29423e8e090dab 0x25c27d8005050e 0x1baa673c5250366)) (q (w 0x104425a80fd0eca 0x8cc11f824b1df2 0x3d3467380031e3e 0x11f40ac84fb0a4a) (w 0x6cc14380a5012e 0x8d2001c00514ee 0xc07ec4990036 0x36dc36a415988fa))) (q (q (w 0xc00280a508fa 0x14940d9809709f6 0xe0018eef02b2 0xbac4c68d2f037d) (w 0xc8c18e8ea10492 0x16ac77a8acd00de 0x12d454c863d0b5e 0x3d343728e09019a)) (q (w 0x19bc752855f0eb6 0x1c4c23e80a50aba 0xa1c0018f070dae 0x1be0d98a77012e) (w 0x8cc11f824b1df1 0x25c424c806f1e3e 0x1414380a508fa 0x3a9404b855f0aba)))) (q (q (q (w 0x6cc53b80030cde 0xe53b80031c66 0xbac002c31f0e45 0x1be5ce8de706ae) (w 0x6cc753847d01f9 0x6647a340fd8006 0x155c07e8d7d0dd2 0x29dc0018ea71d9a)) (q (w 0x6cc14380a5012e 0x8541088acc8007 0x2966888d98812f 0x3f614488b51541) (w 0x236a0acc4e91aa5 0x1f1a11ac30502ce 0x95c525428781c6 0x1b5619d836706c6))) (q (q (w 0x346c36bc27d1a75 0x98c17b8c288dcb 0x33b23b2cc5f04ae 0x35846f548b58122) (w 0x2a0c34849718b12 0x31a40c182df0542 0x2a0e24c836b14ef 0xa841818645175d)) (q (w 0x2d7262fc18318d2 0x3bc43df4ce7996a 0xda413183369a5f 0x339c6974d3b86c6) (w 0x354e00187d899cf 0x24c40aa8055077d 0x1cac4b387071a36 0x15606e801b1db2))))) (q (q (q (q (w 0x6c4b8814b0ec9 0x11f42ab85530932 0x291e0b68a469bd7 0x11f46f58a8310b5) (w 0x1fa2523c551148e 0x291e2a88a4718be 0x1b5c541cd371395 0xd9c16f833104fa)) (q (w 0x1fb406e815f06d2 0x9c4001847d0fb6 0x339c6a98a470fd2 0x36f4172871e98bf) (w 0x1b5c4af86c31396 0xd7c18c833104fa 0x1fb402a823116a2 0x25c40a581150006))) (q (q (w 0x37423e84990036 0x1c1c11e81549bd7 0x19cc1f583d70de2 0x154346869116a2) (w 0x11f424c801b12e2 0x272c0f4872a80ab 0x9f436b829b1a36 0x8f606e800308fa)) (q (w 0x37ac16f80550fd9 0x25c42bf87db022a 0x155c2a984990036 0x339c6a98a4708fa) (w 0x3b4462405598be 0x3664208840d096a 0x1a34348850507d6 0x11f469d82df0932)))) (q (q (q (w 0x354c02a815f0fda 0x17842d2405599ce 0x34dc378470782fe 0x1f7c02a87ee918b) (w 0x19744838ad080ab 0x67c2fc85b8948f 0xf4c2b14c5f8722 0x329c3ed4ce787a2)) (q (w 0x1545ae87bf01c6 0xcdc46b8366994f 0x34ec18582fb1bd7 0x329c6a9815f1c83) (w 0xb6c46b4ea780aa 0x151c49583630286 0x3b2642e816d061a 0xda41b1833511ad))) (q (q (w 0x2b1c46b8ae69d9b 0x3b2246bcecd05f6 0x329c7538801143e 0x1563ef80550006) (w 0x2b9e322828b0f39 0x192c14588e30d71 0x329e07187c491c7 0x36c76b4ea79006)) (q (w 0x3b3623e87c31d93 0x2d32372c47d0dc9 0x2c2c1ab86c301f6 0x31643914ed9863e) (w 0x37413e8a829db7 0x3b6a541c2e90dae 0x344a76cced916a6 0x2640154edb96ae))))))) (q (q (q (q (q (q (w 0xa6c69b8c7e9dbb 0x1a341f586351c16 0x1a4263fc2e90d22 0x200c40f8eef85d2) (w 0x1a441a588949de7 0x29dc40f4ef99d4a 0x12641f58ef894ef 0x60c6184ef988fa)) (q (w 0x30c623e849906d6 0x18d414d4f3b9aa6 0xc7c18d875c9e8b 0x1fb23aec8990562) (w 0xc79d87db18fe 0x15423e84990036 0x1d7613e875c98ff 0x1b94395834f0479))) (q (q (w 0x1f544bc87c2847b 0x12641b58a7692f3 0x12d46db8b5d08fa 0x126400d8d990822) (w 0x3cee23e8c7f0526 0x2d7434682df18d1 0x3cee3f68f3b0a0a 0xdac0018a770fe5)) (q (w 0x3b4a53bc47d0932 0x126400d82930822 0xc7c1594ed388fa 0x369436f80390d8e) (w 0x3b546d04f4781ce 0x36dc25a8f47019a 0x3b4c6cc85050a06 0x31fc02a8b5314ee)))) (q (q (q (w 0x11f424c801b0526 0x29de79d87ed022a 0x3be43bf87731db1 0xf4400d8db70ac6) (w 0x1fcc23e849907a6 0x29dc1498c310ffe 0x29de63f80550006 0x18d4362c6c50535)) (q (w 0xba4618c5d10d1a 0x12641b588031de6 0x3b4e23e805514ee 0x3b4c3ed847d1505) (w 0x2a0e02a8a770006 0xa6c4e581e906a5 0xb9c0cf871e9da7 0x16e41558ed305c2))) (q (q (w 0x36642088417096a 0x339c361800308fa 0xac276cc78504fa 0x3be62578ef38b5e) (w 0x16e40ab8ae30c05 0x7a40fa82ab06b2 0x9f414d89cb1da6 0xb84173872295c7)) (q (w 0x20f45f78ae31e77 0x3be425a80ed1a02 0x3b641ea85050c7a 0x1b0c36481610e02) (w 0x1b5c13e87d50f32 0x216c07180dd0dca 0x2a0c3ff881f101a 0x126400d8c7f0006))))) (q (q (q (q (w 0x203623e805514ee 0x29de4068d0316b9 0xa2400182971001 0x29dc4068d03101a) (w 0x1f3c0718808852f 0xba42e886c49013 0x25e43e186351dde 0x11f402a849906d6)) (q (w 0xefc35d46c5852e 0x103425a811901ea 0x1b1406d8d990822 0x11f424c801b18fe) (w 0x3b343c28ce68d8b 0x31fc36283eb1dde 0x15423e84990036 0x2a646ce46c5852e))) (q (q (w 0x29de23e84af1d9a 0x184c1ab82110b71 0x2e642ec83bf0476 0x46407a87911b3a) (w 0x29dc25a8c4b022e 0x25e428180db01c6 0xf541e985051cfe 0x126400d8b530d8a)) (q (w 0xf5614b805508fa 0x1f6a362cf450d19 0x1d444614297852e 0x5e425a8711005e) (w 0x34dc14d8411081a 0x3b9c17886351b32 0x3bbc17483eb0d1a 0x6c1ea8115052e)))) (q (q (q (w 0x154001847d0932 0xa5e40682a718fe 0xbc627480911571 0x3b4214bc2970fd9) (w 0x2c2c25a8ef90636 0x3360738db7019a 0x22d2073c31318d1 0x2b9c15043d589d2)) (q (w 0x354c3f783470306 0x203614b80550aa2 0xc40089c71541 0x15444068d030512) (w 0x33245acd2f101b 0x1d6c1eb86e30dca 0x154c2ab847d1c16 0x1b5c076875c9187))) (q (q (w 0x12543f887ab1a52 0x15e4330847d094e 0x36923aec1530296 0xd3458582b30072) (w 0xf24236880b0c46 0x1eb404884b50716 0x1eae08a88071b6e 0x1eac11e8ab30fd1)) (q (w 0xfac2c481530eba 0xc46183e306da 0x6c1b586850aa2 0x155c08a847d0932) (w 0x203445a87dd0aa6 0x56211ec055052e 0x5663fd87f702c2 0x1b23aec80d0fb5)))))) (q (q (q (q (q (w 0xc7628da7049e 0x1eb62f986b48f57 0x2b8c17082e70e3d 0x18f477c8c5f096a) (w 0xc3d58d990a0a 0x1e1467386c30f32 0x1bf4368827d0dca 0x37423e86d70d7a)) (q (w 0x1a142a3844a8a0b 0x339c35d85050fce 0x1b9436b80dd0f0a 0xa5c11e87dd0eba) (w 0x11f402a84990036 0x8f63f788b5022a 0x1ea2225c47d18f9 0x1624224850582ba))) (q (q (w 0x22c097475d8296 0x25c41d68a1909de 0x1254705874f06e6 0x155c2bc8661094e) (w 0x11f424c801b0aa6 0x1eae00187d90eba 0x34a435c82b703a5 0x286404885f30462)) (q (w 0x35843f0861d0c46 0x1eac1f1836d07d6 0x34bc225875d0fb2 0x129c24a85790932) (w 0x1544001866108fa 0x229a15bc65d0cf6 0x112e3428f4b12c2 0x1eae32e8af50682)))) (q (q (q (w 0x1542a882b70fce 0x1fbc11e880d052e 0xc4c63487f480ab 0xc4c453423d9166) (w 0xc4c63487d8852f 0x15429080030fda 0x1fc60c189ae856f 0x10443df89a30fb9)) (q (w 0x15429284fb1b32 0x384764480d8fda 0x268c20885630f0a 0x15427d847d1902) (w 0x20343ee8685056e 0x8f43f6480d856e 0x216c18b883c847b 0x39c0ac47ff8ffe))) (q (q (w 0x33400983c10ffe 0x1df43b986e1047a 0x158c29283e507d2 0x1544001847d1b32) (w 0x45402a84fb0a2e 0x203415b890f0fba 0x5666af87fa819b 0x4940288da70fc1)) (q (w 0x12540ac8d53062e 0x243c0018661094e 0x33420889e101da 0xd52066c80d056e) (w 0x6442dc415985c6 0x105c4f080ed057e 0x149427d8d990822 0x8f6144865d00aa))))) (q (q (q (q (w 0xd0448389bf117d 0x33415b823c8dc3 0xade0d58918847b 0x33411e80fd0fd9) (w 0x1f6c02a85170aa2 0xbe41848dea819b 0x14843f340fd9a76 0x99c0f2423d80aa)) (q (w 0xa4c69747ff84b6 0x1f7a459c0cd101b 0xd6e46787ed06b6 0x188416382190665) (w 0x1db412787a306b2 0xcce0ae87ed0f52 0xeec0768e350fc1 0xccc3ec839b096a))) (q (q (w 0x15ec001847d06b6 0x1f7424b87470afa 0x155c6be86e51a36 0x145c066823d1166) (w 0x8f63f3855100aa 0x13ec2b18d1b0f09 0x3b8c372877a8667 0xcce23e86d70666)) (q (w 0x1f7a1adc1670fbd 0x33cc3ef46d58daa 0x1fcc07e88108e8f 0x1b5454787f48f47) (w 0xc2bc890f0f46 0x204a36ac23d1166 0x3b424b8d011d36 0x11f46cc8411096a)))) (q (q (q (w 0x22cc0b0857909f6 0x149400187f3047a 0x3cfc30e47a380aa 0x1ddc20b82470f1a) (w 0x3c9c2958733121a 0x207c27d851707d2 0x13a421888131c42 0x15443d1858f0b22)) (q (w 0x1b540b085790a2e 0x14ae02a823d1166 0x125c6808e9b0fc1 0x104425a80ed0fb2) (w 0x13ec001847d1b32 0x8f445981610af2 0x1fb236ac0550a4a 0x154429586d50f56))) (q (q (w 0x7a405b452b847a 0x1b5419941f383e6 0x14ac11e857900aa 0x35f202ac7ef019a) (w 0x36043df40cd9a36 0x109421386ae847b 0x10ac2ba43338756 0x25a2295caf513c6)) (q (w 0x179444d46d5920e 0xf8c1d786ba8f47 0x160c24c80cb0036 0x21cc23e84b1006e) (w 0x1fb414b87da8f57 0x1543d585170a42 0x22ce29087ec852f 0x85a45ac1531331)))))))))) (q (q (q (q (q (w 0x5ac14b42178a2e 0x1a720b5c0550f56 0x315436a42978402 0x21cc0768b5d0fba) (w 0x142236ac7db00aa 0x8f436a47ab8ce2 0xa2415b46d580aa 0x1ec0428db2856f)) (q (w 0x243c6a980ed024a 0x1540b587db10e6 0x5ac3f346d58daa 0x272c1708722917f) (w 0x15bc2b489729187 0xdc0718f2e921b 0x2466439847d0962 0x15411e86d500aa))) (q (q (w 0x55e05b81568dab 0x3b44b4cd010fc1 0x12c44878d530722 0x22fc36a805510e6) (w 0x1563f7847d02d6 0xd5a0b5c5f90c41 0xf5a36ac31f0476 0x2c446e88c4b0816)) (q (w 0x156408b80e10b0e 0x1f7c65a8d52917f 0x125427949718fb6 0xabc77482b089e7) (w 0x202c44f862692f3 0x29de00886cc9333 0x1b6e23e86db0969 0x2a0e1b880130779)))) (q (q (q (w 0x38ba547c3711c1d 0x12c419086ad0b62 0x1b3255cc05508fa 0x1f72571c0db01c2) (w 0x1b6a573cd531a06 0x1efa36dc0550642 0x25c436d8b5d81ee 0x17f43544b9995ce)) (q (w 0x12d401783bc98bf 0xc5c3f043938726 0x31fe4878d5f18fb 0x320633084a7092a) (w 0x320265aca831b6d 0x32d46a9855901da 0x2b9c4b886db095e 0x2b9a36dc0551732))) (q (q (w 0x1f6c4b886db1572 0x11f41c9868e8db7 0x1b6a1c9c1150db6 0xe4e1c9868f901a) (w 0xe4c2ac890f18f9 0x243c092439380aa 0x15641c987e692e3 0x7d414d439380aa)) (q (w 0x1aa430a835295cf 0xba43458a151d42 0x3a845664b998cde 0xe4e1c9868e98fb) (w 0x1f62347c4570b21 0x2a621c9c0030726 0x2cfc1a94c8181da 0x339e24b8392996b))))) (q (q (w 0x25d43f08d910fd1 0x18f43ef8ea5062e 0xba448780dd01ca 0x11f43378937052a) (w 0x164214ac6db00aa 0x3d2c02883bf0862 0x1b6c06e89711262 0x243c18b87e11902)) (w 0x154423e8ce7052a 0xe4c02a855d0ab2 0x1f7402a85590fce 0x52b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544992735355641897),(2,14905261980171605827628),(3,220453289377796),(15,66498889919009148279898245),(18,8117549280517546090629),(35,113263121064079),(39,67103352950436192794558599),(42,567520080482197589),(50,31434395815932269334568977),(55,122106119759861839340838944),(56,21762140573662811898560516),(65,92918531629193),(75,69827377356839),(82,237713202851774116047855476780),(90,563000536124137532),(92,2662693),(102,3579087231799477575686),(115,16980025513),(126,140200685936800),(137,117657945956485),(154,1126021967399051411),(171,5841571674519511303465231395684360),(172,562985691710447648),(181,508963937866612783),(218,19647332235249081842548777),(238,220455974060076),(249,2951681734118866010120),(258,130306893258912),(265,30239925592079),(267,140204712001629),(282,1085491218207908009),(286,684598826245988407),(288,1139532215182164040),(290,292766964148019217),(308,106115355779217),(323,864774697043623989),(330,418469979155639284913436008502),(331,1139540462862180517),(340,4501446951832817950759),(347,9408663735840825065607),(348,104465886920854),(352,1107989974220185750),(358,2804224892711754342406),(363,9298023808193998979227),(366,1148553159809392795),(376,8892344063958369771673),(379,106115557138606),(406,1432213955031851062),(408,106115690905654),(409,9408965512753007091846),(411,140200686117036),(424,499938595462111254),(429,15100813376),(447,990909029500002437),(483,1013428127148482695),(490,8892344063958235553945),(491,224306412503116),(511,139101979844796),(522,69824827482127),(524,968384434159108228),(525,38387453479846891496267846),(549,140204712927406),(550,441397847418920998),(552,123616723807704897261240361),(558,123709689569481),(570,42041642854912337310820561757572169872),(571,1080987069898621072),(572,68725181653069),(579,14757823148216879308818),(585,4685909891719199383574),(606,999917878962077846),(609,1013428127551529110),(620,16711868569),(633,626472621581253276055060545621),(640,3542193743102302847003),(641,563017029805154349),(642,10805780496),(650,9408852908469007302810),(661,77078356160942575187574974),(676,1148557009375371469),(717,1139531666299519157),(726,12953329760),(809,9408965501757622247602),(819,4132561606655657492524),(828,14905536733288342437946),(839,8892344075504718569632),(858,140203706269886),(859,108313439240333),(861,2804229396311381688324),(862,213856219611140),(863,216055242866692),(864,1992356458997280194564),(865,218254266122244),(866,563000534983155748),(867,213858904293420),(868,222652312633348),(869,9335178507318828335156),(870,224851335888900),(871,945855437886111891),(874,508942495712141344),(875,391858251249393671),(876,68726725247027),(877,544992735355641908),(878,76473782331956945864228918),(880,1148522920622334121),(881,3252501),(882,1842020082055045173),(883,3318037),(884,3350805),(886,3252503),(887,3837314620635906121735),(888,3320765255823988736044),(889,15089679859869974413318),(890,3219739),(893,3318043),(898,3318049),(899,132504305901737),(901,3219749),(902,3252517),(903,103912238178389),(905,3350821),(907,17531416839961858464342022),(908,3285287),(909,216057927548972),(910,213861052039244),(911,217707194990636),(912,216060075294796),(913,222105241501740),(914,224854020571180),(917,1010193228048634083570570797104),(918,3285297),(920,3350833),(921,4575224926977527496780),(922,15952663001182005286527008519512702980),(924,4575080794195117850668),(926,3350845),(927,3187007),(931,1148557008100057152),(932,7969952814326302613564),(934,3219781),(935,3252549),(936,3318085),(939,3252551),(940,25994783138088232987705348),(941,222657145061452),(942,725163660230271068),(943,217709342736460),(944,31435023117832311015792677),(945,3219805),(946,1148524019999645856),(947,33853465129440271045066768),(948,391858252256043027),(949,3318097),(950,9408979010358151610422),(951,3318109),(953,3318111),(956,1085491218744549509),(960,1148541615004664012),(961,140202833862860),(964,1139548160584810669),(966,3285357),(971,12148088979),(973,1148518522240204950),(974,77078356160941473930887350),(975,14647106647829904506884),(976,232759931426677612220204130308),(977,1148557009375428781),(978,824242854582960260),(981,4612109407376003186714),(982,140202632265839),(1016,103366375415977),(1023,132503634845865),(1028,1008905282778824789),(1030,10201243701),(1076,51682885648457),(1077,53332153090127),(1078,1080963974248079414),(1079,103366241099909),(1080,69827377741886),(1081,51682885672982),(1082,563009333223923780),(1083,69825297276990),(1084,110511187443849),(1085,1121500773102297238),(1086,12953493682),(1087,9408812373322977894598),(1088,468412847844802582),(1089,51682885574678),(1090,2576009637333004807194080471728132),(1091,122610379243724),(1092,69827176570942),(1093,1139516820744978601),(1094,140203706269907),(1095,139105000104156),(1096,139104395952347),(1097,990911775527551116),(1098,67624126308374),(1099,51682885394454),(1100,34088551882774),(1101,140204713017564),(1102,9408839395470833500310),(1103,1067452076055724084),(1104,9335174030110567858376),(1105,977347095474798616),(1106,977347096280104984),(1107,140204712886460),(1108,140204713058524),(1109,8117432152838212812864),(1110,8117324066447155920936),(1111,192970331111500),(1112,106113677393944),(1113,138544975421525),(1114,508960090515578897),(1115,544997684701429808),(1116,977365238222078024),(1117,8006751703236677795904),(1118,572017632124526614),(1119,38386973832974677540282391),(1120,9335025395928628043977),(1121,8194254428100493942201408725073926),(1122,2535529008627396288674104045092910),(1123,140204713017532),(1124,138554573168781),(1125,572024229194113079),(1126,2875675),(1127,10805780544),(1128,32989040255012),(1129,16577429685),(1130,3172948079714691497988),(1131,1139516820879122592),(1132,990910679573176521),(1133,1085473625686220960),(1134,1139543211977023641),(1135,136905774579798),(1136,139104395952316),(1137,631423777865780787003830722732),(1138,16711876823),(1139,136904298651801),(1140,12617949331),(1141,1139548159443738805),(1142,120960709206169),(1143,1148522370866495638),(1144,139104999973045),(1145,1139531664621707438),(1146,105007722922016),(1147,139102718173394),(1148,121510666346702),(1149,14832804046),(1150,105015844151461),(1151,1139543211641512124),(1152,139104395829436),(1153,118761551667401),(1154,16980041909),(1155,140200551833772),(1156,8117526769666369167529),(1157,2089209),(1158,1148557009107034335),(1159,10805780576),(1160,1013428673683046536),(1161,69825498669118),(1162,139104396099792),(1163,1139534415481462938),(1164,423386199433330741),(1165,139103053660364),(1166,17114800344),(1167,139654017376430),(1168,8302007725051375820960),(1169,118207768879236),(1170,118760209064072),(1171,968374537145335958),(1172,100615582834820),(1173,139101174366361),(1174,119861063303365),(1175,118761551708361),(1177,508942496181854240),(1178,15167946861),(1179,69827377725500),(1180,124258841370820),(1181,15168315597),(1182,571992890495336480),(1183,571992890495352870),(1184,124259109773476),(1185,117112150016204),(1186,4685909891719199383577),(1187,4685909891719199383593),(1188,1148557009711120606),(1189,900803498021822473),(1190,3320765255821304053764),(1191,2140029502323630850052),(1192,1062973763048087634),(1193,3320792278522472734724),(1194,1135039062660972740),(1195,139100905971886),(1196,12282405028),(1197,572010484829143110),(1198,139103389196484),(1199,34088551882790),(1200,16980091054),(1201,16980353230),(1202,122606351818844),(1203,3320765255824928448516),(1204,8301796029477522948168),(1205,51682885673030),(1206,69827377856604),(1207,571992890495377446),(1208,84122706968672),(1209,139104127500494),(1210,132504104657056),(1211,4685909894469454929945),(1212,38386900023472686910291990),(1213,508960090381426720),(1214,132507124760749),(1215,562985691710398496),(1216,140204578291884),(1217,562985691106377760),(1218,4169401049959085973512),(1219,4169401049959085973529),(1220,4685909891719534927897),(1221,30240126844950),(1222,563017031214440493),(1223,508960090515644448),(1224,97311141625888),(1225,4169292949822187552793),(1226,38388007008284184792236081),(1227,83015275585544),(1228,8781460923784018919476),(1229,114905475416096),(1230,130300517498972),(1231,13154230309),(1232,391858252256043033),(1233,391859901523484697),(1234,1062973769558425768),(1235,563017029805252677),(1236,1062957276078612647),(1237,16711852233),(1238,4132561614353581309996),(1239,103366375415972),(1240,12617949318),(1241,7121298999746523037841),(1242,103366375415981),(1243,436899746289025041),(1244,4169432588350818664516),(1245,495453137776599078),(1246,3837251568591855493145),(1247,12685058222),(1248,68725651431484),(1249,563000536661000252),(1250,954875284611965093),(1251,12148162733),(1252,1747420847360221188),(1253,18135842874295424141901830),(1254,105559626096665),(1255,8707709976289488437393),(1256,900799097895395409),(1257,4169450606598088564753),(1258,139103388934308),(1259,69825297104947),(1260,436895898602676292),(1261,14351814601070975533060),(1262,247715573369208839),(1263,14462535618802949210158),(1264,47834460635158),(1265,1148557009711120574),(1266,9372026914934182633559),(1267,118761551708253),(1268,1139532216055480524),(1269,139103053717710),(1270,117112149426308),(1271,99516876472454),(1272,391851654179504150),(1273,124259109470341),(1274,1017930624781140102),(1275,47833453846550),(1276,391851654179504153),(1277,16711868629),(1278,108312969494662),(1279,7674638263316085088398),(1280,572010485164728400),(1281,120960776315013),(1282,1013430876733325513),(1283,9371909852130196578344),(1284,9224480046622218576019),(1285,572010485164728352),(1286,936832844864536709),(1287,1062973768954380456),(1288,1135039063399170237),(1289,8191327264458348617881),(1290,563017031214342189),(1291,4649007398023202455628),(1292,79171347292193),(1293,292766963879641105),(1294,508960090515800137),(1295,139644487065687),(1296,12148162693),(1297,1013431975908450337),(1298,136905708282057),(1299,118761685950660),(1300,3837251556495415623705),(1301,60480119529542),(1302,495453139454443542),(1303,1148524019999572113),(1304,16711950551),(1305,139100369068205),(1306,69827176570974),(1307,136905708282069),(1308,106115691372716),(1309,72544367589844176610787472),(1310,106115624190112),(1311,12617965749),(1312,9076811514592278274246),(1313,972895730301067411),(1314,118209782145156),(1315,1148550411030290604),(1316,51682885673033),(1317,12953559214),(1318,123708011577518),(1319,1107994922022486151),(1320,4685972943763988234284),(1321,468426044132106278),(1322,495453138313469993),(1323,972869339471618183),(1324,7969808689242353901701),(1325,1148550409084117152),(1326,106115154444448),(1327,67627347935302),(1328,8302025743848334500000),(1329,9335065929974206242976),(1330,69827377872990),(1331,8892344075504450134176),(1332,8892344072205848141984),(1333,1013430327178879136),(1334,74355948493304304097362073),(1335,972888031169290373),(1336,9408708772937415852192),(1337,16845865141),(1338,1139543209829392544),(1339,224859053506566),(1340,1085498367181136048),(1341,139104999973052),(1342,869298094457749649),(1343,9076811516241478590614),(1344,103366240837765),(1345,468421095390232581),(1346,139105000104124),(1347,69827377897566),(1348,124807187701924),(1349,887266306565939208),(1350,15235195044),(1351,27203967239142594794635270),(1352,9335065929974206136480),(1353,3837283095438514528273),(1354,1085473625753428145),(1355,1085473625350774944),(1356,47834259333142),(1357,495453139454468134),(1358,9372053980518184034454),(1359,1085497267669508272),(1360,1148539963052540076),(1361,1148557005885464757),(1362,1107986125795221654),(1363,9408852906269715611798),(1364,6752255998341136670743),(1365,100615380787239),(1366,572019282331631664),(1367,9408965512753543889007),(1368,1080943079768596521),(1369,1148557009375445188),(1370,1148518522441531542),(1371,4685981949313774182441),(1372,36573843389496063555018807),(1373,6494006103054195196039),(1374,1121500773102297223),(1375,16846258372),(1376,8855337958878606925848),(1377,1139534415280120018),(1378,1013430876934242399),(1379,139101174472878),(1380,100617462030469),(1381,8855301925678172479529),(1382,69827377872958),(1383,16711950537),(1384,9408947495606255337644),(1385,309519165997544756919897989124),(1386,1080973869852729385),(1387,117112082866329),(1388,138004548583588),(1389,1139540462862368932),(1390,2039991),(1391,118211795779737),(1392,9408924968811891458255),(1393,224855832338438),(1394,1148524019664150688),(1395,490925348289396781),(1396,544757996422807953489852440646),(1397,131400163344446),(1398,4169401060404647960601),(1399,3136320334185749331972),(1400,4169432588350818648072),(1401,2140020493476518051844),(1402,1148557009710989502),(1403,1787959290313760772),(1404,869298093987987519),(1405,1837530776884428881),(1406,257510570782376071020819980296),(1407,4685972947612547407904),(1408,508942496047636512),(1409,212944427136656475319624056836),(1410,3173083187703512612868),(1411,279253416822448153),(1412,4575283472122610548780),(1413,47832917008403),(1414,34088551653395),(1415,53332421550148),(1416,572010485097603104),(1417,1148557008100319422),(1418,1148540514956067020),(1419,45633893752854),(1420,4575067281746565644332),(1421,378330957209452548),(1422,468428242014363689),(1423,9408812373322977894601),(1424,69822679752751),(1425,247725470047715335),(1426,508960090381459488),(1427,328785314934104086),(1428,572019282331631696),(1429,12953329680),(1430,563003285440167968),(1431,2361457992901419450412),(1432,37782916774043436552929324),(1433,175375997321260),(1434,4648867771589467684908),(1435,4648867771589669011500),(1436,120960709206217),(1437,68725651243067),(1438,9408965508355497582782),(1439,69827176046639),(1440,69825296998447),(1441,167679415926828),(1442,33852284393686771224117264),(1443,2576143337577404545406726624821264),(1444,9408924967160811806901),(1445,468412848314703913),(1446,30239858483222),(1447,247725470584791078),(1448,68725651152941),(1449,68725651284027),(1450,2662705),(1451,57181181501447),(1452,468428243692281929),(1453,468428243826499616),(1454,83568722632727),(1455,18610672678221916912980718385530798089),(1456,105007051849766),(1457,307037240588845604125068541956),(1458,787368252881775604444546121774),(1459,16980287669),(1460,1139531664957284516),(1461,69825297080375),(1462,69825297129531),(1463,120960709206212),(1464,103908211408928),(1465,139104999932013),(1466,3837283095438648746009),(1467,572024229395554336),(1468,572025876515348512),(1469,378330957544996868),(1470,3837359656632179695633),(1471,247720521641435143),(1472,57177356419077),(1473,968378385771700374),(1474,122604070346814),(1475,9261089781600605954142),(1476,972895727079120967),(1477,972895723387936791),(1478,572024229395554366),(1479,69826370846779),(1480,1148557009375109293),(1481,9076653868811559428119),(1482,572010484829143113),(1483,4132561614353581310013),(1484,14905541237437054328885),(1485,68725651497020),(1486,1819489987478298665),(1487,571992890025566240),(1488,4648863265240792809516),(1489,9408947493957323702462),(1490,9408979020803646873781),(1491,9076798001594171441302),(1492,314465183056012789434441646124),(1493,50583642480708),(1494,1139540462862188716),(1495,9408947495606255362220),(1496,12953510069),(1497,468404600568053768),(1498,139105066926284),(1499,116004651442244),(1500,999917878961037335),(1501,132505782591689),(1502,139104395690171),(1503,1824027674583752780),(1504,1783495277937418316),(1505,12913288357382778961998),(1506,563003286044188704),(1507,563003284902903825),(1508,132504104681649),(1509,16845807780),(1510,9076798001593969074199),(1511,9297978721614351212598),(1512,12953493668),(1513,981902929958609095),(1514,562985690770808864),(1515,972891882211819653),(1516,468404601037856804),(1517,9408965512754752110798),(1518,9408979020253891322062),(1519,8191327264457543311495),(1520,990904630581133457),(1521,12148162734),(1522,3837359659931050475552),(1523,2988701341748555882518),(1524,12027664488512367419431),(1525,33853944681730844303654916),(1526,4132561606656597205053),(1527,35737819299887),(1528,30239925387271),(1529,143617669132005410184198504452),(1530,57181181976655),(1531,7674638256168252850309),(1532,9076653868811560542377),(1533,1148538315999994054),(1534,5172623582532897679568862473322534),(1535,563017030878896181),(1536,131405062922374),(1537,119859250946199),(1538,436900845800652817),(1539,76473782548133020070199364),(1540,571992890830938144),(1541,8302034751047723458720),(1542,122609909424262),(1543,905307647540011140),(1544,1148557009173799084),(1545,1139534415280120004),(1546,972895729294246041),(1547,4990007617582793573218541529931926),(1548,609134509375722247366001213577),(1549,13154680941),(1550,132505111470256),(1551,140204444491929),(1552,74357129233564152391721113),(1553,122608969900166),(1554,62128984285257),(1555,69826572435518),(1556,1148524020469432480),(1557,824251651280019591),(1558,109962438058089),(1559,118757994471559),(1560,7231686686777123766325),(1561,16577495204),(1562,120960977641668),(1563,55312193593522814957699135),(1564,55313042283380487353983049),(1565,132506319233197),(1566,8855193826645483528232),(1567,9076770979996407218326),(1568,123709823819977),(1569,9076653868811560534184),(1570,140204712829121),(1571,91819355553924),(1572,110016382146549456971333649),(1573,1842020078028251140),(1574,572019280922140745),(1575,16711868617),(1576,123709823836373),(1577,97318054715526),(1578,12282405037),(1579,563003285842878496),(1580,563000535318634528),(1581,8892344075504450085024),(1582,8892344075504382976160),(1583,572024230469156911),(1584,108314513285254),(1585,1013430876733325465),(1586,8892344075504718635209),(1587,990910679573143685),(1588,12617949353),(1589,8117549289861649940613),(1590,1148548761964372158),(1591,1148550411231813822),(1592,7969930299079226761349),(1593,950367285595668612),(1594,139104060408001),(1595,139104395952321),(1596,1139543209829277849),(1597,139104999932097),(1598,14905541237436853002284),(1599,614082944839078678723394535496),(1601,129756667912356),(1602,8302034751047723122833),(1603,9076770979996205965462),(1604,118761551708365),(1605,436884902143926289),(1606,131398619643974),(1607,572025878461554743),(1608,16711950489),(1609,1013431976714698945),(1610,1013428677710028996),(1611,9076798002144061571207),(1612,8302007728900203028615),(1613,139104396001444),(1614,328780366661992465),(1615,1085498366040023185),(1616,4686035998007800373303),(1617,139102651064473),(1618,8892303534860459868296),(1619,819738700769837109),(1620,140204712624221),(1621,1130525566757953671),(1622,8302034753247350628505),(1623,15101239497),(1624,68010268698602297154412704),(1625,69827377897534),(1626,4686022469615054454831),(1627,1085497266528592041),(1628,1085497266528460975),(1629,9408852908468806017232),(1630,120960776315027),(1631,8892402629995650343087),(1632,117111478493331),(1633,972865490711134217),(1634,571992890830938160),(1635,77077913403062605470744752),(1636,972894631460675782),(1637,1139529467276435661),(1638,571992890495352854),(1639,571992890495377430),(1640,4685864843627626668057),(1641,9076798003793396162695),(1642,4169459613797343305769),(1643,139104395993269),(1644,140204713058485),(1645,1148550410023805104),(1646,846764701211828357),(1647,1085497266461343919),(1648,1148550410090963120),(1649,609133602681357536394523246726),(1650,69825297096763),(1652,9076798003793396162710),(1653,15839420612),(1654,8892344072204908527752),(1655,7969898751338826875015),(1656,626473225859542464713911304240),(1657,1148557008100139191),(1658,91816201044038),(1659,1148524020133838998),(1660,7969930299079092674713),(1661,9335065929974743187652),(1662,1148557009039925461),(1663,1108010315185176726),(1664,8301940149613870915734),(1665,12282405033),(1666,423386197419933718),(1667,123708816703633),(1668,19647073935790005314174980),(1669,103366643851433),(1670,8818516562414382162116),(1671,1837528577726980174),(1672,38386715538020300621275180),(1673,88859885105833825941127174),(1674,37783433377475084505653318),(1675,4169401061505099178009),(1676,83569393803297),(1677,224855832567814),(1678,563003285440069692),(1679,1139548159443722414),(1680,9335133486711153532953),(1681,2535603286540910613948541442342918),(1682,563017029805056045),(1683,959377232891216025),(1684,614085967227608350223638904977),(1685,8302034750497363517593),(1686,391858252457369619),(1687,12080840789),(1688,1764713253186827332293595865694212),(1689,16108085391),(1690,563000534983090213),(1691,563000534513369133),(1692,9261373516625682489504),(1694,9408852905718818726041),(1695,14430150857),(1696,76473781971626089083576337),(1697,4021858626415561875526),(1698,140203706007647),(1699,140200484135007),(1700,9261373532570748764310),(1701,631423777755100336306609701014),(1702,8892344075503443116185),(1703,572025879736885335),(1704,572025879535558743),(1706,562996688169050163),(1707,120960574963913),(1708,423386197419933721),(1709,1107989974488637606),(1710,17114783798),(1711,614085967227608355171911016598),(1712,508960089911697440),(1713,138003474981060),(1714,77078356160951919358492861),(1715,1013430876934627488),(1716,12839492372788973043793),(1717,4685909891720273322016),(1718,114905475432480),(1719,972870438983245957),(1720,30239925542934),(1721,139103322169557),(1722,139104395829441),(1723,123709555384530),(1724,139104395944149),(1725,563012080190726176),(1726,1837521980522930254),(1727,468396903651024903),(1728,423386199433338905),(1729,2990417),(1730,47833654960147),(1731,33539064520742),(1732,468404601105014822),(1733,495453140192780361),(1734,9408979012556504359090),(1735,8321941556),(1737,10846928735012546469897),(1738,423386199231766547),(1739,27204041017110587443822596),(1740,4649011904371877331020),(1741,9408839397120100843670),(1743,2535511675048994654128691340165124),(1744,47832447107091),(1745,563017029335531597),(1746,234200375970807812),(1748,869299194304921649),(1749,1747425245675167748),(1750,972895727750684819),(1751,1013427027099984008),(1752,139652338819167),(1754,1080973868241920017),(1756,9408852905719624155286),(1757,1085491220154261664),(1758,508963937866604583),(1759,307043285955930541509908742220),(1760,4169432579004164341805),(1761,3542193746401240399948),(1762,114912388505734),(1763,69826371084375),(1764,572017629976780822),(1765,38386900045993434027507756),(1766,123709689569425),(1767,124809335447748),(1768,53332622811168),(1769,1139543212849496240),(1770,83019436843090),(1771,191870819483724),(1772,37480131907821365780660300),(1773,1144037465621504206),(1774,468428242215575559),(1775,7896107245602079424593),(1776,9335183005420361162902),(1777,21761550277852453192908804),(1778,4169459613798484222000),(1779,14905261978522136944672),(1780,3837359664329499680836),(1782,869299194305052817),(1783,2555742085427971425037309714677764),(1784,495453137306697750),(1785,495453137306722326),(1786,140204712665279),(1787,69822679785519),(1788,999917878961954963),(1789,139104395854000),(1790,905316443633033350),(1791,139104060407987),(1792,8302025743298779947161),(1793,8191327264454791602311),(1794,314474552341826793549437788213),(1795,4686022496006420889679),(1796,234200376306352132),(1797,1783478785128718412),(1798,77078245480485829779841196),(1800,391847256133115929),(1801,499953988624900146),(1802,572010484829167689),(1803,34088551882793),(1804,309519165997544756920166334510),(1805,468404601037856776),(1806,14905532195049400811564),(1807,4685972946511357853718),(1808,468422195371647044),(1809,391843405828792327),(1810,549493036447842323),(1811,423386199232012307),(1812,7969961814378463568008),(1813,972861642219069576),(1814,1013431976244936864),(1816,391851654649405465),(1817,4685941416916590977065),(1819,1842007985816510510),(1820,572008835561627710),(1821,38386973868998523199995908),(1822,436884902143983641),(1823,4685941407570742140969),(1824,1148557006153785504),(1825,161082346160172),(1826,68726725238869),(1827,1004372540053184550),(1828,34088551784470),(1829,3837251556495415607321),(1830,243207575561093124),(1831,113263121064103),(1832,90713736257586),(1833,34156249986664490223484972),(1834,292763116058746912),(1835,69827377856572),(1836,572017632124346423),(1837,572025879736623159),(1838,314474553005963631645853958188),(1839,495453139924344905),(1840,143617669242703890125752049668),(1841,17531453764978502212616217),(1842,27203708975707365537005572),(1843,68723436593188),(1844,34088820334630),(1845,69827176439887),(1846,378340305340129286),(1847,3099395315889243996164),(1848,68725584339012),(1849,3837359658831538552840),(1850,69826370871355),(1851,3837283095438514528281),(1852,68010268698602296885641361),(1853,143617668984422448746939432964),(1854,508942496182009897),(1855,68726725271643),(1856,15053106176229332729888),(1857,68726724976693),(1858,1639378441399312428),(1859,27203708975711765798461486),(1860,2576175538829759688598221079699511),(1861,508942496182009901),(1862,563012080190865453),(1863,4169459613797343174701),(1864,508967238012370989),(1865,4612122903329531928601),(1866,436895898468458528),(1867,617050326775963686),(1868,4612235519711716900941),(1869,468426593351049284),(1870,887266307572621385),(1871,1010196855158192875277879296077),(1872,1819524072808636460),(1873,4685981961960238399550),(1874,563017029469773901),(1875,819754098429173814),(1876,139104060448961),(1877,67627347935270),(1878,572019282063114278),(1879,47832447131667),(1880,3837346153530214768681),(1881,4169432579004298559535),(1882,14647106637931078631428),(1883,14610114074992051601452),(1884,2140029502325107499012),(1885,57180443566087),(1886,57181181829167),(1887,118760209064086),(1888,1787975784867184646),(1889,572024230267854903),(1890,508963938873499696),(1891,319784162456428548),(1893,468412297619251205),(1895,441403896880578610),(1897,160950945671151469604966121478),(1898,549484239281078311),(1899,15089828510543649062916),(1901,88859885105833825941127191),(1902,882795696649994373),(1903,572025878461669447),(1904,572025877991931983),(1906,3837206520499544596516),(1907,68725584339004),(1909,123709890969806),(1910,15101305038),(1911,563009333223759925),(1912,12080291865),(1913,445895399463862294),(1914,88255421988844984502124548),(1915,14462814842529937571886),(1917,1459210814321369092),(1918,9334872255943473496118),(1919,563003834994483255),(1920,117270416693082401068769324),(1921,314474250848327227831791239244),(1922,68726725025851),(1923,15053115190025522962517),(1924,2988696837048477204484),(1925,436899746759057433),(1926,8892344063958369992857),(1927,1148541615004565708),(1928,5922721114836959459402475278508036),(1929,38387232123412259082248233),(1930,7383104139014942495836986222895145),(1931,9335065917328211706009),(1932,1148524020133937302),(1933,6752183940748373983326),(1934,9076667379610442629270),(1935,57177826205701),(1936,1148518522441482390),(1937,1148555358832697527),(1938,139103322218702),(1940,123705863905296),(1941,9408839333888450289705),(1942,138546988695614),(1943,3136189716049170718726),(1944,9335119953376042066052),(1945,15053115172981817532478),(1946,4021858607171692167176),(1947,139102986403963),(1948,9408695262138332397718),(1949,1819489987679658030),(1950,4169450606598088564777),(1951,1639378441399410732),(1952,1783494178157273166),(1953,139104395755684),(1954,67623992074276),(1956,1315111018065862660),(1959,138546988810332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613440,get4 s2613440 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613440 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203218bc5fd0c3d 0xc3ec86db052a 0x3943618f40852b 0x253a1c9c49901ba) (w 0x1b6a498c0dd01ca 0x2afa14ac2951232 0x188a48cc88f0bba 0x1c6c4ef4abf83ea)) (q (w 0x1f5448c87d093bf 0x339e03d800e9903 0x20e269dc90f1abd 0x354e411883d18f2) (w 0xf5c6afc3e50775 0x2a0c07c86cd151e 0x11f436b8391096a 0x157c2ae86db052a))) (q (q (w 0x12bc4bc4a8380aa 0x84c0ab835692f3 0x230a0abc3211642 0x55e0ab8ed305ce) (w 0xfc438086d100e6 0x1b0c35e86c907ca 0xc841c980e50e66 0x157c2ae849704fa)) (q (w 0x2a0c4bc84b501f2 0xc02a827d0dae 0xe4e14a847d0db6 0x9f43378e051a45) (w 0x15e4487896887e3 0x25e425a80ed0e67 0x15423e827d1506 0x1cca461c2950db6)))) (q (q (q (w 0x230c43980ed1492 0x13ce27987d48e67 0xe4c07c87c707e2 0x157c4bc89a3096a) (w 0x15433084a70aa2 0xa5423e86d704fa 0x1ccc11e85790db6 0x2444b8423d852a)) (q (w 0x268c25a87cf01da 0x1564541883712f2 0x1b6c02a847d04fa 0x2da1c9c23d052a) (w 0xa6a05bc1f703d6 0x1c7c0aa80b703e6 0x105419383250b0e 0x147c6be8f330816))) (q (q (w 0x2de380896b04fa 0x1cc05b8d3b1011 0x1b9436186bd0da2 0x3b407c8a4901ca) (w 0xe4c6c08ab910e6 0x19842538495047a 0x11f436b82930006 0x2de14a86db00aa)) (q (w 0x55e13e832102ad 0x243c69d8d011aa5 0x1f3c27987c683e7 0x3b40ab8b2903e6) (w 0xfb41f183eb096a 0x2a3c1eb897900e6 0x15642ae855f1e0e 0x198425384950aa2))))) (q (q (q (q (w 0x38c02a827d0006 0x1c0436486e50932 0x39435e86d10d86 0x11f405b80dd0dae) (w 0x1efa02ac6db052a 0x160a039c49518fe 0xe4407680731df6 0x1d4c02a896b10e6)) (q (w 0x38c24c80e50dca 0x11f433084a7016e 0xc3ec82950db6 0x15616f87f08007) (w 0x1ce0b084eb0251 0x2de2d288c90055 0x55e009801b15e1 0x11f443988bf0961))) (q (q (w 0x271c78e8a9c83e7 0x7e459741f78512 0x1faa14ac219047b 0x154455743938006) (w 0xfc62908a0a87db 0x1fc220acd030fb5 0x5fc4ea44f3937e 0x1b6e2ac88728da3)) (q (w 0x5444d08be70b11 0x54c4db473381ee 0x230e304862a917f 0x25a64ab869304b6) (w 0xa924b5c3e70775 0x17ac0f249798626 0x2a244ea81e4936f 0x75410e89571a16)))) (q (q (q (w 0x60c0488a8383a2 0x2ae60428ce6955f 0x2a0a5f3c9bf0549 0x2a0e3cb8ab90306) (w 0x29ce478831314e5 0x199455cc6450541 0x35f263fc3930306 0x15644384ce79dae)) (q (w 0x342e2e98e189a03 0x1f6a691c0f70db5 0xc344024c7f98fe 0x188c207861e9a77) (w 0x364630283de9aa7 0x36762ef83790b49 0x21ca6d3c4ed0cd5 0x181c4cc4db39b62))) (q (q (w 0x1a1418089610ffe 0xc8c65a49998c22 0xc5e11d8316996b 0x1dfa60dc36b1835) (w 0x37ae2b18db78d86 0x25c2702cccf0fb9 0xc42db497180a2 0x6c270cc3bd1c1f)) (q (w 0x7540e88e2f843a 0x17d41c88a2c9c6b 0x149428e86f09d93 0x3b4616f8af89d9b) (w 0xac476cc211166d 0x53c22485889dc7 0x18142f0862a9dd3 0x3bee23185949df3)))))) (q (q (q (q (q (w 0x1efa62dc4e718b5 0xe2c1e44f079922 0x369c3df4f1d80a2 0x3f60b380fc9e4f) (w 0x3cce0af8a4b06d1 0x1f9a278c4f10cd5 0x3c9c3f04f079e0e 0x1fba7a3ce151e4f)) (q (w 0x3d361c98f4b9216 0x3d4641f8da70fad 0xe4c7838f471e99 0x3d36452866a9e8f) (w 0x3d4633286551ea1 0x3d4e18c814b06c5 0x3d1e63f80e31e8d 0x253a6cbc39b1b2d))) (q (q (w 0x19d451a4f558346 0x11243104f578aba 0x3d6e21083de9eb3 0x326a002c31b0009) (w 0x37827aec88f0c8e 0x177434a8f5d02fe 0x3d7e23183de9bc3 0x3d2a7b0c321184d)) (q (w 0x369c3f04f639c2a 0x3d8e7b18f269ecb 0x3c1a7b3cc910fcd 0x31fe63f80e31ec6) (w 0x3c1e3fb8da70f81 0x3a5a442c1751109 0x24ac0af81250462 0x66425980ed0f7e)))) (q (q (q (w 0x3d3423e85591e0e 0x12c274bcc7f0cc2 0x87c4794f079e26 0x1f62789c36906c6) (w 0x11f474b83911e0e 0x10ec1e04e9798fe 0x3a5e74b87de9e0f 0x3c6e25980ed1e35)) (q (w 0x2a4a7a6cadd0f89 0x19644094f63888a 0x21a4335866509da 0x3a5c7a6847d0ab2) (w 0x1f7447387e69ed3 0x3a5e74b8f4d1ed2 0x30a27a6cdf50d65 0x3da646385eb02be))) (q (q (w 0x2bd274bce971e95 0x3dae33d86b10856 0x13ac3f78b950fcd 0x1f6a7b6c47d0cd6) (w 0x3db43df4f6f860e 0x3dbc7b44f279e4e 0x1f7c74b8f270f7e 0x3a5c69187dc9d2f)) (q (w 0x3da60cc8d049e4f 0x201c55b889f1d51 0x3c9a44fc6851006 0x3a5a793c6650cb2) (w 0x2adc3f04e9781c6 0x227c1838a850fd2 0x196431f87e7159e 0x3c9c33286590fba))))) (q (q (q (q (w 0x227e63f87d91d2e 0x3d2a63fc2290571 0xcda44fc7df113e 0x16fc3f44e978bca) (w 0x1efc27688a11eca 0x190444f84950cd6 0x18fc3654f278cca 0x139c2ac88568d97)) (q (w 0x2a1441c88631b02 0x195431f86cb060e 0x1b7440146cb8cd6 0x17042e380e30d96) (w 0x3c9a365c6590c7e 0x222c3ed46dd81c6 0x1b2c36e86450fb2 0x1f7c332889f1e4e))) (q (q (w 0x100e20188868d97 0x1682365c6cb0fd5 0x168236ec59d1e62 0x231a401c381031a) (w 0x3cdc353488792e6 0xf7c22a862e9117 0x167433e8bc906f2 0x3c9e5de8bc8913f)) (q (w 0x1f62798cad50fed 0x227a79bc7e90b96 0x17745428bbd0c8e 0x3db63e487d1113f) (w 0x25427b8c89f0fc1 0x238454285170c8e 0x170c00149518bba 0x231a7bac6cb1ee7)))) (q (q (q (w 0x18c451a4f778bd2 0x37ee2348dfa9ef3 0xa7bdc5c50005 0x3dac2014f7d8b7a) (w 0x3dfe7b887e88807 0xc3436580030b7a 0xc2de87fc8d97 0x3dd436547fd9ef6)) (q (w 0xde44ae46cb8fbe 0x1fd455787c692bb 0x2abe2f281e48feb 0x258418a86071821) (w 0x19044d28a84862b 0x269633285dd0c7e 0x3dd650781fb0b3d 0x27124d2c9a50fd5))) (q (q (w 0x191c2ce859f07fe 0x18921ffc5dd150a 0x1e7430383df083e 0x2584180854f0a76) (w 0x222a4e2c5dd1042 0x18344f1488b8bea 0x3e0e21c85869f03 0x26da7c2c6c91e75)) (q (w 0x153c34a49b78cfe 0x38c7a84f878bd2 0x359c787858e9ea3 0x3e2e1908e169f13) (w 0x283a7c6c03712b5 0x12ca7c7c6950c8e 0x1564071847d1e5e 0x3cbc7c684b29e5f))))))) (q (q (q (q (q (q (w 0x3d84797c55908fa 0x3d863f486cb0ab2 0x1f727c6c8850535 0x1b2c33186591f16) (w 0x38c7b088a50fb2 0x2c227a8cf51134a 0x3d443ed4f6187ce 0x3e4602b811e9ea3)) (q (w 0x33520f9c55903e5 0x2a3a7c9c9490be6 0x19547c94f9580b6 0x110c2e68551143e) (w 0x1f6452487e90d96 0x3e4e0b280c49493 0x258434c89b70d39 0x359c787879c936f))) (q (q (w 0x195427588e702c2 0x3e1c53d83010a8e 0x8b422543018cf6 0x239e7b58f808897) (w 0xd1c3f383011019 0xc0652487ef0d96 0xc061808e150fcd 0x25840f285ef0d39)) (q (w 0x17ac14b89d48bdf 0x27560ae8124852f 0x21a42a381611589 0x11f41808d2f09d6) (w 0x261602d89848603 0x3cea524c5cd1bc9 0xc043ed4a7b8476 0x26da180c9a51ea2)))) (q (q (q (w 0x17dc72949a58a8e 0x118404e8406958b 0x101e2f483790a9e 0x4da729c1730535) (w 0x16c0e14f0f8a22 0x3e5e03a800e9f03 0x284a6cdc5711b35 0xa245104a13899a)) (q (w 0x13e26b804e9f33 0x386a556c5bd1559 0x19747064e1b8b8a 0x3e6e0b389749c1b) (w 0x3622471c64511c5 0x192c5c34d89833e 0x37be1638dee970f 0x23a26cfcaef1b3d))) (q (q (w 0x13743354f9d8626 0xb3601982cc9f3f 0xf7a4ccc3131331 0x19044504fa19f0e) (w 0x88c0f248a18cca 0x10f4031894c9f47 0x3d867b08620929b 0x2aba7d2c9470d95)) (q (w 0x258434c869d0cfe 0x3e9e1d083c8955f 0x22a27d4c1831935 0x34343124fab9e4a) (w 0x18fc32582c29a1b 0x3ebe0fc861e9f5b 0x17341dd894d0779 0x3ec62e081be929b))))) (q (q (q (q (w 0x4b27d9cf991251 0x24147a8412d9252 0x7cc4104fb5875a 0xa7c13d8d7083e7) (w 0x7cc07b86db1002 0x3ed43f387bf0626 0xffa7a8c3ad1ea2 0x2c9c41f4fb5892a)) (q (w 0x7cc07b86db1002 0x1f1236dc6cb02a2 0x1b6c3e087d7128e 0x215a36dc9050d96) (w 0x20641898fb5156e 0x1b6c41b87fb10ba 0x1b6e7a88301120a 0xc041a38fb31539))) (q (q (w 0x1b6e36d86590d96 0x1fbc3ec8fa50fb9 0x1b6e3f586db0fce 0x3d4608f80510791) (w 0x1b6e3f5890b0db5 0x1b6a7d2c081024d 0xc063f5830114e6 0x1b0401a839b0b75)) (q (w 0x1b066d38d2e8b77 0x218a36dc90b107d 0x12547a388a10b7e 0x1b04180890b0db6) (w 0x29ce4ad88568db7 0x228453985bf1e8d 0xc0423e84950722 0x324436d86c10fc2)))) (q (q (q (w 0x1fac18080e71a5e 0x91c11d87248603 0x1b6e2e287fa8d83 0x20023fdc5c50f81) (w 0x30f47984a738b8a 0xdc7844c3d95aa 0x12cc25885830196 0x6c1b58ab30aa2)) (q (w 0xeb445485170932 0x11f461686db14e6 0xa648c3010006 0x193c15e4d2f8b4e) (w 0x8046034da78c82 0x16742cf8a0f06d6 0x8062ee8b871b4e 0x80419085c50fe5))) (q (q (w 0x256c69786ad0632 0x1b6c2ac84b301da 0x11f43658c910006 0x19040fb42018602) (w 0x3b434f85dd0b3a 0xc36d85590966 0x804180847d1922 0xdac1898c06941f)) (q (w 0x3b45c38a0f180f 0xc36d85590966 0x804180847d1922 0x169c72c87f28403) (w 0x15644ad82010b8a 0xc23e8c910db6 0x3642100c3010d96 0x22a431285330a86)))))) (q (q (q (q (q (w 0x17746168a7308d2 0x1b6e10083010006 0x193c18c8c430fb9 0x88c1a98cc50c82) (w 0x37ec31282311eea 0xb7c2ee8c2d08d2 0x11a465c8dfa941f 0x25445078957185a)) (q (w 0x11f42ee82010db6 0x1ff418080030d96 0x22a43f742018602 0x21ac3728d7c8db7) (w 0x126428b88a91042 0x3947c246e588fa 0x1b5c5f7829b01ba 0x1ff623e882104fa))) (q (q (w 0x231c16f88d11389 0x5c432087fd1152 0x1b941b58f430b3a 0x1b9636585dd068e) (w 0x231a3fece511935 0x27162ee87ef062a 0x1b964e286e50fcd 0xd64118899b0c5d)) (q (w 0x203c4cc88c69337 0x1b9610085dd0dca 0x1f9a4ccc5a70961 0x25ba4e2c2a71e5e) (w 0x11f44ad8f2f0b52 0x283e18086cb0006 0x1b5c0cf8f851da5 0x2064190896f04fa)))) (q (q (q (w 0x37407289c5141e 0x1b9410081b308fa 0x2692372c7db0d96 0x20fc4b7cdfb04b6) (w 0xc10086e50b86 0x151c45449a58602 0x27f24d2c6e5134a 0x378448c8c2b0206)) (q (w 0x27162a381611eba 0x170c4e2896f0f91 0x9f436b8ed2938b 0x237440946d78642) (w 0x271436b87c50b86 0x374071895105be 0xc365847d134a 0x1b9410081b30602))) (q (q (w 0x170c4b788068d97 0xc0400186e50d96 0xcc78446cb8402 0x2684399811f0b12) (w 0x6c06d815101ee 0x301a36bc47d0932 0x60c64d8f430c8e 0x1fa4365820108fa)) (q (w 0x80618080030b7a 0xc060ec82e11395 0xc365c5bd0fd1 0x1f4404888388dcb) (w 0x36c0708ce68e67 0x215c3e8886b0dae 0x201e00185bd08fa 0x198a46ec5bd1071))))) (q (q (q (q (w 0x3d4259466389c2 0x25be33e869492a3 0x23ca4d2c54d18e9 0x226a479c36504ba) (w 0x256a3c4c67b0f12 0x35ac2c349c58906 0x15642fa88bc941f 0xd5453d8356970f)) (q (w 0x1b22603cea114f7 0x7a43114c4382ea 0x87c0f24c7583ea 0xd641238ea09923) (w 0x19d42844cb986aa 0x3cea673c55d0906 0x301e6038cb903ae 0x32e616f834f19e1))) (q (q (w 0x14fc502864918f5 0x298e53183de99e3 0x3ec1588039096d 0xa5e14b8f8e8073) (w 0x1872697c41d07bd 0x9240e24d6b8b92 0x37860a883549b23 0x81435b8a3911e5)) (q (w 0xf02102c30d0292 0xf8c1de4e51823a 0x3b4e07a8f909cb3 0x3aa434c82051ac5) (w 0x8162a6830d02ce 0x712698c1731a61 0xc745ce4d639caa 0x34c272ac35906aa)))) (q (q (q (w 0x4d41ef4d3184fa 0x3cbe18a89009e13 0x1672798ce110fb9 0x19344ae4f479b9e) (w 0x9c01180be92bb 0x3dd624184b29ebb 0x1b7c0744f918aba 0x6414d46df8d7a)) (q (w 0x39345c34fb38dbe 0x389e2428e26970f 0x12ca7dac63b0535 0x3ede36f8e4d090a) (w 0x3ee6193819312bd 0x16542e884311e79 0x9c4494fbb8d2a 0x3efe487858c9f7b))) (q (q (w 0x3d7a591c0fb1645 0x14fc2ca8d671af2 0x3eca7e0c16109be 0xc45c34fb384fa) (w 0x172c0e281bf1e3e 0x33ac4974b878496 0x1272675c5dd06fa 0x3daa7e1c5370916)) (q (w 0x107c3154df59bea 0x19746bc852a9f8b 0x35c613e8d709f8f 0xd827e4c537114d) (w 0x1ff274bc8c71d2e 0x359432082df04fa 0x9c47208e9706ba 0x181c6a28a528ffb)))))))) (q (q (q (q (q (q (q (w 0x2a146758ac70fc2 0x17140cc8e170632 0x1f7c33d87fd0fb2 0x14ac6b28fc88ffb) (w 0x129c19887dd0cba 0x15d2675c69f0af2 0x1ad429b8693198e 0x33aa2bac6071152)) (q (w 0x7f47e24cc78ffa 0x347c48389490d26 0x19ec1ef852b0c0a 0x14dc45546938cba) (w 0x231a29bc69f0d0a 0x241c1a085e50d26 0x15e425385370a56 0x204432e85490c22))) (q (q (w 0x12c2295c7fd198e 0x2f242ba45378c6e 0xc2c17d8ac7066e 0x22a22bac579094e) (w 0x15d454246938a9a 0xcdc6b245758cf6 0x18ec43447fd8616 0x17940fe862a998f)) (q (w 0x7841a14ceb883e 0x153463d4d4583be 0x246433e892c9acb 0x192424e4919911e) (w 0x2b1c5e488c29d2f 0x33ac4a442fb85f6 0x230e302865d1822 0x1b443ff8cdf03c9)))) (q (q (q (w 0x1b462ee86470cfe 0x337e1388cdf158d 0x2462636c33d18d9 0x1b4629f888f0da2) (w 0x27e2460c4e31181 0x122c47b4ceb8332 0xe444fc48f789be 0x5b46b349f98332)) (q (w 0x182c6364fc589be 0x137c0b08d6698db 0x38447a9811e9f93 0x8144104f5381ee) (w 0x1ac186880f1ea6 0x35943248a05107e 0x81640087d70a7e 0xa7246ec5c311b9))) (q (q (w 0xc1c47581830c96 0x28b418c87ac9acb 0x162a3d6c0f71c62 0x2b1a7a9c4db08a6) (w 0x13943354fcb834e 0x28de31f8a369f9b 0x25ce67e856f12e5 0x28de29f8a370d31)) (q (w 0x3f3e2e385c11071 0x12da7e8c0f7023d 0x1eb607b87ad0aa2 0x351a7e9c3250e45) (w 0xaac43b4d478632 0x3f56529888310d2 0xd5a7ebc16914e9 0x1a46c84fd98466))))) (q (q (q (q (w 0x49c2468c0e9b23 0x15d43ef4fdb893e 0x138c1bf8fda8aeb 0xab42d8895a86ff) (w 0xc8443b86ad13ae 0xc8c7ec48778ab2 0x3f6662287de93af 0x3e322bac5750fdd)) (q (w 0x9f45918e27064a 0x294c5c988829f1b 0x3e344d288111046 0x17746ff84a306fa) (w 0x238416f86490c7e 0x223c33686ab0632 0x3e3a5c9c5750ab2 0x23842ee83070616))) (q (q (w 0xc2c5b388048617 0xbec4f5430b9726 0x17cc793862a85f7 0xbec542866d0d4e) (w 0x160c21887df0bba 0x15d42ac830b0a2e 0x3eb217dc7d90b8a 0xc643f980ed0322)) (q (w 0x1aac465888314a6 0x129c4568a070fee 0x3ed2185cc2d0cda 0x36c45298869036e) (w 0x129c41f8391077a 0x10c4118862a836f 0x1ea22bac58706b2 0x9843d447f788b6)))) (q (q (q (w 0x54c3fb862b136e 0x156435385f30aea 0x24b4616830b036e 0x1a14251836b06fa) (w 0x19242ee88a90c22 0xb7c447867d0cda 0x15345b387db11c2 0x23ca0dbc7e705f6)) (q (w 0x6dc3f4426182d2 0xc2e18687de85f7 0x1b7a2bac3131a75 0x3f643f747f79c4e) (w 0x28d41688328915b 0x19b45b942d1984e 0x28d43198f1a9197 0x26de23d8dd491e7))) (q (q (w 0x281e51a863310d1 0x36d41be84e30939 0x1aac18c82610f72 0x145c34c86490cda) (w 0x127a130c5850b0e 0x19246ab866109ea 0x129c2c285170d32 0xc2c2ac82610ab2)) (q (w 0x222a0dbc1b7115a 0x15640db85850a2e 0x3c4a0dbc30b115a 0x1a62130c14b0a9a) (w 0x8c457c4b739d2e 0x2e4e0cc8eac95f3 0x1f7c0db830b04c1 0xe4621829a836f)))))) (q (q (q (q (q (w 0x9860028e2704fa 0xb7c0db8b010fb1 0x9f4729430b85f6 0x35744f1426184c2) (w 0x226c2e8861f0be6 0x153412587ef1137 0x172c1a9831904c2 0x1fba130c7db0496)) (q (w 0x15fc66a85f30d6a 0xd4c18c82610aa2 0x2d9c16f824b0b96 0x2ab4742862084c3) (w 0x1c943c889e38bea 0x2db43428b8702e6 0x9841918cc50ab2 0x1f6412585cb06a6))) (q (q (w 0xb7c17d830b02a2 0x6de5b387db036e 0x1fba130c2191741 0x6dc2a686990cf6) (w 0x15342ac888a8617 0x1f9c0db82fb0616 0x28d44658aac836f 0xc2e2fa8df285f7)) (q (w 0xd641aa82470009 0x3cec06f86c89117 0x12cc07889130646 0x375c29648cb8906) (w 0x127c4db837e970f 0x1564507437f89c6 0x309c10882d0936f 0xe4457442d19d5a)))) (q (q (q (w 0x310e22185830a2e 0x188c0e2836b133d 0x93612680691526 0x12924cfc6c30e01) (w 0x2a4e1be84e30a9a 0x2a4c3f04d3b907e 0x357632685a29527 0xe4431b8edb096d)) (q (w 0x263c3f04dd590d2 0xe2c2578f509baf 0x2e565ca87ee895f 0x38826ffc37d1e8d) (w 0x15e40db4e8587d2 0x3a5e62287ee836f 0x1f7263ccc79036d 0x14aa46bc14b11ae))) (q (q (w 0x14ae10088311176 0x120c38a87631ad1 0x1f723b1c8691baa 0x2aba6eac7ef1f8e) (w 0x1f746ea83410a9a 0x220c0c88aa8955f 0x294e4088a5310d2 0x22c09280ed1105)) (q (w 0x1f82554c14b1432 0x24a4095437f86fe 0x3c6e0ab86de9bab 0x1b6a7a3cc790fbd) (w 0x1fa236dcfd50a9a 0x389c08a82011e36 0x1b6e13e80390db6 0x1f6a634cc690fb5))))) (q (q (q (q (w 0x39e0db86db01ce 0x1b6e3088a531155 0x1a142c387630b09 0x1b6a455c1b30402) (w 0x22ac34288d70a9a 0x22ac55481b701ce 0x1fa2073c0e7036e 0x33e2073c0e71886)) (q (w 0x32dc41188bb06fa 0x138c1e746db8bba 0x1ccc41c837d1157 0x138c67c4733822a) (w 0x21dc41f48d786fa 0x235c3f04a539152 0x294c36d4c438862 0x294e0db88d70402))) (q (q (w 0x310e0db8c430b0d 0x310c0a5854d06fd 0x145c2c440e781ce 0x189c21884211232) (w 0xdfe2ee8271196e 0x3ad248cc14b1a4d 0x2d9c3ed4c4381f2 0x145c16f899a99f3)) (q (w 0x177433d88a9150a 0xdfc3ef8db11337 0x349e07381b7094e 0xefc1dd801706e9) (w 0x382c3a783911d6b 0x3a142c44f1b8886 0x1fa4742cf1b0886 0x349e0738d270402)))) (q (q (q (w 0x382a3a3c7470fb9 0x1f7a78dceb50e9e 0x12143b44e419c82 0xe4475d86df0ed3) (w 0x1fa465c829b0032 0x804720854d1152 0x15fc0a58115036e 0x9f433d80e71a4e)) (q (w 0x1b4c3b486be9973 0xeec1df801700da 0x33e23b4c3911d76 0x32e60738a1f1972) (w 0x32e407385510e8d 0xe1c0c28edc9c83 0x22c0928103001e 0x52c3ee8a191856))) (q (q (w 0x32e469381b71c82 0x39e07384a71b62 0x2012295ce970a55 0x3cec44547f58fea) (w 0x39c5494c2b8eb6 0x2a4e00c817881cf 0x1eb248cc9190fc1 0xfbc5c347ad8722)) (q (w 0x3643664cb98c3a 0x39c3df4d2781be 0x12cc2418d689c83 0x180a6b4c5870b0a) (w 0x155c1c88a2d1d0a 0x28b42548ed49dbb 0x3b740388d410c06 0x35a42ab85530cf2))))))) (q (q (q (q (q (q (w 0x1af436487930ee2 0xc7c18d8e230d7e 0x47c15880df01b2 0x1a1472080f71c22) (w 0x1a7c0db81b30402 0x34647ec827d0cf6 0x39e67c80e71fb2 0x1fba33cccb90b11)) (q (w 0x3dc25b85b1117a 0x35a62d888bc9973 0x341276aca350fdd 0x3dc0738cb99972) (w 0x39c2538db11c82 0x3b761be83c881cf 0x12a631b84a90b65 0x47c24280df00e1))) (q (q (w 0x1c625b839b0966 0x12cc24180df16c5 0x1f7a5b1cdd10b0a 0xdfe3f481b706fe) (w 0x17d43a08dc70e41 0xdfc21b87ef05a2 0x3f6407385871ba2 0x10e40198b6286ff)) (q (w 0x161c038811f096e 0x2d8e03f8dfc80e3 0x18dc2418b5b1bb1 0x85e10b85849bfb) (w 0x3d4625884831bb1 0x1f843d4808f1db9 0x35040db838b0862 0x10dc6e88f510cf6)))) (q (q (q (w 0x39c2c385850ec6 0x1a1410081b70366 0x374a10bc37f042e 0x232c2f983590462) (w 0x26dc6ec88cb9b8e 0x10c46e888211036 0x16143b1807101ea 0x1a140d982010b0e)) (q (w 0x10c4465883e9ba7 0x6cc0388dd901ea 0x8041cb85871ba2 0x33fa465c5850d0a) (w 0x16942ce81c90c82 0x232c2ee837d1dba 0xe2c6e980ed0862 0x6cc073876300e2))) (q (q (w 0x39042c28587036e 0x1c63f486850402 0x1c46ec84ff1da9 0x1a146fe886b0962) (w 0x16142c38dd10402 0x1c61bf82170fb6 0x7262a985570cf1 0x85e06f80d91dad)) (q (w 0x85c2a98afb0391 0xc346d441c98952 0x129c55787e8842f 0x1c42ac80e70af2) (w 0xdfe03884a71b62 0xdf40bf85eb0b49 0x19ec3ee87e11c1a 0x7242f98e850aa2))))) (q (q (q (q (w 0x39c720807106fe 0x287c3428201036e 0x1f72038c7db00e2 0x2d9c03841c981ce) (w 0x1c40a88fd880e3 0x236c3f4437f9c82 0x6dc3ef814b061a 0x13fe720807102a2)) (q (w 0x19e63de83311365 0x6923b1c30d11e6 0x2d043a180350e32 0xbec1688ead117a) (w 0x1d8c418854d0bea 0x6dc0d9837f09fe 0x53c0a8814b01ce 0x7260e48e4100e2))) (q (q (w 0x3f64418830d0cf1 0x6dc0e4814b0ab2 0x1c40a7815101ce 0x117c4f440719c82) (w 0xdf465b8cdf1902 0x31e43e48f6d0bba 0x1c42e185bd0d0a 0x35b439940e7836e)) (q (w 0x7262e185bd0fa2 0x115422f8fc307bd 0x22ec41186db06fa 0x8040e480e70f8e) (w 0x39e03885c3036e 0x1f1c402852b1055 0x170c07385591d2e 0x32e2073c0710b7a)))) (q (q (q (w 0x17cc6e342d181ee 0x37442188b870c5a 0x156450785870b0a 0x80434282710fde) (w 0x156416842fb836e 0x16f417d886310da 0x1f7c62280e700e2 0x1fa4168c99b01cf)) (q (w 0x204a17dc0710b7a 0x204a1bfc81b0b92 0x10c428b88d714a6 0x13fe0db85870b0a) (w 0x170c27f85591a75 0x21dc3eb44ff80e2 0x15640e4452b8f8a 0x16f429584ff10c6))) (q (q (w 0xbec0738071036e 0xbee3208f6a8393 0x20fc27fc54d1bfd 0x169c4ad4679928a) (w 0x37445c384831b8e 0x15644db89770b4f 0x1a142ee86791042 0x170c0e480e70402)) (q (w 0x2682073c2d100e2 0x15342d48d5708f6 0x20e407b827d0562 0x170c073880b1036) (w 0x39e03881c90b7a 0x1f240e4c37d1e85 0x170c0db8a830306 0xc1c7b842d180e2)))))) (q (q (q (q (q (w 0x60c7a1837d1046 0x19e603885c3036e 0x25a4302841f1291 0x22a454289eb0c82) (w 0x1b6e0db867b1f52 0x3d0c1be8493107d 0x170c0db80f70306 0x1b6c168867900e2)) (q (w 0x60c0e442d181ce 0x6dc2e182d11026 0x1f42073c0e700e2 0x16a425b41c98b7a) (w 0x1b2c03842d19a0a 0x1f82073c0e70927 0x26943ef46798b86 0x21dc69d46db8bba))) (q (q (w 0x14aa38cc54d1152 0x5442e187190d26 0x14ae36d807101ce 0x5443e285c31231) (w 0x1b6c03881b70a56 0x2574460452b81ce 0x3f0c1e5841d07be 0xdf4271809111ae)) (q (w 0xb447ec89e48d27 0x72407b80710b7a 0x6dc46e886d0d26 0x722168c52b00e2) (w 0xb440a888dd0d26 0x1c40db80e70a56 0xb462e1882281cf 0x189c6bc8ccb1eb5)))) (q (q (q (w 0xb442ee8271196e 0x227a295c66109ea 0x1f7c51c82bb1f96 0x1c1c2ce86410c9e) (w 0x3d1c2ee852b06fa 0x1c40db8579094e 0x230c4f5452b81ce 0x1a4e2ee88a9118e)) (q (w 0x376236dc5c3107d 0x161c6e883b3138a 0x2aa42ac89b70b0a 0x14ac03882010d0a) (w 0x1b6c3f08559036e 0x6de03880e70d26 0x15644db85a70b09 0x169e2e187c88767))) (q (q (w 0x1b6c1d9871982a2 0x80434281b70d26 0x13fc29580e700e2 0x16f441540718bba) (w 0x1c6038849281cf 0x26f20dbc9f90fc1 0x1c43f343b38722 0xdac1d987e08927)) (q (w 0x19243ec87bf0946 0x124c29f8fc1111e 0xdf468644a3985a 0x128c26d84690bba) (w 0x35aa251c4a70926 0x165c21882970ba2 0x11ec67d42978b22 0x15441dd886906d6))))) (q (q (q (q (w 0x137c2ca858f0862 0x13fe1c8853f02da 0x15446c588b1052d 0x1f441028a070bea) (w 0x311429f807109fe 0xf7c2e8896e852f 0x16542188ccb0c3a 0x17d40b68fc509be)) (q (w 0xa5c41f88390f92 0xa5e622853f187a 0x66c1eb8a770db9 0x31346c585b90b2e) (w 0x36145ba836b07c6 0x17d46e383910766 0x45410287e90fc2 0x1f7c61e8c45052e))) (q (q (w 0x8163ec84930946 0x166a14bc14b1e25 0x124c102853f060e 0x332c5da42058fbe) (w 0x14fc6b385951f76 0x1efc3f484df02c2 0x39ba27fcc3d0fb2 0x7143ed819b02ea)) (q (w 0xf8c3f4824b1326 0x1f6403583b316ea 0x13fc10083911b0a 0x128c61e8493040a) (w 0x312c3a942058fc2 0x8165b382048947 0x3f0c4b98f5307bd 0x1a542f484db06fa)))) (q (q (q (w 0x310227fca050c92 0x81610284930a7e 0x2fe2295c03f0585 0x19443218ac706ba) (w 0x1a8c154435d96e6 0x2c5c54c42a99b92 0x1a4e0f48aac8b37 0x12da351c01b0779)) (q (w 0x365236ec0f50736 0x59473c4733890a 0x3d41cd8a2c8e87 0x23dc4968c1281eb) (w 0x1efc29f84df1f92 0xaac2dc47638926 0x18c46c54805945a 0x1c842eb8aac9017))) (q (q (w 0x69438b8715048e 0x220c3528a2c8baf 0x1c5e1c880f71c22 0x1afc21e8061077d) (w 0x8440d287150e42 0x362c2dc86310d52 0x17d462680f51b8e 0x361445687170fd2)) (q (w 0x124c36881b30722 0x20c4678883e8e2f 0x1b443f448779fb2 0x16bc25482a8915b) (w 0x22b42fa8805117a 0x3dc13e8e110562 0xaa6249871710ee 0xdf4502835d0b1d))))))))) (q (q (q (q (q (q (q (q (w 0x23cc2a887e109b6 0x1fa43ef853f0fba 0x1b4438b88770552 0x1a9425b42a98926) (w 0xd7607b8e31145a 0x14fc3ef8d650fb5 0x8143b182a90926 0x39c67888dc8553)) (q (w 0x81424986d10552 0x120c20b8dea8553 0x26844418a2d01be 0x36141c880f71d76) (w 0x33f4486876c8953 0x272a38bc53f10c6 0x362c07a82470c72 0x304448385f31136))) (q (q (w 0x229c3c482df0fba 0xc023b6cd850a7e 0x1db43f7430184fe 0x1b4403884a90e2e) (w 0x1f82038c1b30926 0xaa4038853f09fe 0x1fbc10287630926 0xdbc03083bc80e3)) (q (w 0x1e1c1a489e28953 0x13fe18086c71396 0x91c1738ae71559 0x18e4318888909fe) (w 0x17d418085d70b6a 0x8ec7b0831689ff 0x36418bc4ff03ae 0x33440d98a2d072e)))) (q (q (q (w 0x13fe2fa8dc701ea 0x17d46e38397062d 0x157c19185d6862f 0x16cc3188f791112) (w 0x3c418083170b72 0x17d407a8dc709fe 0x1a140388cd10fd2 0x81424986d10366)) (q (w 0x1afa038c7630552 0x158c6cc877d0952 0x28b425b8483082e 0xe4407b8ebb1342) (w 0x60c3ed40f19b0a 0x1c60388cf88553 0x12345b1845d079d 0x136c1be8a051f86))) (q (q (w 0x14fc368807111ba 0xd4a038c2050926 0x32c36f42058646 0xc5e5a182528603) (w 0x12ea249c4270c19 0x1642254c56d099e 0x17142d944ff82ca 0x122426384ba8baf)) (q (w 0x1c5e2488c188da3 0x1b0a3b1cbd7001d 0x540df476d81be 0x1e260c98e7a8efb) (w 0x21de3618f410dbd 0x176244dc9370fdd 0x103429b48ad87d6 0x54c2c3453797ea))))) (q (q (q (q (w 0x1e2457b82b09177 0x22f613e80d901be 0x4e648b81390d31 0x4e4460c2010fc9) (w 0x4e6299858f0cfa 0x4e43f1848b1585 0x47c5e683be8273 0x232e03887e29187)) (q (w 0x1f7c46bc14d0f51 0x23de02682c291b7 0x31ea486c2011195 0x1faa48cc67d0a66) (w 0x3e7c3f5495d89ba 0x1f924b4c7e300e2 0x25a64b487e31ae6 0x25be20e83f907bd))) (q (q (w 0x25ce2fa8eab0d51 0x1d8a4b4c8c112d1 0x114c1cf8bdf1bf2 0xf7a229c56b099e) (w 0x1d8e75485e91232 0x10742628c030285 0x19fc3b1856b0b22 0xc340b386990c92)) (q (w 0x151c4b4865f1232 0x133c2b58c0a8cff 0x246632d89488d33 0xf7c1fc83f515b5) (w 0xb7c13e829b02e2 0xfe423a869c87f3 0x163c2b38e011ace 0x206a1fcc16d09a6)))) (q (q (q (w 0x1ebc23185cf049a 0xf7c40e88130fe6 0x359c26c867f07f2 0x163c2b38e010862) (w 0x151c3ed816d09a6 0x38041ef846507f3 0x134c2c785671ace 0x1164792447582da)) (q (w 0x164c2b583de903b 0x14cc2a184d302da 0x11d440e83f892d3 0x32121fcc47512d2) (w 0x87c13c8f250ad6 0x28cc79383631e26 0x5b41fc8f17060e 0x95c49543f989a6))) (q (q (w 0x159c09c447587f2 0x134c5638a90903b 0x207423a83df02da 0x35bc007447589a6) (w 0x107425e8109020a 0xfe423a856b0b26 0x298a1fcc4d302da 0xfe434c84d3103a)) (q (w 0x196c25443f982da 0x1304287857688eb 0x17ec35644a9897a 0x16fc710450f8ab6) (w 0x12e625c83a88d33 0x47a40ec5d51395 0x8fc5ea49698026 0xbac1718dca934b)))))) (q (q (q (q (q (w 0x31645a9871e9367 0x196c2b68af4936f 0x27161768e52937b 0x27ca3fbc7f71f6d) (w 0x6fa4f1c18d151a 0x146c1eb49e583e2 0xa4408680d693e7 0x2d341ab40d78922)) (q (w 0xa0c018894e941f 0xabc1598969023e 0x12ea50fcb0d141e 0x2052529c6450ca2) (w 0x209a531c8170402 0x111c1264a778006 0x1c943c885da849b 0x281e2ac8a069507))) (q (q (w 0x28f2548c2e906a5 0x15744344a3d82ce 0x1c44214aa98906 0xba414d4aad8402) (w 0x2b0e2b98b14955f 0x2b6e1ce87570e3d 0x2bbc3aa844d0e35 0xa0c38d444d873a)) (q (w 0x180c5ab87930562 0x1d62226c003089a 0xacc156803301a2 0x6646c48ebd1c36) (w 0x15b444684748eb3 0x2c5e269859295eb 0x2d8e24184fb0961 0x3ad25b3c3e91abd)))) (q (q (q (w 0xfbc6e14b738c36 0x22be4578560976b 0x13025eac56d1231 0x197c0858a131846) (w 0x2a125ebc4cd0912 0x15146584bf58cf6 0x3740728b0297f3 0x3747604b0384fa)) (q (w 0x68c1ca85b89817 0x304e1d384c49823 0x2c5a530c53d14c1 0x2efc7504b178ada) (w 0x4745458b6e9833 0x2d0e5a182509517 0x21d2611c325171d 0x131261ec36d0ba6))) (q (q (w 0x2fa42d94c4d8222 0x15042524be98b6a 0x29fe2b68a7e98f3 0x163a63dc111097d) (w 0xd62640c5670a62 0x3142642c24f029a 0x26546624cb18a82 0x25424cac66f0642)) (q (w 0x149c36484830aba 0x1dbc06f80e301b2 0x109c19d86b48edf 0x15b432d83a718f6) (w 0x31ee1448d8c92a3 0x1b2261ec5251879 0x128265cc0db01c2 0x17045c94cc5898e))))) (q (q (q (q (w 0x332e29085829727 0x12c2329c2890ca5 0x160a668c4831cfe 0x31e266fc4430aa6) (w 0x159c64b4c7989be 0x33ee31984b499e3 0x255267ec47d0931 0x17ec53249399272)) (q (w 0x41c15b49559d8a 0x33fe06c86be856f 0x219a50dc1531435 0xe343ad4d058a42) (w 0x34ee29185889a1b 0x108c05e4d5f8876 0x35960b18423818e 0x292a6b6c5df0b39))) (q (q (w 0x92c7d8425d84ba 0x35e61258a909adf 0x2eca6c6c557096d 0x15942c14bb380d6) (w 0x16401a811e8acb 0x1db606c876c9b2b 0x3bea6e4c06b1185 0x32041ef4dd38a7a)) (q (w 0xd62640ca691ba6 0x27726ecc1f903de 0xc6444c49dd80b2 0x37f6069813e9bd7) (w 0x1282286c50d026d 0xb943c44dff891a 0x390613e8aae9c43 0x16242c2840d089d)))) (q (q (q (w 0x50416b81489ca7 0x39be77182ae85af 0x33a273cc3e306e9 0x14e424f45678ace) (w 0x127c01189ec9cf7 0x150463c8c2f025e 0x11e42c449ed82c2 0xe0c64a4e858a42)) (q (w 0xf6c2a28c6a992b 0x8be11780aa98d7 0x283251dca3b0d61 0x131c6404e978852) (w 0x3aa652583649903 0x2472756c2830f11 0x2b947994ec189aa 0xc9c5974ae582be))) (q (q (w 0x90c3114ed5864a 0x17cc53245cd8b9a 0x297412e8a7c9dc7 0x29f622f8c1c84bb) (w 0x3c9a226c7590899 0xe9a3acc25f158e 0x8ba563cbfb19a6 0x164361422f885a)) (q (w 0x133425d4c1d80c2 0x6144a04efb8912 0x308632f8c209e27 0x18ec24087890561) (w 0x3c9e446887e9e2f 0x3c9a76ac3211da9 0x3ad220ec421083a 0x17d47514f278e9e))))))) (q (q (q (q (q (q (w 0x2fc65ab8bf09d47 0x37d2799c01b12cd 0x196c7a64df58cb6 0x3cce79984989e83) (w 0xad632882b50989 0x2f7244ac8951d85 0x11b464f4f478ada 0x3d3613a8dec993f)) (q (w 0x246630285731231 0x27627a8c01902f5 0x104c1dd49d986da 0x104e2ad84330d4e) (w 0x3d4e2ad84330b05 0xb1c344829514c9 0xa563378871126e 0x3d6e0708aef0931))) (q (q (w 0x30227b0c65b175d 0x43415f4c0982a2 0x3b727b5c65f0522 0x31a76ec07f0742) (w 0xa5213ac16904ea 0xca27b6c58502a2 0x86467286f105d6 0x1d1433786ab14ca)) (q (w 0x7ac1ab4f718eb6 0x32760a78c9c9ef3 0x3e361df8e790779 0x2dba5edc68117b5) (w 0x7ac50f4f8f870e 0x347c11689489f53 0x1632116c67b0d66 0x30743af4d1f82ca)))) (q (q (q (w 0x3ed619089729f63 0x584635c00b18d5 0x9c20083889f6f 0x100606f8cfe804f) (w 0x197435c864b0575 0x102e205853699ff 0xb5616a81fd1921 0x14de4c686351389)) (q (w 0x12dc25886371db5 0x14bc1e985289923 0x14be6d88a648a53 0xef24f7c9ef13e9) (w 0x3e4a4fac06b0b9e 0x3dac0074edb88ca 0x3eee00187e49f27 0x3f060c483110545))) (q (q (w 0x26d651c82f71369 0xa244e3879b1539 0x1f2c10087cc9f87 0x3f1e46087e29f8b) (w 0x70c565cab11595 0xcec1af4fc99296 0x3f563c888ac9f97 0x224a7ecc0030fc5)) (q (w 0x38c3f1416f82de 0x11fc28e87aa9fb7 0x3f760f783528f57 0x1c7456684170d55) (w 0x19bc7ee85d90f0e 0x395c292851d05d2 0xba4337868d05d2 0x8341f386f09fbb))))) (q (q (q (q (w 0x2d4c1ac83550d22 0xb1c11e4fdf98b2 0x27c27f0c68d047b 0x24fa018c0330062) (w 0x11bc27f49f18c6a 0x38c42d482b289ff 0x45c1aa4fe381ee 0x29fe32d8a7e9fcb)) (q (w 0x19b43188c8d0d71 0x25b41b7896a991b 0x29443918b670d92 0x7bc345436f8c02) (w 0x3bfa4b5c2eb06a6 0xdbc25582831c26 0x21c4585859b0aba 0xdba255cebb0722))) (q (q (w 0x1a9471388690906 0xe4475d84ab064a 0x25b41f38d4286df 0x86453244ab96ce) (w 0x12e2709c8711a87 0x15a409c44b98096 0x2c5e0b68b168273 0x3322678c48f19e1)) (q (w 0x12246624cc989c2 0x10762b9841c998b 0x26d277fc4df1221 0x153c2f743398672) (w 0xece2e383b28bdf 0x36324dac5c514a9 0x171c5d94d8d871a 0x3b262df8ec89767)))) (q (q (q (w 0x305a507c31f141d 0x17041854c17990e 0x186630c8b728617 0x2aa1d4c9510751) (w 0x2ae06380bf0442 0x204a110c5c31079 0x30c477749518b86 0x2dce174836b092e)) (q (w 0x1fb216bc6b705ad 0x178454f46b78402 0x3ccc28b8c929863 0x3f9e23e85510aba) (w 0x3efe2bc84e91f7d 0x3b9c7228bed1755 0x49a5d5c3d30a3a 0xbc41d5804b121e))) (q (q (w 0x129c2bc84e90122 0x3b847994bed8dca 0x17143ec4f339d4a 0xf740018bed1fd3) (w 0xe6c5714bed8f7e 0xc847f14feb87ae 0x157c7f54fe38006 0x19bc6c089e11d4a)) (q (w 0x2fb43ee80f70d6e 0xac27f6c4f90fde 0xc2d48feb1aaa 0x3dc4f0841108fa) (w 0x38439a4feb9b02 0xc2d4839b1b42 0x1cd607b89e11b02 0x3faa649c5351925)))))) (q (q (q (q (q (w 0x243c6a64fef89f2 0x3fbc2b485790f7e 0x1f7435b8fed0dca 0x3efe28b8fbe9a9b) (w 0x1c7452889b31e01 0x26ce3ad8c7d0c02 0x38c20ac4150fb1 0x2fb46a680030b8a)) (q (w 0x26664cc8a6497db 0x268c3e18e410f8d 0x72c1e4838b1d4e 0x60c0b8837904e2) (w 0x8d440741839b3a 0x208439a80e31062 0x1b943088bab0af2 0xf7a11ac6b7075a))) (q (q (w 0x2fb411a8c7d99b6 0x1f5a6a6c6e514fa 0x29f46a68c7d98fa 0x20426a6cbed0dca) (w 0x2eac39a4ea79fd6 0x53447a86b48e6b 0xf7c3d786050ade 0x15e411a8ea70e6a)) (q (w 0x184435b8bab17da 0x60c3df83ad0dca 0x3534118827104e6 0x60e35b86e508d2) (w 0x36c1588d551b2d 0x2eac4f085a901c2 0x8d607b847d0006 0xeb40c187f30f82)))) (q (q (q (w 0x60e35b86e50c22 0x91211ac2350fe5 0x3b8c53c424585d6 0x11a41d682711fce) (w 0x3a9c7f187dc8b53 0x18445d582350b52 0x19bc75283ad0dca 0x8d623e86b71dc2)) (q (w 0x323c190896b1365 0x1f143e085a90f8e 0x2eac7528ee1046a 0xeb423e81830cde) (w 0x171435b86e50c22 0x36741ef41838006 0x25f454f860503f6 0x291c11ac4690bc2))) (q (q (w 0xd6402a880e8b53 0x1ef4418814d01c6 0x29e464f823104e2 0x13cc40740558dca) (w 0x29f41ef44f381c6 0x13cc02a825b0c12 0x2fb437288010fae 0x15600185c50306)) (q (w 0x29f40e38d5b0ffd 0x16a432e87811b3a 0x15411a89070fb2 0x17140c18bed0dca) (w 0x340c77840558006 0x18e42dd41c78306 0x7d41cd8aaf13c2 0x1a9468d80e501ba))))) (q (q (q (q (w 0x1f0c4d98fdd17fe 0x26641eb81c70f8e 0x2eac7528ee1054e 0x340c1d686e50c22) (w 0x19bc23e80030306 0xc7f486b700aa 0x60c7f389988307 0x1543378ea51dc2)) (q (w 0x11a41d6847d0006 0x2b8202ac6b70dca 0xde424c83df0a2e 0xbc47868a7306d6) (w 0x11f425889990716 0x13a435b8bed0dca 0x3efa0c1c00300aa 0x154402a86e508d2))) (q (q (w 0xdac1ea87d8838f 0x11f40c181c70932 0xc2e280550dca 0x60e0988ce680ab) (w 0x15602a8f730fc1 0xbb472b81f511a1 0x342c293896c838f 0x1a3211ac71d0ee2)) (q (w 0x13ec34642f18a42 0x15b411643d58ce2 0x47c0798ae289d3 0x16a621d8e9489e7) (w 0x16ee279805915c5 0x7840f1860d1c19 0x340868c128dcb 0xc4c0a4471d8cbe)))) (q (q (q (w 0x28e415d47358a8e 0x209402a88268f03 0x2d3c0df47c3905a 0xb2416382ae8fe7) (w 0x196c2b68c968593 0x3b4c65c806e8fff 0x11642b5858c80df 0x203e2088ede9003)) (q (w 0x25f6207840d14c9 0x26ce10882190b71 0x3ed24f0c41d0b25 0x49a539c5c10332) (w 0x19545124a79810e 0x2a7e1c38cc48cab 0x17145a7c1991101 0x2fe65fc8bd297db))) (q (q (w 0x281624585311409 0x304e07b85591ed1 0x7f451d8d3904f1 0x9e619d836706c6) (w 0x318a018c02f0061 0x38e251dc48b0a62 0x30de1c88559186e 0x318e08484d719dd)) (q (w 0x3a493c289124d 0x135c5378c631b5a 0x4142488aa694df 0x14943b34aa789a6) (w 0x2bec69d4c9f8a3a 0x3a042ab855307ae 0x339e2ac8e12998b 0xfb62c183ed0c41)))))))) (q (q (q (q (q (q (q (w 0xefa677c4d7025d 0x1e543908c1d1cb2 0x27d23cac6030f26 0x5445964d0386d6) (w 0x27de4fb82ae9a73 0x38aa69dccb90e45 0x844a04d4d811a 0x25ea6aac64d18e6)) (q (w 0x1d6a6adc1510a42 0x18e458e4dad8a46 0x33f62908cfc9c57 0x161a71cc7251fa9) (w 0x260435c4e598866 0x17647224e818c1a 0x395a74ac79107ae 0x3f844b64ea59bb2))) (q (q (w 0x173c5ba4ea78cde 0x3b7e7d686b896eb 0xf5a6a6c4d71a99 0x3f7c2c44ee38816) (w 0x8b448c89ea9de3 0x82c10785b89e03 0x3da64d983571e1b 0x16dc2f981911dbd)) (q (w 0x1a2276fc65d0b66 0x3dce291858307ce 0x30a78dc57b1e35 0x1c9474a4fb5813a) (w 0x3f561b68e769f7f 0x3f607e825d04f1 0x16da12ec43b1fa9 0x11ec31b82b1179a)))) (q (q (q (w 0xc7c36342798c76 0x3f7600d83729fab 0x27622e6c5d50b99 0x155468549d98c66) (w 0x38fc5dc82b29fbf 0x2ee619081990b8a 0x347a7f0c03f0361 0xf745ed4d1f8a82)) (q (w 0x2fe62678bf897b7 0x187431081ef1685 0x3dc70f8d589687 0x11e21480469c3f) (w 0x10a61b18a9506cd 0xf2e2ce896f0795 0x299a3f9c1930fe5 0x296c3ed496f8ade))) (q (q (w 0x1a3e2b7868e94cf 0x2a5629885691959 0x16ca17bc2f70fb5 0xfa44d34fe38822) (w 0x6644f886a887d3 0x1c43f649a78642 0x3f9e5c08b1a93e3 0x19dc141832505a5)) (q (w 0x3fb63218fc29fd7 0x3a4585831f1d6d 0x5e4388870d0dce 0xe43fb46e78032) (w 0xb6616c81e48073 0x3ab2585c15106b1 0x195c3324ead850a 0x1f9c6d88f2c9d6f))))) (q (q (q (q (w 0xc1c3ac83689e5b 0x296c79687ee860f 0x135418384290632 0x1fa43f0866b09ce) (w 0x15c45ed43078fb6 0x21c418687ec8853 0xc6419b8db10fde 0x13541b383690612)) (q (w 0x3cc43f24a5b8cd6 0xd8a19ac319066a 0x296c5e4833505f2 0x1fb217cc66b09aa) (w 0x271433343359182 0x2f26270892e94b7 0x1f8418382f90fd1 0xc1e34083de85f3))) (q (q (w 0x552796caf71781 0x1b1c3c886fd1892 0xbe43df4c498e4a 0x10467642f99eca) (w 0x24862348921181a 0x3322676cadd0fb9 0x316c27384691242 0x154443987e289cf)) (q (w 0x1f9427380f718b6 0x1efc67687e71462 0x1f847b287e905f2 0x139e11281b085f3) (w 0x3f6a331c6631fb5 0x1f8433186431792 0x21ce071884a8cc7 0x198e7b286630f7d)))) (q (q (q (w 0x22943eb83f10fd9 0x242c3e687cb1f8a 0x1f2462789ab0cd6 0xfc42d648a58cc2) (w 0x26ac3f187ed0296 0x208407b8db29243 0x2294490884b10ba 0x2b3c4d584a70296)) (q (w 0x210a452cadd1216 0x80428b884b1416 0x199431f88a511d6 0x1f6c4d58acf1216) (w 0x3d9417c87e10296 0x3adc41a42f98cc6 0x229662787e48cc7 0x70217cc2f90cc6))) (q (q (w 0x3bc07988850232 0x6644af8d71064a 0x21c47b98d108cc7 0x86a475c66f038e) (w 0x84c300819f1b12 0x2c8410d4921864e 0xc9c1098601033e 0x1c410088449357)) (q (w 0x15c409a84189417 0x37c6cb41358d02 0x12dc31984831ee6 0x2f2607b84b30e66) (w 0x2faa62dc2e51675 0x34dc3488cc987d6 0xbc431980e50932 0x3d52676c27d0a42)))))) (q (q (q (q (q (w 0x9f444c82b10422 0x26ac73586f09b67 0x29e460781269d6f 0x196c2b88ce8981f) (w 0x14f629e88d899d3 0x289a46cc3a10789 0xa047124c6198c2 0x3cc62b68a469c4b)) (q (w 0x212a7aac0550fc5 0x1f927f7c85500aa 0x3e6c3f44ff19eaa 0x2a5e54b87da9fe7) (w 0x14f27fac56707bd 0x59c6dd453d89b6 0x2d265a487da9fef 0x143609f850d0291))) (q (q (w 0x17625d8cbb10fb5 0x113e1f3844f1b06 0x24da43ec87d0fb5 0x355a6c1c8711da2) (w 0xc347bf4ed18a2e 0x39762918e5c9eff 0x3952732c0df1cc9 0x1f9272ac9d71e76)) (q (w 0x3644e54ff99aa2 0x2dce5b989c29ff7 0x301a238c42108e1 0xfec2384c07977e) (w 0x11c6232859487f7 0x3f27fec2eb0e49 0x26fc0a440fd82ce 0x400647d849e9fff)))) (q (q (q (w 0xa8a801c4790de1 0x3e947cb42a3851a 0x154c7ba4f97824e 0x2f465e887da9eeb) (w 0x2dca7d2c31b02b1 0x2c0a5b9c52105d2 0x9f415782ad006a 0xabc75682b29607)) (q (w 0xba413e81b49d5b 0x584776858e836b 0x318663087daa00b 0x39ea710c2ed1c41) (w 0xa7c3ed4e7b8916 0x401e16f8d1c853f 0x40262c384fb170d 0x135627684d51f89))) (q (q (w 0x209a238c16508e1 0x253a805c8250402 0x275c5868b7f01c2 0x1ee24a7c32116f2) (w 0x361c58c47b99b6a 0x40361f083de9b6b 0x2b8a807c5fb1a15 0x2fec1ef501196fe)) (q (w 0x405617c8822a027 0x70a80bcaf71131 0x11c47c450198c36 0xbb4573868a88e3) (w 0x3e2645e871e95cf 0x2b1280dc27d138a 0x407630f862307ca 0x32f280fc1610b25))))) (q (q (q (q (w 0x32143d750218a82 0x6646b750239036 0x3f5618d8fd49adf 0x2f6a520c6571481) (w 0xc143ed50258cb6 0x409e2e98eb4860b 0x15cc43f84271291 0x155c2c1487f8cb6)) (q (w 0x19b44ce5029886e 0x3aca4cec6af0c56 0x19242504b4d969a 0x67c0d18d3a8943) (w 0x339c6728c489d67 0x25b40fc8a010b0a 0x34447b84a01926e 0x157c6e14c4990e2))) (q (q (w 0x157c193823499cb 0x29945668c231d32 0x25211ac66f1b8e 0x371204ac0c517ee) (w 0x26c4ff80bd0082 0x2e5c4b649ff808e 0x19bc29084ab05e2 0x3a825cbc55b0aaa)) (q (w 0xc8444a4dc79d4a 0x181c65f86b0912b 0x3a966c28fb0997f 0x129272cc5571cb1) (w 0x1f6a7b8c54b0706 0x15c4563487b90f6 0xa343ed4ac787ba 0x3ec628d8584851b)))) (q (q (q (w 0x1f6a815c63b15cd 0x2cfc3104a3f947e 0x9fc7fd502d8bfa 0xe442e1835ca05f) (w 0x2ffc0f48f4486bb 0x3d161738dd906b2 0x40c61f4843d0781 0x1f6a819c41d162d)) (q (w 0x61c3ed430f861e 0x5f60be87da830f 0x1f6a14ec29d0fb5 0xb043ed42a18542) (w 0xc0e18187da8583 0x1f6a152c2a50fb5 0x6043ed486f90de 0xa2614487da8303))) (q (q (w 0x1f6a145c28b0fb5 0xbfc3ed42fd85fa 0x6260c487da85ff 0x63a0c6c18d0fb5) (w 0xc4c3ed418f8526 0xc4618887da8627 0x1f6a484c9090fb5 0x24143ed49af935e)) (q (w 0x26fe4df87da920b 0x1f6a4acc9590fb5 0x28cc3ed4a819502 0x271e4e387da9467) (w 0x1f6a4abc9570fb5 0x2a8c3ed4a9d953a 0x2ad655a87da9547 0x1f6a552caa50fb5))))))) (q (q (q (q (q (q (w 0x28843ed4a5994b2 0x2a2654487da9443 0x1f6a546ca8d0fb5 0x1e5c3ed4ac99592) (w 0x2e0e5c187da8f2f 0x1f6a5d2cba50fb5 0x2da43ed4b919722 0x2f8e5f187da96d3)) (q (w 0x1f6a478c8f10fb5 0x31543ed4abd957a 0x336666c87da98ab 0x31ca367c6cf0fb5) (w 0x335c3ed4c738526 0x3e667cc87da99af 0x1f6a77ecefd0fb5 0x7dc3ed4f219e42))) (q (q (w 0x2026149880883ef 0x1f6a471c8e30fb5 0x1fc43ed4a7194e2 0x1d963b287da8fe3) (w 0x1f6a370c6e10fb5 0x2f9c3ed48d391a6 0x2ae655c87da97cf 0x1f6a4bcc9790fb5)) (q (w 0x3e743ed48e991d2 0x200e40187da9f3b 0x1f6a4f1c9e30fb5 0xadc3ed46538ca6) (w 0x31ee63d87da856f 0x1f6a19cc3390fb5 0x27bc3ed4fc39f86 0xb5e14982d693df)))) (q (q (q (w 0x1f6a61dcc3b0fb5 0x26c43ed4fc19f82 0x1cd639a87da9363 0x1f6a493c9270fb5) (w 0xa4c6aa4bcb9796 0x35567f687da8527 0x1f6a151c2a30fb5 0x3ffc3ed4a2f945e)) (q (w 0x3fb62698ac68fb7 0x1aa44388417115d 0x17241264fff8cde 0x4dc7878bdaa06b) (w 0x22161928884a06f 0x177c31783f50b49 0x40e671b8d0e87eb 0x39fc1638b3f1d0d))) (q (q (w 0x2b3472b8e070c3e 0x381e3378e9914ca 0x112e4de844b17a9 0xaec43780d3188d) (w 0x197437082890582 0xa2c17e829c988f 0x3174812845c9cff 0x24ba62ec56d0b26)) (q (w 0xf3c02089ef0c9a 0x16821e2cdff078a 0x137c4f649ef951a 0x40967cc892893db) (w 0x3ff25d3c65b174d 0x390c7a44ffd85c6 0x14d427f4e438baa 0x132458f4f498ad2))))) (q (q (q (q (w 0x1224497503b8912 0x150c5e9503d899e 0x387c6f8503f8a66 0x8d66a882349be3) (w 0x196c34085710d5d 0x2a14325829c9c3f 0xe747154a859ede 0x38ae0cc8b7f055a)) (q (w 0x45c3618dd10ebd 0x19fc3ef504181be 0xc9c3f687e70fba 0x42c6aa467f8646) (w 0x15b44f04d559842 0x410e237809493c3 0x32b279ac1731e69 0x2c5e2b68b1707ee))) (q (q (w 0x1622656c3791ad9 0x1f7c3f384491432 0x1cf639e87909adb 0x4116174854d10a5) (w 0x2ffc823c3ef0bb1 0x1bc2824c2e90d1a 0xaa42d2504b96ee 0xf4c5f58e44a09b)) (q (w 0x97e12f836087a7 0x3f7a1e7cbbb079d 0x9ec1504bbba05a 0x413e7ea89c897d7) (w 0x41460728b0311a2 0x257a829c313053d 0x3ae210cc2150432 0x3ae63468d370ce6)))) (q (q (q (w 0x172c11b82190c41 0x377e6ef8588a0ab 0xacc01b828501fd 0x6642e28b4b127e) (w 0x415e190871f0dda 0x411e0ec90471d05 0x62c2d182070055 0x41168228826840f)) (q (w 0xdf466088791155 0x5ae11b816a9157 0x1934271837d0795 0x22ac66088790916) (w 0xa4c49743cb95ae 0xeaa149c37d0112 0x32941ef43ab87b2 0x31cc0078cad00fe))) (q (q (w 0x280c65e864d0916 0x3b72455c37d093a 0xf7c639800f08aa 0x2362501c37d091a) (w 0x24ba46cc3df08aa 0x22ac2a585391406 0x2b5c14983ce95af 0xa4e1be88ab0a72)) (q (w 0x193446c8803001d 0x37fc481892f1cf6 0x1ea2149c37d0526 0xf2c2c487bf029e) (w 0x145c2458d569157 0xf7c218846d1156 0x373a22ac45508be 0x3b44362446d8a2e)))))) (q (q (q (q (q (w 0x25b43f748ab85d2 0x136c22a87e691b3 0x136c3f344558526 0x1fc7d3492f8526) (w 0x38d2639c00f15af 0x2b5c1e484251c1a 0x9c453e4ca58c0a 0x32f62a88bae94fb)) (q (w 0x1692025c04b11ed 0x262247bc5e10312 0x26262ac8d591ad2 0x7ac4f24cc181ee) (w 0x2dac4f2c19914a2 0x395c6a887fb0ab2 0x1f044b685230a36 0x17444978cc10faa))) (q (q (w 0x27926b4c3cb0bba 0x27965b58a650b8a 0xe744da86a51c55 0x15f43ab85c516fe) (w 0x395c4f2855b1782 0x1fe44b685230a36 0xeb46b487cd10a6 0x24bc14984c90796)) (q (w 0x3ada3abc5dd0ba2 0x19bc13e81c71d06 0x24244b6851b0a46 0x25b428b8e5705be) (w 0x24bc14984c910a6 0x1d5e3ab85dd0ba2 0x1d5c1e58cc10f7d 0x32dc8224757925e)))) (q (q (q (w 0x1c466087d49213 0x37dc5f949099212 0x31224dac27d01be 0x15642418e6b1ee6) (w 0x18f406789b50f9a 0x242433781c71cce 0x413413e8d570536 0x115414984c90796)) (q (w 0x16742cb864d125e 0xdf43ab85a502e2 0x38cc50087d4819f 0x1f043fd80710ab2) (w 0x171433149098f9a 0x145c4848cc10ff2 0xa4c26486111aae 0x1d5c2ce864d125e))) (q (q (w 0x24261e580cf06fa 0x6640e08f1d0b6d 0x27963fc85c5136b 0x3dc2e281991be1) (w 0xa526b4c7d91403 0x35a43ea8ca108da 0x24244f280710ab2 0x16942cb8171019e)) (q (w 0xf2c1be87570b3a 0x24bc22a82930992 0x11541be89b4819f 0x268214acfe90fb2) (w 0x18dc31c80f71de6 0x146c6c38e8688db 0x1a2434581bf0a46 0x1f540cc886b0fe6))))) (q (q (q (q (w 0x174423687c10ff6 0x18c431b85970b3a 0x24bc1be82950c72 0x18b214ac0710796) (w 0xf2402881c30462 0x2c742da838b0be6 0x11b63e087fb0332 0x1b644d0857d095d)) (q (w 0x3dc6ac82b10c76 0x12bc0cc87d8895f 0x165c23687ed0ba2 0xa540b889410b4a) (w 0x24bc22a83cb06fa 0x10ac4f4429580e2 0x152455988a90c4a 0x2e8a215c37d0bba))) (q (q (w 0xa543f2446d8c82 0xaa214ac2930992 0x1f92257c1711c82 0x47a2a4c2930992) (w 0x1d5e3df80f711b6 0x181432386410d61 0x14404787568f83 0xa5438383370796)) (q (w 0xf223abc54906fa 0x2b5c3e087570666 0xa5422a82930992 0xcce1be86470c82) (w 0xccc1ef85391b9d 0x2f22199c37d1b3a 0x1fb425787df197a 0xccc3df82a90c82)))) (q (q (q (w 0xdf4383892f0796 0xcce2a48071052a 0xcce19980cf0fdd 0x3bda245c48b1405) (w 0x2fcc0d182e70802 0x262c14d8211058e 0x5c406c80df1c22 0x2504154827d019e)) (q (w 0x152407b8333052a 0x355c29c8c7c8eaf 0x1f5425787c704e2 0x3c4c154848b0eae) (w 0x1c41998941195a 0xf2c06782950a92 0xa561e587be819f 0x174431485f31ff1))) (q (q (w 0x1fbc3f6827112da 0x24bc22a82930992 0x12be29c83de8667 0x145c1998a7d19b6) (w 0x177465b433384e2 0xf22199c4550666 0x18940e5825b123e 0x22ac40841cb8c5e)) (q (w 0x26a415d4549903e 0x18a430288f88eaf 0x152448385390eae 0x190432781710396) (w 0x33c22a859d0b4a 0x15341be87070936 0x1fb20e5c2930666 0x145c314c66d0d12)))))))))) (q (w 0x282463984ae8c9f 0x5c42a4864f0b32 0x177c0c280cf0936 0x153419981cb0ba2) (w 0x12be1be829308aa 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,1819489987813892140),(3,220453289377796),(15,66498889919009148279898245),(18,8117549280517546090629),(19,116561655931021),(24,47832446869511),(28,28412966872745219692101636),(35,13423403151),(37,9076694405056833142919),(39,8191322753158112985223),(42,123703179010133),(50,31434395815932269334568977),(55,2535516627715366463940708771561497),(56,139102516093015),(57,136904298406038),(65,92918531629193),(74,4219236426774196490002951008534662),(75,69827377356839),(82,237713202851774116047855476780),(85,62871743399174749788635270),(90,563000536124137532),(91,9298239984823329423493),(92,2662693),(102,3579087231799477575686),(103,1085484621674520631),(107,118209782169747),(115,1080969471806218304),(120,38085000673021548472754201),(122,495453139454074887),(126,9408947495056700874935),(137,117657945956485),(150,7969817686545534091396),(154,77077138554231571474866308),(156,1148557008301678808),(171,508963939007668229),(172,562985691710447648),(181,508963937866604585),(183,554663636563574358597918916748),(190,95119098552372),(192,92919806599220),(193,85233956170207278378991634),(195,95118829854772),(196,11611185204),(198,11074052148),(199,774711505958502453),(218,4611978786491718869033),(219,900767757921230873),(227,572025875844210733),(228,1080947481573662744),(229,596758433713330813435198251061),(238,220455974060076),(249,76773504597268781186072601),(251,1144049557564473396),(256,16979255381),(258,571992890830880815),(259,1017921279536201861),(265,30239925592079),(267,1139516821348810801),(268,61026586763311),(272,1135017065582633065),(278,1148557009710989532),(279,16040190086),(282,314474553079809160783900344375),(286,4021678473083544305710),(288,1139532215182164040),(290,562985690569318417),(294,508963937396793361),(302,31435650361178962618818585),(303,1085473625820594351),(304,4649079440771954163756),(308,106115355779217),(314,72845455346594921403482248),(316,74357129228999521345134630),(323,864774697043623989),(324,12282388532),(325,12550823988),(326,12013690932),(329,132505648406729),(330,14295834648),(331,1139531664957341729),(334,103366039732276),(335,12617924660),(336,11946721332),(337,103365100068916),(338,12617809972),(340,11342749748),(346,74357129229051205103542439),(347,9408663729242681434164),(348,104465886920854),(352,1107989974219931700),(356,33539064520726),(358,342312608973602825),(360,900825486711398464),(362,12819341489),(363,623988277988792413892524507189),(364,138001394286764),(366,1148553159809392795),(376,563017030140862524),(379,106115557081140),(380,136902150586440),(381,1148557008435798206),(382,12685107252),(383,139100906020916),(384,378315564382208004),(385,106115557072948),(386,12953559092),(387,140204578554060),(389,572019278774345750),(391,12684992564),(392,139100905906228),(393,16980090932),(394,1148557009375174839),(395,33852062992223840661471248),(406,1432213955031851062),(408,106115690905654),(409,8892326056157131579561),(410,14362312789),(411,140200686117036),(412,106115691372596),(424,499938595462111254),(429,15100813376),(430,4686017978110793146393),(439,314474553005995153544509317164),(447,8855337975369738035254),(457,136346421878869),(468,42373706442658588031062236888810274950),(469,117661503119494),(473,391853304319385625),(482,7969952820925855989812),(483,1013428127148482695),(485,14295834777),(487,8892312547007516934280),(489,309518863101984545312187187204),(490,68725852823612),(491,224306412503116),(500,68727664648261),(502,42374213577169033840686215347518963760),(504,4686035998007800537120),(506,132504909906084),(508,1139534415212847257),(509,8855513638850856026253),(511,1139543211104600252),(512,216057591832582),(513,77078356160949722348757182),(515,139101979877521),(517,57180443779151),(521,38387896246746154290192452),(522,12281348136),(524,968384434159108228),(525,38387453479846891496267846),(526,1148536666665394383),(529,7637744768020833730696),(532,1148553161017614551),(533,9408979020803043098825),(549,140204712927447),(550,51839470476738916504685416950760845239868972393072837232205021188),(551,33853944704252141176717328),(552,123616723807704897261240361),(553,1013428127551529143),(554,132505447047369),(558,123709689569481),(566,1148548762098712766),(568,9408852908468805566609),(570,9408852905719624179910),(571,1080987069898621072),(572,68725181653069),(579,14757823148216879308818),(581,72845639895128493096206389),(585,131957435981998),(592,138003206545604),(593,1463717709329129476),(596,628947897159993720095716720790),(597,4686036001855420047430),(599,4990069516398257229583632273711157),(604,119310435016855),(606,999917878962077846),(609,1013428127551529110),(618,9335174016915488710680),(620,16711868569),(627,105015575634054),(628,9408979023552627572951),(632,9187487472685860585624),(633,15089819488501457166344),(639,1085491220154384529),(640,3542193743102302847003),(641,563017029805154349),(642,10805780496),(646,846778995265650828),(647,572019281593229374),(650,9408852908469007302810),(660,1567320846489067604),(661,74355948493304302285168775),(663,9371909829592087380065),(667,4612194960922965811241),(670,123709353992393),(676,5111694646052978504508664900395044),(690,866596112242166784197556568142),(691,9076811514592278274198),(698,139100905013300),(717,391853303916847126),(723,900803496478842904),(724,436895898267099168),(726,12953329760),(733,15089819498398605377561),(742,4612194969170645196841),(747,544996034628599849),(759,139101979754670),(780,802219301633099083632540696625),(788,138555310309468),(809,9408965501757622247476),(810,140204444491977),(817,4685941399323599511577),(819,4132561606655657492524),(828,13422764137),(831,572025328839942191),(839,9408924968811891384480),(841,4686017992406793035813),(844,508954592017981508),(849,468414498118631429),(858,140203706269886),(859,8322211925),(861,2804229396311381688324),(862,213856219611140),(863,216055242866692),(864,1842034374364053553),(865,218254266122244),(866,563000534983155748),(867,213858904293420),(868,222652312633348),(869,16107118697),(870,224851335888900),(871,945840594210676788),(872,9076811516241478590662),(874,508942495712141344),(875,29319845718424221232062489),(876,68726725247027),(877,1144024264971591785),(878,51682885181447),(879,378315564046663684),(880,1148522920622235700),(881,3252501),(882,77078245453455434848886967),(883,215426956676192526798804000792),(884,3350805),(886,3252503),(887,3837314620635906121735),(888,3320765255823988736044),(889,15089679859869974413318),(890,3219739),(893,3318043),(898,3318049),(899,132504305901737),(901,3219749),(902,3252517),(903,103912238178389),(905,3350821),(907,609134509375722241865087606921),(908,60451899335923152221380641),(909,216057927548972),(910,67103316034432799172124819),(911,217707194990636),(912,216060075294796),(913,222105241501740),(914,224854020571180),(917,1010193228048634083570570797104),(918,3285297),(920,3350833),(921,51682885181459),(922,1139534411521425460),(924,4575080794195117850668),(926,2990397),(927,3187007),(929,8302034753247350694033),(931,1148557008099082294),(932,7969952814326302613564),(934,3219781),(935,3252549),(936,3318085),(940,139104395731121),(941,222657145061452),(942,725163660230271068),(943,217709342736460),(944,31435023117832311015792677),(945,139103322095809),(946,1148524019194265652),(947,33853465129440271045066768),(948,257517825259743560169148317712),(949,3318097),(950,218256615088134),(951,1002769818758124531896023425049),(953,3318111),(956,1085491218744549509),(958,3837138962656239099909),(960,9076667379610442629286),(961,140202833862860),(964,17531453724441157293981700),(966,3285357),(970,171520924371698959144977193805692927156242),(971,11342602292),(973,1148518522240204950),(974,77078356160941473930887350),(975,14647106647829904506884),(976,232759931426677612220204130308),(977,1148557009375428781),(978,824242854582960260),(981,563001636575420442),(982,9408307899786773061657),(988,8855337954478413062225),(993,9150598488138068787264),(1005,990887586271690804),(1016,103366375317556),(1017,3837170492802037260324),(1018,76471974546469242857127960),(1019,3468379745206075965444),(1022,9408979023553701093565),(1023,9408852906269715611783),(1024,68010194893611054184792209),(1025,124258303909940),(1026,4058752118410801831991),(1027,594278924311236132982439288887),(1028,1008889885857849397),(1029,554003234286133321),(1030,10201243701),(1031,69827377619015),(1038,2535581007850779731441294495596550),(1076,51682885648457),(1077,53332153090127),(1078,1080963974248079414),(1079,103365435498548),(1080,69827377741886),(1081,1144030862040801305),(1082,563009333223923780),(1083,37782363308648837968609284),(1084,110511187443849),(1085,1121500773102043188),(1086,12953468980),(1087,9408979007059281985743),(1088,468412847844802582),(1089,51682885574678),(1090,314455812589526081664652034054),(1091,1148557007831810236),(1092,69827176570942),(1093,14905478154053365456928),(1094,140203706269907),(1095,139105000104156),(1096,139104395952347),(1097,990911775527551116),(1098,572017630178107414),(1099,51682885394454),(1100,34088551882774),(1101,139646366089276),(1102,9408839395470833500310),(1103,1139543210366345404),(1104,1139547611097366728),(1105,977347095474798616),(1106,16711753814),(1107,140204712886460),(1108,140204713058524),(1110,1639371844329447468),(1111,3542202753600629358668),(1112,106113677393944),(1113,138544975421525),(1114,508960090515578897),(1115,544997684701429808),(1116,977365238222078024),(1117,436900846270685201),(1118,119988027666791615414214681),(1119,436899746289295377),(1120,16980295765),(1121,40878264097695863098152565067800059912),(1122,2535529008627396288674104045092910),(1123,140204713017532),(1124,138554573168781),(1125,139096341798996),(1126,2875675),(1127,10805780544),(1128,32989040255012),(1129,16577429556),(1130,3172948079714691497988),(1131,79169199546393),(1132,139646366220380),(1133,105562780213273),(1134,131954818097257),(1135,136905774579798),(1136,139104395952316),(1137,77077913330979720786182196),(1138,16711876823),(1139,9408979023553633960110),(1140,12617670708),(1141,314474552489441285133971152949),(1142,120960709206169),(1143,1148522370866495638),(1144,139104999972916),(1145,6752080350259759005783),(1146,105007722922016),(1147,132504305901620),(1149,14832804046),(1150,105015844151461),(1151,1139543211641512124),(1152,139104395829436),(1153,118761551667401),(1154,16980041780),(1155,140200551833772),(1157,2089209),(1158,16979533911),(1159,10805780576),(1160,1013428673683046536),(1161,69825498669118),(1162,139104396099792),(1163,1139534415481462938),(1164,1148557009375387855),(1165,139103053660364),(1166,17114800344),(1168,572014330972094511),(1169,118207768879236),(1170,118760209064072),(1171,968374536339898420),(1172,100615582834820),(1173,139101174366361),(1174,119861063303365),(1175,132505446981728),(1176,3136207730449156767750),(1177,508942496181854240),(1178,15167946861),(1179,69827377725500),(1180,1135039062661013700),(1181,15168315597),(1182,571992890495336480),(1183,571992890495352870),(1184,124259109773476),(1185,117112150016204),(1186,4685909891719199383577),(1187,4685909891719199383593),(1188,1148557009711120606),(1189,900803498021822473),(1190,2292135137996457148764911801876486),(1191,2576175530365655480172649411510297),(1192,900819989153259574),(1193,3320792278522472734724),(1194,4686036006805034360880),(1195,139100905914420),(1196,12282265652),(1197,572010484829143110),(1198,123709622493304),(1199,34088551882790),(1200,16980091054),(1201,16980353230),(1202,122606351818844),(1203,3320765255824928448516),(1204,17593863946245),(1205,563017027993190445),(1206,69827377856604),(1207,9408924968811622949024),(1208,84122706640905),(1209,572019282062852134),(1210,132504104657056),(1211,4685909894469454929945),(1212,16979886132),(1213,508960090381426720),(1214,69827377635407),(1215,562985691710398496),(1216,140204578291884),(1217,562985691106377760),(1218,4169401049959085973511),(1219,4169401049959085973529),(1220,4685909891718528049174),(1221,30240126844950),(1222,563017031214440493),(1223,508960090515644448),(1224,97311141625888),(1225,4169292949822187552793),(1226,4686036006802416959543),(1227,83015275585544),(1228,4686036002406316826706),(1229,9408979020795257298976),(1230,5172623588277066647075771267391580),(1231,158880638222340),(1232,391858252256043033),(1233,391859901523484697),(1234,562985690569449504),(1235,572017630178107433),(1237,69822679760943),(1238,4132561614353581309996),(1239,103366375276596),(1240,12617564212),(1241,57179302780975),(1243,14610384306913283522592),(1244,4169432588350818664516),(1245,495453137776599078),(1246,1148557008301646014),(1247,12685000756),(1248,68725651431484),(1249,563000536661000252),(1250,562979093835259945),(1251,11946795060),(1252,1747420847360221188),(1253,18135842874295424141901830),(1254,105559626096665),(1255,8707709976289488437393),(1256,900799097895395409),(1257,4169450606598088564753),(1258,84122707042440),(1259,571992889958408224),(1260,553996086185402441),(1261,14351814601070975533060),(1262,328793011515498503),(1263,2361467000100808409132),(1264,9408852906269715587232),(1265,14295277620),(1267,118761551708253),(1269,139103053717710),(1270,15101239449),(1271,13154680884),(1272,117106310848599),(1273,15053106167432971141196),(1274,4464440867097980248089),(1275,391851654649405462),(1276,391853303446970393),(1277,16711868629),(1278,108312969494662),(1279,7379593942578301763729),(1280,4686017978109585072153),(1282,123709756711113),(1283,572019281593294921),(1285,1139542655241158743),(1286,936832844864536709),(1287,292764215503224854),(1288,1135039063399170237),(1289,999917329071923353),(1290,563017031214342189),(1291,4649007398023202455628),(1292,79171347292193),(1293,436884902009708561),(1294,508960090515800137),(1295,19647332212725034982252566),(1296,11946467380),(1297,1013431975908450337),(1298,136905708282057),(1299,118761685950660),(1300,3837251556495415623705),(1301,60480119529542),(1302,495453139454443542),(1303,1148524018590162996),(1304,16711950551),(1305,139100100599860),(1306,69827176570974),(1307,1139547610023633084),(1308,106115691372716),(1309,123709756711065),(1310,123708011692206),(1311,12617965620),(1312,9187491979034535583942),(1313,972895730301067411),(1314,118209782145156),(1315,1148550411030290604),(1316,4169459609948582707241),(1317,12953559214),(1318,123708011577518),(1319,1107994922022486151),(1320,4685972943763988234284),(1321,999917878962077875),(1322,495453138313469993),(1323,972869339471618183),(1324,7969795168547397214260),(1325,2535578531971291479010751478612009),(1326,106115154444448),(1327,67627347935302),(1328,8302007727800557576352),(1329,1139528367697477686),(1330,69827377872990),(1331,1148550409083945012),(1332,8892344072205848141984),(1333,1013430327178879136),(1334,74355948493304304097362073),(1335,118210990178457),(1336,9408708772936543371316),(1337,572019279445549097),(1338,1139543209829392544),(1339,7896071221203576725568),(1340,7969898751338826875013),(1341,14905478154053499658272),(1343,1148541614467752086),(1344,103363288014900),(1345,4575283464424686731308),(1346,1139543209829236788),(1347,69827377897566),(1348,124807187562548),(1349,544758604907153001020634963993),(1350,15235055668),(1351,27203967239142594794635270),(1352,562985691710398512),(1353,160531650773029),(1354,77077323021672859131453593),(1355,1085473625350602804),(1356,47834259333142),(1357,495453139454468134),(1358,9372053980518183780404),(1359,123709488275589),(1360,1148539963052540076),(1361,1148557005885464628),(1362,1107986125392363572),(1363,1148541614467260563),(1364,69825095983177),(1365,100615380787239),(1366,1139533859148005463),(1367,562985691106394148),(1368,1080943079768596521),(1370,1148518521837371444),(1371,4685981949313774182441),(1372,16577232948),(1373,6494006103054195196039),(1374,1121500773101920308),(1375,4169432579003291901989),(1376,8855337958878606925848),(1377,140202699579596),(1378,4169464109700120789036),(1379,9408947483511224983752),(1380,100616656429108),(1381,1080969473349263401),(1382,69827377872958),(1383,16711950537),(1384,9408947495606255337644),(1385,309519165997544756919897989124),(1386,1080973869852729385),(1388,138004548583588),(1389,212949263467218826628199448582),(1390,2039991),(1391,118211795779737),(1392,9408924968811891458255),(1393,224855832338438),(1394,140200685994137),(1395,563017027187785773),(1396,544757996422807953489852440646),(1397,131400163344446),(1398,4169401060404647960601),(1399,3136320334185749331972),(1400,4169432588350818648072),(1401,2140020493476518051844),(1402,9408911458012673679558),(1403,1787959290313760772),(1404,869298092913451057),(1405,1837530776884428881),(1406,257510570782376071020819980296),(1407,4685972947612547407904),(1408,508942496047636512),(1409,3173222820734921252888),(1410,3173083187703512612868),(1411,279253416822448153),(1412,4575283472122610548780),(1413,436884902009765913),(1414,34088551653395),(1415,53332421550148),(1416,572010485097603104),(1417,1148557008100319422),(1418,1148540514956067020),(1419,77077323008161509956657305),(1420,4575067281746565644332),(1421,378330957209452548),(1422,468428242014363689),(1423,9408812373322977894601),(1424,69822679752751),(1425,391843407506776071),(1426,508960090381459488),(1427,328785314934104086),(1428,572019282331631696),(1429,12953329680),(1430,563003285440167968),(1431,2361457992901419450412),(1432,37782916774043436552929324),(1433,175375997321260),(1434,4648867771589467684908),(1435,4648867771589669011500),(1436,120960709206217),(1437,68725651243067),(1438,9408965508355497582782),(1439,69827176046639),(1440,69825296998447),(1441,2292184663456304618860934349520912),(1442,33852284393686771224117264),(1443,2576143337577404545406726624821264),(1444,9408924967160811806772),(1445,468412848314703913),(1446,34155991687203214269472790),(1447,468412847844827158),(1448,68725651152941),(1449,68725651284027),(1450,2662705),(1451,57181181501447),(1452,468428243692281929),(1453,468428243826499616),(1454,83568722632727),(1455,18610672678221916912980718385530798089),(1456,105007051849766),(1457,51133398310982),(1458,787368252881775604444546121774),(1459,468425493705203782),(1460,1139531664957145140),(1461,69825297080375),(1462,69825297129531),(1463,120960709206212),(1464,103908211408928),(1465,563003285440045109),(1466,4464472393944773500953),(1467,572024229395554336),(1468,572025876515348512),(1469,378330957544996868),(1470,3837359656632179695633),(1471,247720521641435143),(1472,57177356419077),(1473,968378385771446324),(1474,122604070346814),(1475,4575211414528975290444),(1476,972895727079120967),(1477,972895723387936791),(1478,572024229395554366),(1479,69826370846779),(1480,1148557009375043636),(1481,572019281391706153),(1482,1143967637505196105),(1483,2576175538527343797788370534998086),(1484,14905541237437054328885),(1485,68725651497020),(1486,1819489987478298665),(1487,571992890025566240),(1488,4648863265240792809516),(1490,9408979020803646873652),(1491,9408839394920943370390),(1492,314465183056012789434441646124),(1493,563011532180070472),(1494,1139540462862188716),(1495,9408947495606255362220),(1496,12953509940),(1497,328793012119568409),(1498,4021822604766240997454),(1499,116004651442244),(1500,549710667369640007403244544041),(1501,172884214058004657791356654391719614857274),(1502,139104395690171),(1503,1824027674583752780),(1504,1783495277937418316),(1505,12913288357382778961998),(1506,563003286044188704),(1507,563003284902903825),(1509,16845668404),(1510,9076798001593969074199),(1511,9297978721614351212598),(1512,12953354292),(1513,981902929958609095),(1514,1148557009174143191),(1515,7933059328379182063750),(1516,468404601037856804),(1517,1148553161017639131),(1518,9408979020253891322062),(1519,8191327264457543311495),(1520,990904630581133457),(1521,11946803252),(1522,3837359659931050475552),(1523,11678285876),(1524,98531513050716736928202824),(1525,11006279731),(1526,544974041510125590),(1527,35737819299887),(1528,468428241007689735),(1529,143617669132005410184198504452),(1530,140204713058492),(1531,7674638256168252850309),(1532,68010268689594547875405984),(1533,1148538315999994054),(1534,5172623582532897679568862473322534),(1535,563017030878896181),(1536,131405062922374),(1537,119859250946199),(1538,436900845800652817),(1539,314470925711986937148620578848),(1540,4685909879624235933721),(1541,218258762801158),(1542,122609909424262),(1543,7969898751338826875026),(1544,495453138514796551),(1545,4685909891718528180249),(1546,972895729294246041),(1547,609131789255712102804559700118),(1548,38386973868998526354579500),(1549,11006746693),(1550,1787969185918369801),(1551,140204444491929),(1552,8191327264458147291289),(1553,69826370822199),(1554,62128984285257),(1555,69826572435518),(1556,1148524020469432480),(1557,2292135137996567806704209902288928),(1558,109962438058089),(1559,118757994471559),(1560,1085491218744737965),(1561,16577495204),(1562,120960977641668),(1563,6752080345311486861385),(1564,55313042283380487353983049),(1565,132506319167540),(1566,563012081533165641),(1567,9076770979996407218326),(1568,123709823819977),(1569,1787976884513071108),(1570,140204712829121),(1571,9408686254938473586740),(1572,314474552378742799696000426028),(1573,1842020078028251140),(1574,4990022472863264961743147158880390),(1575,16711868617),(1576,123709823836373),(1577,97318054715526),(1578,12282339380),(1579,563003285842878496),(1580,563000535318634528),(1581,68725651234869),(1582,9408852906269715538080),(1583,572024230469156911),(1584,7969961830873016877108),(1585,968384431541919879),(1586,8892344075504718635209),(1587,990910679573143685),(1588,12617850932),(1589,123708816752773),(1590,1148541613930717359),(1591,1148550411231813822),(1592,7969930299079226761349),(1594,508963937866588197),(1595,139104395952321),(1596,123709353918617),(1597,9408979012556504358964),(1599,1076464776828543126),(1600,1085491219684565152),(1601,129756667912356),(1602,508942496047505425),(1603,9076770979996205965462),(1604,118761551708365),(1605,436884902143926289),(1606,77078097798420454123044934),(1607,572025878461554743),(1608,88859885087828774354337832),(1609,1013431976647590081),(1610,123709555384525),(1611,9076798002144061571207),(1612,8302007728900203028615),(1613,139104396001444),(1614,436889297707253777),(1615,309518863286488021993932832784),(1616,4686035998007800373303),(1617,139102651064473),(1618,347129557522801271459393272891470270201992),(1619,819738700769837109),(1620,140204712624221),(1621,1130525566757953671),(1622,132506319429833),(1623,15101239497),(1624,15101255893),(1625,69827377897534),(1626,572024227247915055),(1628,222656809082886),(1629,9408852908468806017232),(1631,77078245480487479987011759),(1632,572010484828921881),(1633,972865490711134217),(1634,15053106176229332672544),(1635,51682885574707),(1636,4132561604457372418052),(1637,563003286044188752),(1638,571992890495352854),(1639,571992890495377430),(1640,563009333156831302),(1641,9076798003793396162695),(1642,4169459613797343305769),(1643,139104395993140),(1644,140204713058356),(1646,846764701211828357),(1647,4169401060405856100425),(1648,1148550410090963120),(1649,609133602681357536394523246726),(1650,314465787703457599178593173580),(1651,572025878663061551),(1652,1148538315999994006),(1653,391851654179528729),(1654,309518863323345474196097916981),(1655,968384431541919880),(1656,9076811514592278274183),(1657,1148557008100139191),(1658,91816201044038),(1659,1148524020133838998),(1660,16980287540),(1661,67625804152854),(1662,563003285574426692),(1663,9408911456361728368806),(1664,572025878663061566),(1665,7268562140733347536921),(1666,9372080965826292457557),(1667,123708816703633),(1668,19647073935790005314174980),(1669,37783101318059662709833774),(1670,14942268071505056833607),(1671,1837528577726980174),(1672,38386715538020300621275180),(1673,88859885105833825941127174),(1674,37783433377475084505653318),(1675,4169401061505099178009),(1676,83569393803297),(1677,224855832567814),(1678,563003285440069692),(1679,8302034751048126169233),(1680,9335133486711153532953),(1681,4685909891720541560857),(1682,563017029805056045),(1683,224853684854790),(1684,614085967227608350223638904977),(1685,8302034750497363517593),(1686,391858252457369619),(1687,119860794851527),(1688,1764713253186938012756388855562244),(1689,16108085391),(1690,563000534983090213),(1691,563000534513369133),(1692,4612122914325856264217),(1693,3136207726600731697158),(1694,9408852905718818726041),(1695,14430150857),(1696,76473781971626089083576337),(1697,572025878461538351),(1698,105565935550637),(1699,140195182403647),(1700,9261373532570748764310),(1701,631423777755100336306609701014),(1702,968384431072133265),(1703,572025879736885335),(1704,572025879535558743),(1705,508966138500735024),(1706,67103352950431247005589556),(1707,120960574963913),(1708,423386197419933721),(1709,37783101264013718066831385),(1710,129756533653668),(1711,563003284903239712),(1712,508960089911697440),(1713,31434469625427112065499144),(1714,7637821338010592051336),(1715,1013430876934627488),(1717,4464621033075992297545),(1718,8265006115322755514385),(1719,508942495712092196),(1720,30240126869526),(1721,139103322169557),(1722,139104395829441),(1723,123709555384530),(1724,4612194960923569856553),(1725,563012080190726176),(1726,1837521980522930254),(1727,468396903651024903),(1728,423386199433338905),(1729,58337164770965571198763100),(1730,47833654960147),(1731,33539064520742),(1732,57178296033327),(1733,495453140192780361),(1734,436896997912944662),(1735,8321941556),(1736,3837251565841264443409),(1737,10846928735012546469897),(1738,328784215422476295),(1739,3320805788221507256324),(1740,4649011904371877331020),(1741,1148538315932745878),(1742,132504910110884),(1743,309510702373046268248740380676),(1744,47832447107091),(1745,563017029335531597),(1746,234200375970807812),(1747,124807321936022),(1748,869299194304921649),(1749,1747425245675167748),(1750,14942425702990713929806),(1751,1013427027099984008),(1752,139652338819167),(1753,17531453764975202066907140),(1754,37478951158557066876256294),(1755,192965498683396),(1756,9408852905719624155286),(1757,1085491220154261664),(1758,508963937866604583),(1759,307043285955930541509908742220),(1760,4169432579004164341805),(1761,3542193746401240399948),(1762,114912388505734),(1763,122106193817057960648998944),(1764,40878264097695863098152565068404097049),(1765,38386900045993434027507756),(1766,123709689569425),(1767,124809335447748),(1768,53332622811168),(1769,8892344072205713907872),(1770,972878135094739076),(1771,900782054391398432),(1772,59927746158624),(1773,1144037465621504206),(1774,468428242215575559),(1775,64684910555972235048960032),(1776,436884902144081945),(1777,21761550277852453192908804),(1778,4169459613798484222000),(1779,14905261978522136944672),(1780,3837359664329499680836),(1781,105007051874326),(1782,869299194305052817),(1783,311980235037594164794558038020),(1785,495453137306722326),(1786,1148557007630491841),(1787,69822679785519),(1788,999917878961954963),(1789,1139543211977023664),(1790,846764701010518156),(1792,8302025743298779947161),(1793,8191327264454791602311),(1794,819724955532304406),(1795,4686036006805437251688),(1796,234200376306352132),(1797,1783478785128718412),(1798,9408965508355497320620),(1799,468428242013986823),(1800,391847256133115929),(1801,69827377741871),(1802,572010484829167689),(1803,34088551882793),(1804,3837364160231941636103),(1805,544965794703155208),(1806,14905532195049400811564),(1807,140203706245335),(1808,309503447969474753250602401796),(1809,391843405828792327),(1810,549493036447866899),(1811,51682885427219),(1812,7969961814378463568008),(1814,1013431976244936864),(1815,100067437764742),(1816,391851654649405465),(1817,4685941416916590977065),(1819,1842007985816510510),(1820,4132561602807366795308),(1821,38386973868998523199995908),(1822,436884902143983641),(1823,4685941407570742140969),(1824,562985691240636452),(1825,309519165997400627436425879556),(1826,68726725238869),(1827,1004372540053184550),(1828,34088551784470),(1829,3837251556495415607321),(1830,243207575561093124),(1831,113263121064103),(1832,3837283095438514462745),(1833,831929559901807477600748306448),(1834,14905541204447678767136),(1835,69827377856572),(1836,436896997912944672),(1837,572025879736623159),(1838,38388006958735794878496812),(1839,495453139924344905),(1840,143617669242703890125752049668),(1841,17531453764978502212616217),(1842,3320765255823653019654),(1843,68723436593188),(1844,34088820334630),(1845,69827176439887),(1846,378340305340129286),(1847,38083524775852071021019158),(1848,68725584339012),(1849,3837359658831538552840),(1850,69826370871355),(1851,3837283095438514528281),(1852,1459212464192790532),(1853,14698610901),(1854,508942496182009897),(1855,12550701108),(1856,631423777828887307653108580524),(1857,68726724976693),(1858,563003285440143392),(1860,2576175538829759688598221079699511),(1861,508942496182009901),(1862,563012080190865453),(1863,4169459613797343174701),(1864,508967238012370989),(1865,4612122903329531928601),(1866,123315045791160495952724012),(1867,7674777889197714972805),(1868,4612235519711716900941),(1869,468426593351049284),(1870,887266307572621385),(1871,1010196855158192875277879296077),(1872,1819524072808636460),(1873,572019282062917694),(1874,27204041026120539168776201),(1875,38388006873149258003284014),(1876,869299193499730080),(1877,67627347935270),(1878,2287643987311497232388),(1879,47832447131667),(1880,3837346153530214768681),(1881,3136207731548534136857),(1882,97926828689898649003040838),(1884,2535528999559530187260511503294468),(1885,57180443566087),(1886,57181181829167),(1887,118760209064086),(1888,140204444410057),(1889,572024230267854903),(1890,508963938873499696),(1891,319784162456428548),(1892,572019280922091542),(1893,468412297619251205),(1894,37782363340203724858834988),(1895,441403896880578610),(1897,391835709717291015),(1898,4685756755037546512428),(1899,15089828510543649062916),(1900,4648867771589668995111),(1901,8301958167859664371848),(1903,631416522429119541329540169798),(1904,572025877991931983),(1905,15053011587992103034956),(1906,3837206520499544596516),(1907,68725584339004),(1908,508960090381033489),(1909,123709890969806),(1910,15101305038),(1911,563009333223759925),(1912,309514329667076999896604573728),(1914,88255421988844984502124548),(1916,9408924959465169879213),(1917,9076798001594171441305),(1918,9334872225705963733044),(1919,1013427024415604872),(1920,77078356160951921304854741),(1921,314474250848327227831791239244),(1922,68726725025851),(1923,3837359658831538847752),(1924,9224371956932157210771),(1925,436899746759057433),(1926,57179302666287),(1927,122608030015634),(1928,5922721114836959459402475278508036),(1930,7383104139014942495836986222895145),(1931,210474894029341685010047090692),(1932,1148524020133937302),(1933,2109610787862814789968349610188870),(1935,57177826205701),(1936,1148518521434718260),(1937,1148555358832697527),(1938,139103322218702),(1939,119989724897865631441428550),(1940,123705863905296),(1941,9408839333888450289705),(1942,314466089934835922396606816260),(1943,1148557009375305911),(1944,9408924968811555643564),(1945,2576175541549215593437579004493896),(1946,4021858611570007154696),(1947,131952670613609),(1948,9408695262138332397718),(1949,1819489987679658030),(1950,4169450606598088564777),(1951,1639378441399410732),(1952,9408979025751449460929),(1953,139104395755684),(1954,562985691106353184),(1955,9408979020254092648654),(1956,1148550411231912081),(1957,2039934),(1958,1085473625820594321),(1959,138546988810332),(1960,160532187676709),(1961,572010485164662857),(1962,123709286195287),(1963,69826572410967),(1964,4169459613798484017169),(1965,27808430148951558582378502),(1966,7674732831760427630725),(1967,1085491219885859022),(1968,9408924967162288283820),(1969,3837359656632179826705),(1970,16711360584),(1971,16711360608),(1972,468412848515964960),(1973,118209782268051),(1974,38388006895683750760710169),(1975,139101174472756),(1976,14497259725),(1977,563017030140936269),(1978,53332421566486),(1979,140204712763580),(1980,292768064733552672),(1981,66526292647977),(1982,66528037494869),(1983,139101173841992),(1984,3837251556495415623687),(1985,436900846203306001),(1986,19647295310230786880356356),(1987,16980590797),(1988,17531453764976303055118361),(1989,571992890495377449),(1990,97926828689894800309157892),(1991,120960709206149),(1992,69825095983126),(1993,968374536339767428),(1994,222854899623056136559195734025),(1995,7969714099905612628113),(1996,12282011700),(1997,132506252222647),(1998,16979746868),(1999,16711950549),(2000,139104999915726),(2001,131404123218092),(2002,562985691509088288),(2004,160950945708053964401347338262),(2005,1148557009375469774),(2006,1130507972356915350),(2007,4169459613796068098093),(2008,563003286044237856),(2009,25389656068923175989297158),(2010,7674768869354546274446),(2011,123708816695429),(2012,571987392802971689),(2013,117655865196629),(2014,8117549285463603429509),(2015,309518862880592093428566048812),(2016,139100167708724),(2017,1107991073731559476),(2018,1139528367697231896),(2019,16980295892),(2020,594271672232197614029959929894),(2021,9408708775686329204896),(2022,16711852185),(2023,131954817966121),(2024,391843406298685448),(2025,14905541203348301398060),(2026,1751935993403334700),(2027,9335137974922383663249),(2028,116556353568855),(2029,14227513369),(2030,178125984563269),(2031,2576175538829759720132764454305838),(2032,100067236438153),(2033,495453140192845903),(2034,292768064666279959),(2035,31435170597194464908951558),(2037,571990141984759834),(2038,77078097811947202098561177),(2039,9371959417022582866041),(2040,123709421158521),(2041,123708011634800),(2042,74357239914028594380767382),(2043,1085491220154261697),(2045,18135842874295424141959174),(2046,1842040971433844782),(2047,38388006891177951707627582),(2048,118761551708366),(2049,309512213788597724866498904108),(2050,1013431976446247065),(2051,851249055560015940),(2052,307038449625372706996845379616),(2053,1139528367697559616),(2054,14631419981),(2055,314474553079813667132507897902),(2056,15089819488502061203481),(2057,9408812373322709434566),(2058,1121506265894813760),(2059,14646994047942407692292),(2060,34156176262740237086933000),(2061,37781071932996831668412441),(2062,279807093712967188693767290924),(2063,1013431976446263449),(2064,123709555384467),(2065,72542264440274665255387161),(2066,100615582834740),(2067,6571810230749138825169523169632326),(2068,508960090381541455),(2069,563017029201076269),(2070,4686022496006152257583),(2071,18136064248735107538690054),(2072,37783433377475084505653256),(2073,77077323008161510090875033),(2074,544997682218082321),(2075,9408947495054083317906),(2076,269899643983874461590041829422),(2077,1148536116775346377),(2078,123709488275657),(2079,9335065932723656401095),(2080,1967626491485306554723745220673542),(2081,40047557410410626946114397745225777286),(2083,13429792697192867651637),(2084,110016861820450413839032364),(2085,2576168106353119658521862110281760),(2087,19647369106213182938324996),(2088,1744497695367980596859885213515800),(2089,16980000820),(2090,36574175367821401210085417),(2091,21103948817592915276193415527628349464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613440 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25b44298977105d 0x1524257865d0fde 0x126c28b80cf0992 0x24bc2a682950526) (w 0x5c40e585d10666 0x154446d8584895f 0x3294302808f1c1a 0x191c28b853907be)) (q (w 0x36c44e685848a93 0x152628b84c90a92 0x152440f8eef1021 0x17442ef84af1282) (w 0xa54199854d0396 0x1154149837d0e0e 0x72e28b80cf125e 0x14e41ef86050d61))) (q (q (w 0x25b43f78647120e 0x17843ee87ed0a2e 0x3d0c4a085a50ba2 0x33c1be8c331b3a) (w 0x18942e88f4e852b 0x63c01083c9084e 0x145c0e5845506fa 0xcce47d82950fde)) (q (w 0x1ae432581130579 0x14e41ef8427084a 0xeac19989070cba 0x63c00480210792) (w 0xf2c22a84c906fa 0x63e0e582950526 0x63c2f081fb0c5d 0x1f742a6829508aa)))) (q (q (q (w 0x17cc297418f819e 0x145c4b685d10c4a 0x1f920e5c7ef0fda 0x13240e581fb80e2) (w 0x72e149892f08aa 0x126c28b86290ca5 0x72c215818f0526 0x1fb214ac5d108aa)) (q (w 0x166415282df0d22 0x72c22a842b052a 0xa562e88517031e 0x18142c2855108d9) (w 0x152c29c83df1a32 0xa542ce85170fbe 0xf2c1be88f7120e 0x72c497818f1762))) (q (q (w 0x1f720c7c0cf0fba 0x397422840cf819e 0x146c29182ed07ae 0x3a0c4b68e570b8a) (w 0x1fbc4ad88530ff2 0xe2c60684271c1a 0x102400480210792 0x6142e885dd0bc2)) (q (w 0x192423d89430916 0x355c4a0859d195a 0xa4c264837d1b9e 0x33c0c7892f08aa) (w 0x1e4051816e8013 0x250c00783a10792 0x30d46568803091a 0x136c1e58dcf1aae))))) (q (q (q (q (w 0xdf447b818f08aa 0xa4c06780091762 0xa4c27087eb0013 0x33e5228b8280f3) (w 0x1a44346861314bd 0x63e7698d2682df 0x28ac25841cb998a 0xa4e2ab85f7072e)) (q (w 0xd52004c0091859 0x12246bb42959b8e 0xe8601986cc8667 0x61e18781870539) (w 0x412a1d5c4451175 0x148c28d81ef16f2 0x2ffc0a88cb506b2 0x7be33782e9126e))) (q (q (w 0x244a1e4c5551f61 0x26b43638bbf1a86 0x17647a987870f1e 0x162a215c1f90d0e) (w 0x7d430f445188ba 0x115617382470536 0x91c30f81f906a5 0x3dcc163842a88f7)) (q (w 0x21c4178852112da 0x3b345cd442b8cde 0x2640a4448b8de2 0x126e2218cca891b) (w 0x35aa257c40d1d29 0x10d430e44b18886 0x15262698c208a5f 0x1d603a81090249)))) (q (q (q (w 0xe9a2ccc0e31605 0x195c2688a4119e2 0x40b46de8eaa89a3 0x10ec1dd46258bea) (w 0x3de41aa462986da 0x1b2470e8da48c9f 0xf042408013023a 0xdb421d8da30b52)) (q (w 0x25b41ca81f9135a 0x156c29082f1172e 0x120633785c30aaa 0x1c6c318875517d1) (w 0x262a329cb8f0d52 0x82c75546b1806e 0x3a3c7624707967e 0xf742684757881a))) (q (q (w 0x1f063008acc89a3 0x197c248810d0989 0x1fee510800e8ff3 0xb24159819d165d) (w 0xd444c419d81e6 0x34dc82842c992be 0x34da455c2e904fa 0x3844b348bb8c6a)) (q (w 0x3a46dc49907c6 0x32fc4b048f798e2 0x117e22f85e31202 0x1b4c74d83ab00d9) (w 0x37460586bf0ebe 0x2bc428f83bb0066 0x1142036c443161e 0x4e6267856d0272)))))) (q (q (q (q (q (w 0x23fa228c5cf1f01 0x230446545438a86 0x59c6b346d38fca 0x7ec4ae853f8a7e) (w 0x1b4a0fdc53f098e 0x1f4a29fc7bf07f2 0x14fc0fd8fc51462 0x14fc1fc8fc68a7f)) (q (w 0x7ec3f1453f83f6 0x22420fdc53f01c6 0x28c43f545338a66 0x7ec29983de8a7f) (w 0x7ec3b145339aea 0x1c451b87ea83f7 0x1f8c0fd8f6f0fca 0x10ba448c7e31ae6))) (q (q (w 0x28c0a448cb8be6 0x6340b3859108b2 0x3dbc34e8b690406 0x15ac1ec81fb0a8e) (w 0x230444840a38ec6 0x121454c40a38146 0xf661c88f2a83f7 0xaea041c0830fb1)) (q (w 0x15ae144865d0dc2 0x1d6c4c68ea11965 0x23cc74c855d0abe 0x372a3b1c5f50cde) (w 0x2a1c74c8e750646 0x19bc4c685f51966 0x1d7c3b38f269123 0x17fc2af841a9183)))) (q (q (q (w 0x279c346441b92fa 0x1fc63f887d891f3 0x267247fc49716a5 0x4c1d049018a2e) (w 0xfb21d0c3c10776 0x3944e449099302 0x247e13e8aaf1faa 0x3f4a497c0ef13b5)) (q (w 0x20524a0c327038e 0x80442a4943979e 0x15440b48559096 0x40124aec819102a) (w 0x17cc22a497789a6 0x247c35c88dd0fd2 0x9f41d682af0632 0x26a601b8b04923f))) (q (q (w 0x73a4dac2a90fb1 0x111c4e942a98552 0x274e575862a9393 0xa547fe8b3f173d) (w 0x2f1c1e4875b07ae 0x1f6214ac66f02a6 0x1e5c3ec41d583aa 0xce619c80ce8793)) (q (w 0x1f623cbcda31f7d 0x5c414e49db98d2 0x27a614682a093cb 0x270e4e18c1b0d21) (w 0x206a3dcc9d10f71 0x49408588130886 0x226a4e8c7b902d2 0xa2c47e489b85be))))) (q (q (q (q (w 0x2f4443e836906c6 0x300435c487d82be 0x282600c81bc9407 0xa7a515ccfd0d6d) (w 0xf2c3f04a378c96 0x297e7aa87ea9483 0xa53ec0550fd5 0xc1443e4ab38b96)) (q (w 0x260048f3690fb 0xa3b2c76514e1 0x1f62538c8650db6 0x11f45ca407b80f6) (w 0x2b5e7b3890b1eca 0x2b5e56b84d90fc9 0x2bae2a284631c01 0x2b5e56b8fcd0fc5))) (q (q (w 0x1f625b4c3cb1025 0x30143d441d183a2 0x12b44a64b838fc2 0x1d2c4c584351cf2) (w 0x34c435e8e2120aa 0x121413e8b2302ea 0xef2256c2e50906 0x18c00d90311a1a)) (q (w 0x12b43f986df0e46 0x12142418fb305ca 0x271459185cf0c66 0xb1c5c744ad84fa) (w 0xc7411f8724929b 0x275c71b835506b2 0x2e6e1358208972b 0x2ca25cfc4d32065)))) (q (q (q (w 0x641804ba38ba6 0x26fa5e3c2c90603 0x2f2614482bb034e 0x147628e85251ffd) (w 0x1fbc3f68055126e 0x20405e4bcf8fce 0x40c113800f0132 0x2f2453682bb020e)) (q (w 0xc3c4df8907156a 0xa2414f865d0512 0x52c0a98d190f52 0x29b62328fb48103) (w 0x1e0c0a285130d71 0x1194776860d07be 0x2aec05f826d08b2 0x516022803f0136))) (q (q (w 0x11642378bdb07bd 0x9b676d80c50f06 0x77c11185131c19 0x1f6c0a088930f06) (w 0x150400680bb08ca 0x10bc1838e0c8177 0x1e0c27f82770446 0x2ec05f809b013a)) (q (w 0x2ee32e854104da 0xc3c04d8dfd0a19 0x19747e1426d83c2 0x2b240078103085f) (w 0xade3df82b7068e 0x13ac286ca5f0fc9 0x13452b8d3d09be 0x19745528f21035e))))))) (q (q (q (q (q (q (w 0xe4e1c987e2809b 0x52c3f390250099 0x13615b87bf0102 0x15a42b78a6d07bd) (w 0xd0411382290d6a 0x52c15f81af18a6 0x13414488d70cba 0xafe47e89ae856f)) (q (w 0xf7c22c80a70186 0x26c18785350a8a 0xcfc1a0809b0fb6 0x15b43594513920e) (w 0x51400189810fca 0x2ec4df85c50fc6 0xfc02281ad0fd6 0x144c161887b0096))) (q (q (w 0xa243ec88d7056e 0x13432e814b068e 0x11437082c0808b 0x1340a887e70cba) (w 0x15bc22c8590808b 0x354683851507be 0x34e089800f01a6 0xf455e80bb0725)) (q (w 0xa24069804b0086 0x1faa05dc7e50cba 0x2f206ac5c51216 0xcfc187809b057e) (w 0x2ec021803d120e 0x2ee3ec80d501a6 0xf7c2b7826d1541 0x34e14485350a8a)))) (q (q (q (w 0x2ec5f181a70ad5 0x2ee1a3828901a6 0x13fc0a082fd206d 0x34e04c856d091a) (w 0x2fc23680210b45 0x15b4054860b1eba 0x9dc5fb4021920e 0x4fc35c8c47045e)) (q (w 0x17c401089bf1302 0x14d47768dcd18de 0x31ac39a890701a6 0x43c007809904da) (w 0x235c05d856d021a 0x54402287e70cba 0xd1c0a5804d022a 0x11668c87e68043))) (q (q (w 0x4a426984df0a19 0x3a026c14b00e6 0x40c090828914b2 0x1360a5804d020e) (w 0x52c02690250249 0x1ce50c87e6809b 0x1f9a054c65903ed 0xd340e240bb809a)) (q (w 0x1f943ec80091a02 0x1ed205fc0510116 0x54c05f87b31872 0x133448287ed024a) (w 0x1fbc0a5812909c6 0x84812895902e2 0x409405487eb0176 0x197c54e40bb8042))))) (q (q (q (q (w 0x2ec03980a91a52 0x1341a380210296 0x24143f6404da04a 0xb143008d3a8177) (w 0xc641a28acd12d6 0xb408782c1154a 0x2fe3f7866f068e 0x21bc00784910d9d)) (q (w 0x1543f28927035e 0x43466e800e81a7 0xd1c1a282db01a6 0x1543f288d70296) (w 0x1a142bc8bcf05be 0x1343df80bb0632 0x2a0405e40d38042 0x87c086800f0132))) (q (q (w 0xb7c0698aa50456 0x15e40a58319179e 0x1f9405f868511ae 0x1343df80bb00aa) (w 0x4343fd40d38042 0x1f9405f80d30582 0x1efc05d828900aa 0x1fa205fc021009a)) (q (w 0x310400487632086 0x2f240248227043a 0x2ec46b814b0576 0xa7c5f185410fde) (w 0x841a38a9d0512 0x2fc3f18cb10fca 0x3392004c04d0f7e 0xc6443880d38aba)))) (q (q (q (w 0x24dc72b83ef0012 0x32c414f87e505be 0x15e414480bf0fc6 0x2601087ef0176) (w 0xfbc20d8b631b85 0x2fe49b8e570722 0x234c26d82df0fc2 0x1543f18541093e)) (q (w 0x24321865f0fca 0x15e401087ef0176 0x112004c04d008a 0xf404a40d5809a) (w 0x1fa42378acf018a 0x8ac10f82a91966 0x1340a58319044a 0x1fa204ac0210fde))) (q (q (w 0x28943f090431d92 0x3b4007810d0fca 0x13446e641218cb2 0x4845fb811308d6) (w 0xaec5e4821d044e 0xc4c3f68095157a 0xa243f78a3f137e 0x8406a87eb0cb2)) (q (w 0x25602680090296 0x25446b804d0f7d 0x13401080a8809b 0x1f8a004c0090fd6) (w 0x1e43f040219ae6 0x2e9420188c6809b 0x25632e8907114e 0x298a054c4691229)))))) (q (q (q (q (q (w 0xefa06ac81700e2 0x3c2c3e24113983a 0x4fe1ea8fb08243 0x50668e82df0539) (w 0x13520a2c87d0f7d 0x191415a41ad89c2 0x87e32d8428843b 0x2982115c3f10d6d)) (q (w 0x196c563422f89b6 0x9de2678c5c84db 0x97a154c4d3162d 0x19ec7a0425f867a) (w 0xade1448780856b 0x3fb215fc4910e39 0xe041e742c18cb6 0xcfe43e8d54858b))) (q (q (w 0x1ada0b5c5c102d5 0x196c27443459756 0xf3e2e38eb08727 0x1c1a1f8c16508e1) (w 0x17f48074403841e 0x2e0058fbc8853 0x32d222cc521193d 0x5747cb44718cde)) (q (w 0x106e1cb841a891b 0x34c2268c055100d 0x16f447944d582ea 0x13a62e9861889c7) (w 0x28da1b7c5c306dd 0xb6632589c705b2 0x1f62131c2630fb1 0x99c3ec426584ca)))) (q (q (q (w 0x5f60be87d884cf 0x1f6212bc2570fb1 0x9c43ec426f84de 0x9ce13987d884e3) (w 0x1f6212dc25b0fb1 0x22c3ec425984b2 0x23e04787d88117 0x1f62048c0910fb1)) (q (w 0x1dc3ec4085810a 0x1fe03f87d880ef 0x1f620c0c1810fb1 0x6a43ec41a7834e) (w 0x5fe0bf87d88353 0x1f620c2c1850fb1 0x6ac3ec40898112 0x73e0e787d88357))) (q (q (w 0x1f620e6c1cd0fb1 0x6cc0d741d383a6 0x24e0d98092835f 0xd520d9c0030469) (w 0x415a11ac3571f52 0x3cd472b450d8506 0x26d42d0451385da 0x74e13881d28ad7)) (q (w 0x168641183cb1049 0x17060af8a391d51 0xefa305c27115c9 0xea43684619888a) (w 0x40f4244865b0ada 0x9c41b343a9898e 0x5447d2806e8cb3 0xc5e59f831680df))))) (q (q (q (q (w 0x162420683d51de1 0x99c0bf81cc8d9f 0x1c1e0428f928dc3 0x1bc20c3c64b030d) (w 0x148c2ad857b205a 0x96c0f2457b8cde 0x1484777471d84ce 0x135c085812a8e6b)) (q (w 0xe0405b47638122 0x17a434e40b7830a 0x177c1c185a48bd3 0x177c138862e8f03) (w 0x17dc29745df88c6 0x1d4c21a8eb48a5f 0x16460e86cd0ebe 0xec06147d980c2))) (q (q (w 0x16bc4c5403b818e 0x30e31b80f71342 0x4a23edc0851b5d 0x8c49447fb8206) (w 0x5b463c8ebf025e 0x373c2d1480789be 0x2b342fa87e88b47 0x1f5403887ca90df)) (q (w 0x4b403d800e90f7 0x2aaa096c7db0ff6 0x28b42dc886f01da 0x24343f687e10722) (w 0x16e62de85f50c22 0x24343f681b30fb9 0x6ce2dc85bd0bea 0x1c6c2dcca931ccd)))) (q (q (q (w 0x57c60a470b8e16 0x6ac08782b88fb7 0x21be1738e8a8ff7 0x4d2449c8fb18cd) (w 0x40ec4498bfb0a72 0x23bc1a081ae826b 0x1f400782911ed6 0x42c09580870122)) (q (w 0x38c69f88429127 0x18e45b08b3c914f 0x66452a8b1d0be6 0x234e042812a918f) (w 0x33da479c38715bd 0x33a083c1070356 0x1e442b40cf8676 0x190449c4905906e))) (q (q (w 0xf161be8669078a 0x3a8a48acddb093d 0x2ee249ccc271712 0x109472749819c8e) (w 0x26860c082a4884b 0x30fa2a6c54d1671 0x8c5134a258082 0x289601e8a2494af)) (q (w 0x29660ea8e2f03a1 0xa3c15c81a703c9 0x366252fc79b120e 0x14bc3af43e587ca) (w 0x29b61f1876694c3 0xe441b788051599 0x2a4e12b81e49503 0x12ca148c2911e31)))))))) (q (q (q (q (q (q (q (w 0xa4225ac4b50822 0x1473442918206 0x199a54ec23f173a 0xb540e74aab87de) (w 0xc8c3e04abb8576 0x2af66c28c1c8f83 0x241236ec5590db9 0x24aa482c5bd0b86)) (q (w 0x196c3fe492b84e2 0xbdc0d382b68ffb 0xfdc65f42b78606 0x178c7bb869512ae) (w 0x14ec11642f78cf6 0x22a2116c65b0ae2 0x12f21fbc91912c6 0x178e1d38ba709ee))) (q (q (w 0x1fea34ac17d066d 0x5f40ea47fb8676 0x2b1e0d4803f03ca 0x2b26302841d0c59) (w 0x192c181817d0539 0x18142b986af1ec2 0x1e41104b178cb6 0x1334491889c9673)) (q (w 0x290c2128df8913b 0x2140918707001e 0x1e441f412380f6 0x1a5e7b78696884b) (w 0x23da383c1991375 0x3eaa027c491009e 0x92470d48f79232 0x28c41249bb80d2)))) (q (q (q (w 0x21fc20e804e9487 0x15b45ea8f25085a 0x13e09c903f099e 0xb0465d8ae11ebd) (w 0x99c317413989a6 0x115c80f441d8bc2 0x16964da85a4885b 0x196c2b687ff19c5)) (q (w 0x1de41e3800e90ff 0x2f4c3028af48ef3 0x31942a2853507be 0xaa41ef4af58ada) (w 0xe1456c4b61843e 0x2d820c5c5ed0316 0xb643574385973e 0x1b4443f842718da))) (q (q (w 0x15b432d8489098e 0x2e7c16083de85b3 0x371402086e08bdb 0x1b862b68c931b36) (w 0x17b25b0cca71029 0xc1c35942a98552 0xc1e32d856d18de 0x36e22f6c4571df1)) (q (w 0xe2c2f980ed111a 0x66479587070566 0x59c754488d8ada 0x2b1e56381ce9713) (w 0x5b46e98a9507bd 0x15a42c84a9589be 0x12c6dc45698a62 0x4b25cfc00f021e))))) (q (q (q (q (w 0x1e82096c4df02da 0x1e86434848301be 0x28e25d5c2b70fe1 0xadc1b089af02fa) (w 0xfd41ef42b784e2 0x29ac57583de9793 0x1172534c16d14d2 0x136c2c9858f0a62)) (q (w 0x1fa2117c22f0f06 0xfec05e44db80f2 0x34cc45b8231018a 0x99410440bd8be6) (w 0x25e21fdc17f0136 0x2140074531936a 0x7523c1c07b0b27 0x26ba0ffc1ff0406))) (q (q (w 0x2ad44ab820382fa 0x26be32d810b154a 0x29ea535c1031f85 0x20343f14aa58d92) (w 0x2bae5b38b86956b 0x43e0d5810f124d 0x1fc20d5c3110405 0x241c15d81a712ae)) (q (w 0x2f0a0d5c2890356 0x16243b983df0812 0x110c4c78a7b0bde 0x87c253869f0fd2) (w 0x77c473831903c2 0xf7a101c7e10cb6 0x22c132809b0846 0x77c0a580730bde)))) (q (q (q (w 0x297c3ef820303c2 0x1f9c10f87dd0216 0x2dcc3f642039f8e 0x80c3ef87e30623) (w 0x29dc41242038fce 0x14c610185308847 0x80c3ee810b085d 0x20540018816885f)) (q (w 0x14846ef884e8bdf 0x243f387e30006 0x1fb421784230bde 0x2ad446e82030a62) (w 0x10be36083d68407 0x80e3ee82030829 0x13ec615849717c9 0x16a4221898f0b12))) (q (q (w 0x1fa4298c27d17de 0x1662360c8dd0fc2 0x125c03648e78696 0x166418c834d07da) (w 0x1fa43f0844301ca 0x237432d84a70d82 0x1b63f181150cf6 0xe8606e84970741)) (q (w 0x1f7a360c1eb1b81 0x1662036c20300da 0x148445549278632 0x129c455c1150fda) (w 0x1b43ef87e312af 0x36ca036c7e70406 0x3b418d834d157e 0x2344094859901ba)))))) (q (q (q (q (q (w 0x394221814b11ce 0xc42788350a62 0xd62298c8dd0846 0xeac4e488bf2072) (w 0x110c3b48153049e 0x2114420829317de 0x9f408a85311066 0x13bc3f388dd0846)) (q (w 0x1b6101866100da 0x2dc21d5c9b50399 0x1744541869d0636 0x285c20b87570c3a) (w 0x1b542c484fb0a2e 0x110c00185a9131e 0x145c189869c89df 0xd3431183ed0ba2))) (q (q (w 0x110c33d865b0632 0x1d44d0800e8a63 0x52c3d483131f3a 0x237434f8d4109de) (w 0x1d63f487ed0cf6 0x26d43abcbcb0d5d 0x52c3d4808b017a 0x110c24d85890aa2)) (q (w 0x1fa429088bf0cb6 0x237400187e500ea 0x80c03687e30fc2 0x2a92036c7e70fbe) (w 0x13bc3f64075961a 0x11446e82030d3e 0xbc2473c7e900da 0xc641a586b30cda)))) (q (q (q (w 0x27266ad87be9343 0x34e42d48c59095d 0x1f440a885bb178a 0x1b447385211392) (w 0x2a0a257c7e10406 0x17cc30e8e9107de 0xc6418d831f0d72 0x2d9c50b48e78aa2)) (q (w 0x12f42e8838b0a5e 0x287c16f80ed0d36 0x196c4738de10c9e 0x145c221869f094e) (w 0x5444c784fb0aa2 0xa4c575469b8cf6 0x212434d88410722 0x1a6e0a8898f09f6))) (q (q (w 0x13a434387511115 0x285c76284110a5e 0x13ec34d85230f5a 0x21145768151131e) (w 0x1a7c25788330f96 0x1b427b820311ba 0x12ea036c7df0cc2 0x1ad43248cab1802)) (q (w 0x1f9a101c65b0d66 0xbfc5fa406d80da 0xbdc1ef85710f3a 0x104632d8919135e) (w 0x26d4139808b03a9 0xc545fa44af8f5e 0x1e761fb80d50d37 0xba429086cf0b09))))) (q (q (q (q (w 0x1e744e4c7ed135f 0x35455180948f3b 0x12ba04acb910822 0x1f8429088bf0fe2) (w 0x14842c286cf05be 0x1b43ce80950fda 0x20604084ae812b 0x297c797891b0f45)) (q (w 0x1f9448c87dd0216 0x5e4386878a895f 0x12bc18880808f3b 0x1b4001809502a6) (w 0x25634d89508103 0x105404a8b730441 0x206036808112a2 0xc03683f70fc9))) (q (q (w 0x104620887e4812b 0x25400188ab0101 0xa941b59006895f 0x169234dc9b513de) (w 0x1fb22d2c5d106d6 0x25604a84af0d36 0x326c18c82fb07bd 0x5c45818f870a76)) (q (w 0x22a4100867b11a2 0x8042088bf505be 0x2dcc34d42fb822a 0x20404a82fb0442) (w 0x5444cd408180da 0xc03683f70f9a 0xbdc1ef40958102 0xbee32d891904da)))) (q (q (q (w 0x25404080451391 0x39c42d28e448823 0x10347428003142e 0x12be29085890b0a) (w 0x14ee0a880090f89 0x2d6c1b585970ad5 0x38466445a597ca 0x12ba34dce711c8a)) (q (w 0x104434f87ed008a 0x3e8204ac081012a 0x1046136867b1232 0x1044257c5c31069) (w 0x10465b982210d6e 0x1fc455d81a7137d 0xa723d1c9b50512 0x283c07684bf0ca2))) (q (q (w 0x1b3c74a82df0e4a 0x31642c48551081a 0x14845a985851d0a 0x8843d18951008a) (w 0x26d4308865b05f6 0xbee33084f70822 0x1e8a257c201095d 0xedc22748a98cba)) (q (w 0xab413d86d90282 0xc7c1ab82390416 0x16242068e950e4a 0x2d4c2c28e8518b2) (w 0x254438c81418a42 0xbec25782211152 0x13dc04a8411136a 0x1b430886610102))))))) (q (q (q (q (q (q (w 0x20627e8ece80db 0x2564bf8f45209d 0x752110ce410032 0x39fc12d8ac70b26) (w 0x8e64da89e917ce 0x2fc2036c06d0fc5 0x1b43ef42fb8c62 0x25604a8e4080db)) (q (w 0x2442036c06d0fcd 0x112c3f643b78216 0x1b402a87e50823 0x58471487dc889f) (w 0x12be553878309a6 0x1fa450a866d123d 0x3b444c831b1b66 0x196c04a814b024e))) (q (q (w 0x134c3c184af01ba 0x12be072856d154e 0x12bc27ec0550fc9 0xeda257c44f00da) (w 0x21dc75c43b789a6 0xf7c10881a30812 0x3b47db898b1132 0x3747018127001e)) (q (w 0x134c08a80e511a2 0x49a38cc27d0f06 0x22ae553878309a6 0x226410881a31261) (w 0xb9445580ed1316 0x20440b0871905da 0x2a9c1608783076e 0x113c25787c30ada)))) (q (q (q (w 0x16421dbc06d0cc2 0x3d1c5ea85470842 0x104403644af8ada 0xede1db880c9157) (w 0xe4a195cb330655 0x20d441e85790482 0x1c64409424180aa 0xb040b087831c52)) (q (w 0x15b42bc88b9154e 0xe4e1748055106a 0x1f221ccc3990b65 0x9041c9871981c6) (w 0x90603683b71046 0x1fb41c9c67b11e1 0x4ba1dbc24100da 0x134c0b08e030b26))) (q (q (w 0x164e036856d154e 0x31404e80a707bd 0x1dc10f8dcd0076 0xe9c7848c4c8077) (w 0xf741ed8681091e 0x11942c840a78cb6 0x10543ee43db87be 0xf041b8800688cb)) (q (w 0xabc099811b0df2 0x3c1414182d30c36 0x23c65868ee70ce6 0x362438f838f0225) (w 0x9640f24113886a 0x39fc01d826504b3 0x1ea201dc7a9136a 0x10d4310426582ca))))) (q (q (q (q (w 0x30f47738ac50916 0x187c2d882b0886b 0x26342ea8635191a 0xc7c18d8319086a) (w 0x244664287a8886b 0x246e1ac81170869 0x102477680a707b5 0x196c2b6891b085e)) (q (w 0xc6c61e82a71dce 0x237464282651222 0x119464282650076 0x1854608403b8f7e) (w 0x122a1edcf0511e2 0x3a3461e83db0226 0xd4c11d8b0d06aa 0x23743df84650076))) (q (q (w 0x1a1c24c403b8fd2 0x188430f8637075e 0x2e842fc8ebd1ed2 0xb8c175834b0692) (w 0xb7c3f887dc8227 0xf6e65c8004875f 0x34ea217c34b13ba 0xaca245c6d513ba)) (q (w 0x10bc24581171d66 0xebe1d782eb05c6 0x27741ab8d891a75 0xec1d787e8885f) (w 0x90403685930f7e 0x1f7c03684fd076e 0x1a7201dc7e30fc2 0x90648c85e51e4a)))) (q (q (q (w 0xf7c0f282db122d 0x24642a182410c0e 0x3baa120c9bd17aa 0x134c1608139085a) (w 0xec0368ca70ada 0x194452783a68273 0x134c2a48d2b085a 0xebe3ce904885b7)) (q (w 0x15b401d82db1019 0xc1a16dc65b00da 0x2540a58dbb124e 0xec07282db0272) (w 0x113c036856d00aa 0x25603680550fca 0x118c65d83fd0ad5 0x10b443f83df0c9a))) (q (q (w 0x25401d84d30582 0x82209cc06d0ada 0x1a041ef85e70142 0x31bc56886b302fa) (w 0xd0a104c65b0ada 0x387c28a860705ba 0x196c2b6848f0a6a 0xf7c22b8ce08583)) (q (w 0x82216dc9b507ea 0x25423242dd861e 0x4e609c87be861f 0xb041a9823105b5) (w 0x196c2b68ad10632 0x99c6a282dc85b7 0x1b404a803b05b6 0x267216dc30f054e)))))) (q (q (q (q (q (w 0xb761ef85170c0a 0x36ec237827309fe 0xb04217814b11ae 0xa9c32d856d0632) (w 0x2b44133820884e7 0x82632d856d04e6 0x115c30289010d1d 0xb8c104426787be)) (q (w 0x4e416d82df05d6 0xc3c04a806d0076 0x1f9433c87e11156 0x1f7c3f1806d00aa) (w 0x1b61318c288077 0xec572830d02be 0x1e0c09240958fda 0x1f740af82910216))) (q (q (w 0x302c40e8a608273 0x82613e8ee701ba 0x9f410482fb05e1 0x98c12b89088413) (w 0xb7c493835f0462 0x129c29084430412 0x1f9c3f48c3d0cb6 0x4e446e887d02be)) (q (w 0x25601d80950fc2 0x3e8209cc65b1755 0x9b43f6867b1bea 0x198404a84f70076) (w 0x1f74406813884e7 0x304216dc0950076 0x36cc46a8b370432 0xb9406e80e50b32)))) (q (q (q (w 0x34dc3e88c3d0412 0x2024071827d0a42 0x1c3c14f42098e32 0xe541c78a53151e) (w 0x47457883bf0716 0x126c4bd855101b6 0x1efc3f485210886 0x1a7c10487e10fce)) (q (w 0x198427b84a7068e 0x237404a827305b6 0xfdc3f640958076 0xec30580948413) (w 0x2f2216dc80d04e7 0x9b41388b17136a 0x9cc33084f705b6 0xda204ac03b012a))) (q (q (w 0x1b60b3830500da 0x1b2139c0a30fd9 0xec04a8385101a 0x9063fe824085b7) (w 0x2d8419d85df060d 0xec04a82a905b6 0x644370826685f7 0xc6444c895f01da)) (q (w 0x1f540b38ff71712 0x3d840ef82710cb6 0x38c15482410ada 0xec04a82db05f6) (w 0x904036803a8483 0x2cf2036c7e3012a 0x192425d40958be6 0x1b446e8fba8483))))) (q (q (q (q (w 0x182c07185a684cf 0xec13387e50006 0x2eaa154c7e300da 0x3f444a842db8cba) (w 0x2ae415b814b00a2 0x169c4da8a6703aa 0x99c13887e50006 0xec154887d00da)) (q (w 0xefc1f48ea484cf 0xe4422182930d32 0xb6c3d68814856f 0x20cc42087cb0b86) (w 0xaa443e806d04ce 0x117c1ef403b8076 0x1b633d8919045a 0x1f7401d84d71125))) (q (q (w 0x11244738586845b 0x3b444c85051ada 0x135c32d867b0256 0x1fb4677815d0296) (w 0x33bc0a589af0fd2 0x24411682678fbe 0x1b2154c7e70076 0x233c094406d8cb6)) (q (w 0x3740728db301da 0x14846768d3705ca 0xeb40368957105e 0x1b6308827d09ae) (w 0x1f9c154822d0076 0xaa403686ca8553 0x1b63f3803b045a 0x2032116c24f1eb1)))) (q (q (q (w 0x1794523406d80da 0x258c1ef869d0ae2 0xaa679783151232 0x2441e380b7001d) (w 0x407a027caa7009e 0x133c2b6804f08d2 0x1f8c406803b00da 0xc6c1238e60809f)) (q (w 0x1b5413e8de11616 0x399a036c15101be 0x37c5d08673075e 0x3d145858355041a) (w 0x1ada123c2e902a2 0x16f442b884f16e6 0xfac4b342db9f76 0xd14515873510d6))) (q (q (w 0x18443f286b708fa 0xb6c3f383ad01ca 0x13c27e804f0076 0x17ac1fd404f8fbe) (w 0x13e02787e285b7 0x8941148ac31679 0x73420382db03ca 0x736047867b136a)) (q (w 0x1f740d5c65b0355 0x1eba112c7ed009e 0x250c2c4844902ba 0x224c0a586851032) (w 0x3a17dc4d714de 0x2dc14e830f851a 0x3846cf89b5005a 0x1ebc16f808f01b6))))))))) (q (q (q (q (q (q (q (q (w 0x3584774840d0d9e 0x250c0a88b2d178a 0x18441d687c51032 0x89417d84150d0a) (w 0x206a016c04f0076 0x1fb205bc8610356 0xb402780b719b2 0x29640c0800e816f)) (q (w 0x8960958109020a 0x285a17dc09109ae 0x103423c8c590d36 0x4840a88315978a) (w 0x20644a182fb0f8a 0x1e8c3428003075a 0x13c01d869f016e 0xb63ef802d0cb6))) (q (q (w 0xc4c16d82590399 0x35043d489b51cfe 0x1fb4027803b0cf6 0x1d7453740b78fce) (w 0x3f7473841218a42 0x26dc206874f0de2 0x35842c28d7b0b12 0x7362908b530daa)) (q (w 0x1f9c09083ad008a 0x2de016803b016e 0x4863f68cd90fd1 0x7540a582df1321) (w 0x9660488a6f054a 0xb6e3df82a705f5 0xb6c0a883151a71 0x148400183ad0d3e)))) (q (q (q (w 0xec05b87e70242 0x1f1a016c02d009e 0xb43ef40b785f6 0x243c537402d9f76) (w 0x14d45fc41218af2 0x23c3a18165079a 0x1efa16dc4cf08d6 0x15b419f41218242)) (q (w 0x114c306846c85f7 0xaec0d3856d1006 0xea15dc2890cb6 0x752090c02d0242) (w 0x2243f882bb05aa 0x43c6fc800f0302 0x1844267856d103e 0x354c8018622821f))) (q (q (w 0x2a242cf42bb9c8a 0x187c2fc82ba85ab 0xb8c12782d50ba2 0x408c3d782df05d6) (w 0x26d4308841505b6 0xb52087c10f0ada 0xb8c15d83158ba2 0x3214127824505be)) (q (w 0xb6c46b86d50f52 0x48408787ed136a 0xb4225803b0ada 0x1fa2087c7df009e) (w 0xb401d810f15ea 0xf0c0ff85f0805b 0x26d42b5859f06f2 0xb60168fba821f))))) (q (q (q (q (w 0x26d407382590075 0xb2073c04f005a 0x39c0e441218b7a 0x105411240e7805a) (w 0x502112c09109ae 0x1e8c122c7c5008a 0xb411287cf136a 0x33643f681210cb6)) (q (w 0x39e027803b01ce 0xec0738415016d 0x5043f340b7809e 0x1f7408a8045136a) (w 0x196c66c87a30fda 0x13c01681210d96 0x1b2a05bc7df016e 0x2dc01d802d15ea))) (q (q (w 0x7440d48a58816f 0x213a073c09117ce 0x21b407385bd09a2 0x13c01d88a9136a) (w 0x1f3a073c0b7005a 0x18444da8239048a 0x2f1420688da8243 0x54469c847d068a)) (q (w 0x89640c88170a42 0x158a0a0c1510281 0xe6c1cb8ae30f0a 0x21346c089a3068a) (w 0x26d409082250282 0x22a430883ad0d3e 0x13c01d8cd90fda 0x1f7c07380b7005a)))) (q (q (q (w 0xb63f180b709fa 0x2492027c5971269 0xec01684d70122 0x2de3f48f7d0fca) (w 0x19ec6fa821f1f41 0x2de05b880c81cf 0x4866fa821f110d 0xe620a0cf7d1099)) (q (w 0x2b4c31886bb0bee 0x3b9c348868d0ba6 0x37b2112c5211a3a 0x3dbc090424584de) (w 0x106458f90128243 0x200c087865106f2 0x2a24474829d0ad6 0x752087c9b5060a))) (q (q (w 0xc52047c26f011e 0x484087424f85be 0x43e01680b70076 0x16241828ca90fd9) (w 0x1ed40a78449165a 0x16f443e80030f9a 0x50405b89b5011e 0xec01687e9021e)) (q (w 0x23e3f1810f09fa 0x59c1b382571479 0x9c457287be816f 0x6c2087c02d011e) (w 0x97c0ea81cf00fe 0x38c087414184e2 0x1a540a0410f8fc6 0xc145d8827106c2)))))) (q (q (q (q (q (w 0xec016808f021e 0x140588356805b 0x10e41eb875b09e6 0x1fb201dc44102a2) (w 0x16e4392408f9f8e 0x33147a2823b0e26 0x2c617481511616 0x43e6af8e0b131d)) (q (w 0x50613e904f155d 0x77c1a08c7f1c19 0x2cf4249821c84b3 0x114210ec2b911de) (w 0x5ac498425f8336 0xb84125844304be 0x1ae418c8e7d10de 0x92c52485f30cf6))) (q (q (w 0x17dc605875e8573 0x160c28c851f04be 0x110c52482b90aa2 0x1fa43f0865b0496) (w 0xaa15cc02d0fce 0xdec04f82df004a 0x21e41ac854f0dca 0x2ac45e9839f0832)) (q (w 0xb46a68df9097a 0x42c26b8ce90cf6 0x960858d4d00e6 0x146421b8b092039) (w 0x16142c382e705c2 0x172c12586851602 0x27c2038a18813f 0x15442b983df07c2)))) (q (q (q (w 0x1f740858ce9004a 0x9615c84d7005a 0x203204fc2590439 0x963f387e9004a) (w 0x97c1f685f70199 0x33612584431492 0xc4410080250fc9 0xc6406640258fce)) (q (w 0x172c33d87e11c2e 0x2bdc3df40cd8cb6 0x5d4028871f04ce 0x35bc70d831b02e6) (w 0x9f45f78e171ae2 0x172c1258025068e 0xb401280cd005a 0xc443f387e91f8e))) (q (q (w 0xe2c6a486b2819b 0x35c4795831901da 0x202210ec65b1c2e 0x92c0768e1b12e2) (w 0x9406688571ae2 0xe544c24025805a 0x99e01287de819b 0x99c10080e70fc9)) (q (w 0x1fb424d87e081cf 0x192c04f42b98aa2 0x1f740858f19013f 0xae4406869f0662) (w 0x1f7216dc26701ce 0xb6c40684d70fb6 0xb455987e504ce 0x19241c588c684cf))))) (q (q (q (q (w 0xb6e32d84bf097a 0x35c4066815711a9 0x26cc59b43118b96 0x39446a8225006e) (w 0x9f44e28ab30622 0x172c06e8d711c2e 0x1a7c13387ed01c6 0x960738025005a)) (q (w 0x1fa2073cb571609 0x1044012c7e7004a 0x3ce411481ae844b 0x35e2025c04b0d72) (w 0x194402587df0632 0x34f42a4810b0c92 0x942b6865b0fba 0x941c2802d044a))) (q (q (w 0x134c406404b901a 0x12c6b880ed05b6 0xb42e280250ada 0x6be07682da8097) (w 0x92025c04b0fd1 0x3d1a012c04b09fa 0x5745f0404b93c2 0xa6c24b8760844b)) (q (w 0x99e3608b368453 0xb9418ac67305e1 0x1b0c62d871e867f 0x263a1a1c0dd0683) (w 0x2acc3f2435f808a 0x42c47a88ee86cf 0x39f21bcc2890012 0x3cf429881f51b6a)))) (q (q (q (w 0x66422184ef02d6 0x172c34f87e11ade 0xb412583790fba 0x378a1bdc0250fda) (w 0x3b401982b1050a 0xe160cc82db118e 0x15cc2b8840707bd 0x35bc70d8015070a)) (q (w 0x92c33d85cb0f52 0x4541bd84d7075a 0x350412583790fba 0x1fb433d802d0b96) (w 0x2521bcc7e7004a 0x6641598df30632 0x21f41bc87de812b 0x1b546c74379804a))) (q (q (w 0x17cc30f81f91632 0xd5c18c82c7167a 0x172c12580451602 0x176c39e82f286f7) (w 0xde41bd42f383f2 0xdee33d8025005a 0x22dc30f83e705e5 0xc641638b3d0be6)) (q (w 0x92c2e58b0106ae 0x161428b85e885e7 0x1143f38b0105be 0xde41bd85511586) (w 0x1f7a1bcc7ed005a 0x1fb41bc80250242 0xde608e8e1a8243 0x2e8410889e5037d))))))) (q (q (q (q (q (q (w 0x1acc32581cd06f7 0xb7c18c85510886 0x2c041ab85850b12 0x92c32d869f1af6) (w 0x73629085cb16a6 0xacc00a80331c11 0x35bc0cc8e1b1e56 0x5442e5824b0fba)) (q (w 0x73432d80091342 0xaee72182ba870b 0x35bc70d85f9002a 0x172c746824b0e0e) (w 0x941c281208733 0x318c0554385805a 0x1cc04e8461011a 0x15cc56182b9008a))) (q (q (w 0x940e6814b070a 0x1ce0908685005a 0x94046c87d0fbd 0x15c80c409d80e6) (w 0x285c6cf8e450336 0x1a7c3df80e101b6 0x10fc21b8443094e 0x14842e585850b12)) (q (w 0xdc08c8de28157 0x37cc52a8e1b0196 0x259c72286130c36 0x66413c84991702) (w 0x10fc22185210b96 0x185459841cd8892 0x33a13cc2431be6 0x1f7414480cf9442)))) (q (q (q (w 0x1cc3ef80250573 0x73621b81cc870b 0x5ac1bc811704f1 0x1efc29085cb039a) (w 0xb404e80ab070a 0x1cc090865b004a 0x37cc30b8e1a813b 0x1efc15c8117023a)) (q (w 0x1f7c29085cb0b06 0x2742a88585011a 0x1484016802500e6 0x243ee40738242) (w 0xbac17182ba813b 0x92c2e58b010daa 0x39f417183988157 0x2ae0558d6e8243))) (q (q (w 0xde2039c0730fcd 0xbac1ed41cd8496 0x2dfc1258b0106ae 0x134c17d87dc84f3) (w 0x11d215dc02500e6 0x2fb404a838b0c92 0x16c0e042fb8ada 0xb6c07682fa86f3)) (q (w 0xd2c21a42fb8ada 0x172c12581210156 0xb6c07687e10fbe 0x172c15d887d0cb6) (w 0x4402587ed005a 0x134c0128e03001e 0x460398aa70ada 0xe2c4648d5d08e9))))) (q (q (q (q (w 0xe040c688810056 0x21c07685cb0332 0x380c0078011181e 0xaec553856d005a) (w 0x9403984d30096 0x2c02008c07302c2 0x243f083570226 0x9434f824b0fba)) (q (w 0x1cc2e584af0fda 0x1d943ef402b805a 0x9dc012802b0fba 0x9a43d3402b80e6) (w 0x1acc1b2824d0d06 0x196c3e4888d0632 0x12e01685cb0ada 0x386a055c0110f7d))) (q (q (w 0x9e2089c83d00d6 0xac1258113039a 0x2ac03984af005a 0x2be44c941138fbe) (w 0x12c3f08199111a 0x440128113060a 0x1cc01685cb0056 0x44e26782fa8097)) (q (w 0x1cc2e5802b0096 0x129c080402b805a 0xd5c1ad404b806a 0x1afc375804b15fa) (w 0x252c08f80cb006a 0x3840b28fc91596 0x4401587bf0296 0x59c01680730b96)))) (q (q (q (w 0x207a008c02b00e6 0x1945d040358176 0xd5c17182eb04ca 0x172c0a5869f1602) (w 0xe4c565803506b6 0x2ac015802502ca 0x42012c02d00e6 0xb42e580730226)) (q (w 0x1cc0158167004a 0x6bc04a40118fd2 0xe2c12040258b8a 0x171432d8f2b004a) (w 0xd618289b08057 0x12e016801106cd 0x440258f7b109d 0x2c92008c7e3005a))) (q (q (w 0x1c2477a404b8a46 0x1965c0892f0232 0x9641348a4b1f95 0x5a478c864b051e) (w 0x9f459186de80e7 0x3ff478f8f10812b 0x2c2c66282eb0e26 0x172c1258e3d02a2)) (q (w 0x1a441f284b28157 0x18cc3388f3d1aa6 0x92c175898d0baa 0x44e3be81c28177) (w 0x1b22090c06b15f9 0x6646d081c30062 0x3c7c07b80bb000a 0x3c7c75685cb0496)))))) (q (q (q (q (q (w 0x3dc2e5824b0176 0xbac0048b008063 0x241ab40bb8a6e 0xaa43ee41659af2) (w 0x5a600887e50fda 0x4435b82090fc9 0x84422886bc835f 0x22b46648ba10f0e)) (q (w 0x1b1447f873502e6 0x39406e89c10932 0x184434f82e90a42 0x1f9c0d7802d0022) (w 0x541dc8cc8839b 0x6fc0e18b0f1c8a 0x2e842068211142e 0x162462c8e850b0a))) (q (q (w 0x1a7c5a987dd0012 0x148401680110c22 0x17140d781cd094e 0x171401641cd805a) (w 0x1f9c0e68fbb0483 0x5cc75e832a839b 0x96634686c50c62 0xbb45798299037d)) (q (w 0x374072833f04b2 0x21f43e242598a42 0x259454b42659022 0x962134c0111692) (w 0x6bc016869f039a 0x1f7a12cc02d0b8a 0x96413bc7dd04d2 0x7360d78521039a)))) (q (q (q (w 0x1f9a12ccf7b0fc9 0x5cc68441cd839a 0x35c40cc802f037e 0xb413e80e51c36) (w 0xbdc58a4279839a 0x1fb432d8b131232 0x441208279051f 0x271471c42798632)) (q (w 0xba413e87351a3a 0xaee7ea8daa8553 0x5415d82eb1a69 0xb6e70d8199037e) (w 0x148468e88ad0d21 0xaa429082da85ef 0x73418d831f04f2 0x171401680110c22))) (q (q (w 0xb42e28fbb005a 0xbc07188d484f3 0x33b2154c0dd01ca 0x70c0de85cf0532) (w 0x27143c4898b0552 0x39413e833f01ba 0x1c4c7a887f28553 0x19cc3c387910d8e)) (q (w 0x148434682f70c6a 0x1c3439b82ee85b7 0x3b640df817b82f6 0xac216dc2db058e) (w 0xb6a142c2850196 0x162216dcf1f0552 0xbbe1dc806902aa 0x1d343828cb906e6))))) (q (q (q (q (w 0x65c19787410e8a 0xfac0fa81bf038a 0x148478f8d1d0d22 0x159217dc1d703b2) (w 0xd9e1b983d108f2 0x1d34382877305de 0x37bc3a0874501b6 0x391443a8197065e)) (q (w 0x7c40fc81bf038a 0x7642908f1f05f6 0x71615482db03ae 0x3474348801b1991) (w 0x46446a42db8a42 0x332436c42ef805e 0xbbc78b82b10932 0x3b640bd81bd050a))) (q (q (w 0xb6c16382a90a42 0x28220bdc1c50b9e 0x5ec59781930026 0x173c15482db058e) (w 0x1cfc1974013838a 0x1a441f583730e96 0x173c290869f1a3a 0x1dcc1b3417b805a)) (q (w 0xcbc3a087450e9a 0x5ec0fc8e4510ea 0x173c25385210d3e 0x5ee0eb81d9005a) (w 0x21d20dec01b1a39 0x5ec0de81f90036 0x1a7c25381c50026 0x73401680110c22)))) (q (q (q (w 0x9640d7852104f2 0x14943334013805a 0x1f9a0bdc68d0d16 0x64479c40138026) (w 0x62c41e8a451452 0x1f543258647195a 0x1924340854907be 0x15b4359881f148e)) (q (w 0x31bc016865b137a 0x1f9400983190022 0x1a320c5c01300aa 0xdea0dec3591446) (w 0xb7c17481c585c6 0x62c016869f037a 0xf7c231866d0c96 0x15b432d86b30d02))) (q (q (w 0x44009831918de 0x62c27e80128317 0x207c7f9882e8317 0x96600881cd8c22) (w 0xcb213ccff70f8d 0x1a2c2ec87870e7e 0x2e6a154c3e10c22 0x20446568ad9004e)) (q (w 0x42013c5e70c8e 0x32b441142db84f2 0x152416d806b1fe6 0x6fc0e18171004e) (w 0xb7c163832b0422 0x1924323869f0552 0x1acc34083df0cda 0x15b4568825918de)))))))) (q (q (q (q (q (q (w 0x1f9418c89bd0cb6 0x62c02a80110c22 0xa72013c02d0026 0xb7c174818b8312) (w 0xf7c3f68463037a 0x1acc325866d0d02 0x196c4de856d15a2 0xc643f2801118de)) (q (w 0x52c8088278837b 0x162c2c8879109a6 0x1a3434585170bb2 0x96623183e10c22) (w 0x96416f821d0315 0xf7c336864b005a 0x2b4463786b30d02 0x1543f2856d0cb6))) (q (q (w 0x26f43f6818b8022 0x15401381bd0fca 0x2b42013c3190026 0x1f940dec65b0ada) (w 0x154120802703ce 0x4e00883190026 0x5a4013c2e90139 0xc009835706a6)) (q (w 0x6fc14c8bfc813b 0x374072833f15e6 0x2743ef41bf8a42 0x6fe0df802c813b) (w 0x14840df82690fb9 0x6bc32d809d0fce 0x444ba87dc837f 0x154429085850296)))) (q (q (q (w 0x6bc0df809d0fce 0x386c0178e08813b 0x3b46a541bf9e3e 0x2d2c15985f30716) (w 0xb432d81990e0e 0xb212cc09d0026 0x9a6008828f1c2e 0x103c2d583b50899)) (q (w 0x386c0cc87071696 0x148478f85830006 0x4c00886110d3e 0xf7c1f08551005a) (w 0x9643f385710ae6 0x276009809d04d2 0xb7c12ccbf50021 0x9a63f6801306a6))) (q (q (w 0xfdc40f833b105d 0x9e604e82690022 0x9e1ab802706a5 0x9c34f83310fbd) (w 0x9e04e801304f2 0x6fa04ec2090021 0x3ab40168e1b0232 0xb40098e171e3e)) (q (w 0x9e00187e5004e 0xb7c17582590fd9 0x6fe013801306a6 0x6bc29082ed0d89) (w 0x9da104c02d02e6 0x1f9c0d782090a42 0x1f920dfc027037e 0x271204ec003013a))))) (q (q (q (q (w 0x7e4344420984fa 0x66415641f98d1a 0x27429081f90c6a 0x6fc01680270026) (w 0x23f414e40278fce 0x145c3258683133a 0x115c302868f0d5e 0x36ec18382c107be)) (q (w 0xd4c0a5800905be 0x196c1a3801106ae 0x9c1348a910ada 0x25da0dfcfbb0026) (w 0x38c16d42598ada 0x15b41838c6f04b2 0xafc5cf42598022 0x6f46378af5030e))) (q (q (w 0x15b4359864b0c92 0x1f9412c88110cb6 0x9c0df80110006 0x1f942b683071fee) (w 0x61e00880270006 0x15b4269842d2009 0xcf41358a4c837b 0x440de8287066e)) (q (w 0xcc40df87de837b 0xb20c3c1870d3e 0x1f940098187111a 0xb42e280270006) (w 0x1b646d186668027 0x1cd471c8d1c804f 0x207c0c3c2e9067e 0x6fe308881907ee)))) (q (q (q (w 0x35320b4c00302d1 0xe3c1de42698216 0x399c1f789ad0376 0x8fc7828b5311fe) (w 0x37720ddc2e91dce 0x1c7c0bd8c0b0c62 0xba411f82330376 0x20dc13488088377)) (q (w 0x18440c387b70376 0x5a411f82330492 0x8fc1198011037e 0xa3c0b4c02d0026) (w 0x3bf440f41878022 0x1fb20dfc6110d3e 0x61c0df89071722 0x3a520b4c1690022))) (q (q (w 0x3a142c48e530866 0x1dac3c382f7069e 0x2d4c39186c70e4a 0x8fc3f381878a42) (w 0x92400886110466 0x5a60b48013005a 0x302c57980530381 0x1e1c17b80e50532)) (q (w 0x184438f86c7168a 0x4c5a880dd0022 0x14e290802d18b6 0x6fe2908eab0d19) (w 0x126414c82cd0381 0x3aac78686371b46 0x82c29080dd0b6a 0x82c10781bf041e)))))) (q (q (q (q (q (w 0x9dc016801300a6 0x1f9c0b481af0a42 0xb42e280030fca 0x924119818680a7) (w 0x4c0b4c52116a2 0x61e01680110c22 0x18d431d8283004d 0x2cd459b8314804f)) (q (w 0x6646c48027055a 0x1a7c0c3852116a2 0xb400980110c22 0x904029809d0fce) (w 0x6ec57a8812804f 0x6bc00980110c22 0x13fa029c02d004e 0x8c43d985ed1dda))) (q (q (w 0x9c2b680110026 0x92400886110376 0x30c40d7802d0026 0x4c11880531e62) (w 0xb72029c0270022 0x11bc27f8f490a8a 0x2762b6865b0f5e 0x14c04e8c551e61)) (q (w 0x4c11881af0492 0x171401680270022 0x3b345fe4053805a 0xc6418d8349071e) (w 0x8cc0cc888d1e56 0x6bc2b6865b047e 0x9c009802d00a6 0x9c0088af50fc2)))) (q (q (q (w 0x9c27e802d0b8a 0x2760de825880a7 0x15b43ee8b490fbd 0x14c02a87e5013a) (w 0xb204ec011004e 0x1543f2856d0056 0xc640c5402b804e 0x61e7b0888d03ce)) (q (w 0x134c2b681af0f8e 0x1f94016809d0056 0x9c02a801100a6 0xc640f4818a8057) (w 0x6bc009888d1766 0x9c02a80530fca 0x4e04e802b005a 0x15b40d781871045))) (q (q (w 0x15400880530fca 0x4c04e802d004e 0x15400887e515ea 0x1f8c01685c5004e) (w 0x3bec64b8a028027 0x9e26684890cb6 0x80c25f80ed1bd5 0xae00984890cb6)) (q (w 0x13340158f711585 0x1d5a029c7dd0026 0x3bec64b842713fa 0xff41e48ac307be) (w 0x9b40298adf11da 0x4c26684890cb6 0x2a92029c0130796 0x17cc59e831901b2))))) (q (q (w 0x18402c83ef0c3a 0x196c00984891186 0x37643c68f3e813b 0x2e1c296852f0eee) (w 0x154404ec4fb013a 0x110c5768151131e 0x206440888130f8a 0x237400984951036)) (q (w 0x398a0c3c67b0d0a 0x62e5f782e705c2 0xe2c1da8997174d 0x6ee0338b5e835f) (w 0x1b22029c0530f7d 0x17cc22a800501b2 0x9f403a83190d6a 0x1d60a8898f0aa2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,1819489987813892140),(3,220453289377796),(4,100609676443681),(5,990911778010693765),(8,140203840405625),(9,17114497145),(15,66498889919009148279898245),(16,139103322169428),(18,631424986090597118974146043945),(19,631424986090592614280309751961),(21,631416523388494375839443902517),(22,140201960611880),(24,20937876534428526660670805463234060313),(26,12953108532),(28,28412966872745219692101636),(29,1967616586453945731687391428812817),(34,123155503390753),(35,13423403151),(37,563012082338471968),(38,16174981192),(39,11006746723),(41,9408807851575434608664),(42,123703179010133),(50,31434100686038189755015191),(54,34155733365230538657800217),(55,309514329482587034013875380249),(56,139102516093015),(57,77077212224096680593768593),(58,347106791714408475882036486142657520779268),(59,79723788034088),(60,16174981321),(61,84121834545192),(63,110510113611816),(64,53882311630898),(65,80274080735272),(66,84121834528808),(68,110510113595432),(69,84122371432488),(70,10268180532),(71,14363033724),(72,110511187370024),(73,7379346223155702169641),(74,215426956307248636475016888324),(75,69827377356839),(78,104913471093714592266040687206245989808545920542825152695123574809),(79,631421963776043565061848326294),(81,16980385985),(82,237713202851774116047855476780),(83,5172564160807619388041376944029830),(84,1139543212849635529),(85,2535600816101699329332411036409881),(88,309519165554809381203885752345),(90,563000536124137532),(91,123708011692072),(92,2662693),(93,6752071343057886617641),(94,39881687924100338730787830122947682384),(95,38388006891176302305943612),(97,445904195556909081),(102,508960089106096135),(103,9408807857626910441524),(105,38386936975519726260879436),(106,1139528365683712054),(107,118209782169747),(115,31435687259158061925941252),(120,38085000673021548472754201),(122,495453139454074887),(126,9408947495056700874935),(131,9408708772935536533544),(135,119688268336826805729697824),(137,468400752277372933),(144,257513593392104541819395899417),(145,64987142326163054724718632),(150,8301994206005082398760),(154,9408825884671951413449),(156,9408807857626909409320),(159,563003285842657312),(160,309504657190451286855790166020),(162,12952436760),(171,508963939007668229),(172,562985691710447648),(178,55312968442330208312623145),(180,37783064370525570110726185),(181,62127776063529),(183,37783101295542764286033980),(189,309521886191296826383117172780),(190,95118829191208),(191,11611185192),(192,90718635196456),(193,85233956170207278378991634),(194,11074052136),(195,2843689418449362105944193444218275707153203253),(196,11611185204),(197,2398351479399638253593),(198,11074052148),(199,15089828494601804316697),(206,158475065629483205501621837831),(211,100617059360808),(212,96218475716648),(213,9408979006507377393704),(214,1139547609486663704),(215,5172564159296240149042029454950425),(217,900789752583561303),(218,4611978786491718869033),(219,900767757921230873),(221,2271810629665761341916591599796233),(226,17174629176483862739471568387110743772682787323945),(227,572025875844210733),(228,1080947481573662744),(229,309519165554809374606010613785),(230,9298244504363190452278),(231,96768164659240),(232,91270472073256),(233,1085473624209555496),(234,96768030212136),(238,220455974060076),(247,4686035998006323879961),(249,76773504597268781186072601),(251,1144049557564473396),(252,68727664771117),(253,47833654935571),(255,130303738839080),(256,16979255381),(257,9408839395470833418430),(258,571992890830880815),(259,1017921279536201861),(260,562980193548214313),(265,30239925592079),(267,1139516821348810801),(268,61026586763311),(270,77077212323132435109158953),(271,140203840463063),(272,4611978782643293847584),(274,990904630581076113),(276,17281850419771033841500738074010001447),(277,572010484829167648),(278,4169459613798484156433),(279,1148541614333436064),(282,2398355982997856133142),(284,132501419229224),(286,4021678473083544305710),(290,869299194304798760),(291,2555893128923433728809661138010137),(294,508963937396793361),(295,90167268843572),(299,106114751782952),(301,132503030849576),(302,31435650361178962618818585),(303,544975690307805191),(304,4649079440771954163756),(305,106114751766568),(306,819690320177823768),(307,311995045891603033039141576750),(311,106114751537192),(312,132504104607784),(313,15101075580),(314,72845455346594921403482248),(322,3691298835),(324,12282388532),(325,12550823988),(326,12013690932),(328,1148524020133732499),(329,508963939007782991),(330,4686035998007196393489),(331,1139531664957341729),(334,103366039732276),(335,12617924660),(336,11946721332),(337,103365100068916),(338,12617809972),(346,1148557008100319425),(347,2535603291982036199559735286505497),(348,1148536115431915572),(349,19647369106217581253271556),(351,8191322755910046507155),(354,8892312547007516442757),(356,34088551882759),(360,900825486711398464),(362,129754989887540),(363,623988277988792413892524507189),(364,77077323003656810482114612),(376,563017030140862524),(377,347129557137452795062398920247371383513120),(380,136902150586440),(382,12685107252),(383,139100906020916),(384,378322711275036678),(385,106115557072948),(386,12953559092),(389,572019278774345750),(391,98415284355124),(392,20106865588718427436385837564731523090),(393,16980090932),(395,314473646348316744244521140240),(408,106115690905654),(409,123709555400917),(410,14362312789),(411,140200686117036),(412,968380035038740532),(415,563003285439995957),(416,309512817070758266782334631940),(417,309512818251381413798393987076),(418,504453191883726920),(424,499938595462111254),(429,15100813376),(430,4686017978110793146393),(431,67705454217577732002881601),(439,314474553374961560216091942956),(444,3837251552646923583495),(447,8855337975369738035254),(464,123616502397244664659386421),(468,631417430045956587618441511046),(469,792724803009544232),(473,391853304319385625),(482,76171514195253017483747380),(483,1013428127148482695),(484,9865429032),(485,14295834777),(487,423386198628032553),(489,309518863101984545312187187204),(490,68725852823612),(491,224306412503116),(492,77077211823223531830173737),(500,68727664648261),(504,1148541614803320977),(507,140204713058519),(508,1139534415212847257),(511,1139543211104600252),(512,216057591832582),(513,69825968087087),(517,57180443779151),(521,38387896246746154290192452),(522,12281348136),(524,968384434159108228),(525,69827377684559),(526,132505111207976),(529,7896161332229927927872),(530,1144046810798473288),(532,38388006967750691788636218),(533,38388006963239394573197385),(556,37783064352511172675223568),(558,123709689569481),(568,572025876515356719),(571,1080987069898621072),(572,68725181653069),(573,4169459613796336648237),(576,2576175541247722039826465530912814),(579,14757823148216879308818),(582,972861642219077777),(589,4612194978517903646793),(592,138003206545604),(593,1463717709329129476),(596,628947897159993720095716720790),(597,4686036001855420047430),(598,170161290326033190754244088088004068188184),(600,4464621033075992436809),(602,47834259382294),(604,119310435016855),(606,999917878962077846),(609,1013428127551529110),(618,215419098289421144135301373970),(620,16711868569),(621,14295834736),(625,6752080354658409496663),(627,105015575634054),(628,802222928558244474498472001585),(632,9187487472685860585624),(633,15089819488501457166344),(640,3542193743102302847003),(641,563017029805154349),(642,10805780496),(646,21103948817592915165494936686861557784),(647,572019281593229374),(649,38388006927186405009727496),(654,38388006891179600975142974),(660,1567320846489067604),(661,74355948493304302285168775),(665,1139543211976958005),(669,5608247083309310836769),(670,123709353992393),(671,15101255800),(678,139102651064521),(691,9076811514592278274198),(692,9408852907918848819360),(698,139100905013300),(701,21104030014091880470053096371689832492),(716,387356301359243317),(717,391853303916847126),(720,864775246732394560),(721,1062970472634286244),(722,31435650334155164422045728),(723,900803496478842904),(724,436895898267099168),(726,12953329760),(733,15089819498398605377561),(736,7121267467952397320345),(742,4612194969170645196841),(747,544996034628599849),(753,42374172957890139978940767218468831366),(759,7896161326732369788982),(773,1148550409083887656),(780,3837359656632313847816),(786,572019282062999599),(788,3837359663229853835334),(807,35738289020960),(809,2576138397907649428783172820516908),(810,140204444491977),(812,1085473625820364840),(817,4685941399323599511577),(819,4132561606655657492524),(828,13422764137),(831,572025328839942191),(841,4686017992406793035813),(843,1139548160517480500),(844,508954592017981508),(849,468414498118631429),(856,319785813670150151),(858,140203706269886),(859,8322211925),(862,213856219611140),(863,216055242866692),(864,508963937866719277),(865,218254266122244),(866,563000534983155748),(867,213858904293420),(868,222652312633348),(870,224851335888900),(872,9076811516241478590662),(873,16980295801),(874,508942495712141344),(875,29319845718424221232062489),(877,1144024264971591785),(878,572010484828676103),(881,3252501),(883,215426956676192526798804000792),(884,3350805),(886,3252503),(887,3837314620635906121735),(888,3320765255823988736044),(889,15089679859869974413318),(890,3219739),(893,3318043),(898,3318049),(901,14499703821029274386472),(902,3252517),(907,609134509375722241865087606921),(909,216057927548972),(910,132503634845736),(911,217707194990636),(912,216060075294796),(913,222105241501740),(914,224854020571180),(917,1010193228048634083570570797104),(918,3285297),(920,3350833),(921,51682885181459),(924,4575080794195117850668),(927,3187007),(931,1148557008099082294),(932,7969952814326302613564),(935,3252549),(936,3318085),(940,139104395731121),(941,222657145061452),(943,217709342736460),(945,968384433085423656),(947,33853465129440271045066768),(948,257517825259743560169148317712),(950,218256615088134),(951,1002769818758124531896023425049),(956,8892344071655152361618),(960,132505447014564),(961,84122438541352),(970,171520924371698959144977193805692927156242),(971,2535603291679103700820683603165228),(973,1148518522240204950),(975,14647106647829904506884),(976,28412966845735168343711769),(978,824242854582960260),(981,563001636575420442),(988,1080973871396167761),(992,69827377504303),(993,9150598488138068787264),(1004,18777455033915313796304622396339535881),(1005,972895729965523097),(1017,3837170492802037260324),(1018,76471974546469242857127960),(1019,3468379745206075965444),(1020,999917328065290387),(1021,9408807857626910089256),(1023,9408852906269715611783),(1024,68010194893611054184792209),(1026,4058752118410801831991),(1027,1013427027100229785),(1029,554003234286133321),(1030,10201243701),(1031,69827377619015),(1066,1144053407936053374),(1076,51682885648457),(1078,1080963974248079414),(1080,69827377741886),(1081,1144030862040801305),(1083,37782363308648837968609284),(1084,110511187443849),(1085,5608368711287790272536),(1086,12953264180),(1087,77077323008161510292308168),(1089,51682885574678),(1090,314455812589526081664652034054),(1092,69827176570942),(1093,14905478154053365456928),(1095,139105000104156),(1096,4686036006805034426433),(1098,572017630178107414),(1099,51682885394454),(1100,34088551882774),(1101,139650661326940),(1102,77077212323192368895565956),(1103,1139543210366345404),(1104,1139547611097366728),(1105,977347095474798616),(1106,16711753814),(1107,8265109729449125257241),(1111,3542202753600629358668),(1112,106113677393944),(1113,138544975421525),(1114,508960090515578897),(1116,977365238222078024),(1117,563017579560869933),(1118,119988027666791615414214681),(1119,436899746289295377),(1120,18611301549299293467516058235602255888),(1121,40878264097695863098152565067800059912),(1122,2535529008627396288674104045092910),(1123,631424986090592554348200779817),(1125,8191291231262276173935),(1126,2875675),(1127,10805780544),(1128,32989040255012),(1129,972861642218971176),(1132,139646366220380),(1134,131954818097257),(1135,136905774579798),(1136,139104395952316),(1137,77077913330979720786182196),(1138,16711876823),(1141,314474552489441285133971152949),(1142,120960709206169),(1145,118211795427461),(1147,1148557009375469783),(1148,7969952822020266737724),(1149,14832804046),(1153,118761551667401),(1154,1008923422640382048),(1155,140200551833772),(1157,2089209),(1158,16979533911),(1159,10805780576),(1161,69825498669118),(1162,76775054691295452928295118),(1166,17114800344),(1168,572014330972094511),(1169,118207768879236),(1170,118760209064072),(1172,100615582834820),(1173,1139543209829146664),(1174,119861063303365),(1177,508942496181854240),(1179,69827377725500),(1180,65289927034751441219420222),(1181,15168315597),(1182,571992890495336480),(1183,571992890495352870),(1184,14905541237433698803765),(1185,9298113876332685008950),(1186,4685909891719199383577),(1187,4685909891719199383593),(1188,1148557009711120606),(1189,900803498021822473),(1190,69826370838587),(1191,2576175530365655480172649411510297),(1192,900819989153259574),(1193,3320792278522472734724),(1194,4686036006805034360880),(1196,12282265652),(1197,572010484829143110),(1198,7896161326732369723446),(1199,34088551882790),(1200,16980091054),(1204,17593863946245),(1205,563017027993190445),(1206,69827377856604),(1207,9408924968811622949024),(1209,572019282062852134),(1210,132504104657056),(1212,16979886132),(1213,508960090381426720),(1214,69827377635407),(1216,4381532826993512702689191240474662),(1217,562985691106377760),(1219,4169401049959085973529),(1220,4685909891718528049174),(1221,30240126844950),(1223,508960090515644448),(1226,4686036006802416959543),(1228,4686036002406316826706),(1231,158880638222340),(1233,391859901523484697),(1234,562985690569449504),(1235,572017630178107433),(1236,3173159765939943784452),(1237,69822679760943),(1238,4132561614353581309996),(1241,57179302780975),(1242,11073388584),(1244,4169432588350818664516),(1245,4464440864348328763409),(1247,12685000756),(1248,68725651431484),(1249,738659064540209212),(1250,562979093835259945),(1251,11946795060),(1253,18135842874295424141901830),(1254,105559626096665),(1255,8707709976289488437393),(1256,4868310679546705728334973842890806),(1257,72846488431829686724542526),(1258,84122707042440),(1259,571992889958408224),(1260,553996086185402441),(1261,12616892456),(1262,328793011515498503),(1263,2361467000100808409132),(1265,14295277620),(1267,118761551708253),(1268,11007057972),(1269,139103053717710),(1270,15101239449),(1271,13154680884),(1272,117106310848599),(1273,15053106167432971141196),(1274,4464440867097980248089),(1275,391851654649405462),(1276,391853303446970393),(1277,16711868629),(1279,7379593942578301763729),(1280,4686017978109585072153),(1282,123709756711113),(1283,572019281593294921),(1285,1139542655241158743),(1286,936832844864536709),(1287,292764215503224854),(1288,1135039063399170237),(1289,999917329071923353),(1290,563017031214342189),(1291,4649007398023202455628),(1292,79171347292193),(1293,436884902009708561),(1294,508960090515800137),(1296,11946467380),(1298,9076770979996406718599),(1299,118761685950660),(1301,53332153114692),(1302,495453139454443542),(1303,1148524018590162996),(1304,16711950551),(1305,139100100599860),(1306,69827176570974),(1307,16845865012),(1308,106115691372716),(1309,123709756711065),(1311,12617965620),(1312,14295441480),(1313,1139534415010627648),(1314,118209782145156),(1316,4169459609948582707241),(1317,12953559214),(1320,4685972943763988234284),(1321,999917878962077875),(1322,495453138313469993),(1323,972895731307323525),(1324,819745301262811176),(1325,2535578531971291479010751478612009),(1326,106115154444448),(1327,1148518521837371432),(1329,1139528367697477686),(1330,69827377872990),(1332,8892344072205848027289),(1333,9076662876009137332276),(1334,33853465129440271045009424),(1336,9372062992111659311189),(1337,572019279445549097),(1338,1139543209829392544),(1340,7969898751338826875013),(1342,136354542051413),(1343,1148541614467752086),(1344,314474553374930035018700349484),(1345,4575283464424686731308),(1346,1139543209829236788),(1347,69827377897566),(1348,124807187562548),(1349,544758604907153001020634963993),(1350,15235055668),(1351,27203967239142594794635270),(1353,869296994543566888),(1354,77077913344503165864124569),(1356,47834259333142),(1357,495453139454468134),(1358,14905261975772955222054),(1359,123709488275589),(1360,1148539963052540076),(1363,1148541614467260563),(1364,69825095983177),(1365,4132561616001506328620),(1366,1139533859148005463),(1367,562985691106394148),(1369,544997683157966889),(1370,14228324405),(1371,4685981949313774182441),(1372,16577232948),(1374,1787976885721047049),(1376,8855337958878606925848),(1379,6862981519123384008744),(1380,9408924963863753515184),(1382,69827377872958),(1383,16711950537),(1386,1080973869852729385),(1387,2039961),(1389,212949263467218826628199448582),(1390,2039991),(1391,118211795779737),(1392,9408924968811891458255),(1393,224855832338438),(1394,140200685994137),(1395,563017027187785773),(1396,544757996422807953489852440646),(1398,4169401060404647960601),(1399,3136320334185749331972),(1400,4169432588350818648072),(1401,2140020493476518051844),(1403,1787959290313760772),(1405,1837530776884428881),(1407,4685972947612547407904),(1408,508942496047636512),(1409,3173222820734921252888),(1410,3173083187703512612868),(1411,279253416822448153),(1412,4575283472122610548780),(1413,436884902009765913),(1414,34088551653395),(1415,53332421550148),(1416,572010485097603104),(1420,4575067281746565644332),(1421,378330957209452548),(1422,468428242014363689),(1424,69822679752751),(1425,391843407506776071),(1427,328785314934104086),(1428,572019282331631696),(1429,12953329680),(1434,4648867771589467684908),(1435,4648867771589669011500),(1436,9298244497766121152617),(1437,68725651243067),(1438,9408965508355497582782),(1439,69827176046639),(1440,69825296998447),(1441,2292184663456304618860934349520912),(1442,33852284393686771224117264),(1443,2576143337577404545406726624821264),(1444,9408924967160811806772),(1445,468412848314703913),(1446,34155991687203214269472790),(1447,468412847844827158),(1449,68725651284027),(1450,2662705),(1452,468428243692281929),(1454,83568722632727),(1457,51133398310982),(1458,787368252881775604444546121774),(1459,468425493705203782),(1460,959366786456289334),(1461,69825297080375),(1462,69825297129531),(1463,120960709206212),(1465,563003285440045109),(1466,4464472393944773500953),(1467,572024229395554336),(1468,572025876515348512),(1469,378330957544996868),(1470,3837359656632179695633),(1471,247720521641435143),(1472,57177356419077),(1473,900799096821628960),(1474,122604070346814),(1475,4575211414528975290444),(1477,972895723387936791),(1478,572024229395554366),(1479,69826370846779),(1481,572019281391706153),(1482,15090008645184774283296),(1483,2576175538527343797788370534998086),(1484,14905541237437054328885),(1485,72846488364282292471103628),(1486,1819489987478298665),(1488,4648863265240792809516),(1489,4686036006805034369101),(1490,9408979020803646873652),(1492,314465183056012789434441646124),(1494,1139540462862188716),(1495,9408947495606255362220),(1496,12953509940),(1497,328793012119568409),(1498,4021822604766240997454),(1499,116004651442244),(1500,549710667369640007403244544041),(1501,172884214058004657791356654391719614857274),(1502,139104395690171),(1503,1824027674583752780),(1504,1783495277937418316),(1505,12913288357382778961998),(1506,563003286044188704),(1507,25389729855899471699968023),(1509,16845668404),(1510,9076798001593969074199),(1512,12953354292),(1513,981902929958609095),(1515,7933059328379182063750),(1516,468404601037856804),(1518,9408979020253891322062),(1519,8191327264457543311495),(1522,3837359659931050475552),(1523,11678285876),(1525,11006279731),(1526,544974041510125590),(1527,35737819299887),(1528,468428241007689735),(1529,143617669132005410184198504452),(1535,563017030878896181),(1537,119859250946199),(1539,314470925711986937148620578848),(1540,4685909879624235933721),(1541,218258762801158),(1544,495453138514796551),(1545,4685909891718528180249),(1547,609131789255712102804559700118),(1548,38386973868998526354579500),(1550,1787969185918369801),(1551,140204444491929),(1552,8191327264458147291289),(1553,69826370822199),(1554,62128984285257),(1555,69826572435518),(1559,118757994471559),(1563,6752080345311486861385),(1564,55313042283380487353983049),(1565,132506319167540),(1568,123709823819977),(1569,1787976884513071108),(1570,140204712829121),(1572,314474552378742799696000426028),(1573,1842020078028251140),(1574,4990022472863264961743147158880390),(1575,16711868617),(1576,123709823836373),(1579,563003285842878496),(1580,563000535318634528),(1581,68725651234869),(1583,572024230469156911),(1584,7969961830873016877108),(1585,968384431541919879),(1594,508963937866588197),(1595,139104395952321),(1596,123709353918617),(1597,9408979012556504358964),(1600,1085491219684565152),(1601,129756667912356),(1603,9076770979996205965462),(1604,118761551708365),(1605,436884902143926289),(1607,572025878461554743),(1608,88859885087828774354337832),(1610,123709555384525),(1611,9076798002144061571207),(1612,8302007728900203028615),(1613,139104396001444),(1614,436889297707253777),(1616,4686035998007800373303),(1617,139102651064473),(1623,15101239497),(1624,15101255893),(1625,69827377897534),(1628,222656809082886),(1632,572010484828921881),(1633,972865490711134217),(1634,15053106176229332672544),(1635,51682885574707),(1636,4132561604457372418052),(1638,571992890495352854),(1639,571992890495377430),(1640,563009333156831302),(1641,9076798003793396162695),(1642,4169459613797343305769),(1643,139104395993140),(1644,140204713058356),(1647,4169401060405856100425),(1651,572025878663061551),(1653,391851654179528729),(1657,1148557008100139191),(1658,91816201044038),(1660,16980287540),(1661,67625804152854),(1663,9408911456361728368806),(1664,572025878663061566),(1665,7268562140733347536921),(1666,9372080965826292457557),(1669,37783101318059662709833774),(1671,1837528577726980174),(1672,38386715538020300621275180),(1673,88859885105833825941127174),(1674,37783433377475084505653318),(1675,4169401061505099178009),(1677,224855832567814),(1679,8302034751048126169233),(1680,9335133486711153532953),(1681,4685909891720541560857),(1682,563017029805056045),(1683,224853684854790),(1686,391858252457369619),(1687,119860794851527),(1691,563000534513369133),(1692,4612122914325856264217),(1695,14430150857),(1699,140195182403647),(1703,572025879736885335),(1704,572025879535558743),(1708,423386197419933721),(1709,37783101264013718066831385),(1711,563003284903239712),(1713,31434469625427112065499144),(1714,7637821338010592051336),(1719,508942495712092196),(1720,30240126869526),(1721,139103322169557),(1724,4612194960923569856553),(1726,1837521980522930254),(1727,468396903651024903),(1729,58337164770965571198763100),(1730,47833654960147),(1731,33539064520742),(1732,57178296033327),(1733,495453140192780361),(1734,436896997912944662),(1736,3837251565841264443409),(1737,10846928735012546469897),(1738,328784215422476295),(1739,3320805788221507256324),(1744,47832447107091),(1745,563017029335531597),(1747,124807321936022),(1748,869299194304921649),(1750,14942425702990713929806),(1755,192965498683396),(1759,307043285955930541509908742220),(1761,3542193746401240399948),(1762,114912388505734),(1764,40878264097695863098152565068404097049),(1766,123709689569425),(1768,53332622811168),(1769,8892344072205713907872),(1770,972878135094739076),(1771,900782054391398432),(1772,59927746158624),(1776,436884902144081945),(1778,4169459613798484222000),(1779,14905261978522136944672),(1780,3837359664329499680836),(1785,495453137306722326),(1786,1148557007630491841),(1787,69822679785519),(1789,1139543211977023664),(1793,8191327264454791602311),(1794,819724955532304406),(1795,4686036006805437251688),(1799,468428242013986823),(1800,391847256133115929),(1801,69827377741871),(1802,572010484829167689),(1803,34088551882793),(1804,3837364160231941636103),(1805,544965794703155208),(1808,309503447969474753250602401796),(1809,391843405828792327),(1810,549493036447866899),(1811,51682885427219),(1812,7969961814378463568008),(1814,1013431976244936864),(1816,391851654649405465),(1817,4685941416916590977065),(1821,38386973868998523199995908),(1822,436884902143983641),(1823,4685941407570742140969),(1824,562985691240636452),(1825,309519165997400627436425879556),(1828,34088551784470),(1829,3837251556495415607321),(1830,243207575561093124),(1831,113263121064103),(1832,3837283095438514462745),(1834,14905541204447678767136),(1835,69827377856572),(1836,436896997912944672),(1837,572025879736623159),(1838,38388006958735794878496812),(1839,495453139924344905),(1841,17531453764978502212616217),(1842,3320765255823653019654),(1843,68723436593188),(1844,34088820334630),(1845,69827176439887),(1846,378340305340129286),(1847,38083524775852071021019158),(1849,3837359658831538552840),(1850,69826370871355),(1851,3837283095438514528281),(1853,14698610901),(1855,12550701108),(1856,631423777828887307653108580524),(1857,68726724976693),(1858,563003285440143392),(1860,2576175538829759688598221079699511),(1864,508967238012370989),(1865,4612122903329531928601),(1866,123315045791160495952724012),(1867,7674777889197714972805),(1868,4612235519711716900941),(1870,887266307572621385),(1871,1010196855158192875277879296077),(1872,1819524072808636460),(1873,572019282062917694),(1875,38388006873149258003284014),(1877,67627347935270),(1878,2287643987311497232388),(1879,47832447131667),(1882,97926828689898649003040838),(1885,57180443566087),(1888,140204444410057),(1889,572024230267854903),(1891,319784162456428548),(1893,468412297619251205),(1894,37782363340203724858834988),(1897,391835709717291015),(1898,4685756755037546512428),(1899,15089828510543649062916),(1903,631416522429119541329540169798),(1904,572025877991931983),(1905,15053011587992103034956),(1906,3837206520499544596516),(1907,68725584339004),(1908,508960090381033489),(1912,309514329667076999896604573728),(1914,88255421988844984502124548),(1917,9076798001594171441305),(1919,1013427024415604872),(1920,77078356160951921304854741),(1921,314474250848327227831791239244),(1923,3837359658831538847752),(1927,122608030015634),(1930,7383104139014942495836986222895145),(1933,2109610787862814789968349610188870),(1935,57177826205701),(1937,1148555358832697527),(1940,123705863905296),(1942,314466089934835922396606816260),(1945,2576175541549215593437579004493896),(1949,1819489987679658030),(1950,4169450606598088564777),(1951,1639378441399410732),(1953,139104395755684),(1954,562985691106353184),(1957,2039934),(1958,1085473625820594321),(1961,572010485164662857),(1962,123709286195287),(1963,69826572410967),(1965,27808430148951558582378502),(1969,3837359656632179826705),(1974,38388006895683750760710169),(1975,139101174472756),(1977,563017030140936269),(1978,53332421566486),(1981,66526292647977),(1982,66528037494869),(1983,139101173841992),(1985,436900846203306001),(1986,19647295310230786880356356),(1988,17531453764976303055118361),(1989,571992890495377449),(1990,97926828689894800309157892),(1991,120960709206149),(1992,69825095983126),(1994,222854899623056136559195734025),(1996,12282011700),(1997,132506252222647),(1998,16979746868),(1999,16711950549),(2001,131404123218092),(2002,562985691509088288),(2006,1130507972356915350),(2007,4169459613796068098093),(2009,25389656068923175989297158),(2012,571987392802971689),(2016,139100167708724),(2017,1107991073731559476),(2018,1139528367697231896),(2019,16980295892),(2023,131954817966121),(2027,9335137974922383663249),(2028,116556353568855),(2029,14227513369),(2031,2576175538829759720132764454305838),(2032,100067236438153),(2033,495453140192845903),(2034,292768064666279959),(2035,31435170597194464908951558),(2037,571990141984759834),(2039,9371959417022582866041),(2040,123709421158521),(2041,123708011634800),(2042,74357239914028594380767382),(2045,18135842874295424141959174),(2046,1842040971433844782),(2047,38388006891177951707627582),(2048,118761551708366),(2052,307038449625372706996845379616),(2053,1139528367697559616),(2054,14631419981),(2056,15089819488502061203481),(2058,1121506265894813760),(2059,14646994047942407692292),(2061,37781071932996831668412441),(2064,123709555384467),(2067,6571810230749138825169523169632326),(2068,508960090381541455),(2069,563017029201076269),(2070,4686022496006152257583),(2071,18136064248735107538690054),(2074,544997682218082321),(2077,1148536116775346377),(2078,123709488275657),(2080,1967626491485306554723745220673542),(2083,13429792697192867651637),(2089,16980000820),(2091,21103948817592915276193415527628349464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613440 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x285c3a8838f1d69 0x187474883ef000a 0x1a7c18c86b50be6 0x14b20dec55109f6) (w 0x1c7c5e182e307a2 0x307411d87750efe 0x2c346f08e3d0c9e 0x13ec00984950d3e)) (q (w 0x3ad20dfc151131e 0x6f40df420b8ea2 0x263c2a888c30fba 0x129c24a8aed0886) (w 0x237400984890cb6 0x1f843f4805302a2 0x1272029c7df0fce 0xddc264848911f6))) (q (q (w 0x6f681d821f07be 0x1efa029c01300a6 0x83e00981bf9426 0x87e3e8835f0f91) (w 0x4aa11dc20f00a5 0x2f5c266810b144a 0x87c120c65b0026 0x1f3c029823b0aa2)) (q (w 0x27210fc0530482 0x1f844c7897b0886 0x23740a88013092a 0x1fa40d5867b0d0a) (w 0x1f6204ec21f00a6 0x357c50b80d9071e 0x110c27d88c30fda 0x125434f898f12f6)))) (q (q (q (w 0x129c00984890cb6 0x2a820d5c7e102a2 0x1fa40d58289138e 0x87c46e8053013a) (w 0x5442a88dd680a7 0x1f9c10f80530fd2 0x14e00981bd0fbe 0x1f7204ec65b1e01)) (q (w 0x8346af86f10636 0x3d141aa813f0fc2 0x28620d5c2e91306 0x10243f681ab141a) (w 0x371408283a7001e 0x3bec25f8c97008e 0x4c244865b099a 0x1f540228220808f))) (q (q (w 0x14c04e80470f8a 0x295c09740478026 0xf24630800f027a 0x196c26688ed192e) (w 0x11c3df813d8912 0xe1c25040478026 0x226418c80270357 0x325c0768105001e)) (q (w 0x1f1c266813d097e 0x4c244865b1022 0x9c02387e6804f 0x23440f48004804f) (w 0x1b2479d8de106b2 0x9f406f8bef01b2 0x54440f883d13ba 0x91c06f8140808f))))) (q (q (q (q (w 0x5440238e931e8a 0x2743f386110d3e 0x11e01380530026 0x14c3f6809d0025) (w 0x393c02484c48283 0x1dc50b8b82837b 0x1c741ef83ab09f2 0x26d42d28e7f0f02)) (q (w 0x4c3f085c30d3e 0xf7c29c80a7037a 0x1e04244865b094e 0xeaa03bc9b50026) (w 0x131402480a7807a 0x6bc351421f874a 0x125408f88c316f6 0x88600984890cb6))) (q (q (w 0x304062813b0539 0x89c22d81df11c6 0xeac3d481b109ce 0x87c110805100ce) (w 0x26d473f871d00ee 0x1f846af85c313ba 0x4c08a84890cb6 0x50403bc7dd02a2)) (q (w 0x1f9c023802700a6 0x2a9c54f800e804f 0x131c24487ff0f8a 0x2cf433688f88183) (w 0xba406088990632 0x29fc07684c70912 0x4c32d86d1084e 0x1b4421389490fda)))) (q (q (q (w 0x4c0df865b0026 0xc640d58b3c8183 0x2a9c00788111132 0x1ffc06087c717ae) (w 0x21fc2138a7f01da 0x4c36884c70912 0xb7c0b740c18cb6 0x3c55382a30fa2)) (q (w 0x145c51389b5070e 0x122426387ff093e 0xeec55387c8818b 0xdac1c380c5001e) (w 0x122426387ff144e 0x3043f688dd0026 0x1b44213838b1292 0x196c02984c710fe))) (q (q (w 0x2492060c0130912 0x316266889d010a 0x31209dc7831249 0x3043df80130912) (w 0x292c0d38cfe8183 0x12e425040bd817a 0x2cf41b5864b057a 0x196c1c584271372)) (q (w 0x95c19b8e80818b 0x1041d5414184c6 0x29a020c3a71c9e 0x29e02084c5037a) (w 0x9bc6f284771195 0x10c01e83ab0462 0x196c1d284c50092 0xf646e80130912)))))) (q (q (q (q (q (w 0x10e0098cb100a5 0x3fea024c0670c31 0x99c0d188d118ea 0x262c108827d0886) (w 0x1d1c40f405391ba 0x4641df4067868e 0x196c07684c50716 0x5be22180130912)) (q (w 0x1a7c0b780531131 0x10c46e80c1068e 0x1f843f487dd0fce 0x80c015833080a7) (w 0x4c34f8053098e 0x33cc3f640538086 0xda404180bc8357 0x110c64e8b2b0f52))) (q (q (w 0x5042f180ed0fce 0x45432d8661057e 0x14c3fd833b0182 0x2646b240bd8086) (w 0x32743d4826f0106 0x1fe4262800f01da 0x4c244865b018a 0x1fec19d88dd0182)) (q (w 0x20e05e80530086 0x27e32d809f0579 0x1f843f480830fcd 0x1fec04f810d0752) (w 0x45400980530676 0x3132029c0430182 0x196c0a08041014e 0x2cf2020c0130912)))) (q (q (q (w 0x2f2c2138303066e 0x4440c084c5054a 0xf24020803d001e 0x30408a84890cb6) (w 0x4c021805305b2 0x10c02982d90fce 0x14c09c87e90026 0xf7a01ec7e10086)) (q (w 0x40ec26481351206 0x75201ec03d0026 0x10e0448041830a 0x55c0a889dd00e9) (w 0x1d66e188c480a7 0x1622041cc1d0779 0x3a7450b4089a012 0x9e01387de813f))) (q (q (w 0x132409a890317a5 0xf403c8026814f 0x2cac4ff40278026 0x2b943df80490f52) (w 0x51a024c38b04e2 0x300c050c54b0142 0x1ad4340860507be 0x3b444c83190d66)) (q (w 0x1f743f08049098a 0x78400984890612 0x1e401e865b175e 0x4c01e80270fce) (w 0x2ebc0be8bd08093 0x12401e865b004e 0x9c02382d0804f 0x11e009803d00f2))))) (q (q (q (q (w 0x18142398a4b139d 0x5fc20e86270f02 0x77c13880130bc2 0x12601e865b175e) (w 0xf4009804700f2 0xc0c5448c3a808f 0x26d403b82d1175e 0x11c03c813d0b4e)) (q (w 0xf404e8b390cb6 0x9e0098027120a 0x1fb2023c0790025 0x4c01e8077813a) (w 0xdac5be87be817b 0x30645f851716de 0x94c06082470f91 0x4c34f870b0e52))) (q (q (w 0xba41ac8355041a 0xf430880451e8a 0x2f40098a13054e 0x26b474140bd804e) (w 0xc241b040c183b2 0x1f7c1388baf0676 0x9c01e865b017a 0x29c25d40bd8fce)) (q (w 0x196c05e80a78992 0xb4205ec0130912 0x11c02485a7048e 0x184434f8b39120a) (w 0x4c509803d013a 0x12605e8027054e 0x3f0c15081811489 0x9c0248b490512)))) (q (q (q (w 0x2b22013c03d0cb6 0x181435786830e3a 0x131c81e848910fe 0x4c01e80270cb6) (w 0xf665187ec804f 0x4c266802b0fb9 0x231a015c0130796 0x12632d8d71179a)) (q (w 0x4c244867b030e 0x27601580270b8a 0x218441e8053105d 0xac04e87d5103e) (w 0x122029c0270b8a 0x12642d88190cf6 0x261a04ecdf517b9 0x218441e8d71179a))) (q (q (w 0x14c04e87d5103e 0x4c244865b0092 0x12601385c50056 0x2a2c06c85170681) (w 0x17346e4816b01be 0x204c3e280cd0886 0xa12029c4891036 0x1f443e483110332)) (q (w 0x35c40b787e0813b 0x316a05ec0270b8a 0x411c62d40c58a2e 0x2bdc6c48bf30f16) (w 0x35c403581c301de 0x37c05e88390332 0x14c13e8209013a 0x171432d8013094e))))))) (q (q (q (q (q (q (w 0xac02487e7004e 0x4c244865b014e 0x20440a88dc88057 0x204c3e280670886) (w 0x126244865b1036 0x2cf418c804506ad 0x110c1258cd50be6 0x1f543e487c70cf6)) (q (w 0x14e01380131426 0x19e22189cd1b91 0x122432d80530fc2 0x9c56a80130056) (w 0x2dba029c02b0356 0x372469081af1a06 0x1f44679882b02a2 0x122432d88611072))) (q (q (w 0x9c56a80131426 0x29a029c02b00a6 0x27600984890cb6 0x92c022806b1ac5) (w 0x216c3e78cf31052 0x2b540298857106e 0xac5098027013a 0x31439140538026)) (q (w 0x5ac06c86c91f1e 0x131452280df019a 0x110c2e689870716 0x83c32d87e10912) (w 0x9c009802b00a6 0x122432d80a70fd2 0x1dc015c7e70026 0x254c4fa40538026)))) (q (q (q (w 0x6bc6af813f0866 0xba40a880df1b92 0x4c24484950cb6 0x2763ef80270b9e) (w 0x173c013821d0fb9 0xac03c87e1004e 0x2743df40a78026 0x4c0538a1300a6)) (q (w 0xc2405040538fc2 0xafc00981e1026e 0x1ad4340860507be 0x14c5d7833b1e46) (w 0x1e4053802b0cb6 0xae3f380130056 0xdac4dc80251035 0x133477d8adf0716))) (q (q (w 0x9c2e7865b0026 0x963f6867b0f7e 0x14e593819900c9 0x286013809d8b9e) (w 0x2840a88cf9105d 0x4c01281150092 0x9601385cf0056 0x544024cb7f0441)) (q (w 0x286013806b0b9e 0x1f8400980770049 0x3f044838ede804b 0x372408f81af01da) (w 0x20ac63d80090b2e 0x1efc035806710c2 0x4c50984890cb6 0x1dc01385cf0512))))) (q (q (q (q (w 0xbcc41c40778026 0x208c33d8ba50012 0x9c0128077107a 0xad43f640258056) (w 0x960098d3f004a 0xe2c1b589b90fd1 0x196c0098efb15be 0x1f840138ad50f7e)) (q (w 0x19e033881a80ef 0x196c03380a10fbd 0x19e01380130912 0xc6416f8a370d65) (w 0x208c1258e3d1616 0x196c03b80671072 0x19e0138ad50056 0x2cd203bc02b028a))) (q (q (w 0x3ab45a68b371676 0x3b45b7801b0a2e 0x17341c5836b098a 0x1a7c221898715e2) (w 0x1ac00984890cb6 0x1ac02440a1804e 0x2843f44049804e 0x2b5401280770572)) (q (w 0xac0338347004e 0x10c474b40258fc2 0x3c1dd87af2002 0xe2c1b588bf020a) (w 0x2b7c4f384bf192e 0x1f1413284cd1df6 0x3b45f640678912 0x133477d84bf0716)))) (q (q (q (w 0x9c00984890cb6 0x4c32d80670f7e 0x19e01385cf0056 0x3ac03bc6e90ea5) (w 0x32c0d780011f1a 0x2866e48b270442 0x125432d88110a76 0x1ac08a80130912)) (q (w 0x122053c0270b9e 0x9c2e780a7139a 0x53c04d87a8814f 0x17845cd87dd0092) (w 0x29c5d783030312 0x9c32d85cf00ce 0x963f080250056 0x1260098d3f037e))) (q (q (w 0x125432d80090141 0x1ac2e780130912 0x12406787df004e 0x4c69f80250512) (w 0x4c69f87e10056 0x960098cb10fce 0x3222013c92d16dd 0x9a015c489099a)) (q (w 0x15cc2b8801311f6 0x9e3f78025804a 0x1e0c1df838b0ff1 0x13ec781404980a2) (w 0x16244c7851f0a42 0x9c4c7855b0886 0x19e3f087e90fc6 0x16a458883a107ad)))))) (q (q (q (q (q (w 0x24ac3f6409b8b12 0x156c04d40a18fbe 0x29e08581248137 0x1f7205ec3211605) (w 0x1ea2062c505014e 0x2f406280cf8116 0x31604d8445094e 0x1ea4491809904e9)) (q (w 0x1f7c0678505024a 0x26c2228431018a 0x26e01380670f7e 0x2ea47508b4106ad) (w 0xe5470c40c58eb6 0x125c0f4829b0c72 0x31417383591a36 0x161c21983d70b0a))) (q (q (w 0x492062c5a91622 0x9d404cc0991246 0x57c49587bb0116 0x161c21887df019f) (w 0x1f1c63b87d481df 0x145c22c80c501de 0x161c2c284450866 0x9c03386110136)) (q (w 0x2de414a831680cf 0x3be06586c28137 0x19e7ed80670fc5 0x1f82086c30d1e99) (w 0x22c053406780ce 0x4d619085988223 0x2f43d481110fb9 0x1140a9814b094e)))) (q (q (q (w 0x44603380270af2 0x1fb209bcda90c41 0x17ec18c8621042e 0x52c3ef87e90a1e) (w 0x160429083a11afa 0x4e603380270222 0x4e408885210141 0x1f7402480a68273)) (q (w 0x1260a585510afe 0x1ee4415808b13a1 0x9c46c180ce814f 0x111422180a70fbe) (w 0x52c02485830862 0xdb45784049804e 0x18845a18d11015e 0x1fa419283271d22))) (q (q (w 0x15fc2aa8b030d4a 0x31a053cf53094e 0x20ac045826f0132 0x160c21884430f72) (w 0x9c024814b014e 0x2666088d1a8117 0x2c0c05083270901 0x33a050c611094e)) (q (w 0x5543ef87051282 0x160c21884451606 0x9c253808b0142 0x44403381390092) (w 0x4da024c7e10f7e 0x122033c3190d4a 0x5fc0ea404981c6 0x12602487e28117))))) (q (q (q (q (w 0x122050c5f51845 0xe8424c40498cf2 0xe3c0318aef07ae 0x2c3c1dd83c107c2) (w 0x1674014836b0712 0x146428440298b3e 0x19dc5c782cf0aaa 0xdc45418b0915de)) (q (w 0x16d40dc83c106da 0x17440148597184a 0x5ac52484b11d22 0x12422180cd0bea) (w 0xa63f080270fd2 0x19bc2218bbb0935 0xcfc4b68f530fd2 0x9c01487e10a42))) (q (q (w 0x33541308d788053 0x322c352822c814f 0xa646c840af916a 0x2e546be40c79436) (w 0x35f2066c55b0afa 0x3aaa067c5ff0742 0x1a9c1a586350452 0x3142c080cf0d5a)) (q (w 0xe5454740cd819a 0x49402883c1077e 0x2e541eb40cf81ba 0x4462aa843b0afe) (w 0x4961dd8f95077d 0x33a09bca8f176d 0x33e7a985550222 0x2e74088c25f1815)))) (q (q (q (w 0x1bda09cc75b0ebe 0xd34098825f1816 0x11fc33a89130a12 0x2db42c1843b0272) (w 0x3747a980cf018a 0x1240638505019a 0x3163ee810b004e 0x31e3d88a750f75)) (q (w 0x17fc1c786310bad 0x57c06340cf9cd6 0x66c0e040c78f62 0x11141d0413980b6) (w 0x76c12a8110827b 0x3f5c3ef411183b2 0x35f409e80c70fda 0x3143ee80290a42))) (q (q (w 0x31e0248027019e 0xe2c1ca81370989 0x7a42018254826f 0x1cbc605825f0272) (w 0x4945df8bc1088a 0x15442aa81370c52 0xca2092c0dd019e 0x244c08883951366)) (q (w 0x1c8439f872d1816 0x1bfc37e87030e02 0x1614222843b02aa 0x33c06381250b06) (w 0x9c01486110092 0x1f7408581150cbe 0xa63f0880d018a 0x31602480cd004d)))))))) (q (q (q (q (q (q (q (w 0xe843c88f151af9 0x147c29084431372 0x31e02484970fd2 0x3364338c771061) (w 0x4363ef810d0f51 0x5cc366819706f1 0x147c28c8d111afa 0x16c60587008223)) (q (w 0x10cc5f283c102aa 0x166424b8f630222 0x33407280e301ba 0x145c29080c5018e) (w 0xa40248025094e 0x38c05e802680b7 0x38c18840bd894e 0x2641eb40c581ba))) (q (q (w 0x3d4c2c185550d4a 0x129c06287e88133 0xd0c71086b0818b 0x24dc0e3842b172e) (w 0x11141b68098818f 0x4343f640999ec6 0x129c2cc83190132 0x37407280c7004e)) (q (w 0x31430880271f72 0xa4024805b017a 0xdd420940298fc2 0x1e3c0ba89ad0ea2) (w 0x76474190471cce 0x16e28d85230cde 0x2662ad84370b0d 0x191c304893b07bd)))) (q (q (q (w 0x16da05ec62f0c4e 0x148441740c59b2a 0x33641280c79052 0x2f644785dd0179) (w 0x37643085211089 0x3992086cd051095 0x2f2088c38f072a 0x37c1ba40bd8cfa)) (q (w 0x29741318a38824b 0x4e62698a68826f 0x1c7a09ec4d90fd5 0x70a0a0c2e505da) (w 0x130c7fa4147968a 0x17d45244153899e 0x305c248848c82df 0x5fe2698c9882fb))) (q (q (w 0x2ad20c0c4d30665 0x2c220c2c7eb0996 0x100c0e141878aaa 0x23943f54195832a) (w 0x321a09ec13d030a 0x2e8a0c2c00f0212 0x65e2aa8bbf15f6 0x66e0e78fe103a9)) (q (w 0x15744388e1313bd 0x6be7128bf28357 0x19bc49b8bb50d15 0x4de09b83628363) (w 0x1e0a0dccc431d59 0x408424641038206 0x5841ee800b1252 0x208a005cc7909be))))) (q (q (q (q (w 0x1f920dec82b140e 0x2da43e2413d827a 0x76e56b87be837f 0x409a0efc3911345) (w 0x2f040888b290e9e 0x110c2df8ba30aaa 0x15540884203950e 0x8460bc88d0841f)) (q (w 0x1fba10bcad70f91 0xfc43d4421d923a 0x8864f687be843f 0x148c2be87331b2d) (w 0x8a632a87ee844f 0x4f4116ccc10fcd 0x4f63f58add0fba 0x4f609e8f4b0fd5))) (q (q (w 0x1fac33584dd0fc5 0x223a09ec0e3027a 0x8542db40bd817a 0x1fac09e81da842b) (w 0x8ee33587ea827b 0x2842fa8e9117e5 0x642e189210886 0x4f413e80d911a2)) (q (w 0x4cc57b86f68483 0xc9416985551132 0x234400c867716d6 0x1fa212bc27d01b2) (w 0x1b0439c42418482 0x248410184430142 0x28609e827d0b86 0x1fa2101c4ab177d)))) (q (q (q (w 0x28612084950142 0xd7405080490fc9 0x3792050c13d075a 0x4f42e182191b12) (w 0x28605087ee8483 0x3cec0368c0910c5 0x37c06c89dd0d92 0x9f40508bef02a2)) (q (w 0x2fcc0fa869280db 0x9f4468801901b2 0x1db438f40a1827a 0x170c608827d1242) (w 0x7d609e85f51846 0x2840fa81eb1f5d 0x21742fa89211846 0x170c13e806d10ae))) (q (q (w 0x65c543406d827a 0x55c39c82108143 0x110c748871f0e1a 0x3bc66641979846) (w 0x1c8c39280a1032e 0x3a446088c230e3e 0x110c0ab85f50482 0x1b43e887cf0fae)) (q (w 0x1b609e827d0b86 0x2bc40a782510e55 0x1d6c06c8c1d1ce6 0x277c39389130a1e) (w 0x1c7c39187250d8e 0x17ec2ad86a68143 0x18400e8af081df 0xe5402c83be80c3)))))) (q (q (q (q (q (w 0x189481780a0832f 0x110c0cb85f51d22 0x32ca050c13d0b86 0x2844a6873913be) (w 0x110c2fa86251d22 0x2863f4813d0b86 0x263c25883ef180d 0x54409e85f515da)) (q (w 0x1b43f780a10fd2 0x406a036c7bf0fce 0xa43f140a184ae 0x38c33a8b868053) (w 0x261c1c78a35143a 0x2bc42fa84b107d6 0x61c09e806b0b9e 0x17d42588e9107d6))) (q (q (w 0x173c035844315e2 0x1fbc09e8987071e 0x2a1c5d1820e830f 0x4f422185cf130e) (w 0x1fa403681870fde 0x1f92036c7bf0fce 0x2d9c0444187804a 0x110c2e183910526)) (q (w 0x12543f2813d12f6 0x4f403680250022 0x214c62288268423 0x44108815113e2) (w 0x84609e806d004a 0x844427807110c1 0x4f403680250022 0x1c7c59a90168423)))) (q (q (q (w 0x90613e8c5b1a6e 0xadc087811b19f5 0x345c1df8553157a 0xe4409e85c30886) (w 0x46e2ab8794821f 0x8443f2810f0fd1 0x1f9c09e806d004a 0x43e4cf815a80db)) (q (w 0x34b2036c06d0f7d 0x4f40ab8095095a 0x56e28d8cde812b 0xefc00bc01712a5) (w 0x96605188268423 0x1c944078d0f14c9 0x24dc3a884e90c2a 0x2ffc4c18b7908e2))) (q (q (w 0x19bc50a82e91732 0x3f6c6b987ec84c3 0x2122131c06d0fca 0xe547c642659486) (w 0x474134c6c904cf 0x1d4407180df01b2 0x4f473a85c90e46 0x964429426b8bea)) (q (w 0x25f43ec83be84b3 0x3a6454388af0222 0x4f42e485f50cde 0x47a136c0d901c6) (w 0x26cc1ca83b5160a 0xf5417289df0c4a 0x36413081f504da 0x32cc2e480e301be))))) (q (q (q (q (w 0x4f43378a15150e 0x28543e0826a84c3 0x43a135c2610cde 0x18944d98447072a) (w 0x9b41ea82e513be 0x9ac0fa80df01b2 0x2a1c3378a1504c2 0x1fbc09e85c91966)) (q (w 0x43e03682630af2 0x7d612c8d7304c9 0x43a07ec65d01f9 0x1fba087c13d030e) (w 0x43c1d6813d0366 0x1d7c3cf83bc830f 0x128c7c641b392a6 0x61c4f8801084b3))) (q (q (w 0x370a008c13d021e 0xf544e085f71a2a 0x220c54c8a2d19f6 0x4f41c885c90006) (w 0x46608c8258830f 0x17e468a82e500e9 0x61c31d84830bee 0xc54c8a2d19f6)) (q (w 0x1d609e83910b92 0x15e403a80df0231 0xe4409e85c90006 0x1fa4008810f00da) (w 0x37c55e81b28023 0x106c55484ab0ebe 0x4f46c283910b86 0x1d605187d480db)))) (q (q (q (w 0x1fb2008c0110f7d 0x9c09e410f8a66 0x1f920d9c7e5030f 0x944104259804e) (w 0x26a41de4261902e 0x25c0e14263823e 0x320204bc66f167e 0x2ed462d426b8b5a)) (q (w 0x7bc3f3426d9d06 0x20c4012882684df 0x2134012885c84eb 0x27ac05e860e84ef) (w 0x1774313862f0842 0x1f943f382710092 0x441d687ed0fbe 0x4205ec69f027a))) (q (q (w 0x6cc3ef80bd021e 0x43e1728256817b 0x248412bc27d1cc5 0x43c0e3827d0b86) (w 0x17fc2804279827a 0x316c6118feb07de 0x38c12b82e51d06 0x9f449081c704f2)) (q (w 0x80a13cc13d0b86 0x277c3648871072a 0x3942101c5c30e46 0xa1e21d8d5f07d2) (w 0x2b34532820f1365 0x170c33782870c02 0x146c060420f827a 0x254c041428f98b6))))))) (q (q (q (q (q (q (w 0x349428d81110ebe 0x36406f80e31cd6 0x4f42e1866f050e 0x39ac107828f0406) (w 0x19bc14380d901be 0x9e4041c13d0b86 0x1f9c0088611017a 0xfbc2838ffe8407)) (q (w 0x316c1928feb16d6 0x3645f982e51d06 0x9f449081c701be 0x83e2bc813d0b86) (w 0x38c1358f9b1029 0x80c2bc87e5041e 0x6cc3ef80bd0022 0x100c1918e3c817b))) (q (q (w 0x30244ee8f848407 0x80c0a880d901be 0xdd2107c13d0b86 0x3a8473982630ea2) (w 0x38c5858de10376 0x80c0a880d901be 0x9ae09e820f0b86 0x1d443648c1d04cd)) (q (w 0xb8479d82798e3e 0x36406f80e304d6 0x9ae09e85c30406 0x344c2da83b515fd) (w 0x1642008715034a 0x47a02cc13d0b86 0xa6c31c805901ce 0xb9c3278b0b03d2)))) (q (q (q (w 0x36406f820f04d6 0x4f42e1820302a2 0xb247c28fe480b3 0x9f44908321199a) (w 0x9a2073c0d901be 0x3a840dd81a58ea2 0x170c1aa83590cfe 0xb4c28381328377)) (q (w 0x1c6c13f8b6d0cee 0xd4c12987290dea 0x3a841a984030407 0x6ec0a6811d034a) (w 0x37c071813d0b86 0x9e4391420f81b2 0x19fc1ab42698b86 0x4f42e182690806))) (q (q (w 0x6846db856084d7 0x18c433a8eab16b2 0x3cec30086ad0d52 0x9ac08e834b034a) (w 0x4f42e1820f05c2 0x16406c80df01c6 0x83e170826a8343 0x1a941f985090221)) (q (w 0x4c42da83b1076a 0x47c2948d931a26 0x2c143bd87150dee 0x170c69384010d86) (w 0x36406f80e3027a 0x4441ca80c48223 0xa6c31a86390c76 0xd646ec81e903da))))) (q (q (q (q (w 0x7642e180e70c9e 0x31609e82e703ae 0x1f943f680210089 0x16407181a1018a) (w 0x860088611017a 0x1663e08b7904d1 0x47410181a51d41 0x1f042e18059029a)) (q (w 0x36406f82e901c6 0x31443f14059827a 0x1647a287e5008a 0xba449b851701c6) (w 0x4430880bd0042 0x2ab442d40218366 0x99403881cc808b 0x17fc8204059808a))) (q (q (w 0x156436e8e5f1106 0x4f45548d850b86 0x1b402c813c817b 0xd742e18003017a) (w 0x35440f4059827a 0x4f410781ba818b 0x18ec08c8a9881cf 0xb9c1ac81e90536)) (q (w 0x1b406f8d8501ce 0xe442e18003017a 0x157c53640e7827a 0x47444183bd077e) (w 0x2f4073814d022e 0x170c3088aa900b2 0x1e5202cc13d0722 0x18dc2418417042a)))) (q (q (q (w 0x170c4418a99145a 0x46409e8d850722 0x184402c80bd81be 0x4f42e180030722) (w 0x952010c0110042 0x111412f812516aa 0x39cc0448b0504c6 0x198c0358195164e)) (q (w 0x16609e80cf0b86 0x18f2044caf3028d 0x16c42d786a7090e 0x1c39482550386) (w 0x9fc07183950802 0x3640ca80890cee 0x4f42e1806b01be 0x1cc412a825e800f))) (q (q (w 0x3e343a587530d7a 0x20c02c814f000e 0x65406c80df01c6 0x4f42e1866300d6) (w 0x170c0d28722800f 0x37c071806b027a 0x7d43f3405981b2 0x184400380e30fda)) (q (w 0x1af43a88266800f 0x316c82387870f1e 0x38c3088059000e 0x1ac0ca80d901be) (w 0x2d92003c13d0b86 0x1d0431a8f8d0b62 0x349c200829b0ea6 0x392c6bf81c103d6)))))) (q (q (q (q (q (w 0x38c00381d902e6 0x1ac0ca866301be 0x4ca003c13d0b86 0x17fc2838561119a) (w 0x19dc73a8de105a6 0xb8413f8b6d063a 0x5cc11f8e4a8107 0x654003808300b2)) (q (w 0x364035813d0b86 0x84008813d04b2 0x5347168264800f 0x1d9c0c780450296) (w 0x2aa42ac83d700da 0x154421880030c22 0x102c1d983e30f42 0x4f41c885c316ea))) (q (q (w 0x1c1c88003017a 0x184409e85c30042 0xaba003c7bf0022 0x9f41928e67178e) (w 0xb2409a83008023 0xba41908ccf11a2 0x4f42e18a808043 0x362c20b8868808b)) (q (w 0x5dc318863310ee 0x234407c8d3715ce 0x4f42e1827d1d76 0x2d9c78d405985da) (w 0xe444418a991382 0x1b609e85c30006 0x1b14041cf1b198d 0xc1c883011396)))) (q (q (q (w 0x1b4065813d0b86 0x148c05a83ba8113 0x40ac4ad40b58876 0xc05f40bd8cde) (w 0x2fe174813d0b86 0x9f402c8cfb15cd 0x16c62d40598722 0x1c8c02dc13d0b9e)) (q (w 0x4f42e7800319ce 0x1a40ca86f081cf 0x173c25588c10182 0x12ac3ad80e7027a) (w 0x173c0018aa90836 0x3b8a073c391027a 0xc3338eb519a2 0x1c943a98391027a))) (q (q (w 0x1e3c205820a81f3 0x2d9c5b19047135a 0x173c0018c5b1d06 0x2302088c391027a) (w 0x39c28980bd00d2 0xc554841b0956 0x2f61c8813d0b9e 0x39e11989b306a5)) (q (w 0x1e6434686031015 0x3e439283d116ce 0xe4409e85cf0222 0x2bec31140bd817a) (w 0x446132884281f3 0x3cec3788bbf1f05 0x213c0128862824b 0x1c2a687e0826b))))) (q (q (q (q (w 0x4f448687e51fb6 0x53613e818a828f 0x23440f4831b04ad 0x5440a6835906aa) (w 0x3f8a0a6c27d17de 0x3b0c32986ad0c62 0x229c41b41778642 0x63e81e87e28317)) (q (w 0x25b20a3c1470fd9 0x21c448984290af6 0x9441f41a1959a 0x4c42541a5906a) (w 0x2c605882468377 0x71c13e89ab04ad 0x73609e8259021e 0x1f920ebc5d11905))) (q (q (w 0xcc08f41d99a7e 0x18944d9857f006e 0x1b0c0bc8e6713be 0x3a645df8bc10e22) (w 0x17d46598a35142a 0x136c337813d0b7a 0x1f840e680df01b2 0x9647ed8007028e)) (q (w 0x5c40eb4033827a 0x4f40dd8e671d06 0x8340f781a51742 0x3a4c5858f45029a) (w 0xcc174815101c6 0xce09e8147000e 0xf5c0a0851b126d 0x3dcc06f8d270d86)))) (q (q (q (w 0x39ac67385590e66 0x27ca0bcc66f0dba 0x1ccc09841cd8a46 0x154c24186710a12) (w 0x75c68580f883af 0x1bec3938251039a 0x3e639287230d8e 0x47c1cd86371c1d)) (q (w 0x33146258d271dae 0x36406f813d0b7a 0x15f411384b683af 0x3a7c6cb41ed9eea) (w 0x16f407a8a2d1a4e 0x45c7ba80d901be 0x1a420f7c13d03ae 0x17e407c8d0b05da))) (q (q (w 0x3dd40f68c5b03de 0x37c0eb814f022e 0xcc2de8293028e 0x102c2c340f9827a) (w 0x1343f441d78aae 0x5e402681ba83eb 0x80e3f4813d01c6 0x80a105c8bb1a49)) (q (w 0xcc003814701f2 0x3e40a680b081f3 0xce0a3803302f2 0x1f843f3818f0fc9) (w 0x2c60718033000e 0x1fba07cd03d0315 0x5363ef85ad045e 0x62e4118ff31025))))))))) (q (q (q (q (q (q (q (q (w 0x71c19280df035d 0x9f470880c31bee 0x3d4732418f8cde 0x16f47ab85f51d32) (w 0x3d609e841b0cde 0x1e44128ff312b9 0x1f9c02a818b035f 0x1fa40c7813d094e)) (q (w 0xf4413640f581ea 0x1d043bd832f0a4e 0x20407184011a4e 0x262c0d1819f0482) (w 0x384407b80c301be 0x3f4409408184fa 0x1f9c0a68823107e 0x4f43088f7d0376))) (q (q (w 0x20da061c0f50102 0x16b432c40e38316 0x6ba07ec8290662 0x1fa407180fd00aa) (w 0x204253813d0186 0x51c00380b101ea 0x16f444840818066 0x32bc3f040c3827a)) (q (w 0x3df406181bb0fce 0x145c62040c3827a 0x215a071c2e9126e 0x11e41b885d008e) (w 0x21c408b8f451d41 0x6c43b7855d1f22 0x24dc72b83ef0836 0x1f9c09e805505d2)))) (q (q (q (w 0x1540fa81ba81eb 0x30c07a8047027a 0x204019813d000e 0x40f43f24033828e) (w 0xce01980b0808f 0x1f82040c0130fdd 0x502023c007008e 0x11c7ed40b1917a)) (q (w 0x30e4ef81a0808f 0x145c0b885d10b45 0x3d662d8e671d06 0x15c5328e991c75) (w 0x3d406180970bfa 0x28542e5884d06fa 0x136c69f866f027a 0x15e13780df01b2))) (q (q (w 0x25e050810f0161 0x3ee404b80f91099 0xcc7ed8057038e 0x1f840238147000e) (w 0x3b9462f4047800e 0x25b46858299046e 0x145c0d58409126e 0x281462080f507be)) (q (w 0x285429e80e306fa 0x4f433784db0b96 0x71c1928f8880af 0x15e02b8e111f72) (w 0x1f8402b8f550279 0x1c0a38033008e 0x15c0bc87e680af 0x964023c147008e))))) (q (q (q (q (w 0x18d450a4057827a 0x32bc0dd4097938a 0x4f4023805700aa 0x21ca050c0070fc2) (w 0x7d2058c13d0026 0x30e02380b1000e 0x1b1408b857d112d 0x185434840e38536)) (q (w 0x5d408b81ef03da 0x70a07cc1cb01c6 0x25c2e580f915e6 0x4f40e580e302ea) (w 0xdf406c811d01ea 0x2c406187e70396 0xcc02b80470142 0x2bcc0e04047828e))) (q (q (w 0x37c06c8299023a 0x25c17285cb0396 0x30c09e87e7008e 0x51c01980570142) (w 0x2942003c0070fc2 0x1c8c5df8a650f56 0x1e00387be8067 0xc023c47d1331)) (q (w 0x21ea050c6b700af 0x2e2c52a40b18d6e 0x3202061cb931ae2 0x41409d40d982da) (w 0x1f7a06fc0070252 0x38e3ee8007025a 0xa6a07cc129000d 0x3f600381150602)))) (q (q (q (w 0xe207dc27d01f6 0xa6c00c8007022a 0x17c1e0401984fa 0x4dc4104039888a) (w 0xc6416f8362820b 0x1564438801902be 0x57c06f410f800e 0x8644d9821a81bf)) (q (w 0x9f40cf82131b12 0x45402c86e6822f 0x1f847208495000e 0x4f403887ed0fbe) (w 0x3ec0fd8fb2823b 0x170c75d8007022a 0x182c3f44137827a 0x1c7378c4302ae))) (q (q (w 0x1fbc0a0834704fa 0xe4408b8059026e 0x125400381150b86 0x1c43f687e1027a) (w 0x2da08bc11d027a 0x3e407688990632 0x1f9c003816d09be 0xf2c3f2811d022e)) (q (w 0x40c07c40b7800e 0x3a2081c007025e 0x40178f8d00ee 0x20c105402f8196) (w 0x2d4017808901fa 0x1c08a839100da 0xba424a87e100ef 0x20e3ef813d0cf2)))))) (q (q (q (q (q (w 0x1f74044c1610205 0x20c3f3800709be 0x4f403887ed016e 0x1f72041c0070796) (w 0x182c00340e9816e 0x33fa081c0830fde 0x154431b85f319ea 0xe444418a99145a)) (q (w 0xcec07687e1022f 0x369c1c38206823b 0x1e0c007811d14be 0x1c08382910676) (w 0x52c16f8104823b 0x26e41088d5f016a 0xe440ad84430526 0x40c08e883f10c6))) (q (q (w 0x4b43f380b7092a 0x2de003808301d2 0xa443c18041001d 0x237436d8271020e) (w 0x20c09e80e9016e 0x4f403887ed000e 0x1063f280070796 0x204441181c706dd)) (q (w 0x204a041c13d1aa2 0x3284174895100ee 0x10409e84950106 0x16602c804480ef) (w 0x1c08a88111046 0x21c41f780d28107 0xc841748e57126e 0x204a05bc083092a)))) (q (q (q (w 0x1dc04180b7017e 0x4f403887ed0082 0x1c54554872080ef 0xe442ff84ab1922) (w 0x43c4a8881314ca 0x1f82041c13d0ab2 0x38c003811500b2 0x10424a80830fce)) (q (w 0x1c43f68077068e 0x1bec0c14059827a 0x25047358e5d1892 0x71c713801916d6) (w 0x156433786ab1aa2 0x1c1e5805880ef 0x4f461c87e080b3 0x1c26f80888107))) (q (q (w 0x16402080830fce 0x1c43f680070796 0x212a020c7e5027a 0xb43f7405994e2) (w 0x2052041c13d0082 0x15647b980a100ee 0x20c337813d0082 0x20e7aa87e680ef)) (q (w 0x23c09e804100ee 0x22c2e040778082 0x74c1388089834e 0x2444318b731062) (w 0x16435b8f7d0fce 0xb4330884b1fde 0x1c03b813d0082 0x20940238422805b))))) (q (q (q (q (w 0x1f8a023c559027a 0x10402382e905e2 0x4f4041802d0cde 0x170c61b40478082) (w 0x104023808e80b3 0x24404481d2808f 0x1fa413880411066 0x1dc61c855909c6)) (q (w 0x11c016813d000e 0xb409e855900ae 0x15e020813d0106 0x156427180591efd) (w 0x15c3f686b70222 0x1dc0168047068e 0xb63f2813d0082 0x20fa020c13d004e))) (q (q (w 0x843ee40478796 0x1043ef8007022a 0x1a020c02d094e 0xf6020802d007a) (w 0xc8425385990fc5 0x9643ee803d005a 0x1f7c09e802d094e 0x1c26b80de807b)) (q (w 0x37c0034041805a 0x1242668057805a 0x1c016813d0082 0x134c3f34041807a) (w 0xb4003805700ef 0x1d8c01ec03d0082 0x3752020c02d000e 0x133407c88d30246)))) (q (q (q (w 0xf4085813d0092 0x1e0a024c02d000e 0xf4085865f0e2e 0x1f9a02bc02d000e) (w 0x38a2041c0410092 0xf40418057121e 0x104024802d000e 0x1c020804900ee)) (q (w 0x1f747c5802d805a 0x4f425382590fbe 0x133426b8028807b 0x9473d85768083) (w 0x42c2448c87027a 0xf40038a130cbe 0x12a420f83cc8093 0x9403e8bdf0746))) (q (q (w 0x1c085865f027a 0x3744173812480af 0xb44eb87a91436 0x1f6056850480ef) (w 0x21c093814b00ee 0x13e428880d7001e 0x321c2a8857716da 0x42c32f80251842)) (q (w 0xf402b813d000e 0x2bc16287e880ef 0x49c03e802d0f52 0x123c2488879001e) (w 0x1c085805700ee 0x12401487df007a 0x81201ec7e7027a 0x61a024c02d0466))))))) (q (q (q (q (q (q (w 0x104003403d807a 0x5ea01ec13d007a 0xc741a68ecd12aa 0x395c49b83ef1ffe) (w 0x106024866f1dce 0x96201ec03d0fcd 0x129c09480ed1c0a 0xf40b084d3027a)) (q (w 0x6040034049800e 0x200411283de80af 0x1de003816109a6 0x7840f184051759) (w 0x5fc7018f0f07be 0x50c03b8093001a 0x362a3801f0292 0x54c22e85450b29))) (q (q (w 0x42c0b084d30ace 0xf4024865f000e 0x3417487ec803f 0x197c2b3802d05be) (w 0x584269810b024e 0x203c3ad400d800e 0x125c02083bd1caa 0x395c49b851307de)) (q (w 0x1f843f187ed1dce 0x3402884a70af2 0x49c02b801f005a 0x1c0b084d30216) (w 0x1fa2020c03d0092 0x64481a8fad111e 0x9241a981c30632 0x1ea202bc13d005a)))) (q (q (q (w 0x151c3f0805702fa 0x197c00f800d0082 0x124085812700a2 0x1c01e816109a6) (w 0x4f2006c7df030e 0x36006802d0b8a 0x1c006815f18c5 0x160c23c8032803f)) (q (w 0x326c3528d7d0fda 0x165c52a81311cd6 0x2fc401b86f90c62 0x22140ee87250fc6) (w 0x704192817102e6 0x9f46b881991c2e 0x324661802d032a 0x35c40768a79001e))) (q (q (w 0x135c006815f0fba 0xce00383cb005a 0xf62fa80c30059 0x135c01987e90fba) (w 0x4f42538259000e 0x3409c87e7003e 0x135c01e401f800e 0x1f74003801f0fd2)) (q (w 0x7e09e84a704b2 0x1c00684d70fb5 0x4f401685c5003e 0x7c014813c803f) (w 0xfe43f38ca30067 0x10600680070fda 0x1441b58f070ccd 0x7340938a2712da))))) (q (q (q (q (w 0x16c6b8872501da 0x1c0af87e1019e 0x3ee4104801f001a 0x12624a813d005a) (w 0x1c02480d90fcd 0x1060208611001a 0x1c01981390fcd 0x13340204049801a)) (q (w 0x129c12c80070092 0xf43f44041827a 0xcc3f3403d8082 0x1c01e84cd09a6) (w 0x1f7409e84a704b2 0x284c64389148067 0x42c32f84cd0912 0x9400385790052))) (q (q (w 0x1f9c019801f027a 0x5b426981288053 0xcc085800d0052 0x7c3f0400d800e) (w 0x4f4016800d0b9e 0x4f44f887e4801b 0x32843ef401f801a 0x8441340298fca)) (q (w 0x860068007022a 0xa600f800d0051 0x45455783011ae1 0xb413e8b23000e) (w 0x7c01481b30fbe 0x1bcc0e64029892a 0x225c4ad8ee1006e 0x10a452d863b0502)))) (q (q (q (w 0x395c7b9831d0a36 0x34046a88559126e 0x1c08a8ce70cde 0x1f72019c2e9005a) (w 0x8412c40298052 0x8c3a44021827a 0x243c617812f001e 0x23440b884d50192)) (q (w 0x6d4174831f0636 0x1c3f384df005a 0xa400f80210fbe 0x45400840218fba) (w 0xb2407e4011800e 0x1f92011c27d1132 0x203c4754029801a 0x2e041558f75096e))) (q (q (w 0x44713871f0d86 0x8247dc8d010ab2 0x46016827d1646 0x2d1201eca41000d) (w 0x310c00d8f1f0072 0x9f417281411cde 0x30201cc02d0412 0x2cd42ab8c5b0a46)) (q (w 0x3ec01180191eea 0x4401682090072 0x396462b83d68023 0x70c03481551abe) (w 0x1b3435e820d0dfa 0x1fcc6d0895f02ea 0x1c08a80110326 0xf4016827d1646)))))) (q (q (q (q (q (w 0x4624a83470052 0xb400880951481 0x12540148007022a 0xb410480448023) (w 0x2a5200cc029007a 0x137c0b687ef12de 0x443f387e9000e 0x8e00f80210032)) (q (w 0xb41268541043d 0x29043f7800709be 0x1f9c0118019000e 0x1f7400f80210022) (w 0x1bfc14987208023 0x28744c7852302aa 0x660ad8007022a 0xa2006c00d011d))) (q (q (w 0x4609e80111fb2 0x2a010ce7b1259 0xbc726400b8a82 0x39c05e823f1e3e) (w 0x44153839100da 0x1c08a82e90006 0xf409e802d0052 0x1fda011c7e7003e)) (q (w 0x3c7c2be836b0dde 0x110c0538b5301ea 0xcc0018115007a 0x25c1258011054e) (w 0x1c3f380231602 0xba4016813d0052 0x2f43d94023803e 0xc641a982490466)))) (q (q (q (w 0xb5c01f81e70586 0x2c32186511dfe 0x24b424f8929001e 0x15048108e7b070e) (w 0xd1c008816118f2 0x4f40148071005a 0x8c26f801f05d2 0xf7a017c0070796)) (q (w 0xce4b78dd30ad2 0x190c328852b1dfd 0x408424f8929001e 0x1c63c84df070e) (w 0x8c00880398a82 0x7c0178d790632 0xe441df4023805a 0xa4016844500d2))) (q (q (w 0xbc4ba87b0805f 0x1fa400388cf0022 0xbe3f38023007a 0x1c0ae89750fbd) (w 0x8c008802f0fd2 0xf412687a8805f 0x3b408b4041805a 0x1fbc3ef833100e6)) (q (w 0x7c6a780190aa2 0xbc02080ad007a 0x1f9c0118011054e 0x168200cc0070052) (w 0x4400388070006 0x4f401480230032 0x20c45c2858c803f 0x8418c8ae108ae))))) (q (q (q (q (w 0x31e40b084df0072 0x1c403882f0a82 0x1c401180190022 0x1ec2017c13d0052) (w 0xbc005882b206a 0x31e4403801f0042 0x137c09e8011005a 0x1f8c01180070032)) (q (w 0xe09e80290006 0x1c005c5cf1481 0x1e001802d027a 0x1c3f1400d801a) (w 0x39466488d88023 0x442908a2b0416 0xc2e585cf0052 0x4f40038013005a))) (q (q (w 0x3d540144003801a 0x4f400380030fce 0xc840cc89808007 0xf2455c8184800f) (w 0x23cc24484cd136a 0x42c0fb400d8006 0x8fc08986be8023 0x34407f90570dd6)) (q (w 0x24fc15983950506 0x269c0cc8e3f0c02 0x1e5200cc3210b9e 0xc7c4028d851eea) (w 0x36342e183911c62 0x17d444a401f81ee 0x6c08c402381ee 0x1ac1d98391023e)))) (q (q (q (w 0xa64f4800e8037 0x278c0e781d5007e 0x24e2016c9b504e2 0x17d4190889501da) (w 0xc67c87ec805f 0xf605187de8073 0x2e4a01fc0030829 0x2ef2020c30b1e5a)) (q (w 0x334a022c00305fe 0x27a41ef800f0a16 0x23b4024c8f31572 0x12202bc00d099a) (w 0x3426688ed0056 0x3600189b50f7e 0xac00189b500ad 0x3600687e48057))) (q (q (w 0x6f2024c0030471 0xe41e580491942 0x15c65087c680af 0x1f9a006c00d0072) (w 0x512006c00d0442 0x3600680578006 0xc8443885511771 0x1f9401c84cd0fd6)) (q (w 0x38ca02dc7df001a 0x16c3ef87eb0016 0x2e02b87bf001a 0x1fa2006c0030059) (w 0x17c4a9402d8092 0x1a643b480b5077e 0x56c22183910526 0x125446e8a41005a)))))))) (q (q (q (q (q (w 0x1f9c16f87e50796 0xe4024802b13da 0x1fac00189b5054a 0x390c15d8e68805b) (w 0x35bc0b58e1b002a 0x56001824b0332 0x1e643908ffd0169 0x2d2c18f86030f26)) (q (w 0xe4454d85570aa6 0x9642e78199079e 0x1a2202bc6110072 0x1c8429180b5047a) (w 0x26cc31886030f26 0x155c2a98b4b163a 0x6641e783911536 0x184402b80030b9e))) (q (q (w 0x6e202bc03904b2 0x1d7c3ad8063000a 0x2ba202dcde915e2 0x155c814838d0a2e) (w 0x174c02d8ecb12a6 0x110c0ad85cd1e7a 0x15c24a87e90496 0xb412c8a410b9e)) (q (w 0x23202bc0390016 0x15e02b805b8006 0x26ec79480330fdd 0x32541ef845709be) (w 0xf62019ca3b09be 0x21f401988310ade 0x28ec26f8c9507be 0x347a019c0030b9e)))) (q (q (q (w 0x1fa412687a91b9a 0x32541ef87ef0ade 0xcc2e78a3b09be 0x96402b87e71482) (w 0x1efc3f5800b005a 0xa540ac83168017 0xc8471e815112d6 0x34fc41c402d8cde)) (q (w 0x15e0268033909e 0x20dc70380ef1fbd 0x1744703405f8cde 0xc94193805f1906) (w 0xe465985f5150e 0x16f402b8003136a 0x1f7a02bc25900ae 0xb60058039005a))) (q (q (w 0x73c0cd81a90051 0xa9c016827113c6 0x39ac3f48003136a 0xa63f380390cde) (w 0x25ac5c6809b1c79 0xb6337832102a2 0x3272014c02904b1 0x2d0c0018b7d1cda)) (q (w 0x17d40cb8321064a 0x1724221902d1966 0x1f9c01c84950cde 0x17e005802900ae) (w 0x145c28d809f16dd 0x544576898f1abe 0xc5e840638b92 0x285c204802080d3))))) (q (q (q (q (w 0x145c28d84f5094a 0x2bb4031898f1abe 0x9dc034827502a2 0x15c1d6802900be) (w 0xe400589b5022a 0x26cc08d40218006 0x36142cd8883100a 0x3dc7ba82d10722)) (q (w 0x7e116801f075a 0x73c0c88beb0561 0xc07b89b504e2 0x840fa801f0fd2) (w 0x2414078401f8016 0x7c42b8079106e 0x7e010800b045a 0x33143ad8ffd1115))) (q (q (w 0x388c58d8485096a 0x1b54025811f12d2 0xc07b8f7502a2 0xa403487de8053) (w 0x8401c89b5092a 0x1f9c001801f0016 0x866588834803f 0xa600f8cb10fc9)) (q (w 0xc84761835113ed 0x20e202bc0f70cde 0x3c202fc04d195e 0x17c1ae80638b86) (w 0x7c00580290af2 0x96472d80388053 0x32c4034882680bf 0x1b600189b500be)))) (q (q (w 0x32bc02b80630fc1 0x15e2bc806d0072 0x7e2031c0691045 0x120c2fb80a51b86) (w 0x2a644028cfb1a2a 0x17241c888830b36 0x3dc02b8063092a 0x15e40148caf00da)) (w 0x26d40058039003e 0xfc7eb0006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,1819489987813892140),(3,65289926931165348033388585),(4,100609676443681),(5,136353736482840),(6,132505446916136),(8,9372053993162567524404),(9,17114497145),(10,2535600816102142019664982875406377),(11,3320792278522472734729),(12,314473343157698711545572565016),(13,31435281421791687629602841),(15,136353736482856),(16,1013427027569197128),(17,4685981949313237311513),(18,17114521721),(19,14429438073),(21,118211795427368),(22,314474553042857104398700838937),(23,65289926931160952604205111),(24,20937876534428526660670805463234060313),(25,1080981016074174536),(26,12953108532),(28,1745020),(29,1967616586453945731687391428812817),(30,16980385856),(31,1499176),(32,314470925711901357209217605636),(33,110512730841128),(34,16980517051),(35,1144031413609152584),(36,16174489640),(37,563012082338471968),(38,16174981192),(39,11006746723),(41,31434764782341689696321561),(42,123703179010133),(44,6752080354657335697481),(45,1253440),(47,7858857973083359682615),(48,34155991763769904284770309),(50,31434100686038189755015191),(51,3914970567321262461349009656774719),(55,309514329482587034013875380249),(58,1013416029232005144),(60,16174981321),(61,84121834545192),(63,110510113611816),(64,14228111481),(66,84121834528808),(76,572019281593229344),(78,36572699515703863688822809),(81,16980385985),(84,1139543212849635529),(85,2535600816101699329332411036409881),(88,684615321202122776),(90,37782769222615993248432188),(92,2662693),(93,6752071343057886617641),(98,963870384137904182),(99,9298167925025503092800),(102,9298167936027263213632),(106,1139528365683712054),(110,9298239993615932465245),(119,572024230469443663),(134,9372081013107238641757),(144,257513593392104541819395899417),(154,1080933187922559062),(159,563003285842657312),(173,4612194978517702336585),(178,55312968442330208312623145),(180,37783064370525570110726185),(181,62127776063529),(183,4685981954811332263977),(187,2576138397907649401757726295834668),(196,11611185204),(198,11074052148),(202,572014330435149832),(206,158475065629483205501621837831),(208,314474553079782135336167489580),(210,900789202827526216),(212,96218475716648),(214,1139547609486663704),(219,900767757921230873),(221,116556689252436),(223,959366781020323864),(226,17174629176483862739471568387110743772682787323945),(228,1080947481573662744),(230,1837537373954220110),(232,91270472073256),(234,96768030212136),(235,468427693399597088),(236,14295834710),(237,2039832),(239,391859901724811289),(249,76773504597268781186072601),(250,14295105608),(252,68727664771117),(255,130303738839080),(256,16979255381),(267,136902620020760),(270,16711876734),(272,15101239320),(276,136904298799230),(277,572010484829167648),(282,2398355982997856133142),(285,1769592),(290,869299194304798760),(295,90167268843572),(300,8456708182),(301,132503030849576),(302,31435650361178962618818585),(304,819724409534857270),(306,1013426472713093184),(313,15101075580),(322,3691298835),(324,12282388532),(325,12550823988),(326,12013690932),(329,508963939007782991),(331,1139531664957341729),(334,103366039732276),(335,12617924660),(336,11946721332),(338,12617809972),(362,129754989887540),(376,563017030140862524),(380,136902150586440),(382,12685107252),(386,12953559092),(389,572019278774345750),(391,98415284355124),(393,16980090932),(410,14362312789),(412,968380035038740532),(418,504453191883726920),(429,15100813376),(447,8855337975369738035254),(469,792724803009544232),(482,76171514195253017483747380),(483,1013428127148482695),(489,309518863101984545312187187204),(490,68725852823612),(491,224306412503116),(500,68727664648261),(507,140204713058519),(511,1139543211104600252),(522,12281348136),(524,968384434159108228),(529,7896161332229927927872),(530,1144046810798473288),(573,4169459613796336648237),(606,999917878962077846),(620,16711868569),(632,9187487472685860585624),(633,15089819488501457166344),(641,563017029805154349),(646,21103948817592915165494936686861557784),(647,572019281593229374),(654,38388006891179600975142974),(669,5608247083309310836769),(671,15101255800),(698,139100905013300),(720,864775246732394560),(726,12953329760),(733,15089819498398605377561),(742,4612194969170645196841),(759,7896161326732369788982),(843,1139548160517480500),(844,508954592017981508),(859,8322211925),(863,216055242866692),(865,218254266122244),(867,213858904293420),(873,16980295801),(875,29319845718424221232062489),(881,3252501),(886,3252503),(888,3320765255823988736044),(910,132503634845736),(911,217707194990636),(913,222105241501740),(940,139104395731121),(956,8892344071655152361618),(971,2535603291679103700820683603165228),(973,1148518522240204950),(978,824242854582960260),(992,69827377504303),(993,9150598488138068787264),(1018,76471974546469242857127960),(1031,69827377619015),(1066,1144053407936053374),(1078,1080963974248079414),(1086,12953264180),(1092,69827176570942),(1096,4686036006805034426433),(1101,139650661326940),(1103,1139543210366345404),(1104,1139547611097366728),(1105,977347095474798616),(1106,16711753814),(1112,106113677393944),(1113,138544975421525),(1116,977365238222078024),(1134,131954818097257),(1135,136905774579798),(1136,139104395952316),(1147,1148557009375469783),(1157,2089209),(1161,69825498669118),(1169,118207768879236),(1172,100615582834820),(1177,508942496181854240),(1179,69827377725500),(1182,571992890495336480),(1183,571992890495352870),(1185,9298113876332685008950),(1186,4685909891719199383577),(1187,4685909891719199383593),(1189,900803498021822473),(1191,2576175530365655480172649411510297),(1196,12282265652),(1200,16980091054),(1204,17593863946245),(1205,563017027993190445),(1206,69827377856604),(1209,572019282062852134),(1212,16979886132),(1219,4169401049959085973529),(1220,4685909891718528049174),(1226,4686036006802416959543),(1234,562985690569449504),(1235,572017630178107433),(1238,4132561614353581309996),(1242,11073388584),(1247,12685000756),(1249,738659064540209212),(1257,72846488431829686724542526),(1258,84122707042440),(1259,571992889958408224),(1260,553996086185402441),(1261,12616892456),(1265,14295277620),(1268,11007057972),(1270,15101239449),(1271,13154680884),(1276,391853303446970393),(1277,16711868629),(1280,4686017978109585072153),(1285,1139542655241158743),(1287,292764215503224854),(1288,1135039063399170237),(1291,4649007398023202455628),(1296,11946467380),(1303,1148524018590162996),(1304,16711950551),(1305,139100100599860),(1311,12617965620),(1314,118209782145156),(1321,999917878962077875),(1322,495453138313469993),(1324,819745301262811176),(1329,1139528367697477686),(1330,69827377872990),(1333,9076662876009137332276),(1337,572019279445549097),(1342,136354542051413),(1346,1139543209829236788),(1347,69827377897566),(1350,15235055668),(1353,869296994543566888),(1358,14905261975772955222054),(1365,4132561616001506328620),(1369,544997683157966889),(1371,4685981949313774182441),(1372,16577232948),(1376,8855337958878606925848),(1379,6862981519123384008744),(1382,69827377872958),(1383,16711950537),(1386,1080973869852729385),(1389,212949263467218826628199448582),(1390,2039991),(1393,224855832338438),(1405,1837530776884428881),(1408,508942496047636512),(1411,279253416822448153),(1414,34088551653395),(1415,53332421550148),(1416,572010485097603104),(1420,4575067281746565644332),(1424,69822679752751),(1429,12953329680),(1443,2576143337577404545406726624821264),(1445,468412848314703913),(1447,468412847844827158),(1449,68725651284027),(1454,83568722632727),(1461,69825297080375),(1467,572024229395554336),(1468,572025876515348512),(1471,247720521641435143),(1472,57177356419077),(1477,972895723387936791),(1478,572024229395554366),(1479,69826370846779),(1481,572019281391706153),(1483,2576175538527343797788370534998086),(1489,4686036006805034369101),(1496,12953509940),(1497,328793012119568409),(1503,1824027674583752780),(1504,1783495277937418316),(1506,563003286044188704),(1516,468404601037856804),(1523,11678285876),(1544,495453138514796551),(1545,4685909891718528180249),(1548,38386973868998526354579500),(1551,140204444491929),(1553,69826370822199),(1555,69826572435518),(1575,16711868617),(1579,563003285842878496),(1580,563000535318634528),(1607,572025878461554743),(1613,139104396001444),(1616,4686035998007800373303),(1623,15101239497),(1624,15101255893),(1625,69827377897534),(1628,222656809082886),(1643,139104395993140),(1644,140204713058356),(1653,391851654179528729),(1669,37783101318059662709833774),(1672,38386715538020300621275180),(1681,4685909891720541560857),(1687,119860794851527),(1692,4612122914325856264217),(1695,14430150857),(1699,140195182403647),(1708,423386197419933721),(1709,37783101264013718066831385),(1719,508942495712092196),(1726,1837521980522930254),(1731,33539064520742),(1744,47832447107091),(1745,563017029335531597),(1750,14942425702990713929806),(1759,307043285955930541509908742220),(1779,14905261978522136944672),(1785,495453137306722326),(1789,1139543211977023664),(1795,4686036006805437251688),(1802,572010484829167689),(1805,544965794703155208),(1817,4685941416916590977065),(1822,436884902143983641),(1823,4685941407570742140969),(1828,34088551784470),(1835,69827377856572),(1837,572025879736623159),(1845,69827176439887),(1851,3837283095438514528281),(1855,12550701108),(1858,563003285440143392),(1860,2576175538829759688598221079699511),(1866,123315045791160495952724012),(1868,4612235519711716900941),(1872,1819524072808636460),(1873,572019282062917694),(1875,38388006873149258003284014),(1877,67627347935270),(1878,2287643987311497232388),(1879,47832447131667),(1885,57180443566087),(1888,140204444410057),(1891,319784162456428548),(1893,468412297619251205),(1897,391835709717291015),(1898,4685756755037546512428),(1908,508960090381033489),(1912,309514329667076999896604573728),(1914,88255421988844984502124548),(1935,57177826205701),(1945,2576175541549215593437579004493896),(1950,4169450606598088564777),(1951,1639378441399410732),(1953,139104395755684),(1957,2039934),(1958,1085473625820594321),(1965,27808430148951558582378502),(1974,38388006895683750760710169),(1975,139101174472756),(1981,66526292647977),(1982,66528037494869),(1996,12282011700),(1998,16979746868),(1999,16711950549),(2001,131404123218092),(2002,562985691509088288),(2016,139100167708724),(2017,1107991073731559476),(2018,1139528367697231896),(2019,16980295892),(2023,131954817966121),(2035,31435170597194464908951558),(2037,571990141984759834),(2039,9371959417022582866041),(2040,123709421158521),(2046,1842040971433844782),(2053,1139528367697559616),(2054,14631419981),(2056,15089819488502061203481),(2058,1121506265894813760),(2089,16980000820),(2091,21103948817592915276193415527628349464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613440 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2b6a014c00313d1 0x38fc4eb8b79101e 0x269402985c5034a 0x14e00185c516fe) (w 0x14a02bc03900f2 0xe402b884f1a7e 0x1a34555868a80a7 0xd3c15686350506)) (q (w 0x386c0f48233069a 0x1f8403581991766 0x215a02bc03900f2 0x54402b884f1962) (w 0x8441b405380a6 0x7c02f80528043 0x3abc36140538016 0x25a476989a50e3e))) (q (q (w 0xe407b8a0f1f4a 0x1fa4011803080af 0x15c0a88039009a 0x7c005805313f2) (w 0xc61f389ac8047 0x2d1a029c0030139 0x2ecc70d819503d2 0x15e03585cf0332)) (q (w 0xfa477a80b906e9 0x15c0598e77003a 0x173c0cc8bb31c36 0x14c001866f00d6) (w 0x96424a803903ea 0x1f9469f87e0803b 0x2ecc030804080a7 0x13c2da40418b96)))) (q (q (q (w 0x2ecc2fa81711c0e 0xe400e85cb0332 0x2c00f802300a6 0x280400f401d84b2) (w 0x3562011c00b003a 0x6647248df31a8e 0x3dc3f484250b8a 0x7400f802313f2)) (q (w 0xc7f3400b8016 0x172c0cc8ebb1b42 0x7c005801d092a 0xac3e2400b8fd6) (w 0x10540df401d807e 0x2d400b401f8006 0x56c1c883bf0d32 0x206c1bf84430526))) (q (q (w 0xa943f382df0092 0xe424a89ed12b2 0x1efc00183ad136a 0x5e00e87e5003e) (w 0x1efc001865f0021 0x2c3f280250fba 0x7600587dc8023 0x11c7508dad1de1)) (q (w 0x26940eb813f06aa 0x624004879b05be 0x3e644948a3f0b8a 0x125443e89590b42) (w 0x1efc00180390512 0x29ac3d24017802e 0x1643f7865d0f36 0x21f44ac8f990312))))) (q (q (q (q (w 0x5c3df80030512 0x44005801d0fce 0x12c60c40118442 0x14ec6598a870176) (w 0x32bc69f884d104e 0x5e0018bb10072 0x2ec7508e99177d 0x208c65985f5150e)) (q (w 0xe433780170042 0x69200bc0031762 0x134019801703b2 0x40200bc03f022a) (w 0x1b8c37680eb0002 0x2de408f871f0196 0x1ac00489a513ae 0xe424a87df0006))) (q (q (w 0xc00b803f1762 0x44005801d04b2 0x13405587e88003 0x7401f80010072) (w 0x395a00bc0030022 0x1fa200fc9371556 0x32bc42b40219122 0xb7c0e240239072)) (q (w 0x8c1258b0102ca 0x269400b804d0042 0x7401f82890012 0xc01c80010016) (w 0xc00e8bb10fbe 0xc004801a8017 0xc5d887de802f 0x40058495002e)))) (q (q (q (w 0x1714008801d007e 0x63f5801d007e 0x27ec000400b83b6 0x28442cf40118fca) (w 0x1a144f78a8d0706 0x2b1a00bc0030072 0xc4df82fd04b6 0x26d4014800f054a)) (q (w 0xa9400b800313c6 0x200dc003136a 0x3dc724401d8cd6 0x13744a387e68043) (w 0x6c0088001003a 0x8e10e8000803b 0x8a012c391169d 0x2d74012401d803a))) (q (q (w 0x7427288a30b8e 0x40088661092a 0x1e40db40238036 0x96008801b0046) (w 0xae0e68ffd06b1 0x1a442c48ffd15f5 0x315c18f8d0b0056 0x5441cb8fa51266)) (q (w 0x20e441b8ceb0496 0x27e400e84dd09c2 0x8c00d80010072 0x6e3ee80250022) (w 0x3448589891061 0x4400580f70036 0x27e480a400d8002 0x43088079001a)))))) (q (q (q (q (q (w 0x36008800b0036 0x344da80170549 0x13841e240178006 0xc00080390d0a) (w 0x4400589f90fc2 0x1f9a005c017001a 0x1f7400580011f3e 0xb52000c00115ba)) (q (w 0x2e2ee83130006 0x270c006c24f12d9 0x3c0428a588023 0x22244ec8dbe802f) (w 0x6e221850f0bea 0xc4da89790fd9 0x460018010803b 0x1ec0e881a917cd))) (q (q (w 0xc4da89e9002e 0x250c4ca80dc8047 0x1efa012c685126e 0x4412c40238046) (w 0xce2e28bd88057 0xe642580191065 0x19bc3e0850320ad 0xe4290825916a6)) (q (w 0x3ab201cc0010fda 0x4c3f540479d8e 0xac0b880328097 0x18443f6852102d2) (w 0x1302015c0010fc6 0xe0400784190212 0x326c7a186410c9a 0x13600184d713d2)))) (q (q (q (w 0x70449180510255 0x63426b85c50332 0xc015804d02e2 0x4c01c402b8fba) (w 0x25e2015c0010056 0x27543de40398006 0x9ec007893f0212 0x14400190531f3a)) (q (w 0x66401981c10492 0x5c40c685c50026 0xc000802b0072 0x1f9401187eb0fba) (w 0x135c003402b8f7e 0x1f9401187bf04b2 0x3c7c0238b968067 0x68442281691072))) (q (q (w 0x323c012896b05c6 0x2b543f683210cde 0x52012c0030002 0x6942218f3d0b9a) (w 0x4c3f6802510c6 0x1f8a00ac00115aa 0x6c3f440258002 0x1a1419089130fc2)) (q (w 0xcc00a802515aa 0x1f7412c80230056 0x3417840158fd6 0x441280cd001b) (w 0x6e001866f0af2 0x18d475586a10559 0x5600a805a8047 0x1efa015c1a903a1))))) (q (q (q (q (w 0xa1435f4015802a 0xdc1ce87551702 0x2e4c1858a550ab6 0xce2e585f50332) (w 0xde3e9887d1059 0x3cca01cc5c51c65 0x11f433785cf068a 0x31406a85ef1286)) (q (w 0x129c0008039102a 0x3dec42540398c22 0x400980490072 0x21b42f74039802a) (w 0x129c000801d1942 0x212c7be8862808f 0x11e0008013008e 0x1fb450585cb1c65))) (q (q (w 0x2acc40d40499942 0x2acc431404d902a 0x11c02680491096 0x400980150072) (w 0x1f5c65080b08073 0x400980390f8a 0x7fc16a4039802a 0xc4da81d503fa)) (q (w 0xe601c87ea808f 0x129c80589b50035 0x209435b80131062 0x1714001800110fa) (w 0x4253887d0846 0xe400a87bf0006 0x560018039006e 0x1442c484f31af9)))) (q (q (q (w 0x64431683ab0862 0x308c6c38b770be6 0x7ac0168b190596 0x24f41aa82311642) (w 0x9430881510642 0x26d4005401b8006 0x16ec1e9400b8006 0x3a5450b80e1161e)) (q (w 0x2f147428c59081a 0x2c433810d1a72 0x400980250036 0x250a00dc61102a2) (w 0x207a016c0010016 0x98401680110016 0x54000801b102a 0x212a00dc003136a))) (q (q (w 0x432016c013128a 0xb410086d71a46 0x7cc40a402d8026 0x2a72016c013005a) (w 0xde0a8893d0332 0x945bf8cb904b2 0x4016801b02a2 0x94a00dc7dd002a)) (q (w 0x1cbc279805d0bea 0x2f045df8d7d0d86 0xb2c5b58c2316ee 0x7ac290851f1632) (w 0x1cbc12940398006 0xec5718cb915f6 0x7ac07980390b12 0x8d41aa8b0d1642))))))) (q (q (q (q (q (q (w 0x544190893d1622 0x35ba01cc02504b2 0x92c71e800503e2 0x32e46f3803710c6) (w 0x4c012803916fe 0x6c3ee81510002 0x160008015005a 0x16142c485550061)) (q (w 0x2c3f6401b96ee 0xb601285210017 0x2c001866f0019 0xc01289b5005a) (w 0x22cc2ba88e08017 0xc00280250a2e 0x368c31d8b06801b 0x6c4898b8d135a))) (q (q (w 0xbc40fc896d1daa 0x9430887ed0cde 0x6e001800d002a 0xf5a016c0050fbd) (w 0x18ac5718609201a 0x16245bf8b770862 0x34bc25d40319622 0x3f1c3d4855108ce)) (q (w 0xd9418c86ab13a6 0x18fc7b7814b029e 0x1a5c33e866d0c92 0x19b433e80310006) (w 0x11434b84f703ca 0x3dbc3ac8189113e 0x6c2ee802d150a 0x4542bc800b001a)))) (q (q (q (w 0xc0008015004a 0x3600189da8017 0x2c00dc0010101 0x3b54659400b8fba) (w 0x20ac49b896d0baa 0x15e441880c7105e 0xb600180010026 0xb400183050019)) (q (w 0xb6002800b004a 0x1b0c30a8ecb1eb5 0x2f045868acd033a 0x7e42e98f6d1daa) (w 0x24dc4b685cb01de 0xc3f687e90cde 0x2c012802d1166 0x4c3f78015000a))) (q (q (w 0x15d4152402d8002 0x35f2018c003136a 0x9740194037a022 0xc43f485cb0402) (w 0x140058025005a 0x8040194039802a 0x14012802d0062 0xc43f480390082)) (q (w 0x54002800b005a 0x1600080130fde 0xa2c0ea80471525 0xc1401a829d00fe) (w 0x1f72005c003136a 0xbac4a74005800a 0x1faa00ac151126e 0x6b43354005800a))))) (q (q (q (q (w 0xc4c1ff402d8fda 0x1fb43f480030002 0xa7a016c005005a 0x191429080031136) (w 0x94276890b0cd2 0xb63df8005005a 0x242c3f78e15042d 0x13643f2802d004a)) (q (w 0x2152016c7bf000a 0x313c66c87e5128a 0xbe400088251092 0x2292018c003075a) (w 0x298a018c0310d6e 0x4018881f189e 0x39fa018c02d000a 0x22843f640338006))) (q (q (w 0xc600280310002 0xa840218ac7061d 0xc4da80330e3a 0x1fbc2908014806b) (w 0x1f9200ac025006a 0xd403780151d82 0xeb417c87df004a 0xb400280310fba)) (q (w 0x199432b84f0802b 0x42bc8005022a 0x563f4802d002a 0x12016c0030549) (w 0x58c517403183b6 0x2ae433240358006 0x1401cc003136a 0xcd403787e48077)))) (q (q (q (w 0xc4627803b004a 0x356c3f04041800a 0x1040188015003a 0x4844994043804a) (w 0x3f3c3f0824b02a2 0x10400a86110086 0x1f7a020c7dd0062 0x36001800d060a)) (q (w 0x229201bc099006d 0x1bc2021cf4b1826 0x146428f8d11171e 0xbd40998fea808f) (w 0x1b0c39d87230dee 0x155407080db1972 0xe5412180470b06 0x261c0b5816f071e))) (q (q (w 0xc2fa88230886 0xc1414b80368093 0x11a01bc0030a2e 0x5ac0b7838f0486) (w 0xdc41e8443130e 0x8c41b440378bea 0x3ba459587e102de 0x10c0248305006e)) (q (w 0x3a2201bc003004a 0x2a1c5d1861d0aaa 0x19bc2fa84431cd6 0xdc33786a90fc2) (w 0x18440218fcf0bea 0x3843888ef4806f 0x6644c383951972 0x1992023c00300d6)))))) (q (q (q (q (q (w 0x12629086b711be 0x20fc01a8ee90f65 0x943ef8049008e 0xdc30880431f9e) (w 0xc400a80050076 0xa32002c7dd0082 0xc14440158006 0xd60018a328063)) (q (w 0x335a01bc0031441 0xc55c403b8006 0x10e00187f48083 0x3f0a023c0031da9) (w 0xc7e040498006 0x13e0018ea6809b 0x26d2028c0030609 0xc43e40538006))) (q (q (w 0x26001800880af 0x19202cc0030671 0xf1c00b40038006 0xaa02ec0530052) (w 0xb400b896100f6 0x2162015c0530052 0x1340f2405f800e 0x1de40228223002a)) (q (w 0x135c02f8dfb0152 0x6441b401589b2 0x1c3f5404d90b2 0x136400a804d09a6) (w 0x1401286b70fca 0x15c3ef801d0fda 0x133c00c87c8802b 0x28c43e387d3000e)))) (q (q (q (w 0x543e78fc500ea 0x1adc3f680050002 0x217a00ac01d004a 0x134c41580071462) (w 0x215c3e8884f0146 0x1fb4002801d002a 0x219200ac0250d6e 0x1f9426c83f704b2)) (q (w 0x23dc3eb40198d6e 0x400c87cf1f8a 0x5401287ed000a 0x218c60f885e8033) (w 0x6442b81350fa2 0x9400286b7002a 0x754019871c802b 0x14c014801700f6))) (q (q (w 0x143f340178f7e 0x134c00380268033 0x1e26c87eb00b6 0x180449f896b0a19) (w 0x1f0c3378321134e 0x198400980551fde 0x13ac3f5401d8332 0x402b801d0476)) (q (w 0x5400b8019000e 0xa0c3cb4007804a 0x1f04407896b0c76 0x66471f8321127e) (w 0x70a00ac5c50cde 0x3d341b2894b0462 0x1efa00bc16700a2 0x7a003c7e9000e))))) (q (q (q (q (w 0xaca00ec325008e 0xec3f6401f8006 0x4201dc0190067 0x1400087e30a3a) (w 0x14c01d804d8642 0x9c3f5403b894e 0xee00c8a310076 0x2a46fd80351f45)) (q (w 0x543f14035808a 0x6401d80330002 0x1fac01380190a7e 0x7a00ac0191462) (w 0xc84013c1990b8a 0x1f8c02a804d00a6 0x4c7f786d30fda 0x5400380190002))) (q (q (w 0xce56787ea8027 0x20ea01dc0410cc9 0xe4423885103be 0x4c019c0010066) (w 0x1060038019002a 0x5419080210fc9 0x1faa010c041000e 0x27e441d40418452)) (q (w 0x6dc3f2404590a2 0x4c01080330082 0x4e00c8007002a 0x2e2c5a5400d801a) (w 0x66401186ab0566 0x8601e87ec802b 0x8e1398035105d 0x13c28b85ad0b29)))) (q (q (q (w 0xc9c3ef84cf08d2 0x96426785c5002a 0x4c00c80050046 0x6200ac00d094e) (w 0xce00980238042 0x6540f4801d003d 0x17140358bb31c36 0xc6400b401d8332)) (q (w 0x171400e8823004e 0x5400980190332 0xcc003800d022a 0x28c43f584a704b2) (w 0x47f8400d8032 0x5e01c87ea802b 0x541d682f90fd5 0xbe44fc87e4803b))) (q (q (w 0x1f7c00b801d008a 0x64009800d002a 0x1e3ee87e9000e 0xe0cc80030615) (w 0x184402e88dd005d 0x211c003801909a6 0x1f2c132800109b2 0xba006c0190002)) (q (w 0x10c02e84cf0392 0x6405180070c22 0x208c45c802e8027 0x126200bc4a70f92) (w 0xdb43c3861d1e7e 0x67c37886c7087a 0x25cc3198675071e 0xc8423d88891d46)))))))) (q (q (q (q (q (w 0x8400ec5f51846 0x237400c80a3002e 0x1c30887ed0026 0x3a006c005001a) (w 0x12f45298109006e 0x154431885b30716 0x3e2fa8c270d52 0x34518802b0fa5)) (q (w 0x1efa006c0190fda 0xb2009c01900ba 0x14c003899505be 0x19a00bc0570fbe) (w 0x184402882451582 0x1f1c65988b10632 0x5c2fa8e5b14ca 0x34308800511ba))) (q (q (w 0x3a006c013000e 0x20b441d83210b7e 0x15c26984d90052 0x4c00687d300a6) (w 0x3600c8a31000e 0x8426785bd005d 0x163a007c0070032 0x2094008851706b6)) (q (w 0x29942a8800b0002 0x6426780070bea 0x129c029800f009a 0x3e29f80188017) (w 0x740bb400b8016 0x25cc23d87e3033e 0x17d400083211cb6 0x23740118011800e)))) (q (q (q (w 0x129c00580070c22 0x1dc41ea85268027 0x17543638047009e 0x299461180051c0e) (w 0xc9c2fa866f1d32 0x32e2002c0071966 0x17543f087231822 0xc9c2fa8c231c0e)) (q (w 0x4400980051966 0x1c30888dd094e 0x16007800d0016 0x2e0028a73000d) (w 0x16c3df85cb0005 0x1fac00380050016 0x62001c0191462 0x163f58003002a))) (q (q (w 0x12005c0530076 0x163f08019159e 0x140058ab70fc9 0x211a001c0070006) (w 0xc00d40058376 0x1f740018f4b0fd6 0x122003c03f0007 0x197c0188037148a)) (q (w 0x2192005c3470006 0x400280071ef6 0x2e00587e4800b 0x241158a7d0fcd) (w 0x12c00240098006 0x2c00080250012 0x63ef800315ba 0x1f94000803700b1))))) (q (w 0x92000c0030062 0x43f580071ef6 0x315ba 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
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
  have u74 := (R u10 Z459 10)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2613440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4033,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R u51 Z2824 51)⟩,⟨Z178,(R u57 Z1245 57),(R u57 Z2074 57),(R u121 Z3143 121)⟩,⟨(R Z538 u15 15),(R u78 Z1536 78),(R u37 Z2285 37),Z3471⟩,⟨Z923,(R u114 Z1754 114),Z2450,Z3755⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4064,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1158 85),(R u101 Z1987 101),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u78 Z293 78),(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R Z2167 u74 74) u122 122),Z3226⟩,⟨Z600,Z1560,Z2341,Z3522⟩,⟨(R u51 Z955 51),Z1798,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3870⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1194,Z2026,(R u121 Z2936 121)⟩,⟨Z402,(R Z1392 u92 92),Z2220,Z3320⟩,⟨(R u78 (R Z719 u74 74) 78),Z1597,(R u78 Z2368 78),Z3608⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),(R u51 Z2654 51),Z3922⟩⟩,⟨⟨⟨Z156,Z4163,Z156,Z156⟩,Z1218,Z2050,Z3052⟩,⟨(R u10 Z474 10),Z1501,Z2263,Z3413⟩,⟨(R u78 Z816 78),(R (R Z1654 u92 92) u128 128),(R Z2404 u15 15),Z3666⟩,⟨(R u85 Z1062 85),Z1905,(R u114 Z2792 114),(R (R Z3969 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4041,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,Z1958,Z2842⟩,⟨Z183,(R u121 Z1265 121),(R u121 Z2093 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z547,(R u78 Z1540 78),(R Z2299 u173 173),Z3488⟩,⟨(R u114 Z927 114),(R Z1760 u97 97),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),(R u101 Z1997 101),(R Z2908 u116 116)⟩,⟨Z336,Z1352,Z2181,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z614 u74 74) u92 92),(R Z1574 u15 15),(R Z2352 u14 14),Z3546⟩,⟨Z968,(R (R Z1815 u97 97) u115 115),(R u51 Z2604 51),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4122,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1199,Z2031,(R u121 Z2940 121)⟩,⟨Z406,(R u21 Z1452 21),Z2251,Z3325⟩,⟨(R u78 (R Z723 u74 74) 78),Z1608,Z2372,Z3613⟩,⟨Z1018,(R Z1867 u116 116),Z2664,Z3928⟩⟩,⟨⟨Z160,Z1222,Z2054,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨(R (R u10 Z481 10) u14 14),Z1513,Z2267,Z3420⟩,⟨Z820,(R (R Z1658 u92 92) u128 128),Z2411,Z3690⟩,⟨(R u21 Z1077 21),(R u37 Z1910 37),(R u114 Z2796 114),(R (R Z3977 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4050,Z35,Z35⟩,(R u21 Z1140 21),(R u37 Z1969 37),Z2859⟩,⟨Z187,(R u121 Z1277 121),(R u121 Z2106 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z559 u79 79),Z1544,(R u101 Z2317 101),Z3495⟩,⟨Z936,(R u51 Z1773 51),(R Z2485 u128 128),Z3817⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4078,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,Z2011,(R u57 Z2923 57)⟩,⟨Z372,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3259 u128 128)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1578 u15 15),Z2356,Z3551⟩,⟨(R (R Z988 u81 81) u115 115),Z1822,(R u51 Z2613 51),Z3903⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,Z1203,Z2035,(R u121 Z2944 121)⟩,⟨(R u1 Z420 1),(R u21 Z1462 21),Z2255,Z3351⟩,⟨Z796,(R (R Z1627 u28 28) u160 160),Z2382,Z3639⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1873 37),Z2753,Z3936⟩⟩,⟨⟨Z164,Z1226,Z2058,(R u57 Z3111 57)⟩,⟨Z516,(R Z1524 u14 14),Z2271,Z3428⟩,⟨Z883,Z1727,Z2420,Z3742⟩,⟨(R u21 Z1081 21),(R u37 Z1914 37),(R Z2803 u117 117),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4056,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u21 Z1144 21),(R u37 Z1974 37),Z2872⟩,⟨(R u78 Z284 78),(R u10 Z1305 10),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u10 Z567 10),Z1553,Z2330,Z3503⟩,⟨(R u51 Z945 51),(R u51 Z1784 51),(R u114 Z2574 114),Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4110,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1190,Z2020,(R u57 Z2927 57)⟩,⟨(R Z377 u136 136),(R Z1388 u92 92),Z2205,Z3263⟩,⟨(R u78 Z700 78),Z1584,(R u78 Z2362 78),Z3602⟩,⟨Z995,Z1831,(R (R (R u51 Z2619 51) u59 59) u179 179),Z3914⟩⟩,⟨⟨⟨Z150,Z4138,Z150,Z150⟩,Z1214,Z2046,(R u121 Z3029 121)⟩,⟨(R u10 Z462 10),(R u85 Z1482 85),Z2259,Z3375⟩,⟨(R (R Z800 u14 14) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2388,Z3651⟩,⟨(R u21 Z1046 21),(R u101 Z1889 101),(R (R Z2776 u50 50) u53 53),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z174,Z1231,Z2063,(R Z3129 u53 53)⟩,⟨Z528,(R u78 Z1529 78),Z2276,Z3446⟩,⟨(R (R Z906 u17 17) u50 50),(R u114 Z1750 114),Z2435,Z3747⟩,⟨(R u21 Z1085 21),(R u101 Z1934 101),(R u51 Z2813 51),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4034,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1109 85),(R u101 Z1939 101),(R Z2830 u53 53)⟩,⟨Z179,(R u57 Z1248 57),(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨Z541,Z1537,(R u37 Z2287 37),Z3472⟩,⟨(R u114 Z924 114),(R u114 Z1755 114),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4067,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),(R u101 Z1988 101),(R (R Z2885 u64 64) u184 184)⟩,⟨(R Z296 u69 69),(R (R Z1339 u74 74) u122 122),(R (R Z2168 u74 74) u122 122),Z3227⟩,⟨Z609,Z1562,Z2343,Z3524⟩,⟨(R u51 Z956 51),Z1800,(R (R u114 Z2592 114) u122 122),Z3871⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4115,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1195,Z2028,(R u121 Z2937 121)⟩,⟨Z403,Z1393,Z2221,Z3321⟩,⟨(R u78 (R Z720 u74 74) 78),(R Z1600 u79 79),Z2369,Z3610⟩,⟨(R (R Z1014 u28 28) u148 148),Z1859,(R u51 Z2655 51),Z3923⟩⟩,⟨⟨⟨Z157,Z4164,Z157,Z157⟩,Z1219,Z2051,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨(R u10 Z475 10),Z1504,Z2264,Z3415⟩,⟨(R u78 Z817 78),(R (R Z1655 u92 92) u128 128),(R Z2406 u15 15),Z3668⟩,⟨(R u85 Z1066 85),(R u37 Z1906 37),Z2793,(R (R Z3970 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4046,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),(R u37 Z1959 37),Z2852⟩,⟨Z184,(R u121 Z1268 121),(R u121 Z2096 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z548,Z1541,(R u101 Z2304 101),Z3489⟩,⟨(R u114 Z928 114),Z1765,(R Z2482 u128 128),Z3813⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4075,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1169 85),(R u101 Z1998 101),(R Z2909 u128 128)⟩,⟨(R (R Z352 u69 69) u79 79),Z1358,Z2183,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z615 u74 74) u92 92),Z1575,(R Z2353 u14 14),Z3547⟩,⟨Z970,(R (R Z1817 u97 97) u115 115),(R u51 Z2606 51),Z3900⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4123,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1200,Z2032,(R u121 Z2941 121)⟩,⟨(R u10 (R u1 Z408 1) 10),(R u21 Z1456 21),Z2252,Z3326⟩,⟨Z777,Z1609,(R u78 Z2373 78),Z3632⟩,⟨Z1027,(R Z1868 u116 116),Z2665,Z3929⟩⟩,⟨⟨Z161,Z1223,Z2055,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨(R (R u10 Z484 10) u14 14),Z1515,Z2268,Z3424⟩,⟨Z821,Z1712,Z2413,Z3694⟩,⟨(R u21 Z1078 21),(R u37 Z1911 37),(R u114 Z2797 114),(R (R Z3978 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4053,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1141 21),(R u37 Z1970 37),Z2862⟩,⟨Z190,Z1288,(R u121 Z2109 121),Z3204⟩,⟨(R Z560 u79 79),(R u78 Z1545 78),(R u101 Z2322 101),Z3496⟩,⟨Z941,Z1774,(R Z2486 u128 128),Z3820⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4103,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1187,Z2016,(R u57 Z2924 57)⟩,⟨Z373,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3260 u128 128)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1579 u15 15),Z2358,Z3560⟩,⟨Z989,Z1824,(R (R (R u51 Z2615 51) u59 59) u179 179),Z3906⟩⟩,⟨⟨⟨Z147,Z4131,Z147,Z147⟩,Z1205,Z2042,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z443 65),(R Z1470 u157 157),Z2256,Z3352⟩,⟨Z797,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2383,Z3641⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1875 37),Z2767,Z3937⟩⟩,⟨⟨Z165,Z1227,Z2059,(R u57 Z3112 57)⟩,⟨Z520,(R Z1525 u14 14),Z2273,Z3430⟩,⟨Z894,(R (R Z1735 u33 33) u50 50),Z2425,Z3743⟩,⟨(R u21 Z1082 21),(R Z1931 u166 166),Z2806,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4061,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R Z1154 u151 151),(R Z1983 u167 167),Z2875⟩,⟨(R u78 Z287 78),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2144,(R Z3209 u122 122)⟩,⟨Z570,Z1554,Z2332,Z3517⟩,⟨(R u51 Z946 51),(R u51 Z1785 51),(R u114 Z2586 114),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4111,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1191,Z2022,(R u57 Z2928 57)⟩,⟨Z395,(R Z1389 u92 92),Z2217,Z3317⟩,⟨(R u78 Z711 78),Z1586,(R u78 Z2365 78),Z3603⟩,⟨Z1001,(R (R Z1839 u44 44) u164 164),(R (R (R u51 Z2620 51) u59 59) u179 179),Z3916⟩⟩,⟨⟨⟨Z151,Z4139,Z151,Z151⟩,Z1215,Z2047,(R u121 Z3037 121)⟩,⟨(R u10 Z463 10),(R u85 Z1487 85),Z2260,Z3384⟩,⟨(R (R Z801 u14 14) u15 15),Z1634,Z2390,Z3661⟩,⟨(R u21 Z1050 21),(R u101 Z1891 101),(R (R Z2778 u50 50) u53 53),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z175,Z1235,Z2064,(R u121 Z3132 121)⟩,⟨Z532,Z1530,(R u37 Z2278 37),Z3447⟩,⟨(R (R Z908 u17 17) u50 50),Z1751,Z2437,Z3749⟩,⟨(R u85 Z1103 85),(R u101 Z1935 101),Z2814,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4035,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1111 85),(R u101 Z1941 101),Z2840⟩,⟨Z181,(R u57 Z1251 57),(R u57 Z2080 57),Z3158⟩,⟨Z542,(R u78 Z1538 78),(R u37 Z2290 37),Z3473⟩,⟨(R u114 Z925 114),(R u114 Z1757 114),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3757⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4068,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R (R Z2906 u116 116) u128 128)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R Z2169 u74 74) u122 122),Z3231⟩,⟨(R (R Z612 u74 74) u92 92),Z1566,Z2346,Z3525⟩,⟨(R Z957 u17 17),Z1809,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3872⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1196,Z2029,(R u121 Z2938 121)⟩,⟨Z404,Z1447,Z2222,Z3322⟩,⟨(R u78 Z721 78),(R Z1603 u79 79),(R u78 Z2370 78),Z3611⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z1865 u116 116),(R u51 Z2656 51),Z3924⟩⟩,⟨⟨⟨Z158,Z4166,Z158,Z158⟩,Z1220,Z2052,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨(R u10 Z479 10),Z1507,Z2265,Z3417⟩,⟨(R u78 Z818 78),(R Z1656 u128 128),(R Z2408 u15 15),Z3670⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1907 37),Z2794,(R (R Z3971 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R (R Z2855 u115 115) u117 117)⟩,⟨Z185,(R u121 Z1271 121),(R u121 Z2100 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z554,(R u78 Z1542 78),(R u101 Z2311 101),Z3491⟩,⟨(R u114 Z929 114),Z1770,Z2483,Z3814⟩⟩,⟨⟨⟨Z88,Z4076,Z88,Z88⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R (R Z2910 u116 116) u128 128)⟩,⟨Z353,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2185,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z616 u92 92),(R Z1576 u15 15),(R Z2354 u14 14),Z3548⟩,⟨Z979,Z1818,(R u51 Z2607 51),Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1201,Z2033,(R u121 Z2942 121)⟩,⟨(R u10 (R u1 Z414 1) 10),(R u21 Z1458 21),Z2253,Z3327⟩,⟨Z794,Z1614,(R u78 Z2374 78),Z3633⟩,⟨(R Z1036 u92 92),(R Z1869 u116 116),Z2666,Z3930⟩⟩,⟨⟨Z162,Z1224,Z2056,Z3105⟩,⟨Z512,Z1518,Z2269,Z3425⟩,⟨Z822,Z1723,Z2414,Z3696⟩,⟨(R u21 Z1079 21),(R u37 Z1912 37),(R u114 Z2798 114),(R (R Z3979 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4054,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),(R u37 Z1971 37),Z2863⟩,⟨Z191,(R u10 Z1294 10),Z2117,(R (R Z3205 u122 122) u128 128)⟩,⟨Z565,(R u78 Z1546 78),Z2325,Z3500⟩,⟨(R u51 Z943 51),(R u51 Z1775 51),(R Z2487 u128 128),Z3821⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4104,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1188,Z2017,(R u57 Z2925 57)⟩,⟨(R Z375 u136 136),Z1381,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3261 u128 128)⟩,⟨(R u78 Z651 78),Z1580,(R u78 Z2359 78),Z3598⟩,⟨Z990,Z1825,(R (R (R u51 Z2616 51) u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨Z148,Z4132,Z148,Z148⟩,Z1206,Z2043,(R u121 Z3026 121)⟩,⟨(R u65 Z447 65),(R u85 Z1475 85),Z2257,Z3357⟩,⟨(R (R Z798 u14 14) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2385,Z3644⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1879 37),Z2768,Z3938⟩⟩,⟨⟨Z172,Z1228,Z2060,(R u57 Z3117 57)⟩,⟨Z521,(R Z1526 u14 14),Z2274,Z3443⟩,⟨Z897,(R (R Z1737 u33 33) u50 50),(R Z2430 u79 79),Z3745⟩,⟨(R u21 Z1083 21),(R u101 Z1932 101),(R u51 Z2811 51),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4062,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u78 Z288 78),(R (R Z1336 u92 92) u122 122),(R Z2164 u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u10 Z576 10),Z1557,Z2335,Z3519⟩,⟨Z953,(R Z1787 u33 33),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4112,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,Z2023,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z400,(R Z1390 u92 92),Z2218,Z3318⟩,⟨(R u78 Z713 78),Z1588,Z2366,Z3604⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),(R u51 Z2652 51),Z3917⟩⟩,⟨⟨⟨Z152,Z4140,Z152,Z152⟩,Z1216,Z2048,(R u121 Z3038 121)⟩,⟨(R u10 Z469 10),(R u85 Z1493 85),Z2261,Z3385⟩,⟨(R u78 Z814 78),Z1635,Z2394,Z3663⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1895 101),(R u114 Z2790 114),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z176,(R u57 Z1239 57),(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨(R Z533 u15 15),(R u78 Z1532 78),(R u37 Z2281 37),Z3469⟩,⟨Z920,(R u114 Z1752 114),Z2439,Z3752⟩,⟨(R u85 Z1104 85),(R u101 Z1936 101),Z2815,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4038,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1112 85),Z1957,Z2841⟩,⟨Z182,(R Z1256 u17 17),(R Z2086 u33 33),Z3178⟩,⟨Z546,Z1539,(R u37 Z2291 37),Z3475⟩,⟨Z926,(R u114 Z1758 114),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4069,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),(R u101 Z1996 101),(R (R Z2907 u116 116) u128 128)⟩,⟨Z333,Z1341,Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z613 u74 74),Z1571,(R Z2351 u14 14),Z3545⟩,⟨Z967,(R (R Z1814 u97 97) u115 115),(R u51 Z2600 51),Z3895⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4121,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1197,Z2030,(R u121 Z2939 121)⟩,⟨Z405,(R u21 Z1449 21),Z2250,Z3323⟩,⟨(R u78 (R Z722 u74 74) 78),Z1606,(R u78 Z2371 78),Z3612⟩,⟨Z1016,Z1866,(R u51 Z2657 51),Z3925⟩⟩,⟨⟨⟨Z159,Z4167,Z159,Z159⟩,Z1221,Z2053,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨(R (R u10 Z480 10) u14 14),Z1511,Z2266,Z3418⟩,⟨(R u78 Z819 78),(R (R Z1657 u92 92) u128 128),Z2409,Z3689⟩,⟨Z1076,(R u37 Z1908 37),Z2795,(R (R Z3972 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4049,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1133 21),(R u37 Z1961 37),(R (R Z2858 u115 115) u117 117)⟩,⟨Z186,(R u121 Z1274 121),(R u121 Z2102 121),(R (R Z3183 u58 58) u190 190)⟩,⟨Z558,(R u78 Z1543 78),(R u101 Z2313 101),Z3493⟩,⟨(R Z930 u81 81),(R u51 Z1771 51),(R Z2484 u128 128),Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4077,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),Z2009,(R (R Z2911 u116 116) u128 128)⟩,⟨Z370,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2188,(R Z3258 u128 128)⟩,⟨(R (R Z617 u74 74) u92 92),(R Z1577 u15 15),(R Z2355 u14 14),Z3550⟩,⟨(R (R Z985 u81 81) u115 115),Z1819,(R u51 Z2610 51),Z3902⟩⟩,⟨⟨⟨Z139,Z4129,Z139,Z139⟩,Z1202,Z2034,(R u121 Z2943 121)⟩,⟨(R u10 (R u1 Z415 1) 10),(R u21 Z1461 21),Z2254,Z3328⟩,⟨Z795,Z1620,(R u78 Z2375 78),Z3635⟩,⟨(R (R Z1037 u92 92) u116 116),(R Z1870 u116 116),Z2667,Z3931⟩⟩,⟨⟨Z163,Z1225,Z2057,(R u57 Z3106 57)⟩,⟨Z515,(R Z1521 u14 14),Z2270,Z3427⟩,⟨(R Z828 u79 79),Z1725,Z2416,Z3703⟩,⟨(R u21 Z1080 21),(R u37 Z1913 37),Z2799,(R (R Z3980 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4055,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1143 21),(R u37 Z1972 37),Z2869⟩,⟨(R (R Z272 u5 5) u14 14),(R u10 Z1296 10),(R u10 Z2135 10),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u10 Z566 10),Z1548,Z2329,Z3501⟩,⟨Z944,(R u51 Z1782 51),Z2488,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4105,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1189,Z2019,(R u57 Z2926 57)⟩,⟨(R Z376 u136 136),Z1384,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3262 u128 128)⟩,⟨(R (R Z670 u69 69) u79 79),Z1583,Z2361,Z3601⟩,⟨Z992,Z1830,(R (R (R u51 Z2618 51) u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨Z149,Z4137,Z149,Z149⟩,Z1213,Z2045,(R u121 Z3028 121)⟩,⟨(R Z455 u74 74),(R u85 Z1481 85),Z2258,Z3359⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2387,Z3645⟩,⟨(R u21 Z1044 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2769,Z3939⟩⟩,⟨⟨Z173,Z1230,Z2062,(R u57 Z3118 57)⟩,⟨Z522,Z1527,Z2275,Z3445⟩,⟨Z900,Z1749,(R Z2432 u79 79),Z3746⟩,⟨(R u21 Z1084 21),(R u101 Z1933 101),(R u51 Z2812 51),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4063,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u78 Z291 78),(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R Z2166 u74 74) u122 122),Z3211⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1558,Z2340,Z3521⟩,⟨(R u51 Z954 51),Z1796,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4113,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1193,Z2025,(R u121 Z2935 121)⟩,⟨Z401,(R Z1391 u92 92),Z2219,Z3319⟩,⟨(R u78 (R Z718 u74 74) 78),Z1592,Z2367,Z3606⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),(R u51 Z2653 51),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z154,Z4162,Z154,Z154⟩,Z1217,Z2049,(R u121 Z3041 121)⟩,⟨(R u10 Z473 10),Z1500,Z2262,Z3412⟩,⟨(R u78 Z815 78),(R Z1653 u92 92),Z2399,Z3665⟩,⟨(R u85 Z1060 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u114 Z2791 114),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z177,(R u57 Z1242 57),(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨(R Z534 u15 15),Z1533,(R u37 Z2284 37),Z3470⟩,⟨(R u114 Z922 114),Z1753,Z2444,Z3753⟩,⟨(R u85 Z1106 85),(R u101 Z1937 101),(R u51 Z2823 51),Z4032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
