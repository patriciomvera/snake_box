import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2612076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953610063926) (lf 57349) (lf 57349)) (lf 3288703013) (lf 1794255) (lf 69826572574799)) (node (lf 110511187370117) (lf 132504104607913) (lf 8265082710607389065360) (lf 17114816731)) (node (lf 118207768879251) (lf 35738221977645) (lf 14967070931) (lf 3260711)) (node (lf 99517413531813) (lf 46734412161093) (lf 123709890896033) (lf 3219847))) (node (node (node (lf 13221568645) (lf 138551887888456) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 13758931085) (lf 140203773255855)) (node (lf 26940249612297) (lf 12550824083) (lf 14430134419) (lf 139104060407996)) (node (lf 119307280507017) (lf 139100905971885) (lf 8389402717) (lf 3244351)) (node (lf 56628540153895) (lf 954875284611965060) (lf 15839297700) (lf 98966247473176))) (node (node (node (lf 10134610055) (lf 139653010145376) (lf 10134610055) (lf 10134610055)) (lf 16040452263) (lf 14966972615) (lf 132507057660081)) (node (lf 12013723795) (lf 34088551759894) (lf 51682885648406) (lf 3162371)) (node (lf 761883) (lf 11732696719620923899950) (lf 53332690034775) (lf 3162443)) (node (lf 819750800968704134) (lf 127008023060679) (lf 7584161895) (lf 1736788))) (node (node (lf 22541666230281) (lf 62126769446953) (lf 62128917192721) (lf 2056371)) (node (lf 434181) (lf 12819341499) (lf 123709622493337) (lf 3227927)) (node (lf 53330676293657) (lf 35738221944865) (lf 140202699579599) (lf 3309923)) (node (lf 97318121808009) (lf 44535120437257) (lf 1639371844329504812) (lf 138549740404776)))) (node (node (node (node (lf 1204357) (lf 116561118134336) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 6241787981) (lf 13503521126143398363182)) (node (lf 110512261177481) (lf 1466419) (lf 8855446076609772716176) (lf 2072701)) (node (lf 118209782145171) (lf 68723839311917) (lf 1810525) (lf 3195179)) (node (lf 12148088997) (lf 1459208065542299652) (lf 1013431976714698912) (lf 1179664))) (node (node (node (lf 882795696314450053) (lf 126458065109076) (lf 882795696314450053) (lf 882795696314450053)) (lf 3288719399) (lf 5436465223) (lf 1144045712428351662)) (node (lf 2951695242168969052172) (lf 103366241173668) (lf 50583239802948) (lf 69826438225983)) (node (lf 118757994471574) (lf 1564735) (lf 8389369933) (lf 3350935)) (node (lf 10846928735012546469894) (lf 43435608825863) (lf 61029808365607) (lf 116558433779736))) (node (node (node (lf 13355901063) (lf 138554572243056) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 8781650092566125265038) (lf 1085498367919390896)) (node (lf 204819) (lf 100617260679318) (lf 999917878962176198) (lf 3227907)) (node (lf 761869) (lf 106115691372719) (lf 69825498701903) (lf 3342667)) (node (lf 1384489) (lf 118211393151111) (lf 7047274537) (lf 1966192))) (node (node (lf 79790579942186610048679940) (lf 91882494582086001678942224) (lf 132505178595529) (lf 137454121795762)) (node (lf 1237015) (lf 12819325107) (lf 1008925627905540248) (lf 3277083)) (node (lf 123705863905425) (lf 35738154827808) (lf 1144037465621446862) (lf 3244397)) (node (lf 92919873962120) (lf 468418346611146760) (lf 16175177901) (lf 109963242962996)))) (node (node (node (node (lf 73733) (lf 131954281152576) (lf 73733) (lf 73733)) (lf 7315234829) (lf 5167947789) (lf 132507192058063)) (node (lf 7379454313395251101828) (lf 3959873587) (lf 5704933395) (lf 563017030879117372)) (node (lf 963870385950048390) (lf 8389107765) (lf 68725718605909) (lf 3326251)) (node (lf 11611185285) (lf 112713432342661) (lf 23757373539) (lf 116557896908816))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 7449731143) (lf 62129856716849)) (node (lf 7674638256168252850312) (lf 12617949348) (lf 118761551708356) (lf 69826371108926)) (node (lf 1270064576834265106) (lf 69823350956087) (lf 123709890928845) (lf 3293509)) (node (lf 96218610196615) (lf 56630687948871) (lf 495453140528414758) (lf 131951596797976))) (node (node (lf 22541129293831) (lf 35737416622097) (lf 62128917192783) (lf 1007699)) (node (lf 696339) (lf 4228358203) (lf 999917328870719638) (lf 3326211)) (node (lf 2214797329) (lf 140200551833775) (lf 12913288357932669026382) (lf 3211615)) (node (lf 57727649128487) (lf 1035941177416278150) (lf 62129453998121) (lf 100066832859176))) (node (node (lf 110510650499207) (lf 106114751783057) (lf 123709085556937) (lf 8389615675)) (node (lf 47830433718279) (lf 9224227824150620029082) (lf 6376087635) (lf 3178789)) (node (lf 123156108083344) (lf 106115557105825) (lf 53332689952801) (lf 3244399)) (node (lf 483373) (lf 936859236700815496) (lf 16980484301) (lf 138550545711156)))) (node (node (node (node (lf 565253) (lf 117661166649416) (lf 565253) (lf 565253)) (lf 15906250925) (lf 14832771277) (lf 132507191861423)) (node (lf 1216014783430647814) (lf 12550840499) (lf 14430150867) (lf 139105000063196)) (node (lf 2214797321) (lf 139100906021045) (lf 68725987057749) (lf 3277107)) (node (lf 30239724216359) (lf 14295867589) (lf 15839543492) (lf 131951059927056))) (node (node (node (lf 9597689991) (lf 139652339056726) (lf 9597689991) (lf 9597689991)) (lf 12819243183) (lf 4058707078566841466894) (lf 4169459615997977296944)) (node (lf 417811) (lf 34638307581975) (lf 52232641470535) (lf 140204511707326)) (node (lf 14631256219) (lf 11732417495893935570990) (lf 1008927827197329612) (lf 3227975)) (node (lf 127004935774343) (lf 12027736550504854511622) (lf 130857387704486) (lf 1474612))) (node (node (lf 40134925950983) (lf 62125695672361) (lf 53331750395921) (lf 679987)) (node (lf 696345) (lf 4228341787) (lf 123709622509769) (lf 3326221)) (node (lf 6509830161) (lf 1581121) (lf 123710025162959) (lf 3342687)) (node (lf 468396903785332744) (lf 40136939708425) (lf 68727060930637) (lf 117659019165736))) (node (node (lf 84122371432581) (lf 132503030833321) (lf 123709085556881) (lf 13946306041455445753914)) (node (lf 10256632912558071889926) (lf 68723839311931) (lf 4501428942933745877018) (lf 3309861)) (node (lf 29139809902597) (lf 869299194305052832) (lf 53332622835744) (lf 3342703)) (node (lf 1532077) (lf 647245) (lf 1957999) (lf 116560447045686))))) (node (node (node (node (node (lf 155655) (lf 138550679928886) (lf 155655) (lf 155655)) (lf 4094042157) (lf 14631420108) (lf 69826572574767)) (node (lf 110512261111941) (lf 132503030800529) (lf 8855378520966094717072) (lf 17114816699)) (node (lf 100615582834823) (lf 4362575925) (lf 16846151899) (lf 3309863)) (node (lf 95119098552453) (lf 42336097181701) (lf 1013431976714764496) (lf 3309947))) (node (node (node (lf 11074117765) (lf 139651399532616) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 15906611405) (lf 1144046262788341966)) (node (lf 44533509529617) (lf 1482805) (lf 14698569875) (lf 2089087)) (node (lf 119307817394313) (lf 864795044787683500) (lf 68725718556749) (lf 3277119)) (node (lf 56627600613383) (lf 1630279) (lf 1892455) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 12819226767) (lf 16040714439) (lf 132507124990160)) (node (lf 14161207443) (lf 105015642742935) (lf 47834259308566) (lf 3187075)) (node (lf 499745) (lf 11732696719070832541742) (lf 69825498701915) (lf 3195211)) (node (lf 1035923583082487942) (lf 118210990497927) (lf 62129454243913) (lf 1753174))) (node (node (lf 40133852274697) (lf 62125695639569) (lf 101553901283135817486237712) (lf 1859795)) (node (lf 696325) (lf 12685107379) (lf 119311307448473) (lf 3277079)) (node (lf 53330676293649) (lf 35738289143856) (lf 1008928926708973774) (lf 3342691)) (node (lf 792726454291169416) (lf 468418346611163204) (lf 1639378441399271468) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 117660629778496) (lf 1204359) (lf 1204359)) (lf 3020201997) (lf 7315529805) (lf 13503584177088541343790)) (node (lf 110512261243017) (lf 3691421747) (lf 1728595) (lf 68727664902236)) (node (lf 118209782145159) (lf 8389140541) (lf 53332555817045) (lf 3244331)) (node (lf 11342749829) (lf 1459212463857246212) (lf 1013431976446263456) (lf 100065222246416))) (node (node (node (lf 1105927) (lf 131955623329876) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 6376005711) (lf 1974385)) (node (lf 114910844690577) (lf 12617949362) (lf 121510599237843) (lf 69827176546398)) (node (lf 118757524684936) (lf 35738356244535) (lf 123709890978005) (lf 3178821)) (node (lf 10847144907794660253702) (lf 56630687899719) (lf 56631493189671) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 139654083887216) (lf 13356032135) (lf 13356032135)) (lf 35737416622121) (lf 1712209) (lf 132507124760752)) (node (lf 3556974611) (lf 104465886920854) (lf 999917878962176150) (lf 3252619)) (node (lf 761917) (lf 140200686117047) (lf 69825364451415) (lf 3178833)) (node (lf 26940786663461) (lf 127007486173319) (lf 57731273269289) (lf 2064508))) (node (node (lf 79791760533807327459983364) (lf 91882494649641645491191824) (lf 132506252353743) (lf 2056315)) (node (lf 30238247673875) (lf 12819325083) (lf 1794139) (lf 3326235)) (node (lf 123708011454617) (lf 106115691421873) (lf 1843297) (lf 3309933)) (node (lf 96768366002312) (lf 114912455614661) (lf 139104396091597) (lf 123157382692916)))) (node (node (node (node (lf 2483101701) (lf 138551351017536) (lf 2483101701) (lf 2483101701)) (lf 3984766962290204639244) (lf 7315628109) (lf 132507192058031)) (node (lf 9887797121270329483268) (lf 3691405331) (lf 6107619411) (lf 68726725247036)) (node (lf 1253401) (lf 8389107757) (lf 6241869909) (lf 3178801)) (node (lf 12148056197) (lf 14295834821) (lf 1892579) (lf 117657408552976))) (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 4228243471) (lf 5302181903) (lf 62129722499121)) (node (lf 7674638256168252833928) (lf 1499191) (lf 120960574963908) (lf 140204578824383)) (node (lf 120409073868947) (lf 69823350956079) (lf 139103322218709) (lf 3342661)) (node (lf 127005338443943) (lf 56630687883271) (lf 468430992672604198) (lf 138548666662936))) (node (node (lf 40133315338247) (lf 62126769446959) (lf 53331750395977) (lf 1007667)) (node (lf 5704687635) (lf 4094124083) (lf 123709622509781) (lf 3350935)) (node (lf 4362346521) (lf 864796144299327662) (lf 12913288357382577635406) (lf 3277151)) (node (lf 57727112224777) (lf 1035945575865442438) (lf 7047028777) (lf 105564391079976))) (node (node (lf 92919001325703) (lf 132504104607919) (lf 132505178579145) (lf 8523833435)) (node (lf 47832447000599) (lf 1548349) (lf 8255168603) (lf 3195173)) (node (lf 123158188531856) (lf 869299194305052832) (lf 53332622934096) (lf 3260783)) (node (lf 483375) (lf 972888033719779464) (lf 16980484269) (lf 139650057355316)))) (node (node (node (node (lf 4630814725) (lf 123158724870216) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 15906513101) (lf 140203773452495)) (node (lf 113811198713999) (lf 12148170899) (lf 14698586323) (lf 139105000063164)) (node (lf 17593863946248) (lf 106115557138605) (lf 6510321749) (lf 3309875)) (node (lf 25841275035655) (lf 117111747289221) (lf 15839543460) (lf 139647641436176))) (node (node (node (lf 10134560903) (lf 126458870415456) (lf 10134560903) (lf 10134560903)) (lf 16040468655) (lf 14027448519) (lf 508967238012370992)) (node (lf 679955) (lf 34088551858214) (lf 52232641470487) (lf 140204511576254)) (node (lf 270363) (lf 96114251527134608856891438) (lf 1135030266232520908) (lf 3260743)) (node (lf 127005875364007) (lf 118211393167559) (lf 127008761233574) (lf 1490998))) (node (node (lf 40133315338245) (lf 35737416605713) (lf 62128917192777) (lf 67076786634802)) (node (lf 3556974597) (lf 8254906427) (lf 123709622509721) (lf 3211535)) (node (lf 6510092321) (lf 35738356260913) (lf 140202833862871) (lf 3162467)) (node (lf 468400752277372936) (lf 57729796874311) (lf 68727060930605) (lf 123156577386536))) (node (node (lf 92918464454789) (lf 106114751766673) (lf 132506252353737) (lf 17114833147)) (node (lf 10256777027746147745798) (lf 4094124085) (lf 14967087323) (lf 3326245)) (node (lf 29140078338053) (lf 106115624206496) (lf 53332488618016) (lf 3252619)) (node (lf 1532079) (lf 745549) (lf 69826572574823) (lf 117659958689846))))) (node (node (node (node (node (lf 141838207991812) (lf 139650191573046) (lf 141838207991812) (lf 141838207991812)) (lf 3288702989) (lf 1679437) (lf 69826438291535)) (node (lf 92919001391241) (lf 132504104607889) (lf 8855446076609906966672) (lf 16846119099)) (node (lf 118207768879239) (lf 68723839311925) (lf 16846119067) (lf 3326247)) (node (lf 11611218085) (lf 46734143692805) (lf 8302034753247350751392) (lf 3342715))) (node (node (node (lf 13221601413) (lf 117661971955796) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 15906480269) (lf 1080995317645164718)) (node (lf 1771031555610981269512) (lf 4094074917) (lf 1744981) (lf 69827243663455)) (node (lf 87971199107208) (lf 1135012671898730668) (lf 6241820749) (lf 3309887)) (node (lf 56628540203047) (lf 47834058006599) (lf 61029942616135) (lf 105563317338136))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 16040583343) (lf 16040845519) (lf 132507124990128)) (node (lf 12013756563) (lf 104465887019174) (lf 51682885550102) (lf 3195139)) (node (lf 761889) (lf 106115691405495) (lf 53332690001999) (lf 3244363)) (node (lf 1035927981128999046) (lf 127007083520135) (lf 62129454243881) (lf 1835104))) (node (node (lf 40134926016521) (lf 62126769446929) (lf 101553901350691461298487312) (lf 1859763)) (node (lf 696373) (lf 12685107355) (lf 123709622395033) (lf 3326231)) (node (lf 10625756967207516176400) (lf 35738289143840) (lf 1144037465621479638) (lf 3342697)) (node (lf 96768366002340) (lf 468414498119122952) (lf 16980517101) (lf 100067638165556)))) (node (node (node (node (lf 9798992004) (lf 123158187999296) (lf 9798992004) (lf 9798992004)) (lf 7315234853) (lf 6241755205) (lf 13503584176538181550126)) (node (lf 6198790635083801870468) (lf 3959857203) (lf 5839167571) (lf 68727664902204)) (node (lf 819738705199775878) (lf 4094074925) (lf 68725987057755) (lf 3260715)) (node (lf 99517413499013) (lf 117111747322053) (lf 1013430876934635680) (lf 105562780467216))) (node (node (node (lf 1543577607) (lf 138552693194836) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 7449747535) (lf 62129856946257)) (node (lf 7674638247921714299016) (lf 12148162724) (lf 990910679573217476) (lf 69827176546366)) (node (lf 972865490711134344) (lf 69823350956091) (lf 139103322218715) (lf 3195205)) (node (lf 10847144912193109417990) (lf 47833655336967) (lf 61029808136231) (lf 123155503644696))) (node (node (node (lf 7305658333200028598407) (lf 139654889193596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189333009) (lf 53331750412361) (lf 132506990543024)) (node (lf 5704458259) (lf 855784546461073558) (lf 972895731106496662) (lf 3260675)) (node (lf 414364153214615564) (lf 140200686117039) (lf 69825364418639) (lf 3293521)) (node (lf 22542605918217) (lf 127008023044231) (lf 7584161865) (lf 2080894))) (node (node (lf 79791760605864921497911300) (lf 106114751783081) (lf 123709085573265) (lf 8523849851)) (node (lf 47830433718291) (lf 12550824091) (lf 6376104027) (lf 3211553)) (node (lf 123708011454609) (lf 106115691421857) (lf 53332690051153) (lf 3342701)) (node (lf 96768365985928) (lf 972891882211819716) (lf 139104396091565) (lf 126455917625396)))) (node (node (node (node (lf 4630585349) (lf 139650862661696) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 7315496973) (lf 140203907735759)) (node (lf 112161729937549) (lf 11289668611578937106450) (lf 5839151123) (lf 139105067180221)) (node (lf 2214797335) (lf 106115557187765) (lf 8389369947) (lf 3211569)) (node (lf 810742502202318980) (lf 117111478853765) (lf 15906660517) (lf 123154966773776))) (node (node (node (lf 4764917767) (lf 131955757547606) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 7449862223) (lf 508967238281003088)) (node (lf 1204243) (lf 34638307680295) (lf 120960776315076) (lf 140203773386943)) (node (lf 12483518610) (lf 69823216705591) (lf 139103322218701) (lf 3162439)) (node (lf 100616656707719) (lf 12027664488512367419398) (lf 495453140528185382) (lf 139648178307096))) (node (node (lf 22541666164743) (lf 35737416605737) (lf 62127843418185) (lf 811091)) (node (lf 204805) (lf 8254890043) (lf 119311441764553) (lf 3178761)) (node (lf 6509830169) (lf 1144019871287689390) (lf 123710025195735) (lf 3293535)) (node (lf 216195324652584968) (lf 1646665) (lf 13282160193960348811304) (lf 109962437656616))) (node (node (lf 110511187370119) (lf 132503030849681) (lf 114912724066449) (lf 8523833403)) (node (lf 47832446984211) (lf 35738222026805) (lf 6376087579) (lf 3227941)) (node (lf 1351717) (lf 106115624304816) (lf 436900847076114464) (lf 3285391)) (node (lf 163831125229612) (lf 972891882211819656) (lf 15906480301) (lf 105565330604086)))) (node (node (node (node (lf 9463472261) (lf 126457259802696) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 14832738501) (lf 140203773452463)) (node (lf 113261375774854) (lf 12550856883) (lf 14295916691) (lf 139104999932092)) (node (lf 88520954929289) (lf 139101174472885) (lf 68725987057741) (lf 3162431)) (node (lf 56628003282983) (lf 13758931077) (lf 15168209060) (lf 1245208))) (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 14966989007) (lf 508966138500743216)) (node (lf 3422740499) (lf 34088551858198) (lf 52232641372183) (lf 140203706269886)) (node (lf 4093911067) (lf 11732696719620923932726) (lf 1135028616763703500) (lf 3293511)) (node (lf 127005338427527) (lf 127007486189767) (lf 130857387475110) (lf 1572928))) (node (node (lf 40133852209157) (lf 62126769446957) (lf 53331750363153) (lf 2056419)) (node (lf 5704458245) (lf 8254873627) (lf 119311441666201) (lf 3244303)) (node (lf 35736342700049) (lf 35738356260897) (lf 140202833862863) (lf 3195235)) (node (lf 468400752277356552) (lf 44535120453641) (lf 62129722466349) (lf 126455112319016))) (node (node (lf 110510650499205) (lf 132504104607917) (lf 132505178546321) (lf 16980599003)) (node (lf 10256777044238822162438) (lf 68723570860085) (lf 16846135515) (lf 3211559)) (node (lf 1315075283132653572) (lf 106115489988768) (lf 123710025212065) (lf 3187075)) (node (lf 12483674284) (lf 181425459019852) (lf 62129856897103) (lf 123157516910646))))) (node (node (node (node (node (lf 1106053) (lf 109964048269376) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 5436448837) (lf 69826438291503)) (node (lf 110511187435657) (lf 8855234388183685070992) (lf 8855446076609906933904) (lf 1144052860663316666)) (node (lf 118209782161559) (lf 4362575917) (lf 9224371956933029675162) (lf 3162411)) (node (lf 99517145063557) (lf 46734412128261) (lf 1013431976714764448) (lf 83572547584016))) (node (node (node (lf 13221798021) (lf 123159530176596) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 1695823) (lf 1144046262788145326)) (node (lf 2951695233922430500872) (lf 32988906012708) (lf 6241820741) (lf 69827243532351)) (node (lf 972865490711134344) (lf 1135011022429913260) (lf 8389369941) (lf 3326271)) (node (lf 56628540137479) (lf 56630151028807) (lf 61029808365639) (lf 109961363914776))) (node (node (node (lf 11208417415) (lf 139653412798566) (lf 11208417415) (lf 11208417415)) (lf 8781505959783715618958) (lf 16040714383) (lf 1085498367919390896)) (node (lf 945853788618670227) (lf 104465887019158) (lf 118211661586583) (lf 3219847)) (node (lf 499725) (lf 140200686117051) (lf 69825498701911) (lf 3293515)) (node (lf 1035927981531652230) (lf 127008023109831) (lf 7047274569) (lf 1884262))) (node (node (lf 40134926082057) (lf 91880723694654925561987088) (lf 123709085573321) (lf 1728691)) (node (lf 5704687621) (lf 16845873339) (lf 1008925627905638600) (lf 3244315)) (node (lf 106113677861009) (lf 35738289045536) (lf 1144037465621479630) (lf 3178861)) (node (lf 792726454291169416) (lf 468418346611163144) (lf 16175177933) (lf 105565196386356)))) (node (node (node (node (lf 1089541) (lf 126456722931776) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 7315497029) (lf 140203907735783)) (node (lf 7379382255801213173892) (lf 3557187603) (lf 6107603027) (lf 68727664771132)) (node (lf 963853893275631750) (lf 68723570810925) (lf 6510321755) (lf 3309867)) (node (lf 12148121765) (lf 13758963909) (lf 1859683) (lf 109960827043856))) (node (node (node (lf 2617319431) (lf 139652204838996) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 6375989319) (lf 62129856946225)) (node (lf 7674638256168252850316) (lf 103366241173668) (lf 120960776315090) (lf 69827176415294)) (node (lf 118757994471560) (lf 35738356211759) (lf 139103053766869) (lf 3227973)) (node (lf 100617059377319) (lf 56629748359175) (lf 495453140528414790) (lf 126454038577176))) (node (node (lf 1122313) (lf 62125695688745) (lf 62127843434569) (lf 1007715)) (node (lf 434195) (lf 1531963) (lf 999917878962077846) (lf 3293443)) (node (lf 1318945) (lf 140200551866551) (lf 12913153249393756520526) (lf 3277139)) (node (lf 26940786663433) (lf 963883583378350214) (lf 7584161833) (lf 98967321215016))) (node (node (lf 84122371432583) (lf 132503030849705) (lf 132505178595473) (lf 8389615707)) (node (lf 30238247673863) (lf 16845856923) (lf 6241869907) (lf 3244321)) (node (lf 105563922038928) (lf 106115691323553) (lf 53332690051105) (lf 3211631)) (node (lf 385069) (lf 7969930299079227113608) (lf 132507057627309) (lf 131953475846196)))) (node (node (node (node (lf 303109) (lf 116561655005256) (lf 303109) (lf 303109)) (lf 12685025453) (lf 14027432133) (lf 140203907735727)) (node (lf 112161729912964) (lf 12282405043) (lf 12470404365078758055954) (lf 139104127525053)) (node (lf 1677910025) (lf 139101174472891) (lf 53332555767885) (lf 3244337)) (node (lf 1368103) (lf 13490495621) (lf 15906414757) (lf 126453501706256))) (node (node (node (lf 4765048839) (lf 138552827412566) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 7449731087) (lf 508967238281003056)) (node (lf 188435) (lf 30239992635415) (lf 1761367) (lf 140204511707358)) (node (lf 14631002258) (lf 69823216672815) (lf 139103053717709) (lf 3211591)) (node (lf 127005875314855) (lf 12027736546106405347334) (lf 130857387704518) (lf 1376296))) (node (node (lf 40133852209159) (lf 26941055115281) (lf 62128917192781) (lf 811059)) (node (lf 434201) (lf 4228341811) (lf 119311441764505) (lf 3211529)) (node (lf 4362346513) (lf 1144019321196298414) (lf 140202833862875) (lf 3318163)) (node (lf 468400752277372964) (lf 44535120453701) (lf 1941613) (lf 116559507521576))) (node (node (lf 110512261111943) (lf 106114751766697) (lf 132506252353741) (lf 8255135803)) (node (lf 47832446984199) (lf 4362575931) (lf 8255135771) (lf 3260709)) (node (lf 29140078370853) (lf 106115624304800) (lf 53332622934048) (lf 3309935)) (node (lf 1433773) (lf 972891882211803272) (lf 1135039063399170220) (lf 109963377180726)))) (node (node (node (node (lf 11074084997) (lf 131954818023496) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 15906480325) (lf 131407143362735)) (node (lf 1187857) (lf 12282388627) (lf 14698602707) (lf 1139548160517701820)) (node (lf 119307817394327) (lf 139101174472877) (lf 6510321741) (lf 3211583)) (node (lf 30239321546759) (lf 14295801989) (lf 129757540286628) (lf 92369177608216))) (node (node (node (lf 13355786375) (lf 138553498501216) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 16040730831) (lf 132507192107185)) (node (lf 10403111059) (lf 30239925518358) (lf 51682885648454) (lf 1148555359906676926)) (node (lf 499739) (lf 11732696719620923932718) (lf 1826911) (lf 3342663)) (node (lf 127005875298439) (lf 113812943986823) (lf 1071983720075411622) (lf 1638472))) (node (node (lf 40134925950981) (lf 35737416572945) (lf 62127843385361) (lf 2056403)) (node (lf 5704687641) (lf 4501284810151336230938) (lf 123709622493385) (lf 3211543)) (node (lf 53328528744465) (lf 35738356162593) (lf 140202699612375) (lf 3228003)) (node (lf 97318121824421) (lf 57729796874309) (lf 68726792233005) (lf 131952670539816))) (node (node (lf 92919001325701) (lf 106114751733905) (lf 132506252353681) (lf 16980598971)) (node (lf 100615582834835) (lf 8389107771) (lf 14832853147) (lf 3227943)) (node (lf 1315079681447600132) (lf 1613893) (lf 123709890961569) (lf 3195259)) (node (lf 1417261) (lf 1695949) (lf 62129856897071) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12fa427c3ab097d 0x2002428c3b10a8a 0x32429c7ff0b82 0xa5c163485580f2) (w 0x216633686ae90af 0x12a242dc48d0981 0x7f242ec68b0ca2 0x1aba42fc347069a)) (q (w 0x20400648618ca2 0x1584264486380ea 0x16cc32b82be90cb 0x21a61d584c490cf) (w 0x7d419b81990575 0x1b2c378870b02fa 0x1436086c90d86 0x21b627d840290d7))) (q (q (w 0x1ab2437c6650b71 0x62415748718bf6 0x197c35b48738cce 0x21de2f2869890eb) (w 0x194c15e48798cfa 0x21f632c84c090f7 0x21fe34c865f095d 0x1a62440c28b0579)) (q (w 0xeec26748838cf6 0xe5425848858ab2 0x1c063ba8700910f 0x22263f785e50fe1) (w 0x220a445c67b0d39 0x2054408888d8bca 0x22343f0488f9026 0x1d0a448c7df0fc6)))) (q (q (q (w 0x5ac3e248938f02 0x222a44bc12d112b 0x1ecc3da8899863a 0xc8434e489b8f4a) (w 0x138c413489d8cf6 0x138440b489f9036 0x20c244fc89f09ca 0x2062450c81b09ba)) (q (w 0x228645084db09ca 0x132451c16b0f79 0x183c35c404d8786 0x201c2718808914b) (w 0x22a60db85ba914f 0xb7627b82dd0261 0x1aaa27bc3c10999 0x22b625f88ab8ca2))) (q (q (w 0x1a6a457c38d0959 0xf0c26748b18cf6 0x22d619886ae9167 0x7f245bc6df01f1) (w 0x1b7c07d48b98302 0x22f613b81fc9177 0x163245fc38d0969 0x175c34f48c188f6)) (q (w 0x1aac1a148c38a12 0x1a82462c653051a 0x198434d48c78bca 0x1c3c3ab87469193) (w 0x7f2465c1f507fa 0x6d416448cd8c2e 0x234614d82aa919f 0x10de21984371159))))) (q (q (q (q (w 0x32469c28106e9 0xc7434e48d58786 0x7d4369871091af 0x236624c84ae8e23) (w 0x12fa46dc04b03d1 0x6d416548dd90c2 0x60442f837491bf 0x19fc0fe48e1863a)) (q (w 0x2396194836691c7 0xfd2370c77b0dc1 0x1b92473c3f3082e 0x8540fe46e58da6) (w 0x23ae2f586a091d3 0xb2a476c29f0019 0xd3c0fe48ef835e 0x23ce28c87b291e3))) (q (q (w 0x23d63f5816b0fcd 0x22ca47bc28103d9 0x19cc35748b38aaa 0x23ee33382c891f3) (w 0x160a283c67d0a0d 0x179432248fd8a6a 0x1c3e38781f491ff 0xb22480c4430c51)) (q (w 0x240e0db83c511da 0x32482c8610981 0x242608289078202 0x3fc006490b8f86) (w 0xa040f5490d8206 0x24461cf800c921f 0x244e29083110d1d 0x1a3a48ac3990805)))) (q (q (q (w 0xe4c25849178a42 0x246e0a783689233 0x1a3a48ec39f0961 0x106c2cc491f8cda) (w 0x248e2f386469243 0xcc41b349258896 0x100c1cc84ac924f 0x24ae19882ba9253)) (q (w 0x100a496c3930b39 0x1a14334492f8936 0xff4449876e8d0b 0x22d2499c6091263) (w 0x1ada49ac92b0ca6 0x1dec36449378cf6 0x24ee002870b1273 0xe2a49ec37f0b31))) (q (q (w 0xff43a086c30e56 0x167410e85f6927f 0xc840fe49418b32 0x24e43a249438632) (w 0x22da49cc3fd000a 0x1b1e00286c50d8e 0xab245bc28b054d 0x151c25f4945852e)) (q (w 0x25262f88598928f 0xaea4a5c5f10b35 0x63c154494d8516 0x27611f809c929f) (w 0x19a211fc6d30da1 0x24f425446d1853a 0x1b0c39583888da7 0x25461fe8741127b)))))) (q (q (q (q (q (w 0x254e194866b0d5d 0x12fa4aac29d03f9 0x19b43454957891a 0x256e198894c92b3) (w 0x15ea4aec5f10805 0x17bc201495f88b6 0x258632586450876 0x258e32582190c85)) (q (w 0x7f24b2c30506c9 0x1a0c0fe496192c2 0x25a6182836892cf 0x116c1f3496b82c2) (w 0x25be033896d8ba2 0x13124b8c0f30f75 0xa2c15f497381e6 0x25ce2a3897292eb))) (q (q (w 0x15e24bbc5db0d19 0x9241b4497988b6 0x25f62e881da92f7 0x15e24bfc0e90235) (w 0x112c2bd498188c2 0x1b2c36480049307 0x1b2e0ba85a08d93 0x8dc1ba49858bae)) (q (w 0xdfc42e4987847a 0x26262cd859d0bae 0x46a4c5c2f30d1d 0x3cc261498d80c2) (w 0xe824c8c48d131f 0x127c3424993882e 0x265e0138194932b 0x1a2a4ccc7110ef1)))) (q (q (q (w 0x1d9c2f0499b881e 0xff43a086c3133b 0x268614b82a8933f 0x7f24d1c29b0019) (w 0x24ec0fa49a58366 0xaac0c989a29277 0x63c4d049a38562 0x26a620f83a0934f)) (q (w 0x15ea4d5c66b0d15 0x116c1f149ad88ba 0x1c2e38581f4935f 0xf924d8c6570575) (w 0x1d141fe49b380ce 0x26d618a81fc8e8b 0x12a44dbc6510d1d 0x26ee2fa859a9373))) (q (q (w 0xaaa4dec0270741 0x1bc40be49bf8436 0x1436086c31383 0x27160b087bc9387) (w 0x271e22d84610f1d 0xda24e4c5f30b35 0x194c35749cb8606 0x1b0c3608004939b)) (q (w 0x1b024e7c0ef0d87 0x15da360c005127a 0x5542bb493d8a36 0x274e07484c493a3) (w 0x1a4a4eac53f0aed 0x3bc08d49d78616 0x276e38f833893b3 0x130a4eec29d05e1))))) (q (q (q (q (w 0x19ec35c49df891a 0x278e07987c293c3 0x26624f2c0f31001 0x1abc11a8609065a) (w 0x52c2bb49e78d56 0x27ae28484ae93d3 0x14dc4f6c52f0805 0x27c624e800c93df)) (q (w 0xafa4f9c1930019 0x16724fac4c30cb2 0x27e600689f7873e 0x27d24fdc6590985) (w 0x9c00649fd81e6 0x2806329868e93ff 0x12d2501c0e9057d 0xe4c1fb4a05873e))) (q (q (w 0x28261c984ac940f 0x1f8a48bc66b122d 0x1f4a505c7d90a8e 0x1662506c7f5036e) (w 0x8842fb4a0f932e 0x26664cc86089423 0x19a2509c4990995 0x1a32176c2ef05da)) (q (w 0x1d42177c5db061e 0x154c449c3fd1126 0x285e045812e942b 0x1e2250cc25f06d1) (w 0x1f3250dc57b08c2 0xc6c4da4a1d8a8e 0x287e10d8324936b 0xc92510c1930559)))) (q (q (q (w 0x1622511c1f703f6 0x12d2512c509029e 0x175c31b4a2786fe 0x28ae24c84b09453) (w 0x28b6325841b0c89 0x76a4bec06712f9 0x19542d74a2f80ce 0x26d2519c4c31463)) (q (w 0x28d61bd837704e2 0xddc1be827b10bd 0x198410a82a8946f 0x1aaa51cc2190d36) (w 0x164c2dd4a3b8bf6 0xd141a481fc947b 0x24003810e947f 0x290e30e81fc9483))) (q (q (w 0x1322522c5590991 0x1332523c49f0aaa 0x32524c1090942 0x8541584a4b8212) (w 0x156c35d4a4d86fa 0x1e043964a4f8696 0x12402582c88e5b 0x294e29e858294a3)) (q (w 0x232a52ac4430c4d 0x16ca52bc6050c0e 0x164c2dc4a598caa 0x29760d085b494b7) (w 0x16ba52fc27306f5 0x149c3474a618c9e 0x14d4238858c94c7 0x299e33686aa94cb))))))) (q (q (q (q (q (q (w 0x162a534c46b0b15 0x16fa535c46b0ab2 0xb8450f4a6d8746 0xfa250fc2ad0556) (w 0x8dc1bd4a6f88be 0x1a7433082aa94e3 0x7f2539c4a90a12 0xdf41a2834904fa)) (q (w 0xe8c2dd4a7586ee 0x6ec1624a77832e 0x29ee52c84c294f3 0x192a53ec527123d) (w 0xd140fe4a7f88f6 0x2a0e1a582c49503 0xac2542c4d31425 0x172440e4a87803e))) (q (q (w 0x175c2cf4a898ba6 0x2a362f2869a9517 0x2a3e41585fb1051 0x2a46414848d1065) (w 0x16ea474c23911d1 0xa644744a93807e 0x2a561be82ab0562 0xaa254bc5fb14cd)) (q (w 0xdfc1f44a998cca 0x2a7633282ac9537 0x163254fc23b0d71 0x8fc0024aa18836) (w 0x2a8e2ad84ce847f 0x26d2552c06507d1 0x29c41624aa784e6 0xd244da4a718692)))) (q (q (q (w 0x130a554c37d06f6 0xeac2da4aab8756 0xd561708354955b 0xb1430b860f0385) (w 0x11ec3264aaf8d72 0x23c61a888f09563 0x1ae4559c2410589 0xb2255ac67b06a2)) (q (w 0x2ade14b8857047a 0x20421aac85706aa 0xfd255cc6990bca 0x26fc1564abb878a) (w 0x2af62ad84ca937f 0x2afe00480070221 0x2b060cb83290595 0x1afa561c5fb0c6d))) (q (q (w 0x97c3cc4ac58bf2 0x23c442b4ac784c2 0xa5c1aa82aa9593 0x2b2e1798a7c86ab) (w 0x250a566c34b10ad 0x1ae255ac297156a 0x98c4154acf92ce 0x11ec1fa4ad18f22)) (q (w 0x207c131878e95a7 0x2b5e02382c495ab 0x12ba56cc45f0f0d 0xc5c0fe4adb8a66) (w 0x7ec1934add863e 0x8ec4f041fb83ee 0x198435c4adf95ba 0x2b8e2c985b695c3))))) (q (q (q (q (w 0x1ab2572c0210961 0xc2c50c4ae78cda 0x200a50cc7cb0f12 0x185c4b34ae98616) (w 0x2112575c6bd0d76 0xc2c4104aed8616 0x2bc62ec895095df 0x2bce2e985cf103d)) (q (w 0x2a9e5548aa714e9 0x2aa618d827d06f9 0x1a6457ac65d0b3d 0xc7454a837695ef) (w 0xa5c14d8110952b 0x10e021809c95f3 0x28aa04ec4d91109 0xc8451c488589ae))) (q (q (w 0x10de2a684369473 0x12462c28b1189 0x1b1400246cf8d9e 0x1636680048d8b) (w 0x7d2366c70703e9 0x1c340fa47078e12 0x1c2638c829483eb 0xff214ac71b0529)) (q (w 0x1d0c1fe470d8e82 0x1c6e3a383fc8e33 0x125a1fec74907f9 0x1d7c2c844978e9e) (w 0x1d0e3b185908e83 0x16423a3c75d0b21 0x1d6c2c847498ec2 0x1d3e3c286788b23)))) (q (q (q (w 0x19e23adc77f0cf1 0x1df438e46798f06 0x1cd63be87348e3b 0x1c32366c77d0d99) (w 0x1df42c8470d8efa 0x1bce3c086f28b23 0x1c1a362c7810d89 0x1e0438c47078f02)) (q (w 0x1d1e3c087468e33 0x1bd23adc7810eb5 0x1dec37f46f58ef6 0x1cbe3bd872e8dff) (w 0x1d0239cc77b0e71 0x1dd437b47418ef6 0x1d763ba87728def 0x1239dc7750e75))) (q (q (w 0x1dd40fa40058eea 0x1cc63ab873083eb 0x1d3239ec7570e79 0x1d5c3aa474d8eae) (w 0x1b3e3ab86ce8eab 0x1c9a38dc7570e35 0x1ca437d47278e52 0x1bae39486ea8df7)) (q (w 0x1b62382c7290e09 0xdac56f46d98e52 0x1d5e54586928e53 0x12d425885090cc6) (w 0x1d8623d8a068ebf 0x1d8e23d839707ed 0x193433f82790645 0x1dce2f286a10d32)))))) (q (q (q (q (q (w 0x166c14c85e90649 0x62454e82b1055a 0x179c23b86428eeb 0x155c2ae84028ef7) (w 0x1dfe110869c8efb 0x1a0c4df83250555 0xa6c15647818cc2 0x23c416347838312)) (q (w 0x1fa41d587ec8f0b 0x2b7e3078644940f 0x24dc35d824506a5 0xeb43644afb8cf6) (w 0x2bfe081800c95fb 0x259a580c46b0b05 0x1ae42dc85e90366 0x2c0e2c9860f15be))) (q (q (w 0x2b74394834d06f5 0x9c413d8a808e53 0xdea540c37d06ee 0x2b741388b058692) (w 0xdfc2594b079502 0x1ca639483769613 0x24e2585c16112bd 0xfa2586c491091e)) (q (w 0x14fc2684b0f88b6 0x1a7410c88e29623 0x68c49d48e38d42 0x19ec35d4b13833a) (w 0x9ec13881fc962b 0x2c5e07586c884f7 0x23e258cc32906e5 0x115c1fe4b1b8a86)))) (q (q (q (w 0x230c31e4b1d88a2 0xae40ed48c38af6 0x9841b44b1f8236 0x2c8e13d878a9643) (w 0x3f4592c0050dc5 0x1c6c3b585e281fb 0x2ca614982bc964f 0x142c2544b2b81d6)) (q (w 0x2cbe2a18576965b 0x7cc1a04b318a16 0xd2c3e6433d867a 0x157c20143418f76) (w 0x2cd632c82bc9667 0x2cba59bc67f0d39 0x108404b4b2f8a1e 0x2cee0d085b29673))) (q (q (w 0x22ba59ec3bb10c9 0x32436748af8a6e 0x2d0632982ba967f 0x15ea5a1c19f057d) (w 0x3bc58b4b4588ae 0x2d1e033811a962f 0x1c8a5a4c5190af5 0x2d3619f8b4b83ea)) (q (w 0x13542574b4f85a2 0x2d4e338868e96a3 0x42c5254b5585fe 0x8ac11686ac9497) (w 0x8ac11686b096af 0x8a45a08b5696b3 0x1b343894b418456 0x1d2a5adc26b0e27))))) (q (q (q (q (w 0x2d76231874b8e1a 0x13225afc3350575 0xa445af4b618782 0x2d8e14b82aa96bf) (w 0xd2c1ba831b15d5 0x2d9e32b85b296cb 0x2da611582290581 0x1a4a5b5c22b0575)) (q (w 0xbe45a94b6d8406 0x2dc601a85b296df 0xaba5b9c60f1089 0x10d42d74b75863a) (w 0xc745b14b77885e 0x2dc60198b7096f3 0xaea38bc6c90e2d 0xb6c19f4b7b8652))) (q (q (w 0x2dfe307864a96fb 0x26825c0c44d0e89 0x3243644b83863a 0x12645a84b858e8a) (w 0xabc330869c96a3 0x2e2633a86ae970f 0x183c35e4b8b865a 0x2e3e1e085b6971b)) (q (w 0x12642594b918c1e 0x2e5617983649727 0xf9a5cbc5d70d31 0x10b43554b9980ce) (w 0xd925cdc5490af2 0x11741f44b9d865a 0x2e860dd82cc973f 0x7625d1c05513b1)))) (q (q (q (w 0x81c5b64ba5802e 0x2e9e29f885896db 0x133a5d4c3290d5d 0x3a45d5c3a30a7e) (w 0x2ebe33a86ac975b 0x12c45d8c41d0a75 0x2ed630a89369767 0x2ede19085ed1161)) (q (w 0x3a45dcc1970599 0x101c205885c9777 0x2efe337868e977b 0x1c3a5cec2f91739) (w 0xd9a5e0c24b04aa 0x6ec2dc4bc38666 0x9f45754bc58c26 0xdd25b2c34b16ca))) (q (q (w 0x1c8c1a14bc78692 0x2f2632e86be8687 0x2edc5e5c8f10d75 0x12642684bcd8cf6) (w 0x4fe09f84f8979f 0x1a7a5e8c48f0951 0x217c5754bd38cfe 0x9cc42f8ace97ab)) (q (w 0x6840ec4acf84fa 0x2f6633e840297af 0x183c567860f1459 0x135424c8b6097b7) (w 0x3a41d184ce96c3 0x2f7e308840297bb 0x76a5f0c67f0d35 0xc2c347419b8336)))))))) (q (q (q (q (q (q (q (w 0x15242a1871a97c7 0x15242a1874497cb 0x123e2478b2c97cf 0x1afa596c5090aed) (w 0x14642bb4be98886 0x2fb622c857a97d7 0x7f25f7c5210aed 0x217a5f8c27d04e6)) (q (w 0x19841564bf3976e 0x3a41d184d097eb 0x2fe628c880297ef 0x221a5fdc3bb0805) (w 0xc241b44bfd8932 0xfd401083ec97ff 0x300e0d081d69803 0x24dc602c2450c49))) (q (q (w 0x11d41f74c07962a 0x1f1a604c07d0722 0x42c2674c0b8bf6 0x12840064c0d8786) (w 0x17ac29b8882981f 0x2e7e0318b9e9823 0x262a609c0570235 0x2ddc2bc4c158cd6)) (q (w 0x305e01b83b496ef 0x17841c487310ed5 0x306e10780191833 0x307619781a50575) (w 0x2c5c60fc1a7057d 0x3086387870b0d9e 0x308e21684290b5d 0x96c1b44b7796ee)))) (q (q (q (w 0x309e0d782c4984b 0x16c2614c55f0991 0x19ac32786bf0bf2 0xc143464c2b8d1e) (w 0x30be22183d0985b 0x30c6298852b0805 0x15e24cec6cd1339 0x30d60af8c3388ba)) (q (w 0x25a61bc5e50d3d 0x2c605780b1003a 0xd9261cc15b1279 0x3a41654c3b8662) (w 0x25c0594c3d832e 0x119c2c54087810e 0x30fe22083d2812f 0x2932620c081025d))) (q (q (w 0x1a72526c85f0636 0x14fc25f4c438afa 0x311e29984b4988b 0x2c12394c34b0e51) (w 0x29d418b8add17e2 0x31263078ace94eb 0x2a4a625c5d70b41 0xf40954a93807a)) (q (w 0x41c2654c4d8592 0x314622083d0989f 0x17ec3584c538996 0x315e42f837698ab) (w 0x171c3ee4c599552 0xec0974c5b8faa 0x2a742ce4c5d8252 0x296652c884e98bf))))) (q (q (q (q (w 0xca407482cb032e 0x171c42c8c6190d2 0x63c2cd4c638756 0x17343ef4c658bd2) (w 0x31a62cb84b298cf 0x1662635c5930b35 0x9145594c6d8b26 0x31be24c84cc9567)) (q (w 0x215a638c3930969 0x2a0a56bc29715ae 0x2b860dd861d15c2 0x1aaa639c0470385) (w 0x3c411f4c758c02 0x10dc21c4c7781da 0x10e630083a5086f 0x1af435d8ab312cd))) (q (q (w 0xc6c4a74c7991e2 0x31ee44c87e0929f 0x31c2504c4df1411 0x8dc0e14c7d89be) (w 0x2c1a640c2cb18ff 0x2db41b44b0782da 0x11ec2c54c838612 0x19a2643c4d9190b)) (q (w 0x5542bd4c898b26 0xaac14d89fe9917 0x151c61c4c8d8562 0x324630b86bc991f) (w 0x160a649c4e1095d 0x16da64ac47b09b2 0x326630d8c97877a 0x1ada64dc1890561)))) (q (q (q (w 0x157435e4c9d8c1e 0xfba650c615193f 0x8740ca4ca3872e 0x3296045812a843b) (w 0x1a6a653c3c107e5 0x32a62f9867b063e 0x24b2655c6f502f9 0xe4c2d04cad8b26)) (q (w 0x32c6236858a995f 0x32ce26584410999 0x12c265ac5f10d41 0x12ba65bc4af083a) (w 0xf1c4324bb39766 0x32ee12f83669973 0x12d265ec66d1169 0x1242654cbf8a62))) (q (q (w 0x17942cd4cc18992 0x3316031811a9987 0x301635b8c050d75 0x1d7a65ec5471979) (w 0x1a723afc2a702ea 0xb9434e4cc78cbe 0x332e32f8cc09993 0x161a550caa10d41)) (q (w 0x54c1b24ccd82d6 0x11c41c783ee999f 0x334e2fd8ae699a3 0x190a66ac2810c99) (w 0x12840634cd78476 0x100a66cc1010536 0x160a04ec09d1166 0x17945f048b38ab6)))))) (q (q (q (q (q (w 0x336e11c864897c3 0x27266ec0810ec5 0x1d408283c319a2 0x334611185f6813b) (w 0x167266fc49d1231 0x15542834ce18b26 0x338e19883628a0f 0x339621e843f0d79)) (q (w 0x1a62651c0811945 0x105c20d84ad0cbe 0x33a60b5858a99cf 0xaf2675c30912ed) (w 0x33be1458ced8662 0x18ea678c49f1981 0x128427b4cf384c2 0x33d6234864a89ef))) (q (q (w 0xd9267bc6190c89 0xf442644cf982b6 0x33f6672864899f7 0x31c267fc1b903d1) (w 0x14642544c7189c6 0x236626b88d89a03 0x132a681c19703b5 0x198c2cc4d05893e)) (q (w 0x342633d8a4e9a0f 0x198c2ce821d0b31 0x342e23d83f6843b 0x40c686c0750259) (w 0x31360818c4c9a1f 0xb2a688c1970b65 0x22c1fb4d138696 0x345e29984ac9a2b)))) (q (q (q (w 0xb2268cc5331105 0x840954d1b836e 0x2ed62ae8bb49a3b 0x251268fc6ff0359) (w 0x164c5c84d218312 0x348e43e82be9723 0x133c26583cd181d 0xcac05b893a981f)) (q (w 0x349615d8c1d057e 0x349e0c482990551 0xf4a45ec26d1179 0xfb41fb8443007e) (w 0xcd419b88ca9a53 0x166410d89969a57 0x16cc11881a89a5b 0x164c4544d2f8b5e))) (q (q (w 0x1a2c20683e29a63 0x1e72699c5d908aa 0x39c11f4d3582c2 0x14644dc4d3781a6) (w 0x14b424f85069a73 0x119c23884028a0f 0x171c2e6884288e3 0x34f647889e09a77)) (q (w 0x3cc69fc87d0579 0x88417081fc9a83 0x78a6a1c69d0d32 0x30a200ec023003a) (w 0x19b44894023893e 0x3516187868e9853 0x351e04584e3025d 0x210c6a4c3c11479))))) (q (q (q (q (w 0x133a6a5caf30b92 0x167a6a6c10709b6 0x2d0c0be4d4f8bea 0x1c2c36786f501ee) (w 0x8343494d518e1e 0x130a6a9c30f054e 0x355607b82bf006e 0x24126abc429076d)) (q (w 0x191a482c3310a8e 0xd246134d59882e 0x3576284891e9ab7 0x2ff2467c10b119d) (w 0x6245c14bfd89aa 0x6d405f810e9abf 0x296e0dd8a5a9ac3 0x13026b1c7390ee1))) (q (q (w 0x199c15648ab9156 0x359e0c789c89acb 0x35a624c84d51231 0x1a7a6b5c60f13c1) (w 0xda428485d705e6 0x11840b1857b0c7a 0x164c5c74d6d84ca 0x35be20783e2971f)) (q (w 0x17e46b8c53f0d79 0x35d632f84d09ae7 0x5ac1bd4d778d7e 0x35ee18d885e9af3) (w 0x35f633685470d55 0x349a6bfc5210af5 0xf5c2b94d81862a 0x36160a789d49b07)))) (q (q (q (w 0x2aa44da885f14bd 0x24c43054a5f98b2 0x16e422183ce9553 0x361e039812498b3) (w 0x12ca6c4c5f90c69 0x185467a4d8b8726 0x36360c581ec99eb 0x348a6c7c3931a51)) (q (w 0x13944604d9181e6 0x285e2728a169183 0x4a4092808b09cd 0x12a42848c369b27) (w 0x365628b8b44986f 0x2b726cbc3a3128d 0x331c56d4d998c2e 0x1632663c4e10a66))) (q (q (w 0x137c2c64d9b887a 0x19444a34d9d88f6 0x15e26cfcb9b0852 0x1fc0974da18896) (w 0x13de08084f69b47 0x36962f584770c99 0x162a550c5351541 0x2b6a23fc16908fe)) (q (w 0x1aea6d3c49909a6 0x10946684da98cd6 0x36ae2718cde99a3 0x1d8227bc4dd09ed) (w 0x1064673476189be 0x33762728cdc99cf 0x1e0243cc52f10f1 0x137404e47818cf6))))))) (q (q (q (q (q (q (w 0x352e2e78d4a813b 0x10e26d6c25d17fd 0xffc24344398a9a 0x10042b444878912) (w 0xd4457044898aca 0x15a62918bbc8acb 0x2e0a21cc44f0871 0x35459f4ae18302)) (q (w 0x2e1c32f8c68967f 0x316a5c3c69d0d42 0x1540ec4bbd9512 0x3cc42d4c5b8346) (w 0x36be3a6876a98d3 0x26f26d8c41f0d41 0x3b42614db3883a 0x36de1d58db5892a))) (q (q (w 0x36e616882d30575 0x8ac4d8c9b10b61 0xeac2d74dbb845a 0xf8c2458b089b7b) (w 0x19ec3344b09897e 0x17b419086a09b7f 0x156c26d847e9b83 0x371601781a89b87)) (q (w 0x24e2076c0ed0981 0x1d442a84dc78762 0x127c2684dc98e32 0xff428884a89b97) (w 0xafa6e6c23f0d82 0x12a26e7c0f50526 0x18326e8c5231336 0x10ac1f34dd38462)))) (q (q (q (w 0x5fa4abc3a512ae 0x1bc40bf4dd58402 0x376608081289baf 0x376e270816b025d) (w 0x61c6eeca9d13ed 0x378650e87c29bbf 0x326f1c18903c5 0x379e0398de58f06)) (q (w 0x379c6f181b11bc9 0xc5445e89b51bbe 0x5643c44ddf9936 0x290e52185be9bc7) (w 0x3796230845d103d 0x13426cdcd9b0b0d 0x8c431d4de78ab6 0x194463a4de98452))) (q (q (w 0x18ec1038b2698eb 0x13c424b4deb8c6a 0x5760ae8c24892f 0xaf415d803301f5) (w 0x11c02584ce984b 0xec01f84ce9bdb 0x291e1e08a469bdf 0x37c6339854b0d55)) (q (w 0xeda6f9c87b0d59 0x15344654df58e7e 0x11b42014df78a96 0x198c2594df988f2) (w 0x15e420485769bf7 0x37fe27d85629bfb 0x380636787030355 0x20ca701c4fb0acd))))) (q (q (q (q (w 0x2062702c819195a 0x21bc1644e0788b6 0x164c0db85b89c13 0x383636186d49c17) (w 0x383e38586ff0351 0x190a708c45b0c75 0x2f02709c5eb08e6 0x38561b283690656)) (q (w 0x385e22683a507c5 0x254270cc15b17dd 0x195c2d84e1b88b6 0x387e0d08e1d857e) (w 0x2532710cca910bd 0x132a711c1a5066e 0x1932712c4a10212 0x38a623d8e278bca))) (q (q (w 0x14e26d8c41d1b61 0x38ae34d86a10cfa 0x2a2a6cccd9913c1 0x20c0064a8b8cca) (w 0x7ac00f81e49c5b 0x38c633086989c5f 0x2b663d88ad90f4d 0x38ce0b584db0b19)) (q (w 0x4146f68def0099 0x38d60838a12809b 0x270e15380171385 0x1804355842b0c69) (w 0x15341d284be9c6f 0x7d60fa83429c73 0x1d121a1c3cd0b75 0x182271dc5450a82)))) (q (q (q (w 0x6bc4aa4e3d845a 0x1afa71fc2cb0f0a 0x88c04a4e4191e2 0x3441c089389c87) (w 0xe9424684a901c6 0x840974e45875a 0x138c25a4e478742 0xe5425a4e49872a)) (q (w 0xa2c07982bc9c97 0x393e6f088589c9b 0x12c2728c03f079d 0x12c2db4e538cce) (w 0x1ce41db4e558b72 0x1d043a24e578e8a 0x396e08382c89cb3 0x25322d4c5a90575))) (q (q (w 0x146c2bd4e5d8342 0x39860ac857a9cbf 0x76a731c5db1195 0x31cc1634e658342) (w 0x1aa41604c73858a 0x39a61d583e29ccf 0x37d2735c3a30b79 0xe8c4e94df5847e)) (q (w 0x19644c749d3859a 0x283c2cd4e6d857e 0x39be24a865a941f 0x1302738c7410cb5) (w 0x273415d4e7381ea 0x3cc59a898e9ceb 0x23ee47d84ca9cef 0xb0273cc5090951)))))) (q (q (q (q (q (w 0xc043884e7b897a 0x21844274e7d85ea 0x3a060b083669cff 0x3a0e0d08b671255) (w 0xed4742c23f0e7d 0x22ee36288ba9d0f 0x1aa52cc3ab14b1 0x3dc53d4e0d9c1a)) (q (w 0x1bd43854a7b8766 0x19bc288868a9d13 0x6845b382ba9d17 0x3a3629f8e7496cf) (w 0x1b1a747c1a10581 0x39ec73a4e9181a6 0x39ee0d083311d06 0x1a32749c04b07a1))) (q (q (w 0xcc46694e958cda 0x3a662868a569d2f 0x3a6e42786551b79 0x167a74ec06f0259) (w 0x2c5c3854e9f82ea 0x318e2a38c629d43 0xaea751c28d054d 0x2d7c5ad4ea58522)) (q (w 0x152430286aa9d4f 0x8fc399838a9d53 0x3ab62888bd09d57 0x15ea232c74b08c9) (w 0x1d2e22983e9081a 0x9a402e80570e2d 0x3abe03383e88e2f 0x1b22758c22f03b5)))) (q (q (q (w 0xd8a759c70b033e 0x3ade1948eb584c2 0x3ae633784ed0d15 0x1a3275dc11510b5) (w 0x1c2a75ec67105fa 0x80c4654ebf8c06 0x3b0e02483ce9d83 0x18ec762c2070c69)) (q (w 0x25960b089649d8f 0x15ea764c52113a1 0xbc7364ecb8a2e 0x1bf2766c0f30062) (w 0x102431a4ecf8e0e 0x6aa768c5d90d16 0xcb43874ecf9d9e 0x29844384ed38666))) (q (q (w 0x3b5e2468dd09dab 0xb0276cc0210969 0x97c4e54edb832e 0x3b7e32785b09dbb) (w 0x2962770c5fb1476 0x14745f64ee38342 0x3b9607b86c897db 0x29ea773ccab0e15)) (q (w 0x8d42d84ee9834e 0x72c1534eeb845e 0x3092776c363129a 0x13746524b25964a) (w 0x3296107863c984b 0xedc018803703b5 0x10d4215863a9ddf 0xda41838ed29de3))))) (q (q (q (q (w 0x3bd600d81dc9de7 0x3bde1b3814306c5 0x355a77cc42f0985 0x3dc11f4e859d0a) (w 0x3bf61d984c29df7 0xff41c484ed17a1 0xb4c1b14eff8e66 0x299a14ac29505ae)) (q (w 0x153425f8f018862 0x3c166ab84be9e07 0x3b4c2a68e3d175d 0x14445df4f078e16) (w 0x3c2e3a985509e13 0x6b2786c4ed1709 0x3c3e0ec81dd0452 0x762030c06103b9))) (q (q (w 0x1c7c19f4f11806e 0x1a7c33586aa9e27 0x76c0f781ac9e2b 0x6b67878dd502fe) (w 0x1f2c787c31d06f9 0x3c66203857a9e2f 0x76433a85ad0d59 0x1be46ea8bc106be)) (q (w 0x82435383629e37 0xa542d5817f0cb6 0x1be478d81db03ba 0xa5621786cf1bea) (w 0xd942d382d30cb5 0x2f047698675175e 0xcc43564f1b84aa 0x19e633c865a9e3b)))) (q (q (q (w 0x1b3c37e86f90359 0xe046fa4f1f8d8a 0x39ec160819f07fa 0x130c217854b0662) (w 0x37540ec4f21891a 0x37d437c81a11cca 0x152c1fe4f238d9e 0x7646ea81da9e4b)) (q (w 0x36266c486bc9e4f 0x3ca600a83d90d81 0x3cae6f985ad0581 0x1ee2779cef306cd) (w 0x3b5c1fe4f2d81be 0x3cbe2a5854d0cda 0x15ea798c4070d81 0x17942414f3382c2))) (q (q (w 0x11ec1f64aa19542 0x100a79bc4e51e6b 0x1c140d64f398aae 0x3cee2c887430de2) (w 0x75a79ec2970591 0xe9449c4f3f82fe 0x5ac78b4385870a 0xdf46bd837a9e2f)) (q (w 0x347e68f870a9e83 0x395a77ac0151de9 0xd2c1634f438862 0x3b845608c549e8b) (w 0x3d260df85ba9e8f 0x254e34e895306ed 0x2ea63358ba9058d 0x24e27a5ca3f058d))))))))) (q (q (q (q (q (q (q (q (w 0x3d3607185130a4a 0x1b1a5d2c0111749 0x5c0ee4f4f81c6 0x2dc7a74f518022) (w 0x216c24684bf006a 0x52c0a28e149e9f 0x1e227a9c0e30d9e 0x2dc7a94f5582d2)) (q (w 0x216c24684bf006a 0x3d4e06c87bd1e9e 0x29ca521c5931485 0x29ce24684a7063a) (w 0x4a41d284e51041 0x20fc3d9816b1e9a 0x12fc01a852714e6 0x216c7a980e9016e))) (q (q (w 0x1b1a539c0d9091a 0xe227abc4bf006a 0x3d6611f8733070a 0x2e2c1988bc11ded) (w 0x2dc3678f570f7a 0xd453984a90032 0x36442d848d097e 0x3d7611a870a9eb7)) (q (w 0x299c42c8b550626 0x12347ab4a7d94fa 0x5ac54a4f5790b6 0x2de43d187fd1ebf) (w 0x936126870a9ec3 0x3c3a7b1c0d90f39 0x3d9e3e28f6582d6 0x16fc092816b1075)))) (q (q (q (w 0x8ec11b804f0342 0x9ec14381dd03ae 0x3d9c1248bf1042a 0xaac0ba86650532) (w 0xc747b08f630562 0xe8c42d80e901b2 0x3da67ad848d097e 0x3d727b5ca7d0f65)) (q (w 0x299c42c8b5516da 0x29f653e883e9ebb 0x3c9c1c282b911f1 0xd436786f90702) (w 0x23e642d848d097e 0x12a447c8f5d1041 0x123425f80350d92 0xae442c4f5d90b6))) (q (q (w 0x23e47ae882103b6 0x4a409284e5009e 0x12a442d80e902d6 0x3dac7ab8a7d091a) (w 0xd43648f5b1ed2 0x2dc25484bf0032 0xa8c06c848d10b6 0x39c7484a7394e6)) (q (w 0x29ce53987b894fb 0x10c4748c67307f9 0x7727abc6b10d5e 0x3945394f5b840e) (w 0x3c7e00c8f1e94e7 0x123425f83d911f1 0x2a60548e0c91f3 0xcd45c44f5d83ba))))) (q (q (q (q (w 0xa2c0bb886a9ed3 0x3db6335869c9ed7 0x12a42b988f91e61 0x123425f80350a36) (w 0x23e67a7885b016e 0x1c6c12c87771c79 0x3d5c21886750e22 0x68428b86b10d5e)) (q (w 0x12a42478b590572 0x6400b8f5103b2 0x3647a788f90022 0x29cc24684bf10b6) (w 0x19d416886ae91f3 0x23e607288f894e7 0x39627abc60f15c5 0x19e27b7c3a50756))) (q (q (w 0x19e61d28f6f0e36 0x1c2a7b8c7490cb5 0x178a7b9c259049e 0x14443a24f758826) (w 0x95c1264f778a46 0x95e2f285a0849b 0x9341148e0d03b1 0x3a8a7bcc6c90e16)) (q (w 0xf6478f4ea385fa 0x2ad41554f1f8756 0x2a40ed4f7b852e 0x3df67a684a88153) (w 0x1b1a7bfc2f706c9 0x3647a74f81816e 0x3e0e34b859e9e9f 0x12a47c2c40f0d25)))) (q (q (q (w 0x3dde3648f771b9a 0x2a347c185930f8d 0x3e0e2c98f829f0f 0x3df60ee83d91ef9) (w 0x1e727c4c66f1c89 0x101c054814f024a 0x68402784a90d82 0x37d479180991e9a)) (q (w 0x1b7424684bf01d2 0x216c07b80f50d92 0x3e3616d865a9f17 0x3d9c41f4f8f8576) (w 0x3d9e3d6880d0fd6 0x196c0b282dd0299 0x29c15c82b706c6 0x12a41ec83d71e4e))) (q (q (w 0x82c0f780991e9a 0x1b747be817f0412 0x1be436486ef0dce 0x19dc1c246dd8d9e) (w 0x3c9c15b865b1782 0x3d4c25483d90702 0x1d2436e86f906b2 0x3941d286cf0756)) (q (w 0x216c07a80f7097e 0x3df624680d91e9e 0x8147c8c1650299 0x19dc385824d0406) (w 0x66415b865b05ba 0xf641c083851e4e 0x1b747be8f4d0952 0x3941d283ab0e92)))))) (q (q (q (q (q (w 0x1bbc373848d097e 0x3d436786f90d92 0x3d3c42d80f701b2 0x6840f78f3e840b) (w 0xfe42088df51f16 0x1be424684bf0d82 0x216c07b80f50d9e 0x196c0f8874e8dbb)) (q (w 0x3d743a482b702fe 0x10a421983b10152 0x52428981451e9a 0x123425f86dd0952) (w 0x3d436786f9047e 0x1b02054c85b01ee 0x3d4c79184a907f2 0x3d41ac825f1c1a))) (q (q (w 0x39410280a901ee 0x3d3c42d848d097e 0x5320a4c0d911f2 0xa446dc82bb05b2) (w 0x68470680a1049a 0xfe42088df51e46 0x28636484a70d82 0x1ef43ce8f170f71)) (q (w 0x2a412481491ece 0x23e407280d9040a 0x19bc09f40a99e9e 0x4fe293848d1e12) (w 0x3ddc0d083131e7d 0x1b0405083f91dde 0x149c254813f1c8a 0x123425f80e50152)))) (q (q (q (w 0x1b3c37c823f0e7e 0x216c07b80d901ea 0x194c34540a19e9e 0x28607180a08153) (w 0x1fba09fc2571021 0x5263f987f1111a 0x3e02102c51b0141 0x223a16cc0350032)) (q (w 0x38320a4c14911ae 0x101c791857502b2 0xb646c186c107f2 0x12a425f8019006a) (w 0x364246885b016e 0x28610280e50142 0x20042f988f11629 0x81633d88770d32))) (q (q (w 0xe1216cc3e70711 0x23321c2c381075a 0x86c575893705c2 0x10ce33d8a8d04ae) (w 0x3c42289c4e51909 0xb40ec46dd8062 0x1b7636e84c30066 0x130a373c34b1629)) (q (w 0x6846fa46ef81ea 0x66a47cc4bd057e 0x1c6c46580591782 0x92c366419b92a2) (w 0xcc2f081db0ece 0x10d42618cf3005a 0x66e0cd842f0856 0x16e2642c19d0b69))))) (q (q (q (q (w 0x1aea6c1c5930c1e 0x103c0cd4e458696 0x12345b78f090d26 0x10bc07c84c28337) (w 0x34dc00283fd0dc6 0x3e606980e7091a 0x1b8e1d6805907c9 0x130c55583d90359)) (q (w 0x97c0ab8ef2835b 0x1a942fd8f709de7 0x3c4610681dc8d4b 0x3c9c1c487310df1) (w 0x130c016803307ce 0x3c5e000842f0856 0x16479380330985 0x1c6c4a886f9075a))) (q (q (w 0x3bda791c0011e2e 0x24345644f3f8652 0xa5c7a7ca21137e 0x1fc43d98803109a) (w 0x1be438181ac9ea7 0x2f343e441ad816e 0x1b1c78f84c29ecf 0x1eea78fc019091a)) (q (w 0x1f347a987b91ece 0x19ec79f86ba9ecf 0x3dc678f86c09e7f 0x3d9c1308f3f0f99) (w 0x1f9a79fcf530a7e 0x3d9e3f987e50dce 0x3d843fa8f7b1029 0x14fc7a98f3f1ece)))) (q (q (q (w 0x1c6c0d68f1e9e7f 0x123400c83811e46 0x3dde00c8951035b 0x7727bec65d0b31) (w 0x1ac1db82951e36 0x1b5439b8ef30986 0x1b0c36286cf0d8e 0xab406881750dba)) (q (w 0x6b424682970a9a 0x1eec2a5854d0032 0x6b60688f4c80d7 0x123415681750dba) (w 0x1eec24684a9052e 0x1ee479f854d00d6 0x1ee47b087bc80d7 0x28406c87cb00d6))) (q (q (w 0x56c2bd406b81ca 0x15147bb8407052b 0x12a2779c4a70a82 0x12347798f1b8a36) (w 0x1eec5bc87bc9de7 0x1ac3e587b91de6 0x1ae07280a101b2 0x24da779c6a70cb5)) (q (w 0x210c79fc9430c3a 0x3d8633d869d10ee 0x164c7c5c5e50b31 0x3e4e7b088471096) (w 0x29747c982611de1 0x3e5629f842f086a 0x203a594c0f51651 0x3cfe44c888b1e7e))))))) (q (q (q (q (q (q (w 0x3bce1498ef31651 0x76255cc8d71571 0x373c11f801b002a 0x3e5e1308ef68037) (w 0x1fcc3f68d830fdd 0x641c28df49f33 0x3e7600883e89f37 0x1ed44208f5f1029)) (q (w 0x5ac52683769ebf 0x32a442f8b149f3f 0x3e7a7d1c80d1f43 0xc47934fa5863a) (w 0x130a7d4c19f1f4f 0x1b1407b819f1f4e 0x17cc0ca4fa78de6 0x3eae07287b8832b))) (q (q (w 0x3d847d6c2610c79 0xeda7d7c3d71556 0x6c39a8fb18342 0xe2437d872b1f52) (w 0x3eba39ac3fb1dfe 0x3bfe33d86990bae 0x3e1c1578f831085 0x2f047cb81dd02ea)) (q (w 0x3c9c1448291056a 0x1b3c3a186f10cb6 0x641bf823f0d86 0xeb477f80d10cf6) (w 0x3bfe1ec848d1556 0x18f40ee85d71d3d 0x3e2c4254e9f84c2 0x3bfc42385931d3e)))) (q (q (q (w 0x1cd41eb8aab07b2 0xdfc29f848d097a 0x1af274fc4f30032 0x16cc2fc865716f6) (w 0x2bea77fc1a114ba 0x5d41578f838632 0xa4415b8bc103ae 0x3bfc3a1865b0512)) (q (w 0x1b3c11f83590566 0x28429f8019016e 0x1f3424684c301ee 0x39405084f31d3e) (w 0x3e1e1c083b69d3f 0x373c26181a11b92 0x3e9c39d800301ea 0x3a7c2a887510ea6))) (q (q (w 0x6407280a1091a 0x14d429684029d3f 0x109c7ca87c51f17 0x284035837f1d3e) (w 0x14946e44e9f9f56 0x3e9a7cac4ed085e 0x13b42a8875101c6 0x12a47ca84c3016e)) (q (w 0x3d843e64faf891a 0x10ac21a8a5d19e6 0x12a42848f951f5e 0x1ac29f848d1d3e) (w 0x3a7e7d580a101ca 0x3c84160819f047d 0x3c1a790c3311652 0x1b3c77b824b04aa))))) (q (q (q (q (w 0x3c8407b8f970d92 0x123400c8fa70ede 0x3c1e73d83311652 0x3c860a5814506c9) (w 0xcc47838f618952 0x65c6c14f95891a 0x3e5474f87ca9f2f 0x3a7e05080e500d6)) (q (w 0x3e5649b861b0805 0x3e543d78fa5101d 0x3d7c7d185351f2b 0x18e27c9cf991f26) (w 0x1c2c7c98f731e22 0xa440cb81991ba6 0x1d0c378865b1e4e 0xf6411f86c90d86))) (q (q (w 0x13cc39a83ad07ae 0x1d443b7855109d6 0xdfc29f848d1f4e 0x18e67af87f287af) (w 0xf5e00c80d107ad 0x373c00287351e15 0xf5c0d083b31556 0xf5e00c848d097a)) (q (w 0x52429a8f950f71 0x8240a641498cf6 0x3dcc0eb817f0416 0x1943e281650292) (w 0x196c14882b71e4e 0x13ac27984f50d82 0x1d0c378855107f6 0x1b2436186ed0ea2)))) (q (q (q (w 0x2dc07b8fa7047e 0x12341eb84c31dfe 0x18e400c84a70a7e 0x1ee47c58f3e8293) (w 0x109c2178eff0f8a 0x52629f86390292 0x82e3f6888918d9 0x2da4126820116b5)) (q (w 0x3ea477782910dea 0x3e6c1c28d550dba 0x642468fa70e6e 0x1cf47c3871a87af) (w 0xf5c0018ef30e92 0x12f42a6854b091a 0xa4437a8f7289eb 0x1cdc6aa8fa91dde))) (q (q (w 0x3e9c7cd83851e17 0x18da1c2c019091a 0x1c2c7b9871b0bba 0x1aa419a87490e82) (w 0x373c5948ef30332 0x152c24684f5070a 0x1ee227ac1490a9a 0x18e43de8ef39132)) (q (w 0x2840a484a90a12 0x3a7c246806b01b2 0x5260e480e50d12 0x130c07b80b71e99) (w 0x12a405081490a9a 0x12340e4868900d6 0x3cfe148865a9e23 0x1cf438787470cea)))))) (q (q (q (q (q (w 0xedc5b482590e6e 0x37d27a6c0011ea2 0x3c2e7a68fa71e16 0x37ca7a6c6e30359) (w 0x19ac304865b056a 0x1cf455c87470eee 0xedc0ec8b690e6e 0x400880171ea2)) (q (w 0x2da4100870a9573 0x3ea477782910dea 0x37d439b8d550dba 0x3d347858ab91f4e) (w 0x12a428481490a9a 0x3a7c78884bd091a 0x284072868900d6 0x1fa255cc0d10392))) (q (q (w 0x1f9c66684e51e9a 0x142455c87eb0f42 0x39429f848d0952 0x15343448e9f01b2) (w 0x2ae60e480a10292 0x18f435282911ee5 0x2d7c1264f0b8c6a 0x73e3648e0d039e)) (q (w 0x3de412682031f21 0xadc32d867505ba 0x1b246ea81cf1e4e 0x1b0c37880050dd2) (w 0x3d740a1821296bf 0x6640e680990e1e 0x196c33a86a70576 0x2dd409f42138d9e)))) (q (q (q (w 0xa2415b81d702ea 0x534053816496eb 0x21ac0cc82090132 0x19d416e81dd03b6) (w 0x2d7c5ba865b0426 0xe0420784111e16 0x129c1bf83fd080e 0x1ba436786c9047e)) (q (w 0x26600c80b7000a 0xff4203840f1e15 0x1bb43a180990416 0x8fc36486cf0db6) (w 0x130c05b80f71f4e 0x2ae41bf801909ea 0x364072806b091a 0x15342a586891d3e))) (q (q (w 0x2660e480a10292 0x23e415d86a914b9 0x4fc18e82af0512 0x73c78581d702ea) (w 0xff42038381081e 0x15342a58e9f091a 0x1b2400d837f0292 0x1b0c3788f270d9e)) (q (w 0x2640d08dcf14f6 0x36405080e50032 0x29e0e4868900d6 0x1fa478585130fdd) (w 0xff42038381081e 0x29c3f587a111ea 0x6400d86c90d9e 0x364072853f091a))))) (q (q (q (q (w 0x5242a6854b1d3e 0x68453d8dcf0142 0x724344806b0132 0x29c0d684a8814f) (w 0x153404c81a114f6 0x1ac050848d0292 0x3e3a04cc1c90d12 0x2dd432d40a78522)) (q (w 0x3834053874f049a 0x1b2411f86891e4e 0x77209fc6c30de2 0x5340ac8e0d04d6) (w 0xb740f882d502fe 0x66415b865b0e9e 0x1ba411f8689027e 0x1636186f1000a))) (q (q (w 0x18d431e822d0c19 0xe042078411000a 0x1d0c1fe84c3080e 0x151c2a2823f1f36) (w 0xdfc05080990a82 0x3e9c3b78715094e 0x394344806b0032 0x1624681c901b2)) (q (w 0x3dc261838507ad 0x1ac072848d000a 0x2642a085450d12 0x196a002c1c90142) (w 0x1d1c393813f96fa 0x19e20a4c7370e7e 0xedc1c08f6f1f1a 0x2ca426181990292)))) (q (q (q (w 0xc07a80b91b9e 0x39424687b9000a 0x151c2a2868900d6 0x72405080990a82) (w 0x195c11a82ba800b 0x68452e85b30c16 0xe047308e0c8293 0x15042a283fd080e)) (q (w 0x6c25380a10132 0x29ec36186f11e4e 0x68407280d91b9e 0x724344806b0032) (w 0x2642468f1b000a 0x56c78c83fc800b 0x3bba0b2c019047e 0x101c1c0857b06be))) (q (q (w 0x67c79184c30582 0x3e9c39b816501ee 0x1a2403580e5091a 0x72405085410a8a) (w 0x642538099000a 0x1d1c3ad865a839f 0xedc1c086788417 0x130c195820b0e6e)) (q (w 0xc07a80b91652 0x1a24035848d039e 0x2642a085470a8a 0x73e00281c90142) (w 0x3c6a105c2b50cb5 0x73e04c848d039e 0x3c9c20383e10d81 0x56c37884a90af6)))))))) (q (q (q (q (q (q (q (w 0x29ec5d286c30a36 0x140e781a11b9e 0x1234344806b0132 0x2ca2002c1c901ca) (w 0x8fc0cc80b9027e 0x6e39380190036 0xff471d87411e46 0x2662a085470a8a)) (q (w 0x4fe34981430af5 0x14203840f0f96 0x2842468099094e 0x4fa04cc1c901ca) (w 0x3ddc09fc407081e 0x39406c809900d6 0x72405085410a8a 0x8340bf4099894e))) (q (q (w 0x26468087ca839f 0x1c2204cc005091a 0x1bdc2c8865b05a6 0x3ae478481cf0de2) (w 0x1ac06c8f7709e6 0x3c5c36e80030032 0x12340e480a101ca 0x196c1ec8f3a8427)) (q (w 0x3c7c05b80b90986 0x6407280d9091a 0x1cac2c8865a849b 0x9346e683890172) (w 0x2842468f7709e6 0x72403580d901ca 0x3be205cc2130032 0x28410980b91f02)))) (q (q (q (w 0x12340e480d90032 0x84e0168f268173 0x375477784c30066 0xedc261424d8dba) (w 0x1bcc39d824d1f02 0x25642a887510ea6 0xfe41fd8381081e 0x28406c848d0172)) (q (w 0x129c0e4806b01ca 0x18f205cc0990032 0x9ae31a860d049e 0x2e416ac5270951) (w 0x1ae0e4848d00d6 0x3c8c26183ad0e69 0x394050848d01ee 0x83c2f040b98392))) (q (q (w 0x49216ec68b1e12 0x73c0eb4385912a 0xf8416e8f7304d6 0x13cc07282b71e4e) (w 0x9ae14881c90142 0xc4c348820d1eb5 0x3ca479381990e1e 0x196c148826b0986)) (q (w 0x1d0c1fe86f109e6 0x1b3c360876d1e5e 0x2e411f86c90d86 0x3947d3876f0142) (w 0x1e7205cc48d0392 0x255c02787bd070a 0x3c5c26186c101d2 0x123406880b9085e))))) (q (q (q (q (w 0x72405080d901ca 0x64253806b0132 0x6a05cc0050f96 0x1bcc3a3873b049a) (w 0x15443a887530eb2 0x25643e5401b8032 0xfec1c0840f0036 0x28424680b907f2)) (q (w 0x26400281c901ca 0x26d200dc4a700d6 0x5ac7cf837b0476 0x26629387ca80d7) (w 0x123400d84a9000a 0x2e63388f3e8037 0x1a2c34783130bc1 0x1d9c5b8896d0c9e))) (q (q (w 0x8fc55583ab00b2 0x4fc1fe89510e1a 0x2842a0854501a2 0x340400c85190392) (w 0x9240eb413f891a 0x936158837302ea 0x143e5813f0035 0x9341798f08827f)) (q (w 0x3dc2135c8950682 0x2846e4826b0346 0x3440e480d901ca 0x123429384a901c6) (w 0x68c10984c284d7 0x84e37986c50766 0x1ed43d18b650f61 0x15441fd853f04d6)))) (q (q (q (w 0x38c10987510142 0x72407280d901a2 0x22543ce426b891a 0xbcc589824c85bb) (w 0x3ae47848b550bb6 0x149c050855104d6 0x34407182130ea2 0xb741a0848d01ca)) (q (w 0x130a109c1c901b2 0xfe42178f171f02 0x6c10987bc849b 0x149c254824d027e) (w 0x36405080e501c6 0x3943dc848d0392 0xd2c5388c728427 0x3b5c7bb424d852e))) (q (q (w 0x84c2a5854d0cda 0x36424685270952 0x84e0e480e50142 0x1ae526806b0d79) (w 0x2d5415d85ff067d 0x16cc21a86570292 0x15420a4c1a114ba 0x52421783ab0e6a)) (q (w 0x1dbc3a8871f027e 0x28411f8f2f1f4e 0x3945d285270952 0x6846e78a7b0392) (w 0x1f2c24682130036 0x9241b94005800a 0x594641819a8037 0x1514068815b0616)))))) (q (q (q (q (q (w 0x1428c80a10a82 0x123468080190392 0x103c7918f70827f 0xc2c2548f090d26) (w 0x123406880e30a4e 0x72406c80e50142 0xae40eb4149800a 0x1bc45e081cf1dee)) (q (w 0x10bc36186cf0986 0x1d4432985511aaa 0x3e9c784868f0d26 0x38c2938b550616) (w 0x394050848d01a2 0x52409f80050392 0x52478382d4827f 0x394050848d027e))) (q (q (w 0x1c3a09fc0050392 0x3c8c0b24149865e 0x15ec254840701a2 0x394246815b0a36) (w 0x3a7c05085410a8a 0x1600281c9027e 0x3902050cb650f45 0x227463c413f9566)) (q (w 0xa2c6aa4165852e 0x315a109cd370337 0x3d041368277136a 0xe160458d0a84d7) (w 0xf5e2bd8d951c35 0xbcc1568a8b0d25 0x317a1eccc9b0312 0x3643d644118312)))) (q (q (q (w 0x12a41bf83d889e7 0x326c18d8bd489eb 0x19e6796879c8b23 0x217a348c5e910bd) (w 0x1b6e1bb837d04ee 0x9aa36ec0050f6d 0x12a400c83d7029e 0xf5e24685450a82)) (q (w 0x20fa035c16b00d5 0x1ac24683d709ea 0x16443e4406b8a7e 0x270a035c53f00d6) (w 0x1ac7d543d79aa6 0x1682035cf630dba 0x1f3227ac1850bd2 0x2baa035c7bd00d6))) (q (q (w 0xa6445e459191e2 0xc7415882ab11c2 0x1bb65f988d28dd3 0xc5c42f88bd06f5) (w 0x1bb237bc6db063e 0x23d437b46ed863a 0x1b743748faa8e13 0x39431c470d80d6)) (q (w 0x360445e47358226 0xd1445e47439e1e 0x2c123a7c37d06ee 0x1d3c18b8add117a) (w 0x1c3450e87348e9f 0x1ae3de806b1ec6 0x1afa386c29915f5 0x1cd63308299119a))))) (q (q (q (q (w 0xa741788d610589 0x84a178ce3f03fa 0x320c3874213891a 0x34c14583d68eb3) (w 0x1d621ebc3050336 0x2dc4697475996de 0xa9c6a98caa8eb7 0x1a3c20786531c76)) (q (w 0xd92435c3050d26 0x1d663ac83690456 0x200c44ec3050d25 0xf6440148cd8fca) (w 0x12a41bf841087b3 0x1b74470c48d0823 0x293632982a691f3 0x23e43dc886b0f95))) (q (q (w 0x12342548019000a 0xf643e8486b80d6 0x1234254837f000a 0x285c042878e87b3) (w 0x1a46c9812512ae 0x1d640ab86dd029e 0xc2c36186cf0daa 0x130c07480b701ee)) (q (w 0x1425b84a5085e 0x44c24684a90032 0x37241858f088dab 0x21ac03583d90daa) (w 0x275a1eccf630f96 0x1f8424684a9081e 0x1ac00283d911c2 0x194c36582a687b3)))) (q (q (q (w 0xc14365c5d70d1e 0x12a41bf87e5119a 0x1b56246806b07b2 0x1b543dc848d07ad) (w 0xf5e03583d9000a 0xa9c4e1820106c5 0xbd4180870e8dab 0xf5c07287f08eb3)) (q (w 0x3d3c3f143d787b2 0x34841eb8297000a 0x1a3a1eccf6307ae 0xf643dc48cd949a) (w 0xb439882d887b3 0x10ac0be84c30df2 0x37246a982a7085e 0x1a3c78480f90ca6))) (q (q (w 0xf6444e8305081e 0x12a400c8f630226 0x21ac0358005091a 0x2b4a07cc3d70566) (w 0x1f2a16cc4e50116 0xeb426140f981f2 0xe16272838487af 0xd640c4870d0559)) (q (w 0x1ac29f86dd0f9a 0x19ec09f406b81f2 0x1f8c4df8c7881f3 0x1ac6908297000a) (w 0x1af2035c7b90a7e 0x3dc1eb413f8bf2 0x1ae072806a87af 0xf662bd84610f0d))))))) (q (q (q (q (q (q (w 0x1aa435c1891341 0x26443ce48e18a36 0x1eec2928dc9085e 0x1496470806b09da) (w 0x255e3e58f831115 0x31ec3e9499182d6 0x29c644c87bc93af 0x275c538826b1025)) (q (w 0xd644ab49d7800a 0x149c3e2899113ae 0x238403585090a7e 0xa0c0f545258a4a) (w 0x255e17c836491c3 0x1aa4c8c18919c1 0x23c461349d78a4e 0x5960b287ca94e3))) (q (q (w 0x29ee04584e50255 0x14fc29289d702c9 0x1ae3dc806b0a12 0x7f20b2c10311bd) (w 0x19e2292c26f04f2 0x1b9c3de48df8546 0x1f34072806a8dcf 0x275e56687bc80d7)) (q (w 0x6401a8ebb0d8d 0x2dc25484bf0aee 0x1ac28d848d10b6 0x9b413b82f08d8f) (w 0x1e72178c34b06ea 0x1ac3638a8b98d2 0x15dc0a78d928d8f 0x2ae62b584b7094a)))) (q (q (q (w 0x2c544f084450ac5 0x2c164788e3e95a7 0x146c42d80e91571 0x1ac36386dd1573) (w 0x193411d89428d8f 0x17ac2398e130d36 0x2d7e10d86a09627 0x275a5bac0d90f45)) (q (w 0x216c3dd87b901d2 0x275e0358a8b00d6 0x1b743de889504d5 0x1fa2545c6c713ae) (w 0x285c34784bf1f12 0x1b6c1798527091a 0x1f9c3f587090fe2 0x275c36e8a8b11ea))) (q (q (w 0x3d6236dc6c700d6 0x1a4c347840f0cde 0x12a405b80e30616 0x216c24684bf006a) (w 0x23e43dc47098a4e 0x23d60898f528fd7 0x1eea47ccaff1005 0x1b6c38488f51ef6)) (q (w 0x6b236dcf6300d6 0x29ec3df8709874a 0x3a407b84bf0f6e 0x12343e286db10b6) (w 0x1ac3638f63000a 0x1ae07287b90fd6 0x2572363c40f0711 0x29f236dc55d0aae))))) (q (q (q (q (w 0x1f1a3f5c03501be 0x100a47ac3ab1a62 0x1ac3e649d788f2 0x29f62ff863a80d7) (w 0xd9a545c2971a35 0x22a25bec32f04a6 0x272a454cd1b0cca 0x8bc0d54bf384ca)) (q (w 0x317e6e78b2918af 0x37f463b842907f9 0x45406e85791662 0x151c42d879d0a8e) (w 0x31ee246806b128e 0x1b74655cacb1935 0x2a52680c7b900d6 0x34be06c87b305ba))) (q (q (w 0x34be69780d90f49 0x35863fe8b79107d 0x1f2a6c9ca950f95 0x340469747438e86) (w 0x1aa63dc7b918f6 0x151c44a8d931956 0x22f40f64cab80d6 0x1b72680c1891b02)) (q (w 0x1ee43de8c7b1956 0x1b7455c88949957 0xdca55cccab18f6 0x49456582b103c2) (w 0x216442d832901d2 0x31ec6558ab900d6 0x1b7455c87430dba 0x6c403981e283c3)))) (q (q (q (w 0x1ee40f087bc8e87 0x2ae6007823e83c3 0xe1c1db87090951 0x1c0c38c86c50e7a) (w 0x8c401b81ab0dfa 0x130c6f982c10b5a 0x11547ce4709891a 0x1de41c383b70c12)) (q (w 0x1c1438c86c50e7a 0x8c40d586fd0e06 0x39d433984310b5a 0xcc445a80f50d62) (w 0x123425f8035000a 0x1eea1c3c06b10b6 0x1c2263dc6dd1a42 0x2ca42a6854b000a))) (q (q (w 0x1ab2002c06b0662 0x6b420847098c06 0x1436e80f7091a 0x1ac2a68c7b03c2) (w 0x1ae4778942800b 0x784002838718f5 0x295470540058f72 0x39400241ad9a62)) (q (w 0x78610682a6800b 0xe1e3568e3d06c5 0x18da208cb5706c5 0x17947be46dd8c06) (w 0x1c1c4ed4c7b90ee 0x1ecc63d87b093b7 0x240e48188a89957 0x231a697c0730019)))))) (q (q (q (q (q (w 0x10241f14d9395ba 0x316662c85ba9bab 0x1ee252aca550b71 0x33440144e139a42) (w 0x3d2c1aa4cd18b42 0x26d270dc297137e 0x14fc5624d5b9ab6 0x356e14b8d5a9c7b)) (q (w 0x7aa71fc1811341 0x6144e44e9f9ca2 0x238604488e09d77 0x26b2777c6130b71) (w 0x18643244ef982c6 0x250c34b826f1e0f 0x3c3e20583e29e17 0x3c466c088bd1ec9))) (q (q (w 0xb6278bc9c903f9 0x3c5a16cc08b11b6 0x8dc4a18d271532 0x22c46dc1e903da) (w 0x1fc6974d278312 0x26a64d4859a9e2f 0x2bea78cc6c91c75 0x2bee1588319063a)) (q (w 0x3c5c46dc18911b5 0x2d5c36e4f178f06 0x33fe03b8cfe9e3f 0xaac15882991171) (w 0x3c8e766811a9173 0x398a796c54710b1 0x3cbe3378e638bb2 0x151c49e4f3b8d1e)))) (q (q (q (w 0x3cfe11886ac927b 0x18da7a0cde91c01 0x100a7a6c63d085a 0x2afc68e4f4f8c2a) (w 0x185c1378a7e957f 0x179c1c785a09ea7 0x3d762c98cc29eb3 0x185c0f5823d0d79)) (q (w 0x326c18c89430a4a 0x3dbe27d85389ebf 0x149474f4f718846 0x22a414e886f0886) (w 0x1042454c1b71a36 0x94c36e44118666 0x346e2fc85bc8dbb 0x316274fc61b079d))) (q (q (w 0x29440064c59836e 0x3dde11b81c694a3 0x232a7bcc1ed03d2 0x2c627bdc5230a22) (w 0x8bc5a74b1985e6 0x57c230857a9efb 0x3c1678285729f07 0x19327c3c4770b19)) (q (w 0xe8c1f84f8988e6 0xecc6e34f8d809e 0x3e3e0d3893a9b8f 0x100a68dc3a31a35) (w 0xcbc49d4f91887e 0xcac0a44f938656 0x21dc32e8cc28293 0x3e6623b84029f2b))))) (q (q (q (q (w 0x28fc1ba4f9b88d6 0xbc27cec2810bda 0x5e47b542f18cf6 0x3bf607b8efc9ed7) (w 0xdf41bb823911c5 0x3e8e22983e89f3f 0x3d1e26080e91e8d 0x2c527d2ce210d75)) (q (w 0x3e9e33d86b9088a 0x26327d4c31d0f71 0x65c51e498d82be 0x31ca7d9c3a31f5f) (w 0x21b27dac2c5130e 0x32a442f8b151f4e 0x32a62f6885e90db 0x192a7dbcd6b1162))) (q (q (w 0xc7c6d84fb98c22 0x166c01389970742 0x9e2c985e50b32 0x16724cbc2370b79) (w 0x16720cac599032a 0xe827ddc3970326 0x3efe0c98fbd9b62 0x2a34322867d17bd)) (q (w 0x3f0e4ae88b09f83 0x12347828d370e7d 0x10c47b686aa9f8b 0x142428b850b1cae) (w 0x251c42d80351f8a 0x1932285c48d0a8e 0x2fc41c7840308d2 0x2f8428bc5990cfa)))) (q (q (q (w 0x9c2c985e5151a 0x3f1625282a31edb 0x2b7447fc61311fd 0x3f265f08bf09f8f) (w 0x23fe56e8bf111fd 0x3f167e28fcb862e 0x1eda7e6caf30fa9 0x3f147e7c7c90b9e)) (q (w 0x4744544fc5800a 0x3f460db81eb0116 0x1efc16e8a170f89 0x142e3ce8fc50a16) (w 0x1efa7e9c8bd03d5 0xc5c4d28fd30116 0x1e747e2850b063e 0x2f8432e85168a17))) (q (q (w 0x1f1a28bc5e5151a 0x173c425450b8a16 0x108c4364fc58fc6 0x3db47e2888b1162) (w 0x2b7430e89e090db 0x3f2c7e28f6d9c42 0x13ec569486d90da 0x3f2e710888b162a)) (q (w 0x3f5625b856b0f9a 0x285e420816b142d 0x3f5e37b816b1f95 0x3f547eb8a171045) (w 0x18742dc4a17896e 0x22c2c988231fab 0x2b7445e89a503d6 0x21b450b831f062e)))))))))) (q (q (q (q (q (q (w 0x142c3e382a3094a 0x1fa2285c0050f3a 0x145c2cd85991f7e 0x142c25285930bca) (w 0x1fbc2e787ce90db 0x144368fce942f 0xc7447f8a1690db 0x142c002886d062e)) (q (w 0x23fe0c48f5c90db 0x3aec45e89a503c9 0x285e2c98d810312 0x21b6436850b0f72) (w 0x3f5e2e785171085 0xc747eb8d270fb9 0x21b43d7881d0fda 0x22c2285c50b000a))) (q (q (w 0xc747df486d9ee2 0x1794013859b0b32 0x9e5de87df0b26 0x17940c58fbd0b31) (w 0x1f2425285931986 0x106421f84809ee3 0x1934322816b02ce 0xa042f288c706fa)) (q (w 0x9c7b88d3b0f5e 0x12941ea85d30b9a 0x3ef61408fc69ee3 0x9c7b887c70f92) (w 0x142c1ea85d30b9a 0x3a12013c005094a 0x15cc05b80e3006a 0x151c246894710b6)))) (q (q (q (w 0x173c421450b8a36 0x62c670485b8fba 0x145c3d84ce1872e 0x145c3ef4e858f4e) (w 0x145c3df4f718faa 0x38ac20c864c9f7f 0xdf40b585e5118e 0x3dc43e484a50502)) (q (w 0x142e485c11d0a 0x9043224f71804e 0x22c56e88bd1fa6 0x1e843e787ef1112) (w 0xc5c34480e50fd2 0x17042e48f71063a 0x1b4a444c027000a 0x231c54685090cba))) (q (q (w 0x171c00246d38bca 0x2772013c0271112 0x8ec52d48898cfe 0x295652a85ba93bb) (w 0x2b847b8ca3f0589 0x22c27e3c297036e 0x2b8451f4fd38be2 0x9e06c802695c3)) (q (w 0x3f5e322861315b9 0x86c10a8db11f81 0x164c2cd8a0f0b32 0x1724408880f0bca) (w 0x1ef27e0c1c90b9e 0xb841624027804e 0x3f527ecc52505c6 0x25227eac1fd134a))))) (q (q (q (q (w 0x3f6e2018949871e 0x190a7dcc4691f71 0x7f4201861308d2 0x17945468be10cfa) (w 0x19141f589969fbb 0x3f744a186130c86 0x164c6b38599071e 0x174c2e48807101e)) (q (w 0x349c3d249978bca 0x17b40fe4d278fa6 0x197433f8bc50d42 0x85c3224fdd8d3a) (w 0x184464b4fdf8bda 0x3f8611b8644992f 0x3f827f1c6190c85 0x8542cd4fe18482))) (q (q (w 0x65c68d4fe5941e 0x19fc5e281fc9fcf 0x18944f04fe98cba 0x1a6432e8a0e9fd7) (w 0x231646282a69fdb 0x2c9a7f7cf6b054d 0x15408d4b278816 0x3fce1948e5c9fe3)) (q (w 0x27227f5cfa71fd5 0x18ea4e4c5f316be 0x1644b64b5f8d52 0x9842e88e109feb) (w 0x3fe612987589fef 0xa9a52dc61d14b5 0x1640ed4ffb82ee 0x3ffe1e585ba9ffb)))) (q (q (q (w 0x390a59cc0251671 0x13645234425884a 0x372e2af8dca948f 0x288271ac4d71c69) (w 0x13740264e43852e 0x2b0e2e08ac2809b 0x1c32732c5c91cc9 0x7dc07c470d852e)) (q (w 0x36ee0d28dba81f3 0x317a5d4c6611751 0x265c7e04c5f8006 0x37365868dcc932f) (w 0x1dd2794c0311e51 0x56c1b44fc19e2e 0x400e1c78402a003 0x24e2802c43b0b6d))) (q (q (w 0x1f2249cc45500be 0x624661500784c2 0x402e7c5888ca013 0xb32694cd290c85) (w 0x110c761500d8cc2 0x22a67058d311152 0x37d2582c0491609 0x18226fac6010bf6)) (q (w 0x184c4a14d639ac6 0xe8423b8db10c86 0x164c63585990326 0x24e41f24db18bca) (w 0x3cda49cc5d107c6 0x56c2bb4ec386fe 0x40462e281d6a01f 0x4b271fc9431c7d)))))) (q (q (q (q (w 0x56c61d5013921a 0x405e0d082bea02b 0x406608d804f07e1 0x360a80dc1a11085) (w 0x13ec35e501d847a 0x2c4c32285390472 0x250c30b88770bca 0x1e9a589c67b151a)) (q (w 0x6843e3501f81b2 0x408e07287f2a043 0x22e2812c0d90f5d 0x172441d48b99286) (w 0x17243d750278fb6 0x17243ef50298f3e 0x172442347df8b82 0x319c7e647e38fc6))) (q (q (w 0x3f7c34d4c6795e6 0x35ac30788f10bda 0x1fac4a3469b8cf6 0x1fae24685470982) (w 0x251c73a8fe70d61 0x10c44f34e758a8e 0x12342a389471e2a 0x279e34f866b004e)) (q (w 0x3c562c98c971fb5 0x3f3633e8c970805 0x190a1f5c3eb1325 0x2a3423d89430c2e) (w 0x264e2f2867b1626 0x39d27e7cfcf0009 0x2b7c8114fdb8662 0x3f7e2c985e51fca)))) (q (w 0x359c4a18fe9186d 0x2f142f2859906fe 0x3f847774fe98b26 0x164c36989432047) (w 0x102b8bca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6980034645),(13,869299194304921649),(14,792726454290980997),(17,1148538315999994054),(19,139094060081216),(33,13825794191),(38,8191322753158112985223),(48,3837138962656105013265),(53,76471568704654251964833942),(67,4219246337850592347589356008120452),(75,8302034751047723458720),(76,16912195669),(78,1013428127148482695),(80,631422266007399384577456128024),(83,441397847418920998),(84,68726725247027),(88,62871669684270893737582734),(92,563003834994483255),(118,423386199231766547),(124,9408979010355669123247),(126,3173083187703512612868),(159,140202632265839),(164,1819489987813892140),(174,292766964148019217),(178,855784545856987271),(202,9335070422577039343748),(205,391858251249393671),(214,9372026980360896495785),(231,1315111018065862660),(240,490925348289396781),(250,4648863265240792809516),(253,138551150149807),(258,9408979010358151610422),(261,4501446951832817950759),(265,1842020082055045173),(270,950367285595668612),(287,224851335888900),(294,77077507372001861825790112),(299,139104395755684),(309,1148524019999645856),(317,106115355779217),(330,53332488618049),(362,68725181661252),(364,72846082571931021915398279),(366,106113677393944),(374,124258908332187),(375,563017031214342189),(376,631425892489710327135999434904),(414,1432213955031851062),(416,106115690905654),(417,1040455773166289031),(426,1144019870750777494),(450,8892344063958235553945),(451,7423676388582859890083266424193084),(491,391858252457369607),(492,45944494316609227370790936),(501,954878033323925636),(510,224306412503116),(520,572024227247915055),(530,15905980557),(537,1148557009375445188),(539,38387453479846891496267846),(540,572019280922140745),(562,33853465129440271045066768),(568,123709689569481),(575,8892344075504449691793),(579,1080987069898621072),(580,139653010940118),(583,53332421550148),(587,14757823148216879308818),(633,123155503644757),(634,132504305901737),(635,1040449724912705683),(643,1139534415481462938),(645,4685932415216371015752),(649,8892344075503443116185),(651,1139543210366345404),(658,132503634845865),(690,1148544911525994671),(692,68725181653069),(712,1148550411030290604),(724,4095641109555126394930),(796,76776124165536583529168920),(828,12080840789),(834,1017933926403367090),(840,1148550412037005503),(845,1148557009375518903),(850,122106193763040056035655730),(864,2804229396311381688324),(865,213856219611140),(866,216055242866692),(867,1459226207484157956),(868,218254266122244),(869,7231686686777123766325),(870,213858904293420),(871,222652312633348),(872,1126024165750956215),(873,1139543209493045330),(874,160950945671151469604966121478),(876,3350797),(877,1148557009107034335),(878,4685981960860726730799),(880,3252503),(881,3837314620635906121735),(882,3350807),(883,1148557008100057152),(884,1148557006153883817),(885,3350811),(886,9408979020801700700329),(887,391858252256043027),(889,3219749),(890,3252517),(891,1148557006153785504),(893,3350821),(895,3252519),(896,3285287),(898,3350823),(899,216057927548972),(900,572024230469156911),(901,217707194990636),(902,9408979010356273127603),(903,222105241501740),(904,224854020571180),(905,167679415926828),(907,18610672678221916912980718385530798089),(908,216060075294796),(909,222657145061452),(910,3187007),(915,3350847),(916,1148557006153900192),(918,3219781),(919,3252549),(920,3318085),(922,77077913330979720920457388),(924,3252551),(925,3285319),(926,3318087),(928,26643054691),(929,6494042136800291659911),(930,217709342736460),(931,26374619235),(932,27112816739),(933,3837359658831538552840),(934,3318097),(935,1139516820879122592),(938,3318111),(939,8338811117012024787004),(940,1819489987679658030),(941,727940178971584252433408524311),(942,3285359),(943,65289853454939626171441202),(944,1085491219550249096),(945,8892344072204908036229),(953,76473450412175103421218985),(954,1135039610134896809),(957,132507124900045),(958,140202833862860),(959,1139548160584810669),(960,140204578439349),(961,12148088979),(962,1148518522240204950),(1007,131952670482535),(1009,1144040760464621673),(1013,4685909891720541552693),(1063,463922444504809545),(1064,463924093772251215),(1065,1080990366620786742),(1066,689131017068421254),(1067,104465887043734),(1068,69827377741886),(1069,1080990365681262694),(1070,563009333223923780),(1071,140200686117036),(1072,69825297276990),(1073,110511187443849),(1074,9408812373322977894598),(1075,3837386676579804168214),(1076,463922444504735766),(1077,103366375415977),(1078,77078356061862833830920380),(1079,130857387319462),(1080,572024230469492798),(1081,116011094679721),(1082,140203706269907),(1083,139105000104156),(1084,139104395944149),(1085,67624126308374),(1086,51682885394454),(1087,1139540462862532821),(1088,34088551882774),(1089,140204713017564),(1090,118211795779737),(1091,972894631594893445),(1092,9334908288592877379738),(1093,140204712886460),(1094,140204713058524),(1095,8117432152838212812864),(1096,8117324066447155920936),(1097,192970331111500),(1098,106113677860960),(1099,7969862718693315772512),(1100,1148557007965921461),(1101,66497598484775708381413400),(1102,563009333223759925),(1103,977365238222061640),(1104,977365238222078024),(1105,123705863905344),(1106,1148555360108077246),(1107,8006751703236677795904),(1108,8892371092703093907625),(1109,572017632124526614),(1110,572017632124526662),(1111,9335025395928628043977),(1112,140204713017532),(1113,9408852908468806017232),(1114,572024229194113079),(1115,32989040255012),(1116,139100369043625),(1117,3172948079714691497988),(1118,106115355779241),(1119,990910679573176521),(1120,8892344074403931488409),(1121,5132068656567198261872026636910624),(1122,787363113913812902760973451300),(1123,139104395952316),(1124,139104060145843),(1125,3320765255823988736044),(1126,563000534983155748),(1127,968374537145360519),(1128,12617949331),(1129,1085473625820594345),(1130,968384434159108228),(1131,1139548159443738805),(1132,120960709206169),(1133,139100369002632),(1134,572008835561603134),(1135,10201243701),(1136,1085478022457639057),(1137,1139531664621707438),(1138,105007722922016),(1139,972890232944377992),(1140,105015844151461),(1141,1139543211641512124),(1142,100617327526020),(1143,855784546259771542),(1144,140200551833772),(1145,9297843613625530097688),(1146,7305734904835362857031),(1147,1085473624411111560),(1148,76167972019532010070442038),(1149,8191327264456335212694),(1150,9335065933273479381197),(1151,1139543212379513001),(1152,1144045712428294318),(1153,8523301086195570884740),(1154,4685909891719199383574),(1155,968358042658717828),(1156,118207768879236),(1157,84122774044758),(1158,100615582834820),(1159,1085473624411127944),(1160,117111210000518),(1161,68727664812085),(1162,119861063303365),(1163,137997098688572),(1164,118761551708361),(1165,88515048603696),(1166,118761551708293),(1167,69827377725500),(1168,124258841370820),(1169,1085498366040318128),(1170,1085498365838753873),(1171,571992890495336480),(1172,8117549295912521187534),(1173,571992890495352870),(1174,124259109773476),(1175,117112150016204),(1176,201766424133708),(1177,33854018585810625662386222),(1178,572008834085085222),(1179,140204713033950),(1180,2292135137996457148764911801876486),(1181,2140029502323630850052),(1182,572010484829167648),(1183,3320792278522472734724),(1184,1135039062660972740),(1185,139100905971886),(1186,12282405028),(1187,572010484829143110),(1188,139103389196489),(1189,139103389196452),(1190,34088551882790),(1191,106115020243117),(1192,3320765255824928448516),(1193,76472675527315820416852062),(1194,100617327853740),(1195,562985691710447648),(1196,69827377856604),(1197,571992890495377446),(1198,139104127500494),(1199,508960090381426720),(1200,72846562263854626180038830),(1201,132507124760749),(1202,4612122903329531928601),(1203,140204578291884),(1204,562985691106377760),(1205,4612122903328927907865),(1206,4169401049959085973512),(1207,4169401049959085973529),(1208,100061396803607),(1209,4685909891719534927897),(1210,30240126844950),(1211,563017031214399533),(1212,508960090515644448),(1213,97311141625888),(1214,4169292949822187552793),(1215,83015275585544),(1216,508960090515308561),(1217,114905475416096),(1218,13154230309),(1219,106115489980583),(1220,1017903684128571477),(1221,103912238432348),(1222,436871705521209361),(1223,391858252256043033),(1224,127006747828393),(1225,9408979020802975932597),(1226,1017933926738911410),(1227,9335137974367392628777),(1228,33854018585804027250196524),(1229,563017029805252677),(1230,4132561606655657492524),(1231,4132561614353581309996),(1232,103366375415972),(1233,12617949318),(1234,1040433780048076967),(1235,103366375415981),(1236,8338883194402104443012),(1237,137997098778716),(1238,436899746289025041),(1239,4169432588350818664516),(1240,4058752127206357917734),(1241,3837251568591855493145),(1242,106115557138606),(1243,68725651431484),(1244,563000536661000252),(1245,124258572673188),(1246,954875284611965093),(1247,12148162733),(1248,1747420847360221188),(1249,18135842874295424141901830),(1250,105559626096665),(1251,900799097895395409),(1252,139103389319341),(1253,35737685065760),(1254,69825297104947),(1255,14351814601070975533060),(1256,53332622934041),(1257,60151070112832410555760727),(1258,122602056810528),(1259,1013429776953229457),(1260,247715573369208839),(1261,2361467000100808409132),(1262,127005875380399),(1263,47834460635158),(1264,140204713033918),(1265,117651435364375),(1266,8855256872091256037399),(1267,344404972012460996688851864138466435178540),(1268,53332622680096),(1269,118761551708253),(1270,1139532216055480524),(1271,139103053717710),(1272,117112149426308),(1273,99516876472454),(1274,391851654179504150),(1275,124259109470341),(1276,1017930624781140102),(1277,47833453846550),(1278,391851654179504153),(1279,108312969494662),(1280,68725651243059),(1281,83016819294246),(1282,120960776315013),(1283,8486403092793753395252),(1284,1013430876733325513),(1285,9371909852130196578344),(1286,8523260544995784310824),(1287,1062973768954380456),(1288,1135039063399170237),(1289,999917878962200726),(1290,4649007398023202455628),(1291,1139537712271237289),(1292,1134986275296976928),(1293,648580475258634272),(1294,139644487065687),(1295,1135012672032907442),(1296,12148162693),(1297,138551351550127),(1298,1013431975908450337),(1299,120960776314949),(1300,1067415241476603952),(1301,118761685950660),(1302,132507124736176),(1303,3837251556495415623705),(1304,495453140528291910),(1305,4058752127208035762198),(1306,869299193835159697),(1307,1148524020469334161),(1308,139100369068205),(1309,572024230469492830),(1310,15503769766),(1311,106115691372716),(1312,117657945956485),(1313,9408879917969928716454),(1314,8302007728900404797638),(1315,1040455223679312073),(1316,972895730301067411),(1317,118209782145156),(1318,67623992074276),(1319,9408965501208202059959),(1320,896316943107244164),(1321,623989790068521253647528100044),(1322,9372026980363782176934),(1323,38387490413869084560539692),(1324,3837386689776091471910),(1325,140203236188335),(1326,4058752127206894788649),(1327,1148550409084117152),(1328,554003234286264390),(1329,68727664713788),(1330,9335065929974206242976),(1331,69827377872990),(1332,8892344075504450134176),(1333,8892344072205848141984),(1334,1071983720075149383),(1335,4169432575156343152648),(1336,9408663734191960457385),(1337,69825297096763),(1338,1139543209829392544),(1339,127008760193063),(1340,1040435979809603759),(1341,1013420428419604630),(1342,4169432591649823129647),(1343,1085498367181136048),(1344,869298094457749649),(1345,1148524020133937318),(1346,1013431976379195542),(1347,103366240837765),(1348,126457259827241),(1349,1040432131384615062),(1350,139105000104124),(1351,8855473099851636269140),(1352,1035945576267300947),(1353,127008760733831),(1354,139101174407328),(1355,572025879736934494),(1356,124807187701924),(1357,887266306565939208),(1358,15235195044),(1359,1148555356685082799),(1360,42041642854912337310820561757572169872),(1361,9408852906269715513494),(1362,3837283095438514528273),(1363,1085473625350774944),(1364,38085295888482371839295534),(1365,463918595878494230),(1366,4058752127208035786790),(1367,631424986791456282596437459078),(1368,1085497267669508272),(1369,131403921899695),(1370,1148557005885464757),(1371,100617462079638),(1372,224859053506566),(1373,8523368653936024158343),(1374,9408852906269715611798),(1375,7969957318476893986949),(1376,100615380787239),(1377,572019282331623472),(1378,1148555358832672879),(1379,1080943079768596521),(1380,1148518522441531542),(1381,103912372674645),(1382,1148524020133961878),(1383,1148550412104114353),(1384,8855391997672062066729),(1385,9408979011457529856190),(1386,8855337954475728314409),(1387,104465887043719),(1388,8855337958878606925848),(1389,1139534415280120018),(1390,139101174472878),(1391,1148550411970207920),(1392,9334921801040758481065),(1393,15973802182),(1394,972894631594369157),(1395,69827377872958),(1396,1135007166018068534),(1397,1148550411030347948),(1398,1135033556780195901),(1399,1135017062092513341),(1400,309519165997544756919897989124),(1401,131954817966121),(1402,138004548583588),(1403,1139540462862368932),(1404,963869838073323654),(1405,9408979010355602038948),(1406,14647106647829904506884),(1407,824242854582960260),(1408,8892344075504718643407),(1409,9408924972108412747945),(1410,9408735794534576103559),(1411,1139534413736370321),(1412,544757996422807953489852440646),(1413,4169401060404647960601),(1414,3136320334185749331972),(1415,4169432588350818648072),(1416,968389381894357087),(1417,77078356138424576647962805),(1418,140204712902846),(1419,1787959290313760772),(1420,869291495843684413),(1421,69825498669118),(1422,1837530776884428881),(1423,257510570782376071020819980296),(1424,508942496047636512),(1425,7121280982050014674960),(1426,212944427136656475319624056836),(1427,4575283472122811891756),(1428,47832917008403),(1429,34088551653395),(1430,121502545199136),(1431,69825498669088),(1432,572010485097603104),(1433,1148540514956067020),(1434,45633893752854),(1435,139102986404027),(1436,13221855373),(1437,3837386691973973729321),(1438,9408812373322977894601),(1439,27179294726),(1440,69822679752751),(1441,247725470047715335),(1442,508960090381459488),(1443,328785314934104086),(1444,563003285440167968),(1445,175375997321260),(1446,4648867771589467684908),(1447,4648867771589669011500),(1448,120960709206217),(1449,68725651243067),(1450,8389361723),(1451,69827176046639),(1452,69825296998447),(1453,33852284393686771224117264),(1454,33853243727977340482420752),(1455,38387564205351728073662512),(1456,1040453574143418569),(1457,12617965749),(1458,9408924967160811806901),(1459,3837386676580274069545),(1460,30239858483222),(1461,247725470584791078),(1462,68725651152941),(1463,68725651284027),(1464,468430992672219143),(1465,9408974517205159870566),(1466,100065759371318),(1467,3837386691975785865248),(1468,139101174423733),(1469,105007051849766),(1470,508942495712141344),(1471,1148550411634475184),(1472,14610258205025279508553),(1473,1139516820879220900),(1474,3320765255821773815812),(1475,1139531666299519157),(1476,69825297104955),(1477,69825297129531),(1478,1148550411634589886),(1479,130857387614409),(1480,1148550411634532553),(1481,120960709206212),(1482,103908211408928),(1483,139104999932013),(1484,3837283095438648746009),(1485,572024229395554336),(1486,572025876515348512),(1487,3837359656632179695633),(1488,8523251546600273993878),(1489,247720521641435143),(1490,57177356419077),(1491,122604070346814),(1492,1130504121851306078),(1493,972895727079120967),(1494,972895723387936791),(1495,69826370846779),(1496,1135030266232520901),(1497,9298167939327409692882),(1498,1148557009375469775),(1499,1148557009375109293),(1500,855784546460942375),(1501,855784546460033047),(1502,126457260343401),(1503,68725651497020),(1504,1819489987478298665),(1505,571992890025566240),(1506,1085494518957400239),(1507,869298094457880751),(1508,1148548762098712766),(1509,1148555358832615596),(1510,9408979020803646873781),(1511,999917329072046230),(1512,50583642480708),(1513,1139540462862303419),(1514,1148550411030372524),(1515,3837386668332527419400),(1516,139105066926284),(1517,1148550411634450625),(1518,999917878961037335),(1519,1085498917339742412),(1520,139104395690171),(1521,68727664771137),(1522,1824027674583752780),(1523,1783495277937418316),(1524,9408965499558397796542),(1525,563003286044188704),(1526,563003284902903825),(1527,68725987065888),(1528,132504104681649),(1529,508942495577800721),(1530,16845807780),(1531,999917328869679127),(1532,9297978721614351212598),(1533,981902929958609095),(1534,118211795820677),(1535,562985690770808864),(1536,972891882211819653),(1537,3837386668332997222436),(1538,9408965509455546138830),(1539,9408979020254428250318),(1540,7969916788280344584325),(1541,126452360945775),(1542,8191327264457543311495),(1543,8523395679932774531204),(1544,1148557009375371469),(1545,328780366661992455),(1546,138001393885276),(1547,12027664488512367419431),(1548,33853944681730844303654916),(1549,4132561606656597205053),(1550,463906499438460975),(1551,463901001544548359),(1552,2089231806845254059076751080964100),(1553,468430992672694351),(1554,968384432145899670),(1555,855784546461147305),(1556,69827377766453),(1557,5172564151737207253092909745405990),(1558,563017030878896181),(1559,1076486768202145926),(1560,123709890928846),(1561,436900845800652817),(1562,436900845800595473),(1563,76473782548133020070199364),(1564,53332622876737),(1565,571992890830938144),(1566,104465885880343),(1567,1035950524204638342),(1568,972888031169290373),(1569,9335178524913900683425),(1570,122601385640006),(1571,1139534415280120004),(1572,1148550411634352305),(1573,13154680941),(1574,972878136772599943),(1575,8191327264458147291289),(1576,1035950523265114246),(1577,569517707998579934010404946054),(1578,572019281996005438),(1579,10847144917140509089798),(1580,69823804974946435258982534),(1581,3837386660635610390535),(1582,118757994471559),(1583,10847144930335655264275),(1584,453117490250211826354417614911),(1585,55313042283370591749333065),(1586,132506319233197),(1587,131954818482281),(1588,423386199433338905),(1589,15839584420),(1590,15839584452),(1591,972895731307823254),(1592,120960574890137),(1593,8486358058452854882472),(1594,572019281391935567),(1595,1842020078028251140),(1596,1148539963052540076),(1597,139104395952324),(1598,123709823819977),(1599,1035925232349929606),(1600,69520245214845237038596230),(1601,563000535318634528),(1602,4058752127206894723113),(1603,8892344075504382976160),(1604,137454457340082),(1605,53332488618009),(1606,108314513285254),(1607,572010484829167681),(1608,1148550411030347951),(1609,1013430876733325465),(1610,8892344075504718635209),(1611,1085494518957596873),(1612,1148544913740783817),(1613,12617949353),(1614,1148555360108077278),(1615,1148548761964372158),(1616,1148550411231813822),(1617,7969930299079226761349),(1618,4169432579004164341805),(1619,8523368657784315347080),(1620,9408979020804653588671),(1621,8117450181530373455896),(1622,127007888842916),(1623,129756667912356),(1624,8302034751047723122833),(1625,972895731106570390),(1626,139102986543292),(1627,118761551708365),(1628,9408879927867479834831),(1629,292768063391268881),(1630,4686035998007800373303),(1631,1013428677710028996),(1632,999917878962176135),(1633,139104396001444),(1634,328780366661992465),(1635,1139534415078588569),(1636,1139548159443689627),(1637,1130525566757953671),(1638,8302034753247350628505),(1639,35738289143833),(1640,9298239984823329423493),(1641,572025879736934462),(1642,1085497266528592041),(1643,1085497266528460975),(1644,968373436022988947),(1645,8892402629995650343087),(1646,1085491218744549509),(1647,118761551634579),(1648,127007083274373),(1649,571992890830938160),(1650,140201759989950),(1651,1139529467276435661),(1652,8302034751047790502041),(1653,563017031214440493),(1654,571992890495352854),(1655,571992890495377430),(1656,999919528296767623),(1657,4169459613797343305769),(1658,1148550410023805104),(1659,1085497266461343919),(1660,53330676531260),(1661,569519521424225367597751271558),(1662,77077913403062605470744752),(1663,1040442026183917703),(1664,106115020169352),(1665,752158315597078536),(1666,999919528296767638),(1667,15839420612),(1668,9408979012007084171447),(1669,8892344072204908527752),(1670,7969898751338826875015),(1671,7969898763983680381063),(1672,752158319288533062),(1673,1148524020133838998),(1674,7969930299079092674713),(1675,9335065929974743187652),(1676,1148557009039925461),(1677,127004733988935),(1678,972885831676248197),(1679,30829748465705265861550086),(1680,12282405033),(1681,423386197419933718),(1682,255035295166724126634533765124),(1683,76471974546533565092659224),(1684,596758434045385724710295773380),(1685,38386715538020300621275180),(1686,8707881120222623891621),(1687,761192459464155268),(1688,127006882062505),(1689,37783433377475084505653318),(1690,83569393803297),(1691,224855832567814),(1692,563003285440069692),(1693,131956831232073),(1694,1148557009173799084),(1695,423386197889835030),(1696,423386197889835033),(1697,1139548159443722414),(1698,563017029805056045),(1699,959377232891216025),(1700,127008023060646),(1701,1080982119209836585),(1702,8302034750497363517593),(1703,1017926228882333860),(1704,1764713253186827332293595865694212),(1705,563000534513369133),(1706,391858251249369095),(1707,12027736547755672788998),(1708,8892402629995449065648),(1709,869298644213735593),(1710,121504558719036),(1711,1139516820879220905),(1712,8265010639264086229046),(1713,12064675088394053337134),(1714,14161453220),(1715,139103388999853),(1716,14430150857),(1717,1148557009375518910),(1718,76473781971626089083576337),(1719,4021858626415561875526),(1720,140203706007647),(1721,140200484135007),(1722,1130525566690705558),(1723,77077802650529023699435670),(1724,1013416031782568089),(1725,1148524020670898357),(1726,572025879535558743),(1727,68725986951200),(1728,106115422920873),(1729,140203907670182),(1730,122606351818844),(1731,761196308224721031),(1732,77077212210547395784409168),(1733,120960574963913),(1734,96768365756549),(1735,72241804197143181134528713),(1736,423386197419933721),(1737,1139543211641413806),(1738,508960089911697440),(1739,896286151345365074),(1740,9408979020801700774077),(1741,1013430876934627488),(1742,8892344074404737130656),(1743,4685909891720273322016),(1744,114905475432480),(1745,972870438983245957),(1746,1139543211977056432),(1747,139103322169557),(1748,140202632265851),(1749,117111478493331),(1750,563012080190726176),(1751,2990417),(1752,76473450461724046513471669),(1753,995412079304810661),(1754,47833453633555),(1755,463918595274121235),(1756,33539064520742),(1757,468430989786751023),(1758,4058752127208774099017),(1759,1148557008368713906),(1760,1139543211641315501),(1761,9408924968811555397777),(1762,10846928735012546469897),(1763,31133160660864922755940356),(1764,4649011904371877331020),(1765,1148538315932745878),(1766,309510702373046268248740380676),(1767,47832447107091),(1768,563017029335531597),(1769,13503584176538181550119),(1770,3837341644433029382212),(1771,1747425245675167748),(1772,972895727750684819),(1773,1013427027099984008),(1774,117110136406149),(1775,959372835650085017),(1776,139652338819167),(1777,9664471073),(1778,1080973868241920017),(1779,9408852905719624155286),(1780,508963937866604583),(1781,307043285955930541509908742220),(1782,999917878961823879),(1783,999917878961578119),(1784,69826371084375),(1785,572017629976780822),(1786,314470926228392185669124931588),(1787,38386900045993434027507756),(1788,123709689569425),(1789,124809335447748),(1790,53332622811168),(1791,1008928926910300366),(1792,30829305680793252013326340),(1793,1144037465621504206),(1794,7896165820435117293640),(1795,7896107245602079424593),(1796,1071983717189468310),(1797,130857387352233),(1798,21761550277852453192908804),(1799,17531416839961858464342022),(1800,4169459613798484222000),(1801,12282306612),(1802,14905261978522136944672),(1803,3837359664329499680836),(1804,68725987065921),(1805,139650259132566),(1806,4058752127205888016406),(1807,4058752127205888040982),(1808,140204712665279),(1809,572013781216305199),(1810,999917878961954963),(1811,139104395854000),(1812,1139543211977023664),(1813,9335115473968623616188),(1814,905316443633033350),(1815,96768366002309),(1816,139104060407987),(1817,8302025743298779947161),(1818,999917329071923353),(1819,4686022496006420889679),(1820,572004986935435337),(1821,1783478785128718412),(1822,1148555356684542047),(1823,9334876759546322591913),(1824,9408965508355497320620),(1825,12282404997),(1826,1148555358832697527),(1827,65289816597521516652134553),(1828,990909029500002437),(1829,990910679573143685),(1830,391847256133115929),(1831,9371909829592087273534),(1832,963883583378350217),(1833,118761551593651),(1834,130857387704455),(1835,30830929165428868883472390),(1836,459421593857802316),(1837,968374537145335961),(1838,463904850171043881),(1839,53332018855968),(1840,53332488618001),(1841,37783101318059662709833774),(1842,463901001410486280),(1843,4685972946511357853718),(1844,3837386685927331012676),(1845,130857387212871),(1846,3210048751038498021398),(1847,549493036447842323),(1848,1787996129121157170),(1849,423386199232012307),(1850,69820151992636555179573303),(1851,391851654649405465),(1852,121501739794500),(1853,38387232159450402621153321),(1854,1842007985816510510),(1855,4685936917166730846270),(1856,436884902143983641),(1857,38387232159441056772317225),(1858,76471679380598047533236248),(1859,25994783138088232987705348),(1860,161082346160172),(1861,68726725238869),(1862,1004372540053184550),(1863,463904850170945558),(1864,1837538475210555468),(1865,1035941177416278183),(1866,69827377856572),(1867,4686036006804967137335),(1868,2576175538225075449395465706487852),(1869,4058752127208505663561),(1870,7969714099905612619911),(1871,77077839584549018143350918),(1872,17531453733450004876681220),(1873,68723436593188),(1874,34088820334630),(1875,2576143337577404545406726624821264),(1876,572024229798355023),(1877,3099395315889243996164),(1878,68725584339012),(1879,3837283095438514528281),(1880,3837206520499544596488),(1881,143617668984422448746939432964),(1882,508942496182009897),(1883,860249655597301801),(1884,68726725271643),(1885,139103388934313),(1886,68726724976693),(1887,14610393325660497461292),(1888,27203708975711765798461486),(1889,8892344063958369640517),(1890,4169459613797343174701),(1891,508967238012370989),(1892,68725987065881),(1893,436895898468458528),(1894,391843405828792327),(1895,30829748429675369062522886),(1896,4612235519711716900941),(1897,1819524072808636460),(1898,38387564232378275183771710),(1899,563017029469773901),(1900,990910679572619397),(1901,91813382119446),(1902,292763115588943889),(1903,554003234286264358),(1904,4685981958661636603942),(1905,31435871762645741338026025),(1906,14647106637931078631428),(1907,2140029502325107499012),(1908,468430991934283783),(1909,468430992672546863),(1910,19647332235249081842548777),(1911,1085494518957334694),(1912,508963938873499696),(1913,1148557007965921332),(1914,468412297619251205),(1915,4362584112),(1916,436899746289295377),(1917,15089828495700107870212),(1918,463918595878346759),(1919,77077211823232327721869353),(1920,572025878461669447),(1921,572025877991931983),(1922,6612318099878378303702498200322054),(1923,8892393607403165581487),(1924,68725584339004),(1925,626470505813431943620986314921),(1926,28715419661567706930397188),(1927,4021858624766025973828),(1928,9335065917328211648665),(1929,14462814842529937571886),(1930,1139543212379816137),(1931,139100369002649),(1932,29319956398883712532529156),(1933,53332018872388),(1934,572024230267854903),(1935,4686022496006420889647),(1936,6241656894),(1937,3209981184398831304711),(1938,15053115173532311601228),(1939,88255421988844984502124548),(1940,342312608973602825),(1941,4685936904520669257750),(1942,572025878663061566),(1943,37783470270965980770811950),(1944,2988696837048477204484),(1945,436899746759057433),(1946,8892344072204908544196),(1947,8892344063958369992857),(1948,1148541615004565708),(1949,309519165997553764118347333678),(1950,100617462005910),(1951,572024227046481959),(1952,2292169807571370176393482675994628),(1953,33551455035462749084246022),(1954,1148524020133937302),(1955,453124441942654536740139360338),(1956,1040455772025577607),(1957,869295345343234198),(1958,508966138500735024),(1959,1148550412171428044),(1960,57177826205701),(1961,9408924968810616053929),(1962,123705863905296),(1963,140203907670214),(1964,132504910110884),(1965,4021858607171692167176),(1966,139104396042404),(1967,77078356138423475055698056),(1968,382851052867166270),(1969,1245269),(1970,9335065917328211706009),(1971,76472749255711228795732020),(1972,69825297080375),(1973,314454301432251563378183651334),(1974,1148557008704118973),(1975,1008928926910283980),(1976,869295345343234214),(1977,1783487578738401321),(1978,1639378441399410732),(1979,1035927981732978822),(1980,8486322021958314688646),(1981,37782363340203724858834988),(1982,4648867771589668995111),(1983,35738289135648),(1984,243207575561093124),(1985,508960090381033489),(1986,563000536124137532),(1987,8892344074404938490016),(1988,1085497266327330992),(1989,139103322218702),(1990,936859236565573641),(1991,255033179546521786635035754500),(1992,131406270963916),(1993,19647369106213181461676036),(1994,139104395952292),(1995,140203907670055),(1996,1085491219885859022),(1997,132506252427473),(1998,76473450488728050480898217),(1999,1139531664957341856),(2000,140204712902849),(2001,3837359658831538847752),(2002,1148557009979424961),(2003,140204712779966),(2004,139101174472756),(2005,1474645),(2006,4169450606598088564777),(2007,15503769639),(2008,807160482324201356930176049158),(2009,15502729255),(2010,69520355926840925008314536),(2011,9408979020804250935484),(2012,1085494517682479280),(2013,124258304303237),(2014,9335137995813775974569),(2015,1139543209829433416),(2016,1085473075460645017),(2017,1148557007831810236),(2018,1144046258022760553),(2019,9335092938926110187689),(2020,1139543209829433521),(2021,9408979011457261248700),(2022,76473819441644816452649161),(2023,131952670335061),(2024,596756922297666756384080011417),(2025,140204712763580),(2026,9408879933363091505321),(2027,76473450484245341910048944),(2028,8892181924474770497702),(2029,69820151992636555179597879),(2030,9335137995815587905719),(2031,76473450461699304548450389),(2032,132506990272679),(2033,1085497266528706735),(2034,1062973768954421416),(2035,127001042673703),(2036,76473450461700954687971410),(2037,9408979020254427988142),(2038,9335115471767452614824),(2039,2576014589999930154452790685089798),(2040,184665178586136583),(2041,860244157368016937),(2042,4169401049959085973511),(2043,4169459609948582846505),(2044,14905478154053432549425),(2045,270245118056177705),(2046,3837251556495415623687),(2047,1040455772629418119),(2048,53330676514864),(2049,119860593500357),(2050,1071983720075501775),(2051,131945757810729),(2052,1139543212043968681),(2053,1148557009375469774),(2054,1130507972356915350),(2055,53332622934081),(2056,4169428057811008667684),(2057,7969817686545534091396),(2058,572010483352567863),(2059,463901001544704022),(2060,62871559102898828831039510),(2061,8855473044871222468647),(2062,1148550411634335919),(2063,109961364021320),(2064,126447528517671),(2065,1085497268072366255),(2066,126454038577237),(2067,1035951070872674400),(2068,1035920283473354776),(2069,9335137995812969816146)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612076,get4 s2612076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c4c816c5d31035 0x3f7c78d88410fb6 0x12942c9859906fe 0x2c4e2f28005091a) (w 0x15cc05b80351e61 0x10cc29f84c1097e 0x1424254801906fe 0x409c3f183d5111a)) (q (w 0x142468b13177a 0x1f6c78a902c9627 0x86c61b89e70cfa 0x31ac2d1862b03fe) (w 0x16641bf84a90a12 0x123400285e50b26 0x168c28549e79626 0x1ff41988f208a17))) (q (q (w 0xdfc25483d50a16 0x283c7f48b130b32 0x9c2f2859313ce 0x174c3e84c37891a) (w 0x9c7f48fdb0a16 0x1f6a285c48d000a 0x283c61b850b205a 0x1794002859313ce)) (q (w 0x1994163450b9626 0x142c64790268fb7 0x142e0138b13000a 0x190c29685351e9d) (w 0x2ef43f1847b111a 0x14b45ef49e78bca 0x11ec7e686430d32 0x3f7c2cc8db1071e)))) (q (q (q (w 0x1425289e70b26 0x31aa4f3c50b0bca 0x1eea589c5931a5a 0x338c332832918e6) (w 0x9247f2823b06c6 0x2ef423d8e290c86 0x2f7e17985e51626 0x2ef423d8cd71c51)) (q (w 0x1b4c5ef902b1286 0x12342f2850b13ce 0x9e7e78005004e 0x1ac2285c3c50019) (w 0x19942fc82cd0652 0xe8c07485bb0b7a 0x1b4e2a389470982 0x31ac6c181df15bd))) (q (q (w 0x240c45441df8bca 0x260c3264903921a 0x12fa4c1c3690492 0x2ed420145a58b4a) (w 0x7f24f3c52d0a6a 0x6b259bc943166e 0x17043e341ad848a 0x7c417a89c2976b)) (q (w 0x2f7e2e087c885eb 0x30de3d8808b103d 0x3eac0138f171ec5 0x207c2e0881c804f) (w 0x2cbc2148b5c991f 0xd9a66bcdfd0af2 0x13bc25f4d2d9da6 0x13be39e871b1aae))))) (q (q (q (q (w 0x311a6abc67d0d31 0x231a6d8c39309be 0x100a714c5e51626 0xd2c7d34f158a6e) (w 0x3cc67b6888a9e37 0x238a7a7c47d0c95 0x2ea2471c37904e2 0x1dfc4414ba98a8e)) (q (w 0x8fc58e477f8cf6 0x3f366cf85789f57 0x15cc78284931639 0x3f6e14482cc9e0b) (w 0x3f7e1b28ff906cd 0x3b4a7f2c23903f9 0x62c4fb4fe984ba 0x21bc4e94ff98b26))) (q (q (w 0x1aac19485f90b7a 0x151c369865110c2 0x6b60d68e0a8da7 0x274e17b83070e1d) (w 0x3fa61b28fe906d1 0x152c249867309f1 0xbec186870ea057 0x16fc33282c485f7)) (q (w 0x21841d185f90652 0xc3626084c51156 0x21842fc8a6d097d 0x39ac73b4a6d8d62) (w 0x3b6c0798df30bf2 0x12547004e6b81e6 0x3f9e7f388aa9db7 0x3b6a816c9731a46)))) (q (q (q (w 0x350469184c1066e 0x3cc8164edb81e6 0x2994201502d8a8e 0x151c4308e7494cb) (w 0x40be01b84c49ceb 0x3fb2818c0f7057e 0x173431a49c99392 0x16e42218402a067)) (q (w 0x12cc4d283990b76 0x164c32f867f0cfa 0xe8c2fc88aca06b 0x1eda456cd311c16) (w 0x5841b24ac7958e 0x40e620383e4a06f 0x304a7f8c0f11fe1 0x35c3dc4c1381e2))) (q (q (w 0x40f61988e74a077 0x3cc691902f1db5 0x40be549800c9db7 0x34b281fc5d11d5d) (w 0x34b67f48261060e 0x28a2820cf490019 0x198c4a44a29846a 0x411624984c0a087)) (q (w 0x72c0d550478a96 0xc0c77b82a71682 0xcc414586c50dfa 0x177475f41cb92b6) (w 0x3dcc22a863d0c76 0x40ec3ce4ebf8e8a 0x39ce24a8e72a093 0x37f42bc8b2f1701)))))) (q (q (q (q (q (w 0x412e32c82a69703 0x1ac40cb8d1b128d 0xcc42a3892b10c2 0xcdc0cc894ca09b) (w 0x175c2258faca09f 0x1eda828c6990b1a 0x11142c2505384c2 0xfa42df844b122a)) (q (w 0x6fc093804f007e 0x138425a837f0206 0x4bc03f800ca0ab 0x31341948365029e) (w 0x272a82bc1b7058a 0x2b1e0a78169158e 0x319c56390551221 0xc0c82b849b096a))) (q (q (w 0x13843338663093a 0x14cc27084af07aa 0x1efa488d0490f8a 0x4156081800d1c92) (w 0xb3419490531ded 0x1274333800d037e 0x845638126837f 0x414c0df87c8a0a7)) (q (w 0x14cc824905520ae 0x2b6c24e8667188e 0x9c488889f0606 0x31320dfc7c52092) (w 0x3474006489f89c2 0x2b6c24e8667113e 0x1ef244fc4e1188e 0x1304488c53f199a)))) (q (q (q (w 0x122c44f80e920a7 0x412429984e115b6 0x6fe3dc87c5037e 0x3d5244fc1ad0589) (w 0x2fce0a787c917e6 0xac07080cf0395 0x168c00687bb0f9a 0x2b6c623849d1a3a)) (q (w 0x72e82484e1037e 0x72c45184e10251 0x4420e5c7b92092 0x138456d849d096e) (w 0x105c7c84d1da092 0x14fc5f98584a0ab 0x11c2df90550982 0x198c24d8d1d0092))) (q (q (w 0x6fc56d8c470916 0x3a482484e10a66 0x122c82941bf8396 0x138429981bf15b6) (w 0x1ee40e580e92092 0x72e07b8b42837f 0x3e620dfc1bf0f89 0x14cc2c68d9b10f2)) (q (w 0x3f647e84b4389c2 0x14cc0db8b431fba 0x412425b85331c52 0xc0c61d4d1d837e) (w 0x34743dd88a30f9a 0x41240df8b43029e 0x33c07086ce837f 0x1ee40df87c49a3b))))) (q (q (q (q (w 0xbee68e82fa837f 0x2b7268ed03d1001 0x38a61bd837d047a 0x38841c98ce507ed) (w 0xe4c68389189f33 0x339c2424d078bca 0x3e661c98f9907ee 0x3f46297849b0959)) (q (w 0x3eda7d3ce211f4d 0x10f43244fb79eda 0x3f7643c8ad29fb3 0x405a829c0d70f39) (w 0x14bc44550178516 0x22c46548374a0ab 0x32a41b68d989953 0x296282bc2810dee))) (q (q (w 0x2b743df86171ae2 0x39741948a8d1a0e 0x415c3db85c90342 0x35c63de87c70cf6) (w 0xd045698d9920a9 0x4156351856b096e 0x14bc34b8cfd0ac5 0x33f630b888d0d7a)) (q (w 0x3f6282acd7120a9 0x23c449b8697042e 0x100c56986151a86 0x14bc44750578cf6) (w 0x22c2447c6a30d12 0x23c41a885ed20ae 0x15ac25b888f15a6 0x41543fa8c110c56)))) (q (q (q (w 0x3edc3de488f9ae2 0x22c4874d71911e 0x2c4e2f28b129f6f 0x192282ac655097d) (w 0x33f282bc79b08de 0xc5c56e885f17e2 0x33f62b584b7063e 0x41663c4845d0f7d)) (q (w 0x378c35e853f0aea 0x217c65482850c7e 0x222c45885090bda 0x414c3e484e319fa) (w 0x19ec67e8a8c8aeb 0x7dc0fc83568c7f 0xc7c42f8d989953 0x17b410b864899fb))) (q (q (w 0x416e18187f49b33 0x2a3282ec43d1b31 0x19f448a505f8cba 0xbea63dc87718f6) (w 0x413e145904f0396 0x3c1a830c65f0959 0x3c1e18b8add17e2 0x185469e905d126d)) (q (w 0x418e2ab8c9ca0bb 0x7f2832c46907e9 0x19fc75d852519ee 0x2b72833c5e50cba) (w 0x327a67bc28119ee 0x5446625069869a 0x41b637f8770a0d7 0x14cc43b906718f5))))))) (q (q (q (q (q (q (w 0x22be27188aea0df 0x28ca838c49b0965 0x5ac2c650739ae6 0x3ce4666507589c2) (w 0x34642f8853309c2 0x281c0d089fc9e73 0x1f3c7b38f310fda 0xd6435190530f3a)) (q (w 0x257424d8a090aae 0x14cc44c8d191e72 0x14cc24d8c928f9f 0x6841d589fca0ef) (w 0x41e606b87f293fb 0x366a83dc53311ae 0x41a283ec4e102d6 0x222c56e90698c42))) (q (q (w 0x21d4649507f8a66 0x15742708583087e 0x6f41e585bea103 0x41e43da43cb8c3e) (w 0x1af42fc8a328c3f 0x3cc442f87ed140e 0x22643bf80f301ae 0x281c06b8f66940f)) (q (w 0x281e44c86a306b2 0x3cc4647cd3b191d 0x155c504879d140e 0x346479c895d0936) (w 0x19841544a078a66 0x235e18e88d70312 0x39dc5198329027d 0x119c2c1413f81e6)))) (q (q (q (w 0x100a7b3c4df1e73 0x2b7283bd0772102 0x1943ca5079835e 0x34642ae895ca103) (w 0x2cde6e08b36a107 0x3cc09f853f0989 0x37064b188f0827f 0x2182842c3291ae5)) (q (w 0x2964434884f0572 0x29d60b38a74a10f 0x3852844c1550f5d 0x147c2bd4e1593a6) (w 0xd9a846c4532117 0x3854197908f8496 0x3dfe1968f7e9c2b 0x1e72848c63f0f79))) (q (q (w 0x335c4b9509382aa 0x26360798547131a 0x8c42188d63076d 0x273415d89470b5a) (w 0xcc407b88610d62 0x57207bc547120a 0x367c5ae88cb060e 0x2e2c2bc8dfd165e)) (q (w 0xccc847415d8a8e 0xc7c18e8fec939b 0x15d25aec5e5118e 0x42443e64b8b8c56) (w 0x39cc19a8fee99af 0x15e26b1c28b0396 0x3c1c225846f1bc6 0x29645dd88689b3f))))) (q (q (q (q (w 0x367c3fa880f100e 0x2c4c1c989151ac6 0x179471882a30966 0x231c179867d0cbe) (w 0x21dc33586af0652 0x24525ddccd70a8e 0x9d4259864908de 0x190a13ac1590f1a)) (q (w 0x2cdc13a85790896 0x17e45dd8b5d0fce 0x197c335867d0d56 0x335c2a385e510ee) (w 0x72c5c48f6a84eb 0xa2c7398d63054e 0x2eee78389ee9713 0x1aac2fc8fc90c91))) (q (q (w 0x17945dd8a8d0cd6 0x2c26b1c5471777 0x1ef2057c0af043e 0x2eec3de421f9ac6) (w 0x9d428485730896 0x87a13accd70a8e 0x14242a385730896 0x335c13a899716ba)) (q (w 0x65c806421f8f6e 0x296419487d101d2 0x1f5435788b510d2 0x12dc4488a0b0fba) (w 0x412a13acbbd0cd6 0x378452c884f039a 0x211c41183ab07ca 0x92432448b5896e)))) (q (q (q (w 0x265e2bc83690896 0xc8a505c46f0f11 0x265c0b18a0b1b32 0x22d42a386ab0bf2) (w 0xe4c48a8bbd04ea 0xa8c58984b306fe 0x22341ac862b0d12 0x19fc335865f0bca)) (q (w 0x231c17988770cfa 0x92412f905684eb 0x12cc48a861906d2 0x22443f98b3702b6) (w 0x22342f2862b0d12 0xbcc43b867d0cbe 0x56c4cb4891918e 0x22442a386ab0bf2))) (q (q (w 0x231c33582f304ea 0x1f3213ac5e510ee 0x112c32484030c2a 0xbcc1b4857b0492) (w 0x14dc29785e502b6 0x1f32448c2750a12 0x22462f288911162 0x14244488547201d)) (q (w 0x87e3e2821f04ea 0x9d65d180d51709 0x26e13d809b0161 0x2b7442f86210d79) (w 0x26c56e40b1863e 0x238a04dc31f062e 0x5643c3462182ce 0x18c46f8871a8f0f)))))) (q (q (q (q (q (w 0x1c6a448c3691fd2 0x22d66fe8d2d165e 0x1f22471c39320e1 0x38411f4997843e) (w 0x282e739828b0396 0x282c3fa885f13c1 0x18dc2fc8d3d163a 0x220c2eb877f0af2)) (q (w 0x27862e785770a1e 0x21a505ca0b1639 0x1e2c3fb81671c92 0x238c56a40878fea) (w 0x2b4e394816715a6 0xc8e19182cf1195 0x1dfc04388f115a5 0x2b4e12488830be2))) (q (q (w 0x1e9a59bc0d70f45 0x257424d80d71b16 0xc8c5698b371e36 0x964441877f096e) (w 0x37f44f08a0b049e 0x1184228844b12f2 0x1ee42bb850f0af2 0x9d455a87f492bb)) (q (w 0x201c2878c711136 0x15dc344895d063a 0x15e422889791bfa 0x59c687800c84eb) (w 0x226e6d58e4909c6 0x35c50587b5100a 0x1e6c18e87f30a1e 0x118413a88151046)))) (q (q (q (w 0x9d62bb857912f2 0x9641918e210d79 0x18f428f85f9045a 0xc8e2e7857b0c6a) (w 0x72c07080cf1f55 0x151419187bb0516 0x14fc33d8bcb0a82 0xc743de43238f72)) (q (w 0x220c2eb832312bb 0x9d425b8de10efe 0x9d610f87b7132e 0xc8e3de80b10805) (w 0x15dc6f085770a7e 0x14242978537096e 0x3bac387427584ea 0x3c1432786771cba))) (q (q (w 0x116c505849309f2 0x5dc09d81450ae6 0x1b1439b823f0d9e 0x72c15381791ce6) (w 0x1af209dc5cf0516 0x17e4116860d1fe6 0x15c43bb86350c7a 0x4ec367853f0a8a)) (q (w 0xa9c0bc81cb019e 0x175c17985cf0516 0x21c3d1413b9106 0x112c22d87291646) (w 0x5540ac81450ae6 0x21e18b877f029e 0x14fc2b883411b11 0x1ef444185d7010e))))) (q (q (q (q (w 0x220c2f885cf0276 0x21c7d487bc810f 0x26c3c440878f9a 0x14dc22580b11bfe) (w 0xc8c29f857313de 0x14240a784b702b2 0x1f343de85370a5e 0x1edc4cb8275010e)) (q (w 0x21c25b8fca810f 0x1e72043c7cd0f7a 0x1eec3df87891136 0x28ec16d83388137) (w 0x35c04d40b198aa 0x25e42bb85091712 0x1f2417985471302 0x4ee0b3837a8137))) (q (q (w 0xc743db809b0f71 0x28fc138813a8137 0x2b7418f8de30f76 0x151c5c4831d2092) (w 0x19ac5cb427185e6 0x1edc13887b884eb 0x87c043809b063a 0x28ec3288f468137)) (q (w 0x26e04d87bc84e3 0xb6e51d8651109d 0xc5e15584e31ca5 0xc8e1c984e30959) (w 0xca431087991bca 0x1a7432f866b0d5e 0x13e62bb85790a12 0x46a306c0d70f61)))) (q (q (q (w 0x207c0338b7913ca 0x26345bc88008cef 0x18343f7867707aa 0x1edc2a384f90f62) (w 0x13e610f80870136 0x18362a3904f1711 0x197c19186210f1d 0x9ec0b843238d3a)) (q (w 0xca4191895306ea 0x1a74335867f0d5e 0x25e42bb89810a12 0x26c043854709f2) (w 0x53c5408de28647 0x1886830869c89f3 0x1edc30684f90f75 0x183654a87b889f3))) (q (q (w 0x3b8227cc4f9029e 0x13e404346778342 0x21e3de83230136 0xbcc0438b210f6d) (w 0x26e043815b132e 0x142431b8d730aed 0x19ec458869d0bae 0x13e611a81f48647)) (q (w 0xd9c19483230f99 0x21c3db815b04c2 0x27ba191c9970136 0x216c34e85931932) (w 0x3f143ef8c670cf6 0x26e04d821f0646 0x151c2bc84511169 0x265c04d87b702b6)))))))) (q (q (q (q (q (q (q (w 0x2b0a043c7c5010e 0x3fb204dca3b04ea 0x387a10fcac30bae 0x9740a442758bf6) (w 0x3a02191c36906ca 0x5760ae833316b2 0xbcc4e98a290d3d 0x19fe0ad83691d02)) (q (w 0xbcc38d84571185 0x19fe0ad83690cfe 0x492394c4572115 0x39cc77d477f80de) (w 0x216c43e903090b7 0x3f3243ece73047e 0x9541b448838a8e 0x143c33f489b860e))) (q (q (w 0x8bc05848b58a12 0x1822058cee118aa 0x21844a9c6ab046a 0xd472b48618ca2) (w 0x26124c0c4bf0982 0x2a9431e81dd06fe 0x21824c2c26300ca 0x13124c6c71b0eee)) (q (w 0x213c1d586550eb6 0x15042878576932f 0x27964bc87be93c3 0x282e1d184bd2031) (w 0x21a514c5d30f7d 0x2aa46de4a818ad6 0x213c0d286550926 0x2e2c4474a9594b2)))) (q (q (q (w 0x2a961ac8847111f 0x2b4e32586131b25 0x2a943f64b238502 0x11342848a951646) (w 0x15e42bb8dfd0896 0x1e6a54ac62b1502 0x4a404281591716 0x1ee4540814f024a)) (q (w 0xdec1948d3f01d2 0xa046ef8a95029e 0x14245694a959502 0x2a962bc85770896) (w 0xca4552814f06f5 0x2a5484387c71cea 0x223a54aca810502 0x1f32447c7cd06b2))) (q (q (w 0x27a41534ad38c7e 0x7b47148175029e 0x1efc145808b1f6e 0x377c1408a950f72) (w 0x5142b949e99502 0x2c8e4bc8a9588b6 0x15e42bb850f1639 0x53c3a787ba963b)) (q (w 0x20544538d7096bb 0x124c4c64b79804e 0x2e267ee87cc931b 0x124c37f8ea90e89) (w 0x2e2e42789970ca2 0x1c6c1918b7d13a5 0x335407087e6972f 0x179478b83fd10fa))))) (q (q (q (q (w 0x15e4226844b1bfa 0x1ee25ddc5770a1e 0x3c5c1fe887d01c2 0x15dc6fe844d0a1e) (w 0x193243eca810af2 0xa0c0a285730896 0x2a042f289e90f1a 0x21f643e815902b6)) (q (w 0x21f643e8b230f91 0x1ee24f4c6f71095 0x33543b94b239936 0x15e42bb844b0a12) (w 0x1ef23b9cf170bca 0x2a043b9815b16ba 0x2c14425477390fa 0x22b46988c591d76))) (q (q (w 0x1c144cb88430b26 0x1134287880107fa 0x15e42bb8dfd12f2 0x22b61ea81c9096e) (w 0x1f224cbcddf0f71 0x2a043b988ad152a 0xe4c68a477390fa 0x179466a8807114e)) (q (w 0xe4c27183f690fb 0x44c61b881f115b 0x2c163b987be952b 0x2f2e1c984e31a29) (w 0x2a042bc844b160a 0x223407b8822960b 0x2f2c3df4c718c56 0x2c140a285730896)))) (q (q (q (w 0x21f23b9c7731502 0x2a045e5802718e2 0x3c5c4cb87e6960b 0x31ec284857a98e3) (w 0x3354322844b087e 0x1fba64dc5e50502 0x201a66bc8011a42 0x1fda687c7e91bbe)) (q (w 0x53c6a34d159a42 0x34f607a8ee49a5b 0xc8a45cc8b90f71 0x351e38d8d3f93a6) (w 0x1f2445c8227211a 0x142417989829ac7 0x179433d888d151a 0x326c3de8de11307))) (q (q (w 0x36263b98a81096e 0xf9c1f180150715 0xeac6e982be9b33 0x1dbc6f58d99097a) (w 0x151c71d87190e5e 0x367e22d85410a8a 0xeac15f8faf0f8d 0x10341f183a3097a)) (q (w 0x1f246cf845b0af6 0x374e19587069b3f 0x362401386891b3d 0x1fca6c4c7730516) (w 0x31c678b8c711306 0x265c6388d630f79 0x15142a38a811b12 0x1eea638c7730a82)))))) (q (q (q (q (q (w 0xa5c07c46e78dce 0x3e63dd87b91172 0x358e6cc872f1c75 0x23d26c4c3e3081a) (w 0x116c2bd8d890746 0x1eec37389830f92 0x1dcc29f8a81004e 0x23d63b98a1d18e2)) (q (w 0x56c37bc6f70f79 0x1bba6c4c14f18e3 0x31c454046ef892a 0x1b1247ac8f5029e) (w 0x5403486d70dde 0xeac77483e307ce 0x16fe32e85be80d3 0x1bbe3b988f51439))) (q (q (w 0x22c0b38d711f31 0x1efc37b87bd09c6 0x1bde3778a810ad6 0x19ec64e888f16f1) (w 0x287669387e691eb 0x72437b8d0f132e 0x1bde37781131502 0xc0c28f871b0645)) (q (w 0x260c22587c90af6 0x151454087bf1796 0x1bdc37787730a82 0x1c6c3ac83228a3f) (w 0x1bdc0ad851e96f3 0x1ee40458f5e8a3f 0x1ca46a34c718f7e 0x22e645c87c9044e)))) (q (q (q (w 0x22e2687c729172d 0x151429f8a8118e2 0x1bdc37787730a82 0x37845408d890a3e) (w 0xd9228fc773096e 0x22e619486f78606 0x151c2b584b71712 0x1dcc29f851f0dce)) (q (w 0x31c600b817c9713 0x232c37a828d054e 0x1ca4129825d1c76 0x15140e489cb0606) (w 0x1b9c5c487c90a82 0x2a043b9853f0a3e 0x2e2669687be9397 0x2a045c489cb01f1))) (q (q (w 0x147c37787730a7e 0x3e625b87731bc2 0xeac09f451fa0a6 0x15e41ee84c4827f) (w 0x2e12377d08d1c76 0x37f426284290a1e 0x422a287c5790aee 0x1b42878e3b08b2)) (q (w 0x1b2436286d70dde 0x1ef2036c0110192 0x3e8a22cc7b90dd2 0x17437e87190032) (w 0xeac1d28e010356 0x147c22c450f806e 0x3e43ce44599502 0x2a040e4806c8a3f))))) (q (q (q (q (w 0x3cc08d8ecd0236 0x116622c815b0a3e 0x16b4430906d0355 0x7243e688ab0862) (w 0x131401b84c11502 0x1cf438146d781e6 0x31d451d81ab076e 0x124c28786d70f9a)) (q (w 0x130411780370ca2 0x35046918e73098a 0x3cc22c8a810392 0x116425b8de10a3e) (w 0x11661c983f08357 0xa5c1908a711285 0x227a36bc86b0a1f 0x12e42d746ef836e))) (q (q (w 0x3e482444b98caa 0x2a0464d87bc8e07 0x37c438c47738f92 0x1f3405885fb0e3e) (w 0x15e46fe877308a2 0x1dc71647738356 0x1314018806c913f 0x1bb4400406d8236)) (q (w 0x260c4e5c6d70fea 0x1f2454081ab0e06 0x2e1636b87f494e3 0x22663818b2d1131) (w 0x11640d483a30b69 0x22d4382863104a6 0x112c2bb81c9163a 0x1e2c044857908a2)))) (q (q (q (w 0x19ec4bc87f71ada 0x2e1403680f114e2 0x72438181ab1132 0x2b22318c51f1502) (w 0x3a43188ab71c7e 0x2a0438181c900da 0x2b8446946318a3e 0x18c43b94705863a)) (q (w 0x20145c5815c8ee7 0x18c43b98dfd0356 0x57628f8a810392 0x40dc035c32900d5) (w 0x22d6435889985e6 0x37c41ad866b0cfd 0x17ec4488a3b18aa 0x22d4402815d1106))) (q (q (w 0x37f4036850901d2 0x18c43b985790aee 0x147c0d58a810392 0x6ac3dd415d8e06) (w 0x2a0438186d70c63 0x57625b815d1bc2 0x2a2c33fc7051085 0x203a382c0e90f7a)) (q (w 0xc3440a467f8cfe 0x1c1433f81b71f8e 0x2a040ae81ab1396 0x23c4162467f8e06) (w 0x26844078a0d0302 0xa5c0e4850f05e2 0x5746af880e85e3 0xbc43778a810e06))))))) (q (q (q (q (q (q (w 0x3e425b867f0c56 0xa5c540815d0356 0x2ea434e40f98e06 0x3a45458899108e) (w 0x15dc28486d700da 0x57428f81c901f2 0x1b654087030c62 0x18c403686d71bc1)) (q (w 0x5543818a81096e 0x15d47cc406d8a3e 0x323c61b89e902ce 0x1a8c31f87b10fde) (w 0x171c2e085a30ad6 0x212a07cca8100da 0x17042d187f3111e 0x3f84487415d80da))) (q (q (w 0x1efc2f28add0116 0x1b42e38a811f7e 0x32ac23989ec8357 0x17941c98cd519ee) (w 0x1a240d587a71d0a 0x2a0403685c70b82 0x1ec46d08a948357 0x100a178c5c70b82)) (q (w 0xe4c23484731fa2 0x1e94453880710fa 0x2a0401382f10356 0x5720d5c06d0b8e) (w 0x23d440a40f981f2 0x3e43d287e71022 0x171c0d5853f0a8e 0x3c5207cc06d0b82)))) (q (q (q (w 0x2a34463887920ce 0x1f2454087c71f7a 0x142c1f9415d81f2 0x138c0458dab0726) (w 0x2a043df81ab9ff2 0x5743e3806d0b9a 0x208a0aec0f92092 0x77c540450b8b9a)) (q (w 0x17340d5880683bf 0x151c5dd8a808a1f 0xfd44308d968a3f 0x201c277808b0eee) (w 0x37f4225851f114e 0x3f3481885790aee 0x20440ef88150a8e 0x203c3fa828b0a1e))) (q (q (w 0x3e4824815d0fce 0x40ec0368a81004e 0x1f240aec98301f3 0x2de20efc06d0b82) (w 0x100c2a28541080a 0xfcc7e8843b0af2 0x2f2c1c98b7d0896 0x323c42184e30116)) (q (w 0x1b454087ff0fda 0x17343fb44ef81f2 0x17343df450f9002 0x6ac3e4806d0a3f) (w 0x17343f445759502 0x13ba318c7ef0356 0x77c824815d0aea 0x2f2c58287f682bb))))) (q (q (q (q (w 0x15e42bb844b0a12 0x138c68341df9502 0x171c0ef85471046 0x3dc3da41df80da) (w 0x151c17845758f46 0x171c2ba81df1096 0x3e40368a810b82 0xf6c46e41df82ba)) (q (w 0x151c07b83310af2 0xa9a07bc7ff108e 0x12fa178c28b0606 0x15e46fe83db131a) (w 0x20143fb85471106 0x6ac635817505e2 0x1b454085e501ee 0x77c824815d01f2))) (q (q (w 0x40f43f640f78c56 0x3e407b87e50fe6 0x212a07bc1df02ba 0x6ac41142f19a3a) (w 0xf6e540828b209a 0x17341ed81ab0fed 0x3e40368a8105e2 0x412407b84ef02ba)) (q (w 0x3dc277863103be 0x1b454081df2092 0xc7454c40f7a076 0x3c5c0c490090f4a) (w 0x5761c9825681f3 0x2a0478b81890f4e 0x3efa0efc06d0b8e 0x95c1c98807063a)))) (q (q (q (w 0x1b42e38a810312 0x185421e893685e3 0x223454689ef1e16 0x208a1edca810cf6) (w 0x62412b8393120a 0x1b42e38a8101e6 0x3dc1ed81df05e2 0x1fdc0c4815c83bf)) (q (w 0x1b454085c703be 0x3e4540415d81ee 0x2b4c40a41df81ee 0x2a92178c7c7205a) (w 0x20143ff82810a8e 0x42440ef82f10fea 0x1eba0efc15d1502 0x3dc54088ff1e2e))) (q (q (w 0x241442342f182ba 0x2a0447f80f307b6 0xf6c47f87fe87b7 0x2a040ae81df05e2) (w 0x2a64496415d81ee 0x20440efc189063a 0xbc62d185c1191e 0xbc440781df191d)) (q (w 0xbc650b881083bf 0xbc42e68a17100d 0x77e0ef8189195a 0xbc63d785c10f61) (w 0xf6e3e38bdf00d9 0x13be3c18d2f11b5 0x13bc3d345758f62 0x19a2277c5750b9a)))))) (q (q (q (q (q (w 0x3f5418c829910e6 0x18c642585758cf6 0x18c42e685751045 0x32b46b384ef205a) (w 0x6241ed85931ff2 0x1fda318c06d1502 0x20044c885cd0726 0x3dc0ae863110a6)) (q (w 0x1efa07bc06d1502 0x18c6036815d8b8e 0x22bc7e884690805 0x18fe1c984e31796) (w 0x1e9466a847d1bc5 0xe4c2cc86630c7e 0x2a042f287c70c62 0xdf2318c0f702aa))) (q (q (w 0xa9a31fc2811f7a 0x18fc3f3828b0286 0x53c2f28c6b02ea 0x18c454080f701f2) (w 0x3e45ae87f481f3 0x40ea07cc0f71502 0x2a0431880f911fe 0x3e40ad80f681f3)) (q (w 0x100c82188ae81f3 0x2f2c7e883f30876 0x18c61c984e30116 0x323c318815505e1) (w 0x3e407b806d1502 0x142e285884a8c7f 0x6ac28fc51f0f91 0x18fc0ef90490cff)))) (q (q (q (w 0x77e07c806d1502 0x18fe647863105e1 0x3dc0ef81610cfe 0x19fe540806d01f2) (w 0x6247fc8cad09dd 0x58431f867f2092 0x2a0407b80f903be 0x14dc24040f780da)) (q (w 0x29d4322843f18f6 0x3e62f2828119aa 0x77e40785c7100d 0x2a042b5863101f2) (w 0x3e4207cc0f700da 0x3354322887919ce 0x13a40ef85e50502 0xb1483c851689d3))) (q (q (w 0x166433287bd147e 0x1794274839309ea 0x2a042b584b701f2 0x412207cc0f700da) (w 0x13a67fc88ff1206 0x3dc54084b701f2 0x22c482e89ee81f3 0x208a277c5e5111a)) (q (w 0x1fa229bc8470b8e 0x231233fc7ed0b8e 0x1c9c32382010bf2 0x112c1248b591da6) (w 0xda41b283fd0e36 0x278444185791bfa 0x1b5e2a3815b0606 0x1bbe3d785c70f4d))))) (q (q (q (q (w 0x19fc27786d70a6d 0x179407c80f700da 0x187c36b87b880db 0x3dc036863109de) (w 0x1b654085e501f2 0x250c29281af03c9 0x1b40c4886b0632 0x12dc27480f71502)) (q (w 0x203a036c0f71502 0xf6a07cc8110b82 0x23c40d643db80da 0x6ac0c49048835b) (w 0x6b40b241ab995a 0xf3c0248a8b2092 0x164c2218ebb0356 0x1b41ed8e0b1a62))) (q (q (w 0x1b625b8a8101ee 0x26ca07bc9fd0f8d 0x1b43e241658756 0x13842f2887e835b) (w 0x5943df43db8a66 0x1e7425987c706fe 0xf6c43b865f0f6e 0xf6e5de81ad0a66)) (q (w 0x11ec2f283931a51 0x12dc0d683db09be 0x27242eb903287b7 0x13a62c4858f0896) (w 0x213c1bf848b1a2d 0x161c225853f07c6 0x14cc0b584e10b1a 0x41fc3e744ef8756)))) (q (q (q (w 0x36f416e84e88daf 0x187c16d85fb0a7e 0x14cc03684ef0f62 0x175c6ab44e98dae) (w 0x112c67386350806 0x5ac83e84e10b1a 0x208c40f87a70bf6 0x1b5c2998c6709d2)) (q (w 0xff455c819489d3 0x36f42da858f0346 0x2e641bf84070872 0x37c41d581651b6e) (w 0x9645a541958bf6 0x26c058819d0cea 0x1efa058cee11476 0x44c30f87c9032a))) (q (q (w 0x65663386d709d2 0x14cc68c85f120ed 0x187e48882da89d3 0xf6c3e381950f79) (w 0x2e1a0cac7b7035a 0x6b40ca8533063a 0xbcc48d41958f7a 0x98433d888b20a2)) (q (w 0x41446738bd88e07 0x16362998d9b0b1a 0x1c1627087f3158e 0x37c43b9c1ff164d) (w 0x10e410f8ac319e6 0x98438187050bf6 0x14cc34484e10f92 0x1dca382c7b70f3a))))))))) (q (q (q (q (q (q (q (q (w 0x2b0c6798df10a9a 0x208c2fd809b043e 0x1e9c13084e10e06 0x1a2438287d5103e) (w 0x3aaa04dc53318ce 0x7743dc81a302f2 0x101c3e4826112fa 0x1edc03381651732)) (q (w 0x26c01383ab1b6e 0xf6c63381ad032a 0x165c156409b8f7e 0x324c43f8c470cce) (w 0x87e29987b109c2 0x331c179891b0b19 0x87c3ce826109c2 0x31dc399421f8f6e))) (q (q (w 0x35408d838b0b1b 0x5945cc840702a6 0xeac10f87b700ce 0x319c04d87bf004e) (w 0x1f1c0ca81ad07b6 0xfdc01f83ec8137 0x87e27487a4832b 0x41f420146d78dae)) (q (w 0x2c2381c8150f6a 0x112c2c1853f0cee 0x1c0c058c5fb0c6a 0x1a642eb85f10dae) (w 0x137c1c98fd10fbe 0x1f242998a090cbe 0x420c7b384028e07 0x17c426f83931fa2)))) (q (q (q (w 0x14cc504865f0d32 0x2c483d88148be3 0x1a642eb87c90be2 0x282432f84df0fbe) (w 0x4142058c7030a66 0xbcc3e482611236 0x137c1c987df0c42 0x2c42998a090cbe)) (q (w 0xf6c04d87b7035a 0xdb4613409b8f8e 0x2c6310866715ba 0x82e6f986a70415) (w 0x307a1edcb351555 0x52438586cf1a7a 0x12f42d745f18656 0x3cac73b46218c9e))) (q (q (w 0x3b2353c0f30662 0x2cfc69f40ed892a 0xecc519470382a6 0x41fc50340f181e2) (w 0x1e7210fc21f0767 0x1c160d687cd09d2 0x1dce51982b90b69 0x17ec356864f1b79)) (q (w 0x1f242fd87728eef 0x41bc31887bf0756 0x6b4382879d0136 0x1fd448882708f9f) (w 0x138429984ef1022 0x26c83786310f7e 0x6b438287cf0f3a 0x2044277881e8f9f))))) (q (q (q (q (w 0x193c6de87be89df 0x18c427785fb0d5a 0x1f3c3ce809b20de 0x1b3a277c705035a) (w 0x1d646fb83e30706 0x39fc29f85850896 0x3ba41458c1d0756 0x1d6618083311652)) (q (w 0x17ec438862118a9 0x1b5417a8759103e 0xa2c7748b2917e6 0x18ea310c33119de) (w 0x1614707844b04ba 0x28cc2da853f0066 0xcb440085fb05b6 0x16d236ac3ab0666))) (q (q (w 0x1f242fd8a33187a 0x13840e483ab0daa 0x4b236ac7bf0652 0x345c2458aab01d2) (w 0xf9c1f1804f06fe 0x39fc29f85850896 0x1efc27085330756 0x7243108bf30daa)) (q (w 0x1c1431884e10a66 0x26c0d6906f09de 0x1c642ee8ac289df 0x6a470786fd04ba) (w 0x10e451985b50066 0xcb42fd8df10756 0x13bc3ce45dd8666 0x206c31887ac89df)))) (q (q (q (w 0x188631f85c720de 0x41bc036821f0c71 0x1fbc7888810843f 0x1fa478888068c73) (w 0x13bc10f86390c3e 0x41bc299806d0c42 0x26c31881ad09c2 0x2b6c0c48d64843f)) (q (w 0x1f2230fc4e10fe6 0x324a31cc3310eee 0x18fe3f481891aca 0x335c2eec5dd0eed) (w 0x13a430f863f0c72 0x13bc0e48631043e 0x41bc299806d0c42 0x24b210fc09b035a))) (q (q (w 0x1e72277ca090cc6 0xecc3de421f843e 0x6b43e683b3a0de 0x21a43548a328c3f) (w 0x18861d580f31c9a 0x1b1422a805d07cd 0x8bc0d486fd0e32 0x36f42da864f0d5a)) (q (w 0x17ec21c80f11be2 0x36dc30f86210f92 0x6b483781c90756 0xecc6d8882281e3) (w 0xece83787c88353 0x22ac2d584b90415 0xafc1d985fb0ee6 0x6a4079828b1c9a)))))) (q (q (q (q (q (w 0x161a105c1ad01e2 0x137c1c98a090162 0x1eec138853f0f7e 0x82c3e487bd0a66) (w 0x6b483780f10352 0x28cc35484c48163 0x1ee2078c0f31cee 0x6b429987bd11ae)) (q (w 0x62427740b18162 0x26c058821e8353 0x2c46d88c8e8163 0x2c604d81ad20de) (w 0x212c68c86db0409 0xa3417a42058a66 0xf9c3808dc48417 0x37242a884550ea6))) (q (q (w 0x2aac32a84930b66 0xf92146c3ab10d2 0x87a17ac38300ba 0xbd436243b381ae) (w 0x10d42a88dc90ea2 0x263c51984c50926 0x36dc1d580f31dd2 0x17fc2fe828c85eb)) (q (w 0xd92146c3ab1466 0x25c443582f300d6 0x1ee414680e902a6 0x72403682f5040a) (w 0x1ee2035c1ad20de 0x34543f442058312 0x6a43df428d98fa 0x6b4299806b0f72)))) (q (q (q (w 0x1f242ee828c80d7 0x7241d9806b0d4e 0x26c0d6906f0a66 0xfda035c21f0162) (w 0x3f4424e889f08e2 0x323c26f83931412 0x6b4299906f00d6 0x1c0a035c7c70136)) (q (w 0x98c030409b9e46 0x2c61988e6a80c3 0xbcc0a9900706d1 0x3cc0a9809a8353) (w 0x1a7c2cb82ae8137 0x6fc08986d6843f 0xa36035806d2092 0xa34299895d170d))) (q (q (w 0x13a40df428d835a 0x1b6035806d2092 0x87c00683cb1285 0x127424d839f122a) (w 0x324c623865f0cce 0x6fe299859309c2 0xece2c985e52045 0x6b403681bf0f39)) (q (w 0xecc3db81a900d6 0xa34036894300d6 0x401c0ee41a9835a 0x5d43db879d00ce) (w 0x6a446382b118ce 0xa3403681bf0a66 0x6a63df806b035a 0x3ffa036c06d0359))))) (q (q (q (q (w 0x126c00689150372 0x164c56d8c47093a 0x79a0dfc4e11ff2 0x7f4549886f0476) (w 0xa6c14c800d134a 0x14cc46b87bc83cf 0xa360d681a900da 0x1e74058809b1095)) (q (w 0x304c59f409b844e 0x200440281531fd2 0xbcc4a1809b0f46 0x14cc6909035043e) (w 0x41bc2ba828d037e 0x6244c881e7035a 0x6a47fc8ebb00da 0x1b63df806b0b26))) (q (q (w 0x1ac0d58db1010d 0x1c4c134406b80da 0x156c26c84c880db 0x2f144b085b6810f) (w 0x1ae432e86810d06 0x26e1a5860f1892 0xb2a043c65f010d 0x134c26441a99d26)) (q (w 0x184457141ab8932 0x6fe600800c835b 0x3aca0f3c01303ad 0x14543a2421f8332) (w 0x247c3e6428d8d92 0x24e20a80928767 0x41521e5c40f0bc1 0x15e220acc230856)))) (q (q (q (w 0x12c0e044b982c6 0x4d2274c5b90b6e 0xb9634e80bf05ca 0x132a277c0270f85) (w 0x13bc24f850705ca 0x2b6a172c52d0cfa 0xb9617287c10936 0x15d608d8bf707cd)) (q (w 0x3b722eec06b0f81 0x12c166461182ae 0x19f466481348c3f 0x28fc5d081fc826b) (w 0x188418f869c8c43 0x4cc06284d107a2 0x100409a800b017e 0x127c33e85070a5a))) (q (q (w 0x2fe2aa82e509b2 0x3912062c0270bb9 0x2fc3e141338aae 0x261c16240bf818a) (w 0x28fc1ba8fc9050e 0x2e0c14b831d031e 0xeec2644135960e 0x18c62ac8f388c43)) (q (w 0x17743e08da70f85 0x31c1a281388c73 0xa7c2508109058e 0xdb44778adc818f) (w 0x10ec20d840286db 0x19f606c86388c7f 0xdbc45e83711111 0x742f982248d4f))))))) (q (q (q (q (q (q (w 0x3b7c356401d8306 0xbc436ac5fb0307 0x740cb81b70f5e 0x1ec41ba8329147e) (w 0x1a742bf88fa8daf 0x6d41b686611886 0xdb63a7810b119e 0x192234ec6d70f69)) (q (w 0x160420184cf0886 0x1a8429a857d0afe 0x31c09b86a71f3a 0xb0c34e874f017e) (w 0x34241ba8a3f003a 0x343a781370d4e 0x2fc33e80c706da 0x2b740d78e2e803b))) (q (q (w 0x1d3c09b86a7003a 0x2fc063836d001a 0x2fe2778638803b 0x1364310401d803a) (w 0x38940df40c78ab2 0x136423383bb181a 0x4d433c41378ab2 0x25a00ec639003a)) (q (w 0x4a204bc4d90ab2 0x5ac05f84db020e 0x244097401d803a 0x167433184c8817f) (w 0x162c21d812f003e 0x41405f84030ab2 0x136c0b58e470252 0x77205fc52d0a6a)))) (q (q (q (w 0x2b442e88af702ea 0x106c20b80651056 0x100c3eb879108ee 0x15546cd8e33102e) (w 0x4d60b584db0b0e 0x100c20d841715ed 0xbcc14582a702ea 0xb0c55086a08587)) (q (w 0x161c2aa8e331b36 0x2002161c16b09b6 0x1e2c23b85d3130a 0xb0c20187f70fa2) (w 0x38cc2258d9b003a 0x5ac26d85870aaa 0x11e405fc0bf0f72 0x15546cd8e330806))) (q (q (w 0x12940b584db0b0e 0xdb62368f8a8587 0x5ac2c585590805 0xeee296853509b6) (w 0xb0c252836d017d 0x2fa161c2c30776 0x14cc7c585591962 0x120a05fc4db02d6)) (q (w 0x275c09a8b4319ce 0x38cc2c38d9b0aaa 0x136c0b582c3017e 0x3e2c2ac8cb0817f) (w 0xddc7cf8239050e 0x3d9418e8a391f92 0x2fe26d816b017e 0x136c0948c5d120d))))) (q (q (q (q (w 0x136c0b58da302d6 0x155417240bf817e 0x25c26d8a65026b 0x2d3a04bc16b017e) (w 0x159a05fc30b0626 0x8e626784cd0a02 0xa1e2a486010d61 0x16da161c5c31cd1)) (q (w 0x12fa1b6c61b078e 0x46a1ddca671a36 0x9545ff44178022 0x320c5b7870a88cf) (w 0x120e2ad8b1488f3 0x14067ab804b1b05 0x2fba2bec30f1ff5 0x64c6ee457f82b2))) (q (q (w 0x188628683fc8b87 0x24ea33ccb6906cd 0x105c08d8291005e 0x2cac33c82bd0582) (w 0x1a7633384c88cfb 0x1a9e3fd80270ff1 0x261236bc0051015 0x1db42f1445f88be)) (q (w 0x151c16d45e38e22 0x1c0614e8bf08db7 0x3cea382cc7306f6 0x3cba3a8c52116aa) (w 0xc141b147538ce2 0x124c2a5884e8eb3 0x1e4618282a68eef 0x1c1a3e7c5611665)))) (q (q (q (w 0xed45868737014e 0xafc1488706814f 0x29c3058b710ede 0x2f474340a7800a) (w 0x399416082bb0062 0x1f460d08dbb1dd6 0x37523eac4db0b15 0x224c2a747d7881a)) (q (w 0x1f7e2ad89368a9f 0x41c71a8c510999 0x2a323f2c4d70932 0xebc2da47e98cf6) (w 0xf4426847ef834e 0x1f562ad87d48fe7 0x46608c8a9b1725 0x2eba389c71304cd))) (q (q (w 0x4342684853866a 0x16c460b85ae90c3 0x21f62ad8a8490e7 0x161e2aa852b0b0d) (w 0x36fa43fc5091401 0x3743674883852e 0x134c2584889819a 0x19de2e28676911f)) (q (w 0x22461bb88e906f9 0x12ca449c4d30959 0xa5c33444b38a12 0x124c75c84be9133) (w 0x116c2a08572913f 0x22be2ac8cc0914f 0x130a45ac5551981 0x123425448c58ca2)))))) (q (q (q (q (q (w 0x7dc1a68324919f 0x24844a048d785c2 0x3bc43008a6691b7 0x398c189868c91bb) (w 0x247400648ef8e22 0x135c2658cc10202 0x2a0a47dc66311eb 0x23fe14b8acd008e)) (q (w 0x2132481c0cb0d89 0x232a482c0270a32 0xbfc18985150a52 0x114c28e857a920f) (w 0x6b61e381ac921f 0x1662488c3930439 0x244448c491b8bce 0x247613090109223))) (q (q (w 0x13123acc2610eb1 0x25547a549218a8a 0x13ec22089149277 0x255624c8c0f099a) (w 0x25762db84450991 0x15ca4b0c06717ad 0xcc08d45538aa6 0x19c2ba497180ae)) (q (w 0x29124c2c53f12fb 0x14c47c3498d878e 0x26cc2c384029367 0x81c1b4458794d6) (w 0x15c4ec49c9841e 0x275e19488809397 0xfc24ecc49d0961 0x395a1e2c3c500e2)))) (q (q (q (w 0x176c34949e9885e 0x2cfc70a4a018626 0x1e461458790940f 0x15ec2bb842b08c5) (w 0x56429089ac941b 0x1d141468bbe935b 0x7345018126942f 0x101c1c54127809e)) (q (w 0xc2c0ab8368839b 0x29162aa8d049407 0x3cd2532c28103c9 0xc745084a6b8782) (w 0x29d61858c3a94e3 0x2a0628c85690af5 0x1332545c5ef1f11 0x100429d4a958202))) (q (q (w 0x10f42424a9b87fe 0x364453b84c4887b 0xe6465f448581e6 0x2a86170835694ef) (w 0x36e2552c24503f9 0x8845524ab79c02 0x2a96170864d0c96 0x161a55ccd5d0b11)) (q (w 0x59c059458789a6 0x2b0e148821e8167 0xdd2563cce50b15 0x96431e47018e02) (w 0x141434342598ba2 0x29a176c2ed0cd2 0x2b747e440a78fa2 0x304334450584e6))))) (q (q (q (q (w 0x12bc25884fd12aa 0x31b2060c5930932 0x2406044fd8bce 0x30648a84b08013) (w 0x1a1e0118cf107a1 0x1f4602e80570d91 0x255624c84d70991 0x313a564c18b1259)) (q (w 0x14041e74ad189ba 0x87c15f4ad39eae 0x2192248c6590922 0x2b6e21f843b10ea) (w 0x3b52570c72f1b31 0x116c14a4ae38bf6 0x2bde5b88c1e852b 0x100a582cadd0a2d))) (q (q (w 0x2542583cbfb20ca 0x32586c4a90032 0x14244ea4b2799c2 0x2d4459e89ee965b) (w 0x9042dd4b358932 0x188c31383c10b26 0x189e43d8f1c8c47 0x24da43dc55b180d)) (q (w 0x2d4630a8b438ac2 0x1aba5acc01702fd 0x10c41f1495392a6 0x2d762a4844d0d56) (w 0xf8c1f480310771 0x2da61e684cc8773 0xb225bcc1611875 0x11625c2c29f0212)))) (q (q (q (w 0x15e222cc077077e 0x100a5c3c4cb0a7e 0xc2419c4b898a62 0x299c11a8a731196) (w 0x1c6c392866d0d5e 0x2e2e397838a94e7 0x2de45d0c20306cd 0x2ea60b083310cfa)) (q (w 0x2e025ddc15f1989 0x7341f24b8197ce 0x1a0460241cd87ce 0x350c1228936978b) (w 0xe825e5c67b0d76 0x240a012c0250842 0x1984162490381b6 0x1a0c2924bd78d7e))) (q (q (w 0x1052292c64b0d6e 0x85c7f244158852 0x1284086442985c2 0x2a8e2ad84c91546) (w 0x24e624984951271 0x2f6667586530af9 0x1d6a5f3c0d70f55 0x1d6e26284bf0caa)) (q (w 0x2fa61e7844117d1 0x63c2cd82211341 0x128c3424bf38b26 0x1a161708b628947) (w 0x1a1634280c310ad 0x1a1433482e716c5 0x7f2342c2970b26 0x6ee34281bb17e6)))))))) (q (q (q (q (q (q (q (w 0x63c2cd8221055d 0x2ffe6f08a6697e7 0x16e45f98ab303f9 0xa5c2c986850376) (w 0x288452890408377 0x6ee0dd82970b26 0x27e2342c0d91049 0x174c1f2482593e6)) (q (w 0xf347a449f380ce 0x304e5c2800c93f3 0x305e0c9839d0b3d 0xaba60fc0050f85) (w 0x353a190c18f0642 0x26d44d34c23831e 0x1e141aa49a7947e 0x1eaa1aac297137e))) (q (q (w 0x1f02613c7a9004e 0x1242dd4c3789de 0x30f61858b209877 0xf2a621cde30f89) (w 0x24542cc4c478eda 0x1f0263bc5f518a3 0x126c2584c7b800a 0x10d4276893298fb)) (q (w 0x1abc356822d0c5e 0x19b4616841306c6 0x23a2317c305123e 0x97c50146af853a) (w 0x8ac20588ca91d3 0x2dbc1b483650d26 0xbc4fa4c9b9906 0x3fc4364402f8062)))) (q (q (q (w 0x36cc7ae49f581aa 0x24aa655c5e518da 0x104c4984cb18ca6 0x19b448f868d070e) (w 0x10d4336868f09da 0xafa1c3cae710b2 0x3c3a498c2bd18ae 0x1f5c36789590706)) (q (w 0xe0e3038a570e1e 0xc241b182070d19 0xa442d480b898af 0xf6c2a583830976) (w 0x3ba41d588591652 0x213c24983828173 0x2e419a86a91ce6 0x178205cc3ab1dd2))) (q (q (w 0x35ba1c1c71b0872 0x12ee3eb89590816 0x1db425f84930705 0xe0e38787111bee) (w 0x16a642c823514cd 0x2ca6198830b06c5 0xb92049c2110125 0x5ac3ea42118aae)) (q (w 0x4ce340813285cb 0x22d2318c4d90c61 0x128454a47d5893e 0x29ae26c8a6a916b) (w 0x2b6a447c499111d 0xd244d34a958ac2 0x25761e3895c934f 0x2a920b2c5cb02c9))))) (q (q (q (q (w 0xe9449044298852 0x25862e589609243 0x9d233cc32f0cf1 0x174475f42758b8a) (w 0x20842e388448ba3 0x2b6e23d8b7e954b 0x1ffa593ccff164d 0x340265fc7f70b8e)) (q (w 0x17044224cc58116 0x2f7e5ef87c6998f 0x1a4c664c40f0d81 0xc2c07185270952) (w 0x129c365889c99af 0x2122365c30506fe 0x3a453d4cc7998e 0xdfc1f983a30986))) (q (q (w 0x139424685270952 0x2c9a53dcfcf0116 0x3943f881890f06 0x9c0028a7b198e) (w 0x9c3e547f19f9e 0x3643f8879c94f7 0x36044d28a648fe3 0x26962c98c650312)) (q (w 0xca40748fdb0cb5 0x12343368ae713be 0x277c76b8e5893bf 0x12fc2a68df10cda) (w 0x17a455849df891a 0x9c4ef87ca94cb 0x144e0b5851293bf 0x1534593c5271619)))) (q (q (q (w 0x123416a4cc78a96 0x33862eb8c6c85ab 0x3c0c2d189811d16 0x152c5934ce7891a) (w 0xb541bf8ce7164f 0x3c0c3368ed707aa 0x123459342d5891a 0x9c16a87ca964f)) (q (w 0x339e1c784fc85ab 0x3c247458c1b17a1 0x1f321fdc3fb0a22 0xb542c984031932) (w 0x16e411b84e897a3 0x339c5e84c1b8c8e 0x1a048314bd18fe2 0x1fc45e887cd19df))) (q (q (w 0x26425442d585aa 0x1234013838506fe 0x3c0c58640998fe2 0x17243e34bd19dae) (w 0x26467fc7b719ef 0x340616a879d000a 0x31a476b854d164d 0x34043dd8a7b0cda)) (q (w 0x1f9a634c3d50f9a 0x17243e98fc101ca 0x1e823f3c7a5101e 0x17a407281fd1b02) (w 0x1e7c7a982810c9a 0x11ec28987af0b92 0x3bf466b47a18aae 0xf5466bc48d01a2)))))) (q (q (q (q (q (w 0x22c16c8f789a03 0x1f9c0c48d010f5e 0xb5463480d90f42 0x1f7216cc0050fe2) (w 0x1e5a680c3d519ae 0x1ebc272847f11d2 0x84c3b248e98b92 0x335c00285d50fda)) (q (w 0x1f9c4748d0105b2 0xf5400280d90f42 0x155c3f882d50c56 0x84e3dd8a7b18d2) (w 0xd9c0a78e790b11 0x203c2e487d285b3 0x8542d0837f05b2 0x17a4558824904f2))) (q (q (w 0x155c35d832911e2 0x260210ac1330d02 0x19b476b8f03164e 0xb541ea848d108e) (w 0x3b5c66342d989d6 0x175624683d50cda 0x17542d2c5a514cd 0x1f3416c848d000a)) (q (w 0x84c10a80270f96 0x1fc423d8005091a 0xe8c761421385aa 0x14fc28484bf0952) (w 0x12340b585131182 0xb662938a7a842b 0x12a41bf83850f6d 0x3d8c3f8848d05b2)))) (q (q (q (w 0x3d8a16cc0050b92 0x3b5c58640998132 0x1429f88e8870b 0x2643ee8f630226) (w 0x29ec3f882d505b2 0x148c21389808133 0xdfc1c784a90806 0x26425f83a31e6e)) (q (w 0x18ac1ea848d07f6 0x3d8c53d82130fe2 0x854407409985b2 0xb547b182d90132) (w 0x8dc2dc40998fe2 0x258a109c65d12ce 0x8563078cef1f36 0x11dc1d0802103d9))) (q (q (w 0x17a427a81850c9a 0x85610a8bbd04f2 0x1f1c04c815d0009 0x26425b855d15a6) (w 0x1af480e896682bb 0x1ada16ac60f193a 0x11ac23b84030d02 0xb545de852502ba)) (q (w 0x1404c821502ba 0x39433f42d9894a 0x1404c8bbd0312 0x394157867e8a4b) (w 0xba4170815d05aa 0x85416c861703fa 0x14940028099094a 0x129410a815d05aa))))) (q (q (q (q (w 0x57457580050132 0x26400284a5042a 0x85604c87be82bb 0x8542e6815d0f91) (w 0x396432d415d800a 0x26440c489a8842b 0x147c00242d58b26 0x152c69b83fc85b3)) (q (w 0x12341dd8ed71e06 0x6e40158a7b0ca6 0x12dc454880485d3 0xe8c2fc89de8a4b) (w 0x17562d18d311c16 0xeec33fc54b0e35 0x3b5c32d87491c72 0x17543fb88030cda))) (q (q (w 0x1234013852505d2 0xba60dc85a305b2 0x1d241dd8f030cfd 0x12343368ed70cb6) (w 0xa2c0dc8a7b0b46 0x1f3404c815d05d2 0x129416a87b902ba 0x1216ac0070132)) (q (w 0xb543db80991452 0x1de4792895285ab 0x25646a285e085d3 0x34c69b828d0eda) (w 0x1eea1ddc66d01ce 0xb5404c84b718b2 0x142e987b70b26 0x2643df848d07ae)))) (q (q (q (w 0x5760ae87cc85ab 0x1dd41ddc3bb0f71 0x1234781862b004e 0x174c3db866d1dae) (w 0x26941dd43d7800a 0x3b5c2468f030c56 0xb6416a83d70cda 0x174c3db815d0132)) (q (w 0x57604c87bf000a 0x1f2a16ace9105d1 0x171c3e3802702ba 0x57604c87bf000a) (w 0xc3c74a820d116d 0xff433688ee85d3 0xf5e28c868e8777 0x29ac0d68a472005))) (q (q (w 0x19bc276868e8a4b 0x19fe2298eca8bab 0x2e00581090fe5 0x426404815d1015) (w 0x26623a4cb6b03ad 0x295c11a862d085a 0x1d9642c8a670ae6 0xaf23bac1050019)) (q (w 0x3302169c2d305a2 0xfac60d47a18ab6 0x164c2db81930312 0x32ea0c4cc6d18d6) (w 0x27a426043eb82ae 0x20a23e9c0f3131e 0x3c023eec02700d6 0x51448f47e7885e))))))) (q (q (q (q (q (w 0x299a3f8c1430fdb 0x16d23f9c42d0856 0x162a454c22f046a 0xe7c44748c1952a) (w 0x23be0d0886691d3 0x14ac50449538b92 0x16b445549918936 0x261e0fd8986934b)) (q (w 0xa0456f86911605 0x17c660e85f08d23 0x1ee24d4c179047d 0x3fc47c41bb8376) (w 0x16f4022824691f3 0x23e44014045837a 0xbe016802e848f 0x2c7217dc2fb116d))) (q (q (w 0x16f6364823f1c76 0x23e624d852b1925 0x277e572801f1ac9 0xeac2a38c611cfd) (w 0x41426e8d0c93d3 0x28a66ec800c9413 0x295e26e8c411412 0x136c08084a11579)) (q (w 0x2d0459f89d294d7 0x2de45d480ef124e 0x14743454abd82c2 0x2b961df83f495bf) (w 0x40ac2bb813d123d 0x16a209ec5470a1a 0x38f431d4b038a8e 0x40e41f34b0d8ae6)))) (q (q (q (w 0x1dbc3b887190fa2 0x99450147718c16 0x280e0b08b4884cb 0x2c762ff819d0b61) (w 0x12d24fdc9fb0579 0x2acc639439b8736 0x87400f892c9567 0x147438d4b278cc6)) (q (w 0x233e28c88ce96d7 0x15e25bcc711188d 0x259c35f4ba9889a 0x17847454bbd8c4a) (w 0x3a5260dc76d07fa 0x174c5cc4c479392 0x316676c8dda9733 0x1afa630d00d0d7d))) (q (q (w 0x311632f848b188a 0x116c634c5211915 0x33bc3bd84029917 0x259c368477b8c1e) (w 0x31dc20146d183fa 0x10541fe4c778d02 0x326e64d857a9927 0x32ee5e58b5113dd)) (q (w 0x331e114822d0b69 0xd9a66bc42b1b91 0x1a4a663c8a9198e 0x65c6304d018a52) (w 0x31862d785b30bf2 0x14742b9840b0d15 0x15b62b68d629a13 0x16ca686c0831b19))))) (q (q (w 0x122c32a82bf17ee 0xcbc3664d158cb2 0x346600c83889a2f 0x398a12cc5db04b1) (w 0x2f741604d1b8a86 0xcc40d085c91d06 0x347601e81c697bb 0x24c25e2c4011789)) (w 0x81c3894d218526 0x103c6350c76 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6980034645),(4,8523382169133892935827),(5,569519521387309359252769267859),(13,869299194304921649),(14,139103321989303),(17,1148538315999994054),(18,116561655931021),(19,16979255381),(23,47832446869511),(33,13825794191),(34,8781690615065086386311),(38,8191322753158112985223),(48,4169432557562009690129),(52,2109625640724954896890133483814928),(53,16980287575),(54,33852062992223840661471248),(67,9408970004807829496006),(73,1207024624592855044),(75,1139534415212847257),(76,123708547719253),(77,1148550411634352311),(78,1013428127148482695),(80,631422266007399384577456128024),(83,51839018519278748386994819051248711785115019085895743742255874052),(84,68726725247027),(87,62871669742819887916654734),(88,8522967767039607234585),(89,62871263855890825760309384),(92,2576175538225112369901912153579564),(95,567522276753776686),(96,981903480318476494),(98,2072663),(99,1013428127752904905),(118,51682885181459),(120,38387232159450402956697625),(123,8485894127209840713753),(124,1080990367291875392),(126,3173083187703512612868),(132,1013427578131185728),(140,544758604907153001020634963993),(147,534838459649020275948580544521),(153,1148541614736023735),(154,1139534415481471191),(155,1013428127551529143),(157,869299193499558033),(158,572025878663094359),(159,77072858387118536748621849),(164,1819489987813892140),(174,15100207189),(178,3800421132488487018521),(193,4685968447862754230310),(196,72846562344937013403631797),(202,972891882211803271),(205,391858251249393671),(212,69520835587228885514117270),(213,1013431976379195590),(214,132506655056079),(221,15503646772),(223,7969930299079226704006),(229,391843407506776071),(230,97926828689894800309157892),(231,1315111018065862660),(239,1035937878343753792),(240,490925348289396781),(243,3837138962656239099909),(250,4648863265240792809516),(253,138551150149807),(258,11342749748),(259,2292184663456304618860934349520912),(261,2398342471099999207430),(264,1148557008301678808),(265,9408970011955728621740),(266,36876001039406278252265522),(270,950367285595668612),(271,17531453724441157293981700),(284,76775054659769705311027350),(287,224851335888900),(291,9297848146914588983350),(294,77077507372001861825790112),(299,139104395755684),(300,4612194969170645196841),(306,68727060570129),(309,1148524019999645856),(312,55313042229327946379411543),(314,4685981958108659130390),(317,106115355779217),(323,572019281593229374),(326,37782363308677425270931460),(330,508960090381426753),(353,4169428079254102941764),(361,33539064520726),(362,123315119578146137243762764),(364,131954817818709),(365,4685981958111276752969),(366,106113677393944),(370,9408852905719489896601),(372,572025875844210733),(374,9372081020809457844379),(375,563017031214342189),(376,1080990364607520792),(378,311992325771687482215172071449),(381,247727119650816006),(390,69822218338743175975985174),(395,7859218306690127929497),(400,139100369076397),(401,14905478154053365456928),(414,1432213955031851062),(416,106115690905654),(417,1040455773166289031),(426,105565398671510),(438,1148544913740849359),(449,2576135916889267167259876921819180),(450,2535603285634659092710122863575112),(451,38388006963242141405921340),(461,990910679573176453),(473,139646366089276),(476,807168341448901064183173947460),(477,314474553079719074496963362862),(482,8523332621290379026567),(485,1639371844329447468),(491,563017030140862524),(492,45944494316609227370790936),(493,3800421132488084480022),(501,35738288988177),(509,563011532180070472),(510,224306412503116),(520,572024227247915055),(522,468430991934496847),(523,17593863946245),(530,15905980557),(532,132505111355581),(537,1148557009375445188),(539,38387453479846891496267846),(540,572019280922140745),(542,8855446084306689687696),(556,7859249837935705792647),(559,508963937396793361),(562,33853465129440271045066768),(563,562985690569449504),(568,123709689569481),(572,14610384306913283522592),(575,8892344075504449691793),(577,1148557008301646014),(578,8523413627252484005913),(579,1080987069898621072),(580,139653010940118),(583,53332421550148),(584,210474894029341685010047090692),(587,14757823148216879308818),(593,1017933924859789459),(601,117112082825309),(604,436900846270685201),(605,4686036001855420047430),(628,8781690634856698331304),(631,16980295765),(633,123155503644757),(634,132504305901737),(635,1040449724912705683),(636,4649079440771954163756),(638,132506654974148),(640,140203907670151),(642,139104395731121),(643,1139534415481462938),(645,1144046260170244201),(647,1080973873946370102),(649,8892344075503443386521),(651,1139543210366345404),(655,16107765865),(658,1085494518890553545),(667,1144040762612105321),(679,3542202753600629358668),(681,866596112242166784197556568142),(690,1148544911525994671),(692,68725181653069),(694,2109610787862814789968349610188870),(698,4503227309700006360497964179464200),(702,562979093835259945),(703,68725987065873),(707,1085491219684565152),(710,1463717709329129476),(712,1148550411030290604),(722,38388006931717495716503634),(724,69827377741871),(734,279803768539697356875224891396),(735,1130534363857469606),(737,14295670917),(744,980486898678163469707078221865),(746,68725852823612),(750,16979255380),(753,4575283464424686731308),(760,2089303610390326816050881071562756),(774,139101174235188),(776,35737685008401),(783,7342659925882862485639),(784,15053106167432971141196),(785,9372026984761090752713),(787,4685968426419525967894),(791,4686036000755103023157),(792,1013430876867518665),(796,16980385876),(799,130306759336135),(827,4685981958111276490793),(828,292764215503224854),(830,19647332212725034982252566),(831,436895898267099168),(834,117661971955737),(835,631418941461512557183219908808),(840,1148550411634352297),(845,1148557009375518903),(846,999917878962077875),(850,122106193763040056035655730),(851,1139528367697477686),(855,860288146155643045),(864,2804229396311381688324),(865,213856219611140),(866,216055242866692),(867,1459226207484157956),(868,218254266122244),(869,562996687296536629),(870,213858904293420),(871,222652312633348),(872,9408857406568660320428),(873,8523220012053610373207),(874,4685981958661636341798),(875,963875880353570880),(876,3350797),(877,4685981958111478079561),(878,4685981960860726730799),(880,3252503),(881,3837314620635906121735),(882,3350807),(883,1148557008099082294),(884,1148557006153883817),(885,3350811),(886,9408979020801700700329),(887,1035937875659399192),(889,3219749),(890,3252517),(891,35738289086496),(893,3350821),(895,3252519),(896,8892199942722308989107),(897,4169256924873794723846),(898,596756619291480130677003059360),(899,216057927548972),(900,572024230469156911),(901,217707194990636),(902,9408979010356273127603),(903,222105241501740),(904,224854020571180),(907,18610672678221916912980718385530798089),(908,216060075294796),(909,222657145061452),(910,3187007),(915,3350847),(916,62128917159968),(918,3219781),(919,3252549),(920,3318085),(922,77077913330979720920457388),(924,3252551),(925,3285319),(926,3318087),(928,26643054691),(929,6494042136800291659911),(930,217709342736460),(931,26374619235),(932,31434100677034289236590628),(933,3837359658831538552840),(934,3318097),(935,1139516820879122592),(936,37783101318063511000547374),(937,4612240023311276949550),(938,3318111),(939,8338811117012024787004),(940,4612194960923569856553),(941,727940178971566247381821734952),(942,3285359),(943,65289853454939626171441202),(944,1085491219550249096),(945,8892344072204908036229),(946,21104030004186244424891751680094715948),(952,171520924371698959144977193805692927156242),(953,33249297426088228964261943),(954,968358042658816132),(955,572013783632502857),(957,1148550411634614478),(958,140202833862860),(959,720660063086321799),(960,140204578439349),(961,12148088979),(962,1148518522240204950),(963,684626314707345432),(968,562985691240636452),(976,9408852906269715611783),(999,140202699579596),(1000,1787969185918369801),(1001,2069028635076703936651532179808262),(1002,1013430327178879111),(1003,468425493705203782),(1005,124807321936022),(1006,139103656788055),(1007,1148557009174143191),(1009,1144040760464621673),(1010,69521167687169556727668870),(1011,69827377619015),(1012,140204713058492),(1013,4685909891720541552693),(1014,69827377463329),(1015,4058752127207096115207),(1016,8523849761),(1017,69827377635407),(1042,1017930625921990790),(1063,463922444504809545),(1064,463924093772251215),(1065,69826370822199),(1066,689131017068421254),(1067,104465887043734),(1068,69827377741886),(1069,15089860038491833032708),(1070,563009333223923780),(1071,140200686117036),(1072,549710364954037452123342520454),(1073,110511187443849),(1074,9408812373322977894598),(1075,3837386676579804168214),(1076,463922444504735766),(1077,103366375415977),(1078,77078356061862833830920380),(1079,130857387319462),(1080,572024230469492798),(1081,807170154911494033511581073480),(1082,140203706269907),(1083,139105000104156),(1084,139104395944149),(1085,77078356133924276428005582),(1086,1148541614467752086),(1087,121504423968819),(1088,34088551882774),(1089,9408979012556504359093),(1090,118211795779737),(1091,972894631594893445),(1092,222656809082886),(1093,140204712886460),(1094,140204713058524),(1095,123709488275652),(1096,869298094659117216),(1097,8302025743299115630788),(1098,106113677860960),(1099,7969862718693315772512),(1100,1126024165750923445),(1101,35737148137504),(1102,563009333223759925),(1103,563009333156831302),(1104,977365238222078024),(1105,123705863905344),(1106,1148555360108077246),(1107,4169401060405856100425),(1108,468430990793498671),(1109,572017632124526614),(1110,959381083329339528),(1111,8302007728900404797575),(1112,140204713017532),(1113,9408852908468806017232),(1114,972895730300821651),(1115,32989040255012),(1116,105007722962976),(1117,3172948079714691497988),(1118,106115355779241),(1119,990910679573176521),(1120,77077323035183658147897504),(1121,5132068656567198261872026636910624),(1122,67625804152854),(1123,139104395952316),(1124,139104060145843),(1125,3320765255823988736044),(1126,563000534983155748),(1127,563003285574426692),(1128,12617949331),(1129,1085473625820594345),(1130,968384434159108228),(1131,1148556456263917743),(1132,120960709206169),(1133,1135039062661013700),(1134,4686036006805034360880),(1135,10201243701),(1136,1085478022457639057),(1137,120960977641673),(1138,105007722922016),(1139,972890232944377992),(1140,123709488275589),(1141,1139543211641512124),(1142,100617327526020),(1143,3837386676579804192790),(1144,140200551833772),(1145,9297843613625530097688),(1146,999917329072144537),(1147,1085473624411111560),(1148,123709756711065),(1149,1022439175633936537),(1150,9335065933273479381197),(1151,1148524020133961863),(1152,1144045712428294318),(1153,216057591832582),(1154,9371513496330056687701),(1155,563001085946994734),(1156,118207768879236),(1157,84122774044758),(1158,100615582834820),(1159,563003284903239712),(1160,7969952817076155777156),(1161,68727664812085),(1162,119861063303365),(1163,137997098688572),(1164,118761551708361),(1165,132506319429828),(1166,4169428067156857503780),(1167,69827377725500),(1168,436896997912944662),(1169,1085498366040318128),(1170,1085498365838753873),(1171,571992890495336480),(1172,8117549295912521187534),(1173,571992890495352870),(1174,124259109773476),(1175,117112150016204),(1176,88859811125191751070040070),(1177,33854018585810625662386222),(1178,572008834085085222),(1179,140204713033950),(1180,2292127711867563191954186176897030),(1181,869295345074798742),(1182,572010484829167648),(1183,3320792278522472734724),(1184,1135039062660972740),(1185,139100905971886),(1186,12282405028),(1187,572010484829143110),(1188,139103389196489),(1189,139103389196452),(1190,34088551882790),(1191,106115020243117),(1192,3320765255824928448516),(1193,463909248217456662),(1194,999917329072046233),(1195,562985691710447648),(1196,69827377856604),(1197,571992890495377446),(1198,8523413694331284504783),(1199,508960090381426720),(1200,3800358072196287201305),(1201,132507124760749),(1202,4612122903329531928601),(1203,140204578291884),(1204,562985691106377760),(1205,4612122903328927907865),(1206,4169401049959085973512),(1207,4169401049959085973529),(1208,328784215422476295),(1209,4685909891719534927897),(1210,30240126844950),(1211,563017031214399533),(1212,508960090515644448),(1213,97311141625888),(1214,4503227309700006360497964783501337),(1215,83015275585544),(1216,252568181091784311385539313736),(1217,9408979020795257298976),(1218,4361238031037185552546585131614233),(1219,1135013221050474663),(1220,1017903684128571477),(1221,103912238432348),(1222,8523409190731657134287),(1223,391858252256043033),(1224,123709756711113),(1225,9408979020802975932597),(1226,1017933926738911410),(1227,959372834844647476),(1228,33854018585804027250196524),(1229,563017029805252677),(1230,4132561606655657492524),(1231,4132561614353581309996),(1232,103366375415972),(1233,12617949318),(1234,38387195225429858958237718),(1235,106115691372725),(1236,15089675365617135403014),(1237,137997098778716),(1238,68725986893841),(1239,4169432588350818664516),(1240,4058752127206357917734),(1241,8892344072205713907872),(1242,106115557138606),(1243,68725651431484),(1244,563000536661000252),(1245,124258572673188),(1246,954875284611965093),(1247,12148162733),(1248,1747420847360221188),(1249,18135842874295424141901830),(1250,105559626096665),(1251,900799097895395409),(1252,59927746158624),(1253,328793011515498503),(1254,571992889958408224),(1255,14351814601070975533060),(1256,53332622934041),(1257,222105711386670),(1258,122602056810528),(1259,105007051874326),(1260,118761551593619),(1261,2361467000100808409132),(1262,127005875380399),(1263,972894629648212101),(1264,53332421566496),(1265,117651435364375),(1266,900782054391398432),(1267,1148557009375469789),(1268,55313042188794999574552649),(1269,118761551708253),(1270,1139532216055480524),(1271,139103053717710),(1272,117112149426308),(1273,328801260268757017),(1274,14647106630235101274130),(1275,124259109470341),(1276,1040455773166428295),(1277,391851654649405462),(1278,3800421132487614603289),(1279,108312969494662),(1280,68727060791341),(1281,4612122914325856264217),(1282,120960776315013),(1283,2398324450103883145222),(1284,968384431541919879),(1285,515043812096705396166329892889),(1286,831929559901807477600748306448),(1287,1062973768954380456),(1288,1135039063399170237),(1289,999917878962200726),(1290,4649007398023202455628),(1291,980486292923918516938743005188),(1292,1134986275296976928),(1293,648580475258634272),(1294,76471974546469242857127960),(1295,1135012672032907442),(1296,12148162693),(1297,138551351550127),(1298,1013431975908450337),(1299,120960776314949),(1300,7969961801733609930884),(1301,118761685950660),(1302,132507124736176),(1303,3837251556495415623705),(1304,495453140528291910),(1305,4058752127208035762198),(1306,869299193835159697),(1307,1148524020469334161),(1308,139100369068205),(1309,572024230469492830),(1310,15503769766),(1311,106115691372716),(1312,117657945956485),(1313,9408879917969928716454),(1314,1013430327178879126),(1315,1040455223679312073),(1316,972895730301067411),(1317,118209782145156),(1318,67623992074276),(1319,9408965501208202059959),(1320,896316943107244164),(1321,623989790068521253647528100044),(1322,9372026980363782176934),(1323,118210990178457),(1324,3837386689776091471910),(1325,140203236188335),(1326,4058752127206894788649),(1327,1148550409084117152),(1328,554003234286264390),(1329,68727664713788),(1330,1085491218744737965),(1331,69827377872990),(1332,8892344075504450134176),(1333,1148541614467260563),(1334,69823804758733514997424190),(1335,4169432575156343152648),(1336,8855504620655411175605),(1337,314474552378742799696000426038),(1338,572025876515315744),(1339,123709555384525),(1340,1040435979809603759),(1341,8322211925),(1342,4169432591649823129647),(1343,1085498367181136048),(1344,563003285440143392),(1345,1148524020133937318),(1346,1013431976379195542),(1347,103366240837765),(1348,126457259827241),(1349,1085480223628460205),(1350,139105000104124),(1351,8855473099851636269140),(1352,1035945576267300947),(1353,127008760733831),(1354,1148536666665394383),(1355,572025879736934494),(1356,124807187701924),(1357,138553499295951),(1358,15235195044),(1359,1148555356685082799),(1360,1144019321397625006),(1361,631417430082859085715907739782),(1362,1135033563357347945),(1363,1085473625350774944),(1364,38085295888482371839295534),(1365,463918595878494230),(1366,4058752127208035786790),(1367,631424986791456282596437459078),(1368,1085497267669508272),(1369,8818579599613347905704),(1370,1148557005885464757),(1371,2068956826090948387987620001529860),(1372,68010268644528310065274940),(1373,8523368653936024158343),(1374,572010483352526873),(1375,7969957318476893986949),(1376,100615380787239),(1377,16624611785777595736539140),(1378,1148555358832672879),(1379,77077323035183657610887328),(1380,1017930627264356485),(1381,103912372674645),(1382,1148524020133961878),(1383,1148550412104114353),(1384,8191322758109136871577),(1385,9408924972110023606472),(1386,8855337954475728314409),(1387,104465887043719),(1388,8855337958878606925848),(1389,9408924972110761762992),(1390,139101174472878),(1391,563017030879158349),(1392,119989724897865631441428550),(1393,4685981958661636407358),(1394,7969930302377962832007),(1395,69827377872958),(1396,1135007166018068534),(1397,1148550411030347948),(1398,1135033556780195901),(1399,1135017062092513341),(1400,309519165997544756919897989124),(1401,131954817966121),(1402,138004548583588),(1403,3837386691972967055367),(1404,963869838073323654),(1405,9408979010355602038948),(1406,14647106647829904506884),(1407,824242854582960260),(1408,8892344075504718643407),(1409,572025878663061551),(1410,1139543210366345390),(1411,72845824385093275844419720),(1412,544757996422807953489852440646),(1413,4169401060404647960601),(1414,5172633476378964512527236532404272),(1415,4169432588350818648072),(1416,968389381894357087),(1417,9335137995813507465384),(1418,140204712902846),(1419,1787959290313760772),(1420,869291495843684413),(1421,69825498669118),(1422,4169432591651031081001),(1423,257510570782376071020819980296),(1424,508942496047636512),(1425,12617850932),(1426,212944427136656475319624056836),(1427,64383085325809398305849481),(1428,572025876515315760),(1429,34088551653395),(1430,122610378350624),(1431,69825498669088),(1432,572010485097603104),(1433,1148540514956067020),(1434,9408979007059282010313),(1435,100065759117365),(1436,13221855373),(1437,3837386691973973729321),(1438,9408812373322977894601),(1439,27179294726),(1440,69822679752751),(1441,1148557009174061263),(1442,508960090381459488),(1443,328785314934104086),(1444,563003285440167968),(1445,175375997321260),(1446,4648867771589467684908),(1447,4648867771589669011500),(1448,1148557009375387855),(1449,68725651243067),(1450,8389361723),(1451,69827176046639),(1452,160532187676709),(1453,33852284393686771224117264),(1454,38387896246746154290192452),(1455,38387564205351728073662512),(1456,1040453574143418569),(1457,12617965749),(1458,9408924967160811806901),(1459,3837386676580274069545),(1460,8523368657784918950023),(1461,14942425702990713929806),(1462,68725651152941),(1463,68725651284027),(1464,468430992672219143),(1465,9408974517205159870566),(1466,100065759371318),(1467,3837386691975785865248),(1468,4132561602807366795308),(1469,105007051849766),(1470,508942495712141344),(1471,1148550411634475184),(1472,14610393316862055751712),(1473,1139516820879220900),(1474,118209782268051),(1475,65289927304980062171430944),(1476,1013431426824708302),(1477,1787975236655292420),(1478,1148550411634589886),(1479,130857387614409),(1480,1148550411634532553),(1481,120960709206212),(1482,103908211408928),(1483,34155475169369098644021280),(1484,360328107062009881),(1485,572024229395554336),(1486,572025876515348512),(1487,3837359656632179695633),(1488,292768064733552672),(1489,247720521641435143),(1490,57177356419077),(1491,122604070346814),(1492,436900846203641888),(1493,972895727079120967),(1494,972895723387936791),(1495,69826370846779),(1496,1135030266232520901),(1497,9298167939327409692882),(1498,15435964521),(1499,1148557009375109293),(1500,855784546460942375),(1501,436889297707253777),(1502,631421964071223004235155488940),(1503,68725651497020),(1504,1819489987478298665),(1505,571992890025566240),(1506,1148549861811667163),(1507,869298094457880751),(1508,1148548762098712766),(1509,140204712902876),(1510,9408979020803646873781),(1511,999917329072046230),(1512,2576175541549215593437579004493896),(1513,1139540462862303419),(1514,1148550411030372524),(1515,9408911456361728368806),(1516,4612194960922965811241),(1517,1148550411634450625),(1518,549710667369639997507639894057),(1519,16108011625),(1520,139104395690171),(1521,68727664771137),(1522,1824027674583752780),(1523,117657945423925),(1524,77078245336349749439611014),(1525,563003286044188704),(1526,563003284902903825),(1527,68725987065888),(1528,132504104681649),(1529,124256962101421),(1530,16845807780),(1531,999917328869679127),(1532,9297978721614351212598),(1533,981902929958609095),(1534,118211795820677),(1535,9371909829592087380065),(1536,972891882211819653),(1537,3837386668332997222436),(1538,9408965509455546138830),(1539,9408979020254428250318),(1540,7969916788280344584325),(1541,126452360945775),(1542,8191327264457543311495),(1543,8523395679932774531204),(1544,1148557009375371469),(1545,968374536339767428),(1546,138001393885276),(1547,1062973770632175749),(1548,33853944681730844303654916),(1549,123315045791160495952724012),(1550,463906499438460975),(1551,14362148949),(1552,2089231806845254059076751080964100),(1553,1017926228882399405),(1554,968384432145899670),(1555,1139528367697231896),(1556,69827377766453),(1557,5172564151737207253092909745405990),(1558,563017030878896181),(1559,1076486768202145926),(1560,123709890928846),(1561,436900845800652817),(1562,436900845800595473),(1563,16980295892),(1564,53332622876737),(1565,1040455769877831815),(1566,563012080190693408),(1567,1035950524204638342),(1568,972888031169290373),(1569,15033565217),(1570,9408911450314413629510),(1571,4686035980413802225696),(1572,1148550411634352305),(1573,13154680941),(1574,972878136772599943),(1575,8191327264458147291289),(1576,1062973771504853198),(1577,569517707998579934010404946054),(1578,572019281996005438),(1579,563017027993190445),(1580,68010194893609953733582981),(1581,3837386660635610390535),(1582,118757994471559),(1583,10847144930335655264275),(1584,5172564151739347282571593406758982),(1585,55313042283370591749333065),(1586,132506319233197),(1587,131954818482281),(1588,68725986951193),(1589,15839584420),(1590,15839584452),(1591,972895731307823254),(1592,160531650773029),(1593,8486358058452854882472),(1594,572019281391935567),(1595,9408970005357451133101),(1596,1148539963052540076),(1597,14227931223),(1598,120411020501188),(1599,1035925232349929606),(1600,69520245214845237038596230),(1601,563000535318634528),(1602,4058752127206894723113),(1603,8892344075504382976160),(1604,137454457340082),(1605,563012082338439193),(1606,108314513285254),(1607,131956832010345),(1608,1148550411030347951),(1609,123314270987379752888311884),(1610,8892344075504718635209),(1611,1085494518957596873),(1612,1148544913740783817),(1613,309514329667076999896604573728),(1614,1148555360108077278),(1615,1148548761964372158),(1616,1148550411231813822),(1617,7969930299079226761349),(1618,4169432579004164341805),(1619,8523368657784315347080),(1620,139650796011693),(1621,9335137995815655211208),(1622,127007888842916),(1623,129756667912356),(1624,572024777003687974),(1625,972895731106570390),(1626,139102986543292),(1627,118761551708365),(1628,9408879927867479834831),(1629,9408979020803647135957),(1630,4686035998007800373303),(1631,1035937877672665142),(1632,999917878962176135),(1633,139104396001444),(1634,905329640121639065),(1635,3837386676580475330592),(1636,4021714505176212094980),(1637,1130525566757953671),(1638,8302034753247350628505),(1639,35738289143833),(1640,9298239984823329423493),(1641,572025879736934462),(1642,1085497266528592041),(1643,4649011904371877355596),(1644,968373436022988947),(1645,8892402629995650343087),(1646,1085491218744549509),(1647,118761551634579),(1648,15503753325),(1649,571992890830938160),(1650,140201759989950),(1651,132506654974153),(1652,8302034751047790502041),(1653,563017031214440493),(1654,571992890495352854),(1655,1148550411634614491),(1656,999919528296767623),(1657,4169459613797343305769),(1658,1148550410023805104),(1659,15435898921),(1660,53330676531260),(1661,569519521424225367597751271558),(1662,1148557009375207613),(1663,15436415081),(1664,68726725124156),(1665,752158315597078536),(1666,999919528296767638),(1667,1139543211373142217),(1668,563017030140936269),(1669,8892344072204908527752),(1670,110512731136133),(1671,34155733477830425617817632),(1672,752158319288533062),(1673,1148524020133838998),(1674,67103315556994605969236006),(1675,14351859657960319279148),(1676,178125984563269),(1677,2576175538829759720132764454305838),(1678,1035927981531652233),(1679,30829748465705265861550086),(1680,88859811125186252303917062),(1681,423386197419933718),(1682,255035295166724126634533765124),(1685,38386715538020300621275180),(1689,37783433377475084505653318),(1690,83569393803297),(1692,563003285440069692),(1693,131956831232073),(1694,1787976884513071108),(1695,14905478154053029838880),(1698,563017029805056045),(1700,127008023060646),(1701,1080982119209836585),(1702,8302034750497363517593),(1704,1764713253186827332293595865694212),(1705,563000534513369133),(1706,391858251249369095),(1708,8892402629995449065648),(1709,869298644213735593),(1712,8265010639264086229046),(1714,14161453220),(1716,14430150857),(1717,1148557009375518910),(1718,76473781971626089083576337),(1721,140200484135007),(1722,1130525566690705558),(1723,77077802650529023699435670),(1724,1013416031782568089),(1725,1148524020670898357),(1726,572025879535558743),(1727,68725986951200),(1728,106115422920873),(1729,140203907670182),(1730,122606351818844),(1731,761196308224721031),(1733,120960574963913),(1735,72241804197143181134528713),(1736,423386197419933721),(1737,1139543211641413806),(1738,508960089911697440),(1740,97926828689898649003040838),(1741,1013430876934627488),(1742,8892344074404737130656),(1746,1139543211977056432),(1747,139103322169557),(1748,140202632265851),(1749,117111478493331),(1750,563012080190726176),(1751,2990417),(1754,47833453633555),(1755,463918595274121235),(1756,33539064520742),(1757,468430989786751023),(1758,4058752127208774099017),(1760,9408924975957911527607),(1761,9408924968811555397777),(1763,31133160660864922755940356),(1764,4649011904371877331020),(1765,1148538315932745878),(1766,309510702373046268248740380676),(1767,47832447107091),(1768,563017029335531597),(1769,14499433610549794291756),(1771,1747425245675167748),(1772,972895727750684819),(1773,1013427027099984008),(1776,139652338819167),(1777,9664471073),(1778,1080973868241920017),(1779,9408852905719624155286),(1780,508963937866604583),(1782,999917878961823879),(1783,999917878961578119),(1784,69826371084375),(1786,314470926228392185669124931588),(1787,38386900045993434027507756),(1788,123709689569425),(1789,124809335447748),(1793,1144037465621504206),(1794,7896165820435117293640),(1795,7896107245602079424593),(1796,1071983717189468310),(1797,130857387352233),(1798,21761550277852453192908804),(1800,4169459613798484222000),(1801,12282306612),(1802,1819489987276906528),(1803,3837359664329499680836),(1804,68725987065921),(1805,139650259132566),(1806,4058752127205888016406),(1807,4058752127205888040982),(1809,572013781216305199),(1810,999917878961954963),(1811,139104395854000),(1813,9335115473968623616188),(1818,999917329071923353),(1819,4686022496006420889679),(1821,1783478785128718412),(1824,9408965508355497320620),(1825,12282404997),(1826,1148555358832697527),(1829,990910679573143685),(1830,391847256133115929),(1831,9371909829592087273534),(1832,963883583378350217),(1834,130857387704455),(1837,968374537145335961),(1838,463904850171043881),(1839,53332018855968),(1840,53332488618001),(1841,37783101318059662709833774),(1842,463901001410486280),(1843,4685972946511357853718),(1845,8522967767039405907993),(1846,3210048751038498021398),(1847,549493036447842323),(1848,1787996129121157170),(1849,51682885427219),(1850,8522967772538641825847),(1851,391851654649405465),(1853,38387232159450402621153321),(1854,1842007985816510510),(1856,436884902143983641),(1857,38387232159441056772317225),(1860,161082346160172),(1861,68726725238869),(1862,1004372540053184550),(1863,463904850170945558),(1865,1035941177416278183),(1866,69827377856572),(1867,4686036006804967137335),(1868,2576175538225075449395465706487852),(1869,4058752127208505663561),(1870,7969714099905612619911),(1871,77077839584549018143350918),(1872,17531453733450004876681220),(1873,68723436593188),(1874,34088820334630),(1875,2576143337577404545406726624821264),(1876,572024229798355023),(1877,3099395315889243996164),(1878,68725584339012),(1879,3837283095438514528281),(1880,3837206520499544596488),(1882,508942496182009897),(1883,860249655597301801),(1884,68726725271643),(1886,68726724976693),(1888,27203708975711765798461486),(1890,4169459613797343174701),(1891,508967238012370989),(1892,68725987065881),(1894,391843405828792327),(1895,30829748429675369062522886),(1896,4612235519711716900941),(1897,1819524072808636460),(1899,563017029469773901),(1901,314467601055266492132563820548),(1903,554003234286264358),(1905,31435871762645741338026025),(1907,2140029502325107499012),(1908,468430991934283783),(1910,19647332235249081842548777),(1911,1085494518957334694),(1912,508963938873499696),(1913,1148557007965921332),(1914,468412297619251205),(1915,4362584112),(1916,436899746289295377),(1919,77077211823232327721869353),(1921,572025877991931983),(1924,68725584339004),(1926,28715419661567706930397188),(1929,14462814842529937571886),(1932,29319956398883712532529156),(1934,572024230267854903),(1935,4686022496006420889647),(1936,6241656894),(1939,88255421988844984502124548),(1940,342312608973602825),(1942,572025878663061566),(1944,1148557008704340161),(1945,436899746759057433),(1946,8892344072204908544196),(1950,100617462005910),(1951,572024227046481959),(1952,2292169807571370176393482675994628),(1953,33551455035462749084246022),(1954,1148524020133937302),(1958,508966138500735024),(1959,1085498365570318481),(1960,57177826205701),(1962,123705863905296),(1963,140203907670214),(1964,132504910110884),(1965,4021858607171692167176),(1966,139104396042404),(1968,382851052867166270),(1969,1245269),(1972,69825297080375),(1974,1148557008704118973),(1975,1008928926910283980),(1976,869295345343234214),(1977,1783487578738401321),(1978,1639378441399410732),(1979,1035927981732978822),(1981,37782363340203724858834988),(1982,4648867771589668995111),(1983,69823350923296),(1984,243207575561093124),(1985,508960090381033489),(1986,563000536124137532),(1989,139103322218702),(1990,936859236565573641),(1991,255033179546521786635035754500),(1993,19647369106213181461676036),(1994,139104395952292),(1995,140203907670055),(2000,140204712902849),(2002,1148557009979424961),(2003,140204712779969),(2004,139101174472756),(2006,4169450606598088564777),(2007,15503769639),(2008,807160482324201356930176049158),(2009,15502729255),(2010,69520355926840925008314536),(2011,8892235973167320187033),(2012,1085494517682479280),(2013,124258304303237),(2015,1139543209829433416),(2017,1148557007831810236),(2025,140204712763580),(2027,76473450484245341910048944),(2028,8892402629996657107120),(2031,14905478154053499658272),(2033,1085497266528706735),(2035,69820151979125755559075862),(2036,14905541230836763295776),(2037,9408979020254427988142),(2040,391835709717291015),(2042,4169401049959085973511),(2043,4169459609948582846505),(2046,3837251556495415623687),(2048,53330676514864),(2050,1071983720075501775),(2053,1148557009375469774),(2057,7969817686545534091396),(2058,572010483352567863),(2059,463901001746030614),(2061,8855473044871222468647),(2063,109961364021320),(2064,126447528517671),(2066,126454038577237),(2067,1035951070872674400),(2068,1035920283473354776),(2071,1040455768535539844),(2075,436884902144081945),(2079,4169324488765286457369),(2082,51683154124822),(2083,69825095983126),(2089,1245237),(2092,109960827248721),(2093,864791188107345973),(2095,139104396009660),(2100,1148541613930717359),(2101,40133852315665),(2105,631406847849362325410199158806),(2106,8302025742199268319385),(2112,8264789916149677891593),(2114,140195182403647),(2116,1035911484024823841),(2118,53331481927712),(2121,10201341985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4e0798e671b21 0x18fe2cc863f07e5 0x29a23a4c1990e91 0x297c3dc4a698aba) (w 0x183c2c984e89a4f 0x34a62ab8ccc89d3 0x26d43dc4d2d8a56 0x34c66b588329a5f)) (q (w 0x1ee22d7c42f0b5d 0x10344cd4d379b02 0x68465886ac9337 0x1ac3e54cb18662) (w 0x1f5445784029a83 0x22be3a58b808fab 0x31925c0c6c90ba1 0x1a0435d4d438b26))) (q (q (w 0xa4419a82de9a8f 0x2c5c5a342df8cea 0x19c0aa88af01aa 0x22be28d882c8ceb) (w 0xda26a7c2e703f9 0x1c244cf4d5782c2 0x216435684351196 0xe6e298839a9abb)) (q (w 0x1ee25b4c10516d1 0xa4c56147818f02 0xc74282837c9587 0x358e2d689729abf) (w 0x1f2a6b3c55f1789 0x1a042014d6f89de 0x1ac013882a9ae3 0x342406d8dc69b03)))) (q (q (q (w 0x3b426286510926 0x2d4a076c0f30982 0x103c60c4b5385fa 0x12a46a986931833) (w 0x14641eb865101ce 0x16fc35f4d898516 0xafc1178f8e8b7f 0x34126c6c28b1102)) (q (w 0x14c445f4d058abe 0x365e1df83ec917f 0x15ea6cfc0c91e31 0x32345154da18856) (w 0x36c65408a0c9b47 0xfba147c28f1cdd 0xfba6d9c04b007a 0x36cc165803b0092))) (q (q (w 0x34361408d0c9b67 0x24ea6dfc55b0b21 0x28fc42b82cb130e 0xc9c1718c72930f) (w 0x1c047da42e383f6 0x2ac61b88ab08e03 0x192a639c3c11801 0x371623d81370c52)) (q (w 0x156431881ab0a79 0x18a448083ff0802 0xd241b582210c92 0xdae23d801d147e) (w 0x18a613983710e09 0xdac3148ab106f5 0x1af43308ab286d7 0x18a61a5855b149e))))) (q (q (q (q (w 0xdac1108e4305c5 0x31cc314801d0e02 0x88626c8d0d08f6 0xd141a48bf11b89) (w 0x31cc68686290442 0x3a52110c47b09b2 0x5743e042e38622 0xdae13e8a8a868b)) (q (w 0x2663d480990f55 0xe4427280811a15 0x2641a286848c53 0x18a611086290133) (w 0x18a426f85311c95 0x4cc65084028c53 0x14ac25a46318696 0x1a161ca84df0806))) (q (q (w 0x32021dec3bd1e69 0x162c5208a7f06de 0x11ec61f84430a26 0x1a141de8d0d000e) (w 0x137c60084df072a 0x5ac04c436f88f6 0x20e40ae882e8133 0x144e1a287c2877b)) (q (w 0x1f24110862906de 0xdbe07287c08443 0x26455346298f72 0x2a9c3dc40998c52) (w 0xe4c26f8f348c53 0x137c23d858b0882 0xf401d82ca8d0b 0xfb41df808c8e0b)))) (q (q (q (w 0x137c23d83930ec2 0x363a046c16d0226 0x2341408a7f1f72 0x1a1420184df08f6) (w 0xb72046c5130806 0xbcc1bb46858ad6 0x19b442c83290d1e 0x1ecc12381289203)) (q (w 0x162c284853f1202 0xacc3e686851b3a 0x23426f847b003a 0x144c4c885130c62) (w 0x100a046c2210f92 0x136409b8a4b148a 0x261a046c221011a 0x4de00e836b1496))) (q (q (w 0x20a2123c4df117d 0x1ee21b5c83302ba 0x91c04c463196ca 0x1f24110808d026e) (w 0x36bc2f0408d8f7e 0x2d8a04cc40b08c6 0x19b43dc868f05e6 0x1d9209bc7cb0a42)) (q (w 0xbfc09e89591a12 0x1484336891f0626 0x88627b81c2827b 0x247a0c6c18d0561) (w 0x32123c8591632 0x4dc3e242218442 0x312463f4137811a 0x209a17fc37511a6)))))) (q (q (q (q (q (w 0x41c5d98831000a 0x140c7a78171023e 0x159455790270cbe 0x26d46ad83710c2e) (w 0x2b3447f8a8305fe 0x21041a58a5f16ca 0x2fbc3e5411f852e 0x297c5b2853f029e)) (q (w 0x1c642ef870688c7 0x16cc218860b0ede 0x2d54327866f0b62 0x211c29086930d1e) (w 0x6bc23187e3109a 0x26d451f822714f2 0xbcc08f8297032e 0x2a0c3e6411f8636))) (q (q (w 0x2a0a08fc297023e 0x1f341a588ff05fe 0x2343e48137023e 0x47e3dc82970f7e) (w 0x1ee408f831d0a2d 0x2c1208fc7bf0f92 0x4de3e487bf0692 0x1f2217fc7dd1065)) (q (w 0x1994559431d9f7e 0x17945898a0f0c8a 0xc7c09b811f0546 0x1f2418e8add04e6) (w 0x3edc4708170826f 0x2b7409b874f035e 0x1f243df808d063a 0xc7628e8e98826f)))) (q (q (q (w 0x259a231c9db10b1 0x128c201450398ee 0x159606589c28947 0x25aa2efc6cb1371) (w 0xa7c163464584c2 0x1c42342c90d001a 0x3fc42a46cb8612 0x1d3e094812f18ba)) (q (w 0xaba3b2c5691195 0x150482242af8536 0x21560a98c3c8fc7 0x177a45fc32b12ad) (w 0xb022efc519060a 0x327a470c2bd1586 0xa2c77649018c36 0x26d63ba8c0e930f))) (q (q (w 0x303a507cda30f71 0x28d24dac9b50202 0x2aea51bca371af6 0xaac3dc4a419526) (w 0x261c0e58f928557 0x98c0ee49878516 0x297e1308e8084c7 0x29e640480271015)) (q (w 0x1e62545c61b1685 0x3bc59f4aa79bca 0x176c0544aaf93a6 0x3cc2558c2bd11c2) (w 0x89c52a4ab393de 0x2aee2d181971d9e 0x76a251c2a10945 0x7843464ac38c66))))) (q (q (q (q (w 0x10fc52941e1861e 0x2f1460286b707fe 0xc2c3f68a74959b 0x10041ff8a528fdb) (w 0x100c2388ae494a7 0x24760d0891c94eb 0x24da56ec32b1a2d 0x21962b088650886)) (q (w 0x270a572c39f1455 0x1a3c32880cf1aaa 0x2c1614583111aa6 0x2c4e22885450ae5) (w 0x3df2582c5211609 0x12341c24b199aa6 0x2d0e32f84b0870b 0x29ce42c8d2b14e5))) (q (q (w 0x3b442a683370775 0x37c45338ae710a6 0x311c7694b658cda 0x15462ea85509803) (w 0x23f2313c3310c4d 0x336c35c48fd88ee 0x15145d44c058c2e 0x215e42b87b8988f)) (q (w 0x1a1e200855f0d0d 0x15da14dc29b0f71 0x19640f04c738a1a 0xe6e270839a98ef) (w 0x31fe3018b570c75 0x3c25afcb5f06cd 0x2932078c3ab0b8e 0x27241b48c2d0402)))) (q (q (q (w 0x11541f44a4d8602 0x2f42614c819336 0x1b244548939042a 0x174476883dd07c2) (w 0x174c301870918fe 0x17c02c84390cda 0xeee29483ba842b 0x10e410a8e6312b2)) (q (w 0x1b3c05e8e70842b 0xf7412c870f0e16 0x12fc16d85a90982 0x19b410a84930a96) (w 0xb9210ac05f00b2 0x6043dc42db952a 0xaa615487b88303 0x1ee2156c2ad0f71))) (q (q (w 0xc6c3dc4315862a 0xac615887b88637 0x1ee20c3c1870f71 0xa8c1934297852e) (w 0xa6614c87b8864f 0x1ee218cc3190f71 0x64c3dc418f831e 0x17464d087b88327)) (q (w 0x1ee249cc9450f71 0x28e43dc4945950e 0x26fe4df87b89343 0x1ee250fca1f0f71) (w 0x2ad43dc49439286 0x288651087b89473 0x1ee251aca350f71 0x2a743dc4a879532))))))) (q (q (q (q (q (q (w 0x7ee15181fa9533 0x1ee254ecaf90f71 0x2e0c3dc47838f06 0x2be65e687b8956b) (w 0x1ee25c1cbb70f71 0x2b5c3dc4b6396c6 0x2ede64687b895af 0x8725e6ccd90f71)) (q (w 0x390c3dc421d8546 0x327e79e87b8991b 0x1ee266cce1b0f71 0x1c343dc4cdb9ac2) (w 0x1cd639a87b88e1b 0x1ee2050c0a10f71 0x21ac3dc424d849a 0x9ae13587b890d7))) (q (q (w 0x1ee2374c6e90f71 0x2bec3dc46ed8dda 0x34367dd87b895f7 0x1ee24c9c9930f71) (w 0x170c3dc4317862e 0x226644c87b88b87 0x1ee2538ca710f71 0x23fc3dc48d191a2)) (q (w 0x220e44187b891ff 0x1ee24d3c9a70f71 0x305c3dc435586aa 0x209641287b8982f) (w 0x1ee2611cc230f71 0x31943dc4bf397e6 0xc8619087b898cb 0x1ee24d1c9a30f71)))) (q (q (q (w 0x2fd43dc41898312 0x2c9e1518b2697eb 0x1ee268bcd650f71 0x357c3dc49df93be) (w 0xabe15787b89ab7 0x24420c6c18d0f71 0x33143dc42a38546 0x33166a187b89223)) (q (w 0x1ee251bca370f71 0x136c34347b9929e 0x98e2e78262929f 0x1ab442c84350a9d) (w 0x34dc45e4d438cda 0x1fcc3f383e6917b 0xf9c1d486ce9a6f 0x19c43a986330e1e))) (q (q (w 0x46a6afc68f0d26 0xd2c5634d618fe2 0x2d5c7604ac78aba 0x38dc31b8eb905a2) (w 0x3b445338ae71d2a 0x37bc53a4d658cda 0xffc09a855b1546 0x1f7c26c887b0886)) (q (w 0x1a0c14c866894eb 0x13fe27f81388cd3 0x321c2388a471789 0x24a22c5c55b0b16) (w 0x2462494c4d30932 0xfdc01f88250cc6 0x1672523c9d907da 0xbe43654aa39532))))) (q (q (q (q (w 0x13243318c988d97 0x3ff43674bc58782 0x3a240e74c87843e 0x5ac62041cf8bb6) (w 0x126426a8b3c9af7 0x3b4c7f88b3e967b 0x363e0ad8cf91136 0x4345228bfb0999)) (q (w 0x24623eac4d90faa 0x2fea6cec4d90932 0x1312296c52d0a6a 0x38725fdcd231fce) (w 0x1aa45fd47138e26 0x145a5fdc0f31cd6 0x305c04a4da39f52 0x2a640b3831b084a))) (q (q (w 0x2041cb82b10052 0x233204ac1931882 0x59c69344258622 0x1a042af86b6982f) (w 0x199c14d87d49883 0x1eec00e87bc8fab 0xccc19b87cb0f8a 0xcce3118b8e803b)) (q (w 0xd5234ec69d0559 0xc445314daf820e 0x23062ad88c09b8b 0x33326e3c1771eb5) (w 0xb962ad82e50832 0x20d21c7c38f1235 0x178248dc5d308be 0x1a3c6168ccd8826)))) (q (q (q (w 0x1540ee4dd5860a 0x377e10285a09bbb 0xab2139c27306e9 0x2b744e04de58512) (w 0x8c411a894c9383 0x354c3388ee6846b 0x8d431d4deb8d1e 0x15ea6f8c5cf049e)) (q (w 0xa4c07d4df39c0e 0x2d9c49582c1006a 0x266437081a10b92 0x3af2370c3310e16) (w 0x1c02666c1f1199a 0x174c33a470191a6 0x167c11180288ceb 0xc0c40540298322))) (q (q (w 0x234e29086928447 0x22b66d588631159 0x17da6fec4190a75 0x93c53e441b8836) (w 0x138c1c9863e94fb 0x36ac431849b0cc6 0x1184730463f915a 0x18fc271891888c3)) (q (w 0x18fe6f1857a89c7 0x2102431c0d70f65 0x35c3d648ad923e 0x35c3c3857a9b57) (w 0x11ec23e8dab09c6 0x138c1c983ed0896 0x126c48c43ed8a12 0xf4c673853b1bff)))))) (q (q (q (q (q (w 0xfb425b806b1536 0x35a45f343d38ad6 0x36aa1e9c4e307a6 0x24621e9c3d309c6) (w 0x337c00643ed964e 0xe4c04183ec964f 0xf4e1e98761164e 0x1dc1c787610a75)) (q (w 0x246468382a30cc6 0xe4c1e9800718fa 0x1162151c393096a 0x100c10e800d08d2) (w 0x365a10ec393093a 0x6521e9c40308d2 0x221a0cac3d308e6 0x2c9a1e9cd0d0cc6))) (q (q (w 0xa8c1e98393032a 0x57c3c441959bfe 0xa8e271857b0f3a 0x11f4151850911c5) (w 0x11a423984030896 0xa8e0ca84df0f8a 0xf4e0ca84df0f89 0xb321f6c53f17a9)) (q (w 0x11661f8803d0076 0x1974340838f0805 0x11ce024861e88d3 0x12d62f4818f0b41) (w 0x22ac3f385ad1265 0x14742868d9112e6 0x151c7968959066e 0x175c31587cb01e6)))) (q (q (q (w 0x14844ac453b8bca 0xf4c29d87b30b5b 0x14ee27185e50bae 0x135429d85ad106d) (w 0x17942eb83d3032a 0x25cc4d28eda8a77 0x187e2a380f31b22 0x187a111ccd50445)) (q (w 0x88c03587b301b6 0x388c61042238392 0xa2c06d861f1066 0x3aa46848a728c3f) (w 0x1eac3d785470926 0x3a8c32d80bb0c3e 0xa9c111866d05d2 0x138c0e48ddf0516))) (q (q (w 0xf4c151819509aa 0x5d42cc858f18da 0x2ee1c9853b0b42 0x16ca111c13d0f65) (w 0x187e0d081d91f1a 0x1d863ec88330b92 0x3cc2e481a10e25 0x22ac0cf8f428e27)) (q (w 0x348c68489730fc6 0x151c38988450cda 0x1ac1ea87b701e6 0x1d8403585470446) (w 0x16842c781750176 0xe4c29d859918da 0xa8c0ca84d509c6 0x187c3e340bb87a6))))) (q (q (q (q (w 0x33fc3db82a30726 0x1f4c56f88448447 0x263c15f87e30b56 0x1954327865701e6) (w 0x14346dc8ec08a77 0x1a2c34681d70a3a 0x1ecc0d088510e92 0x14ec3cf87af2052)) (q (w 0x163c6aa85990bae 0x88c32b864f0caa 0x138c1e9839307aa 0x924325422380d6) (w 0x17e41f8804f03b6 0x68459d85b10746 0x14ee3cf87af2052 0x2a44c7856f1415))) (q (q (w 0x3cc6c882bf0cb2 0x15bc81087b68adf 0x163c29d87cb0bae 0x88c0ba892d0b42) (w 0xf4c15184e30726 0x8dc5bf422380d6 0x88c3e684e91b06 0x88e15980bb0546)) (q (w 0x2234321844513d9 0xe4c2f28c110866 0x135411187c28867 0x1e441024223832a) (w 0x13543e1453b82ea 0x278c3ce45ab832a 0x1a4c05f82bc8c3f 0x6946fd85090152)))) (q (q (q (w 0x1e743e587c70ade 0xa8c2d085d70c3e 0x16ac2c9806b0176 0x138c0ca84d507a6) (w 0xfb4076456f8726 0x1f2c3e3853b0f7a 0x2c62076c2050b26 0xa2c0ba82a70a76)) (q (w 0x3b43ce43ed840a 0x13d41e984e30ade 0x16ac03582230726 0x3b405d87cc81db) (w 0x87624d821c81db 0x69c18089031e25 0x14241f688451842 0xb440cb8d831b16))) (q (q (w 0x39344ba82a7045e 0x5d403580cb01b6 0x87414580bb0f9a 0x88c564892d040a) (w 0x16ac07980ed071e 0x2ec58287b28177 0x1ac076892d040a 0x138c11181c90b56)) (q (w 0x138c3ce40bb87a6 0x19ac34587ca81db 0x3b606b80ec834f 0x175c32185f917fd) (w 0x1f343e5850912b2 0xfb603587c28447 0xf4c15184d50446 0x69c44c4223832a)))))))) (q (q (q (q (q (q (q (w 0x3b40ca84ab0a12 0x175c15182230866 0xbcc34987ca834f 0x10cc0d385950562) (w 0x142407682230546 0xc2c3de41a78bae 0x267a24dc5090d26 0x320c5bb840b0a82)) (q (w 0x34d42e4857b0aee 0x14242c787b70f8e 0x1f2c315849b0f7a 0xe4c3e181a70b32) (w 0x138c70984d50376 0x3b41ea862b023e 0xa8c111843307a6 0x69e05d87bb032a))) (q (q (w 0x116205dc0bb0f75 0x3214388422388e6 0x147418783fd063a 0x256474a85c90a1a) (w 0x20dc41987d91d7a 0x110c72087cd128e 0x7c1f883a3187e 0x17a42138c97000e)) (q (w 0x8740c585d70bca 0xe3c32f848b125e 0x37ec6c5892d0b32 0xa8c0ca84d50726) (w 0x87605d81a707a6 0x1f84409814b1b1d 0x2b9c2bb87b3106e 0xe422485f91bc6)))) (q (q (q (w 0x1f346f0848900e2 0xefc19488f107e2 0x24bc2f2800d0446 0x16641c78d0d093a) (w 0x138c6fd8d8b1c26 0x69c1e982a309be 0x18ac08f8393096a 0x2ec10e829707aa)) (q (w 0x1f3201cc19509aa 0x175c2d640719c9e 0x52e7f189428177 0x29820caca4b10ad) (w 0x69e349868f0c5a 0x17f41d88a31097d 0x151c455421d8a8a 0x4f62a3813c8447))) (q (q (w 0xce2151cc0106c9 0x124c39384c101e6 0x8fa16ac93305aa 0x117425c431d8062) (w 0xefe2a18c728673 0x291a1e9c4710b05 0x83431b43f188e2 0xa9e180825d054e)) (q (w 0x97431b820f06c5 0x10ce2938be284bb 0x11664658f7b177d 0x22da244c1ad0ef5) (w 0x10ac60d448b8402 0x12ae22786348937 0x49225ac4db189d 0x3b7a25cc06f020a))))) (q (q (q (q (w 0x13d62fd8c7f1bd2 0x21ca29dcba106c9 0x1ab4383864f0e6e 0x8a476f456f975e) (w 0x3b14778459596ae 0xcc44045ab8856 0x194c6a94033929a 0x101c06e89508b5b)) (q (w 0xe1453d44078952 0x187e651800c870b 0x13642ad821107a5 0xf4e2e98ffc8423) (w 0x177229ac53511d5 0x31a277c7c309de 0x25c27740c78942 0x177646f87a889df))) (q (q (w 0x10fc802464381ae 0x1c9e7d482aa8d5b 0x61c15847618536 0x18e42778f628f3f) (w 0x11262fc844889df 0xd5a31ccc870e1d 0xcbc6e94357848a 0x2dc49888810dfa)) (q (w 0x2aaa001c28b0006 0x17c62f882b9092a 0x18e6197832b0c71 0x25323e9c3ab1dfd) (w 0x21223ecc3371e7e 0x20443d8883d12d6 0x1d142328ae08fc3 0x18142a6843688cb)))) (q (q (q (w 0x382c3db44378fe6 0x21464f5868e906f 0x2dba435c86b0f6d 0x4418e44a7894e) (w 0x354218ec3e907c6 0x22dc070814105be 0x19b448f82e90fb2 0x18ba0a0c3110516)) (q (w 0x131c16642df8662 0x3c743288f6087d3 0x3ac4e744c78662 0x21ce7b78fa48fb3) (w 0x22ba443cbf90ff1 0x146c3fc48998a42 0x20bc01388389157 0x16e474f85ba915f))) (q (q (w 0x237e1cb8ca68b77 0x1ff43fc815d0ff5 0x23ae10287b691c7 0x240e1ff84010a71) (w 0xa8c3658b571785 0x2fb41df871b07fa 0x2f320b1c66d02c6 0x2edc006831509fe)) (q (w 0x31ba151c88511b2 0x41409583bf807e 0xe7c15144ff89ae 0x1f0c48cc88509fe) (w 0x7b60f687b6925b 0x1d5e2938a990ead 0x7c4a282f30042 0x136c09787cb0f82)))))) (q (q (q (q (q (w 0x1f0c3e2816b0c1a 0x5ac514460d925a 0x1e0c3db493189b6 0x324c7c5d312d7) (w 0x7724d2c60d11a2 0x1edc50081751abe 0x20f40718783055a 0x149c48f88411a4e)) (q (w 0x26941798d2f044e 0x494450804f131e 0x1f2c05a89091bb2 0x209c006829b0e4e) (w 0x24b43e1860d1262 0x269c0ca460d912a 0x3bcc21188b09263 0x2c8c3db48b19f52))) (q (q (w 0x269c3fe498f8ba6 0x273e33282aa934b 0x149c48f8a431081 0x3ea418d83150f96) (w 0x5d415449e385e6 0x27b6543834293d7 0xa640ed827b2101 0x206c4f682a9032e)) (q (w 0x75a4f6c7b70492 0x1edc4f681751f5e 0xdcc5918249079a 0x263e504881b131e) (w 0x263c69781bd13c5 0x1c3a0dec827079a 0x3443678b551402 0x349c41e80e3131f)))) (q (q (q (w 0x89c293891f1082 0xbcc7d48d2f0f96 0x27b614c82a893c7 0x1940ba879504f6) (w 0x9240d08e6503ae 0x22f43db4a0b8b8e 0x20ec4f183731416 0xac42b87fd037a)) (q (w 0x209c504881b020a 0x278e45e837c837b 0x68415d82890555 0x278e19489e30f6e) (w 0x41409289cf1525 0x26940de89e31076 0x24b43068895037a 0x149c45649a58f86))) (q (q (w 0x3ea418d87cb10be 0x22540de89a505e6 0x183449687c3104e 0x5ac26d8c5c837b) (w 0x6f63e1860d037a 0x15cc12380a30f35 0x92403785210aee 0x3403c879a8c1b)) (q (w 0x15dc2b982470146 0x14643e040a38492 0xa8a051c0a3115b 0x1834051892d93be) (w 0x1d5c41740a39bb2 0x841798521123e 0x24b4006801f128a 0x3764051853f1bde))))) (q (q (q (q (w 0x208c4d6879a8147 0xbcc290891f0c1b 0x357a3abc94500f2 0x2d541138b5b01c6) (w 0x2db415582f31a5e 0x208c05a829b0a32 0x24b61ac800d105e 0x92448f82f306f9)) (q (w 0x24404f892d115a 0x28c26b8757009e 0x134433382aa8eaf 0x247c12382f30a7e) (w 0x1bc01f860d115a 0x28c26b81210eae 0x26b43df40a38492 0x28e05181670f12))) (q (q (w 0x2e1c2bd84991131 0x48422e87888243 0x47409187bf0d12 0x1b1a090c14f02ce) (w 0xbcc69c86930032 0xa8c39788171346 0x1f2403780791ee6 0x349c2908b5515aa)) (q (w 0x4042508b10848f 0x25b400685730746 0xbcc154460d88b6 0xa24329868f0d8f) (w 0x8ac0ec82bb02ea 0x2d6a3abc04f0452 0x1bc03c860d16aa 0x2db40278359013e)))) (q (q (q (w 0x2d544d68b5a813f 0x18fa456cb6d06b2 0x1d5c04f88ad138e 0x226204fc121048e) (w 0x1a2404f850911b2 0x132a04fc7b70146 0x47400684a113aa 0x2042908a57029e)) (q (w 0x1f0c04f807509ba 0x13dc3e3409f837a 0xab2051c075001a 0x4860ba811d8536) (w 0x10ac20584590f81 0x15dc2bd8671041a 0x14846f1868f0d26 0x8403c82f3110a))) (q (q (w 0x4840064247928a 0x7740ed8199048e 0x1342090c7b7009e 0x4142bb853f1a2e) (w 0x1bc2908de3007e 0x1edc0ee81750242 0x6f43e1809f009e 0x8415183a0813f)) (q (w 0x2a4c635859d0bce 0x173c3e48a890b26 0x48627b800c8043 0x1d4123c11d0019) (w 0x863db80210102 0x7c3db85c90145 0xbb45e640a38042 0x3460b829b0942))))))) (q (q (q (q (q (q (w 0x2a242c98a930122 0x1f24010801f0146 0x1edc3e1809f0b9e 0xbcc155401f8d12) (w 0x305c14d8805123e 0xa8c048800d110e 0x26b43c540218d12 0x2002051c079013f)) (q (w 0xa8c01088870c1a 0x13c34487f70146 0x269c42b40218f6e 0x8601081070147) (w 0xf464f809f0fed 0x86010810500de 0x327c42b83490441 0x20403a87bb020e))) (q (q (w 0x6f43e1801f0042 0x8618d818c803f 0x24243e184dd0129 0x1f0c26e812b0f86) (w 0x24643e0406f803e 0x1a4c1bf8c4a812b 0x636179809f9372 0x3428c81930562)) (q (w 0x2540928101020a 0xa8e4e38aa68443 0x53c0b390590af5 0x1bc04a85190442) (w 0x7e0de87c3003e 0x15ca037cfa916c5 0xfc268853f0a36 0x64c0068105024a)))) (q (q (q (w 0x1c9c15886670536 0x397a04ac2a31f52 0x1f2c1518095029e 0x2563e181bd003e) (w 0x1bc20c83571245 0x2f844638e2b06ea 0x15ac04a85050bca 0x7c3e58fa9037a)) (q (w 0x12e44d1406f894a 0x1f2c03781671f52 0x283a037c7c3003e 0x1f0404ac4d709fe) (w 0x7c3e587c31f52 0x1f2428d8a1a824b 0x295c0a781671b46 0x1f2c0de812500de))) (q (q (w 0x21ca037c7c3003e 0x1bc779867b1162 0x7c3e58fa9012a 0x7e0de856b0f86) (w 0x14fc037cde30aed 0x496151857a812b 0x9ac0b38911029e 0x88637487cb0a42)) (q (w 0x7c110820511ed 0x1a0c45242a3837a 0x32cc09c83d1068e 0x349c09188b51a0a) (w 0x3408084a1179a 0x88448882a300e6 0x4e63e1801f037a 0x305c5ea85210129))))) (q (q (q (q (w 0x1bb43e581390042 0x860de801f0442 0x7c10288f7003d 0x1cc3c1800c812b) (w 0x25600f809500fe 0x1e7c00681051b0d 0x1f0209cc7611f52 0x3092110c9970a36)) (q (w 0x1d847d4879f0eea 0x53c0b381248547 0xa8e1518221024b 0x20bc4158a8f1c21) (w 0x4e6151813885db 0xeca092c12506f9 0x88445e812505e6 0x25448881390f96))) (q (q (w 0x6f43e1801f0042 0x8644c806e803f 0x3a72037cc2f0d7d 0x233c53d409582ce) (w 0x4e633082aa824b 0x217c0fe8a9f06e9 0xa641588139031e 0xe4c18b41bd8556)) (q (w 0x98c41380651036 0x7c0ba85cf000a 0x1a2401088268443 0x98e27187be8043) (w 0x140108de312f2 0x8843ca42a38b9e 0x1f2c062801e8443 0x8842a382a2862f)))) (q (q (q (w 0xa6444881670f9a 0x1f2459182ab0f6e 0x6f4158801f062e 0xa8e1a2801e8443) (w 0x31740948a9d0555 0x8840b5801f096e 0xd1e27082a2862f 0x393a110c221062e)) (q (w 0xdcc19487c5096e 0xaac3e6829917e2 0x8846ad87cb037a 0x37845f74317803e) (w 0x53c1a4c4b70f8a 0x6f600f81bd062e 0x4e40de8a8d0f95 0xa6415541bd8442))) (q (q (w 0xac40de816b1122 0x3466f82a2837b 0x13940b58c5d1af6 0x245423680ae8443) (w 0xd1447c84b1196e 0x34bc13d8a350486 0x7c25b81110186 0x4a462e81bd062a)) (q (w 0x242057c34702d6 0x376c27089df18ba 0x88405782a302d6 0x12dc3c181108123) (w 0x5ac62e8129003e 0x13841a240918122 0x32048c01f0122 0x1e0c5518abf0e86)))))) (q (q (q (q (q (w 0x34bc00f84b7040a 0x139c0de826b06e2 0x129400f84b70122 0x192c6728480815f) (w 0x305c5f88617145a 0x1442f8d2f18ce 0xc5418d801f015e 0x1f22057c091037a)) (q (w 0x173c00240c392be 0x1f2448887b70223 0x1a0435c4205803e 0x34bc30b8c910ac6) (w 0x217c67a801f096e 0x2bc1028bf10636 0x2be04881bd062a 0x339424080390041))) (q (q (w 0x3244516864b0a7e 0x34bc42f8c170c2e 0x6f47d487cb0636 0xc545f880af0122) (w 0x2fbc3e24021837a 0x1e242908460815f 0x3ea43e587c90f8a 0xc6c42f837b02ce)) (q (w 0x8604881bd0042 0x3ea43e58c43015d 0x14fc18a827b0122 0x34bc010823b0d7a) (w 0x860de831b10be 0x14843498b130ea1 0x1f141948070815f 0x1f2c00f84b7146a)))) (q (q (q (w 0x8404881bd1f52 0xd2400f407182ce 0x310c0108fa90f96 0x7e0de809100e2) (w 0x862a687f31611 0x2b5c07f8c8d0019 0x6f418d8a3f10ae 0x9ac126401f803e)) (q (w 0x2462e4800480e3 0x120dec5c10009 0x1cc3db42058a6e 0x886072801e80e7) (w 0x208211dc66d1b89 0x138c3fb424389c6 0x9ae18888d2849b 0x132a0f4c1e90f6d))) (q (q (w 0x30cc3c4427b820a 0x53c04a853f0f7e 0x25613d8105025a 0x138c04a8105112d) (w 0x312421d864a812b 0x9ee7ab860f15a6 0xa8e0d68a2d0805 0x15841b6865d1939)) (q (w 0x183c62082a2862b 0x13a218bcc490547 0xd1e1a6834b0d22 0xc5c13d8c9908d1) (w 0x183c1a386b90cba 0xe8c0cb8e6c868f 0xd2607985b70b72 0xb6a112c27d0449))))) (q (q (q (q (w 0x10d44cc42db89b6 0x14442918d4286af 0xece07f835486e3 0x1f1222cc1530f39) (w 0x136c289446d9a6a 0x1e43c4448189c2 0x3fc03cc00d02ae 0x53c0948c5d025e)) (q (w 0x11640ad87c50902 0x861d2802082af 0xd744ac862d15cd 0x112c2c48ab90a12) (w 0x6ec41d4459829e 0x12e60dd87c68903 0xd54272ca211495 0x3143e18359052e))) (q (q (w 0xe43df44e78f96 0x1fec03586a689d3 0x13846948ca889ff 0x3ccc3d145638a56) (w 0x18fe2ea8c728c1b 0x1e72348c6c71a71 0x15845e246a7803e 0x162e26c858a8d8f)) (q (w 0x9ca172c4db05c9 0x3b5c53d4273869a 0x28600f80a0869b 0x3dc2374c0391325) (w 0x128400546ed852e 0x1c9e2e28b1c8017 0x36ba022c6130089 0x171453e4743803e)))) (q (q (q (w 0xfee1fd8a7a8b8b 0x16523abc5cb1dc5 0x19b42084595845a 0x52e34b814a8823) (w 0x9c21d8c3b1086d 0x171c05c42718b82 0x26fc6a781388173 0x9dc3db41398cc2)) (q (w 0x9e613c87b684ef 0x1eda0c0c1810f6d 0x9fc3db426d84da 0xa0614087b684ff) (w 0x1eda141c2830f6d 0x2143db426f84de 0x22604487b6810b 0x1eda045c08b0f6d))) (q (q (w 0x1ec3db407f80fe 0x1de03b87b680f7 0x1eda0c3c1870f6d 0x6c43db41af835e) (w 0x6ce0d987b68363 0x1eda0dcc1b90f6d 0x6143db41b7836e 0x62e0c587b6830b)) (q (w 0x1eda041c0830f6d 0x7943db41b5836a 0x78e0f187b683cb 0x7120f5c1eb0f6d) (w 0x7240e041c58392 0x70e0e481c28383 0x3a520e4c2910dc1 0x2a221bc30f1b8e))))))))) (q (q (q (q (q (q (q (q (w 0x23ac2ce46978bae 0x137404583f28ec3 0x201c271880887e7 0x1e0e17083268eeb) (w 0x1b211ec23d0381 0x175464d406d96ae 0xb522eac57b0856 0x25cc6848f690862)) (q (w 0x32f47968b031afa 0x304a16ac66d0a8e 0x190420d443180fe 0x9e413781fc8837) (w 0x1e5628c889c8c83 0x1e7e0c5839719a1 0x16823dbc08b07e9 0x224a2d0c5e70732))) (q (q (w 0x14c41cc87c30932 0x12ae2fe84aa8733 0x1d14399844f1b31 0x17402b87d1047e) (w 0x1f2c06781408a63 0x21ce28a8e628283 0xeee48f85150775 0x4a2448c07f1bb5)) (q (w 0x3174006489381fe 0x5ac270889318b2 0x404c382800c912f 0x2b9c60587c88e0b) (w 0x1ecc03587a8913b 0xca43328a6c915b 0xc3407482cb0592 0x1cc006430d836e)))) (q (q (q (w 0x224644888932026 0xeea449c4e1112a 0xc143178411065a 0x1f043e288930f7a) (w 0xc346f080c50f96 0xc3621c84b70d46 0x8540ed83ad1a3d 0xcb413085d90706)) (q (w 0x18bc616841117b2 0x1f2c3de866d060a 0x1f121c1c5cd018a 0x247c28488971852) (w 0x1f2c3e083110f96 0xacc1868383018a 0x3140a087ba861b 0x18ac16c9053061a))) (q (q (w 0x2b020a0c7c70f7e 0x28cc2da889d01d2 0x3143e587bf0756 0x17042fd85a30c56) (w 0x2d943dd42d98282 0x17042fd80c50f96 0x3a8a0a0c2d90282 0xb66379870718e2)) (q (w 0x6a204ac0730129 0x6a624c8c6f1966 0x188c21f8a41037d 0x6fe1e08b8f0b26) (w 0x2e1416383510385 0x1d400684f7053e 0x41c09580810116 0x6a608381a880eb))))) (q (q (q (q (w 0x287c51181c30589 0x7c14b8b63189a 0x195c5bd86be8387 0x68452e8b3b0bf2) (w 0xd461cf8884861b 0xfdc02184210159 0x11d41ff828303d6 0xa0c0f6404382e6)) (q (w 0x40c0da8d12815b 0xa0e6298c6e82e7 0xe0e2c9818b13ed 0x20f20cac34b0329) (w 0x6fa1ddc81b0072 0x380c25743ff89ee 0x10fe24c8cc08843 0x10fc2b384451fb1))) (q (q (w 0x25221fc5e50a0a 0xa7432040958932 0x2b8a23ace5b03d6 0x3b3a2b3cc551756) (w 0x3a345ee42318462 0x18be2208e928c47 0xa0a379c1870561 0xec1df42838932)) (q (w 0x224e0db8430877f 0x225e0f68f7703d1 0xb2c16486af03d5 0xb2c0d781fc8d5f) (w 0xb2e3c288f1053a 0x2b9a204c4091b91 0x2e61d580b90ee6 0x7aa44ec8eb1271)))) (q (q (q (w 0xa7c7a248bd836e 0x130c21784c0919f 0x3a8c4d483fc91a7 0x1b8a47bce630bb2) (w 0x23dc3a280011716 0x3fc46740018bb2 0xad615a85f0919f 0x9545e081491d49)) (q (w 0x23de0db8a3c8be3 0x7a2488c1571879 0x1ec05646af8d5e 0x203418b883a80f7) (w 0xeea056c83d1082 0xc5e41d85c10b8e 0xc6c69781af0dd9 0x250c20c8c04835f))) (q (q (w 0x19ec2f58fd30d32 0x100c30b8c408777 0x10665a883bb1286 0x14bc2f5c0e51011) (w 0x1fa420c8cfd111a 0x100c60885ea8d33 0x106467e8b510d32 0xf446e545eb8fd2)) (q (w 0x157c24f8ad1020e 0x1a660c0885e893f 0xf40fe818103d9 0x2a54325403d8362) (w 0xe455246ed8c2a 0xdd434c82b09233 0x24b60fd82729247 0xdd210dc21b03d9)))))) (q (q (q (q (q (w 0x32aa18fc31f1952 0x17947eb88c70a2e 0x29243178e248a2f 0x1fc0918431001a) (w 0x141428b412380e6 0x145e01c88228863 0x3bba317cfa90561 0x2a2c55949458366)) (q (w 0x1c3638682a892db 0xd6407288eb1286 0x264e0d089b092e7 0x136250804d0c3d) (w 0x26f2250cb512015 0x19042cc8cc31b4a 0x231c43b82e70cba 0x97c73242e78bca))) (q (q (w 0x1564580461f80ca 0x231e277880890ef 0x156c5458f8b1795 0x219454a804c932f) (w 0x156c3ef8f8b088e 0x136108852d09b2 0x23ac0a5905f1985 0x17940dd81888297)) (q (w 0x17a413c864c8423 0x111e2358a5284f3 0x14b62ad87a119f5 0x193666e809d0019) (w 0xe4429e849f112d 0xf0c46a8d0b13fe 0x11ec26c87b70116 0x258c109439194d6)))) (q (q (q (w 0x127e3078b7f0787 0x26ea3dbc16d146d 0x100c30e81fd030a 0x1aec6a386bd0d06) (w 0xe7457a49638b26 0x1ada0c8c5f50322 0x14b422190690272 0x156c24c84d30356)) (q (w 0x1c141cd84028273 0x13840b588cf158e 0xdf21cdc1330696 0x253c201437d82d6) (w 0x1eba16dc2e505b6 0x21d46f342e581ae 0xb041d185f901d2 0x156c0d08eff1326))) (q (q (w 0x158c5348402873b 0x35e44d982e1064e 0x138400f816b06fa 0x6c404742e18502) (w 0xf601e81e4811f 0x5ac4d98d2d0805 0x155c2c4456389c2 0x17bc32445578a56)) (q (w 0x17d62708ce88b13 0x3408584731bcd 0x197c3308dbf0322 0x100c2ad8a4f0016) (w 0x2e099834b1942 0x4ce270816b1121 0xb120d7c1af10d5 0x376c14e804f1a06))))) (q (q (q (q (w 0x5ac1bd824917e2 0x6142f48c6a853b 0x2004455829486f7 0x11ce3fe87f50fee) (w 0x17cc382c1850b35 0x1cc03f800c8be7 0x174214fc29f10eb 0x61c15648918302)) (q (w 0x268e3678fde9157 0x42e0da810b193d 0xca43de815b0ded 0x41c16581f71fd6) (w 0x1bde61b87c50f76 0x1ef43e085df0f95 0x202237bc7c50dee 0x28e443546d78dae))) (q (q (w 0x11ce37b847310d7 0x1bde37b8daf0f75 0x26963fc80050ff5 0x1428c8df31069) (w 0x26940ab87c50f82 0x11cc3e586f70dae 0x190e3218473991e 0x175463c82f31121)) (q (w 0x1f2c28c85770a7e 0x21ac3e08157052e 0x13cc41346f78f7a 0x11cc3dd86430dee) (w 0x80e1018ca488e7 0x2e52321c8eb03c5 0x175c2f186a10656 0x285421a85ab0c6a)))) (q (q (q (w 0x2df42bd84ed0a12 0x116c002867f12f2 0x19fe35185ab82b6 0x1bde3e487cb191e) (w 0xa52448cbf50d6d 0x1efc37b87c90a32 0x1f143de84730f82 0x11ce59589a2852b)) (q (w 0x18d476384130bc5 0xcac19786bf0bf2 0x132237bc53f0652 0x1af432f8ccb185e) (w 0x1bd43b449a38d76 0xc2c2ea417d82fa 0x26c628c89a98aee 0x56c14a89830f96))) (q (q (w 0x5840ab87a2852b 0x3a2c06e8c189307 0xf7c04c49b99d5a 0xaec14480a90d22) (w 0xcbc1b382510452 0x15ec2158c1b0e22 0x2dbc2bb8a811906 0x29344e042298a32)) (q (w 0x1ef414a87c084a3 0x53c45c42958f8a 0x1a460ae87c287bf 0x1a7219dcb4b0675) (w 0x21ec3ef844311d6 0x1a762ad84db0f96 0x120c3ef824512e5 0x333a122c55b0f66))))))) (q (q (q (q (q (q (w 0x9143e584830652 0x156c475870c848b 0x1a7412282f30f96 0x39414a815d0f86) (w 0x4a403f890a848b 0x5741328f55025e 0xa5412287c909b6 0x307457b898e848b)) (q (w 0x1a7607186530c9e 0xa5434882451ec5 0x2f2a122c7c10f7a 0x9142ad87cb13ce) (w 0x3e2c350470d852a 0x141a2f6cb510bda 0x185c20181fd05d6 0x1f7c5a885350bda))) (q (q (w 0xbae17987cb0906 0x1d820bec17d1ba9 0x198c23b88b3083a 0x253c223852d0806) (w 0x156c072824509b6 0x1e743868689052a 0xa540ae87c301b2 0x8867b182210f82)) (q (w 0x1e8a122c5eb0f95 0x13bc3e54295913a 0x1a3c42f8da8888f 0x248a283c2f30636) (w 0x8843e045358636 0x640088b0e8443 0x132632f84c88023 0x3e2a2f5c8b50019)))) (q (q (q (w 0x294c1c845ed96a2 0x32542f684d908f6 0x5f475143918ab6 0x8ac06d81f50ce2) (w 0x5845268d5706ca 0x8dc4a1417d860a 0x23ac0f682b103d2 0x21ac3dd42378116)) (q (w 0x2bc22f6c7cb06de 0x34e478486930032 0x15dc2bd842b15d2 0x53c34487fd110e) (w 0xf5426e8a5700ea 0xaa414d800c80eb 0x3734475802b0f3e 0xbcc04480cd01ba))) (q (q (w 0x3e0c21585d50f16 0x5845a48beb1b2a 0xf543d187fd110e 0x26c2015c6890c56) (w 0x1d401584f302ae 0xae1b782210bda 0x1d6424886b1001 0x88403a86e90f95)) (q (w 0x3203ac02b06de 0x4140808897030e 0x22c26e812b0bdb 0x320c4dc8a148e1b) (w 0x1e7e5f5842b0ad2 0x1c343d1860d02c2 0x141ea87fd110e 0x1a8c03a889d0d12))))) (q (q (q (q (w 0x1ef4015836f0442 0x88411b87ca8057 0x26a203acf6306de 0x8de28c8a57029e) (w 0x1cbc4658d191d59 0x36b42bd84790856 0x2dbc5be8d950aee 0xf5423684798a32)) (q (w 0x88403a87c5046e 0x1ba43e440758056 0xbcc4bd42378f96 0x295c15881ed029e) (w 0xacc386460d8116 0x1e7c501470d8f3a 0xf54351870d02c2 0x4b2386c519000a))) (q (q (w 0x1e7e04584dd0bda 0x1d43e2870d046d 0xae015836f0442 0x17b46828043160d) (w 0x22c26e80438f3e 0xac3de40758f4a 0x21ac53a402b983e 0x3d52026c221009a)) (q (w 0x10ca11bca5704ca 0x1e72132c5270d3a 0x13411087cb046e 0x8de1b7802b0c56) (w 0x3a2c7a687650c79 0x175c543859a8bdb 0x1ef406c82368d3b 0x1f241c8879c846f)))) (q (q (q (w 0x1ec006470d8442 0x36fc712816f0302 0x1c3203dc55b0216 0x307c015823701b2) (w 0x3e430682208057 0xbc41b7802b11d6 0x227402140f98056 0x26c2021c08b09ba)) (q (w 0x1f2c02187ad08da 0xdbc11080f90dd2 0x10c44e80748087 0x3641b7822101f2) (w 0x1f5421482a88087 0x23ac13c8f5915d6 0x162c03d855b08f6 0xac1b78bdf0722))) (q (q (w 0x10e021822109b2 0x9c17f85c11069 0x1ee185809e80eb 0x23ac03a87cb0a4e) (w 0x1d6021802b06de 0xfec5f5842b080d 0x14640b08a03091a 0x8a207cc7fd0ff6)) (q (w 0x9bc0f6410b82c2 0xa640c682a88303 0x1f140f688990c82 0x63647587cb0116) (w 0x8a63d682290f45 0x8a407c810b09e5 0xf54475818d08da 0x1ba444e87cb0c56)))))) (q (q (q (q (q (w 0xac1b7822100ea 0x10c34887bd0086 0x56c4f0402b8f82 0x7a402588968087) (w 0x3e9c6b38fc28097 0x197420e859880eb 0x160c566853d0846 0x1d207ccd6708e2)) (q (w 0x2240f640759f52 0x1e1c1ec408984fe 0x1a72085c89901b2 0x42c279418d85e6) (w 0x1f2447580750112 0xac072801f0442 0x136402680f88113 0x39411080890ab6))) (q (q (w 0x1406c87aa809b 0x1340728bb5003e 0x1363e0802b0f92 0x71a044c1550e51) (w 0x9cc0f681e500ee 0xa041ba86990502 0x3e61ea862b023e 0x192c53f847d02e1)) (q (w 0x7c6938d2f0c2e 0x1341b7828101f2 0x1aba015c2210056 0x27e40db81071126) (w 0x199c1f4404d8b26 0x164c2f988f10da2 0x3e60db8a3d14b6 0x16ec54980490d5d)))) (q (q (q (w 0x1260db8593147a 0x42e4e080331385 0xf041f983970241 0x33220b8cd490372) (w 0x22320e3c0d301ce 0x190445e42219956 0xb1407f834f10ea 0x183c0db886f1c12)) (q (w 0x4422d8f408453 0x3f4c2af8538846f 0x9be7b68fa11e62 0x183c62083150805) (w 0x1ec42e687a684e7 0x107c50882b0858b 0x164c475859b0b3a 0xd3e0dd87ba862b))) (q (q (w 0x26221c8c0e50056 0x100a1ecc59311d6 0xfa65a883bb1882 0x7f41f9c2990559) (w 0x164c66288eb128a 0x252c5998afa880f 0x1f2c2c988eb06da 0xe4415980e50056)) (q (w 0x30e46d08b968853 0xf6228dcd950a36 0xd4c6a345398a32 0x100c0fb81f90abe) (w 0x1d841b6841f0bee 0xac2c988eb0b36 0x10a434482b301ca 0xfa43e543538722))))) (q (q (q (q (w 0xd4c07285390c1e 0x14e46b787c50056 0xd4e3e280e50056 0x1ff21c8cc370f95) (w 0xfa62c981bb0692 0x167420f8a710561 0x10a62c988eb0b36 0x14e601580e506a6)) (q (w 0x14e2151c2810545 0xd1e0158353068e 0x3941a389970629 0x1a441a343538056) (w 0x394015840706a6 0x317c36443478f82 0x6dc6c143538dfe 0x14f620f8a108a73))) (q (q (w 0x3a41d18d750d75 0x397480b8eff0652 0x18361d78ff48be7 0x133c32f83a30619) (w 0x4445d44cf8996 0x185e2e790170c1a 0x405c325c0e9099d 0x1a66460887a8ccf)) (q (w 0x113c02c83a907cd 0x9be13787bc8753 0xf5a101c203169d 0xbf617e869d8ce2) (w 0x1b463648b530e15 0x2522374c46d12f1 0x4443e1470d8b26 0x41c47282c68ecb)))) (q (q (q (w 0x1efa163c29702ae 0x1eec2e786a30b56 0x1f2c1a38261058e 0xa4c70645ab81ca) (w 0xc340748031057e 0x30e2018c1a1099e 0x4c01887878a7e 0x173c3e3891d1cca)) (q (w 0x13741ea82610cf6 0xb1c3dd81130b56 0xd1c2e78d6d04c2 0x1f1407287cb0cf6) (w 0x98416387ba8063 0x19fa163c0e5068e 0x26d22d5c7cb0b9e 0x8c2018c090f0e))) (q (q (w 0x1efc1e084dd0d8e 0x19ec6b687890b56 0xb1c1a387cb0b9e 0x2b12011c7c50062) (w 0x6841608e1f0652 0x7c01187bc8063 0x19a40fe402381ca 0x189411385e2858f)) (q (w 0x18dc2eb869f1206 0xbdc19486bf0bf2 0x2c8444d836705e6 0x173c130815b0e52) (w 0x8c279867b068e 0x15dc2848cb489e7 0x1f142d5cb2105e6 0x13cc29f87cf08da)))))))) (q (q (q (q (q (q (q (w 0x13ce3e583470046 0x13cc07280750f79 0x1c3480f40758f96 0x15dc50a84eb0806) (w 0x18dc2eb869f0a12 0x116c22885f90c36 0xbcc19488c30d7a 0x1a8c5908d9506ce)) (q (w 0x98403a8023096e 0x11b433d83470b9e 0x1d603a826f0046 0x22c43de846d0b55) (w 0xd1c03a853f0f9e 0x1f2c3e2802301ca 0x8bc4f581d68047 0x198423c807583ea))) (q (q (w 0xca429f845b0d76 0xd9c2bb857b05e6 0x9843518dad1642 0x56c28c85cf16de) (w 0x73e0e785ec84df 0xd1c072826f0045 0x11e600f87bc84df 0x2b0a137c26f01ca)) (q (w 0x373474581a300aa 0x1e7406e80cd142a 0x114422d84b70d46 0x173c2bb857b08ae) (w 0x9bc84987c70a32 0x338202ac3470046 0x3ab474580cd86fe 0x15ec2158457142a)))) (q (q (q (w 0x146425b86a30aee 0x1eea011c02300aa 0x9bc849405582ae 0xbe40e740238046) (w 0x173c5908b7d0612 0x8c3e241cf84c2 0x3943a187ba8047 0x11464cb869884df)) (q (w 0x254c01883a3010d 0x156c26780e90ab6 0x173c13287c6810f 0x1e40e744578f7a) (w 0x29ac096804f03ba 0x1c3e585cf09b6 0x18e203cc261001e 0x149c5008ab101a2))) (q (q (w 0x173c03c80e90f7e 0x26d4130800f0f96 0x9bc22887cb08ae 0x136c2ad8347003e) (w 0x7c3de80e50046 0x120a03cca5701ca 0x1ef41f58a190652 0x1e40a781691eaa)) (q (w 0xd1c01180e5003e 0xa644ca40239ec6 0x8e01187c880f3 0xc62e4864b0061) (w 0x3bfc01883a30991 0x2e8c44441cf8b92 0xd7c08a82c083bb 0x68451785f103ba))))) (q (q (q (q (w 0x136404341158b92 0x8c3b240878b92 0x216c39941dd868e 0x25441c4854511a6) (w 0xdfc4a08019080a 0x6ec40083fb0952 0x174c28c88430b26 0x1234013883d0b92)) (q (w 0x20d40ae800514f6 0xd1c072802303ba 0x14745a240238f82 0xc140ad8b20804f) (w 0xa2c3a482fa83bb 0x45c3788f2684df 0x2d3217dcba50fb2 0xfae16082bf0522))) (q (q (w 0x1302228c34b0275 0x3eb47a686930812 0x33ac2ed86510cde 0x76a204c2610612) (w 0x3bc42a841e783ce 0xd740338b1e88af 0x36d47788457076e 0x6840cf821f1ce6)) (q (w 0x1d5439e832b04c2 0x115e07984090292 0x373c0ed802f0d9d 0x3cc204814908ae) (w 0x23842e782611ea2 0x173c13084091ea2 0x3244fa402f81e6 0x115e0ab83668813)))) (q (q (q (w 0x2082260cd310f95 0x174c0118a891ad6 0x2e443e344c9868e 0xbcc436888a899f) (w 0x1f2c0ad8b1506d2 0x1f0a279c3290f8a 0x15460118a7b048a 0xf4c36144f389e6)) (q (w 0x30640fa8767045e 0x129c3ca81770796 0x34c4db84a9119a 0x1a8c182851901ce) (w 0x13cc1a380230c56 0x2e443ff44a78f8a 0x175c0c445ab8fee 0x178e35d866b0d16))) (q (q (w 0x3a2c00983e11831 0x28540eb81db091e 0x15dc0fa842b045e 0x55c2bd8c831502) (w 0x18ac3518b6f0f76 0x12dc28c83470046 0x12e42d543e189e6 0x8c1f085c90ba6)) (q (w 0xd1a1f0c4a7068e 0x307c0dd842b99ee 0xf8625383e10f76 0x1f12240c5c90901) (w 0x30541bc43e187c2 0x201a1bccc49114a 0x1e8a247c09b1722 0x18a2253c7f5003e)))))) (q (q (q (q (q (w 0x12e601186311b0a 0x1f1a312c10710ad 0x12e43de448f891e 0x18e607286378f76) (w 0x1f14279851907c2 0x75c0bb8d2487c3 0x399480b81a1005a 0x1f2a279c28b01ce)) (q (w 0x19a63e3864b9ad6 0xca4011834709e6 0x133c264467f87c2 0x132601183470b92) (w 0x2c545a883bb1665 0x19fc267c7cb0777 0x132619480230992 0x1e5469c857d16f1))) (q (q (w 0x375a33fc3050516 0xf2c349469995ba 0x15ea1e5c5191a72 0xd7454085770936) (w 0x2b7438887670796 0xd7628c832f0656 0x320a24dcd830f8d 0xd7628c835d02b6)) (q (w 0xf84011862b0992 0x13ce2e484f28993 0x13cc34c82092001 0x39940d081d70026) (w 0x8c53d84c10b92 0x13241f083470652 0xf84011862b06ba 0x22ea104c5510027)))) (q (q (q (w 0x34c073802d01be 0x174c1528d8881bf 0x25d406f81db03aa 0xbf4069857d043e) (w 0x1d2206fc0e70516 0x1db436686fb16b2 0xf2c32986710ece 0x2832152c5190d1e)) (q (w 0x1b0c6438a8100a2 0x1be43a680d10286 0x75c0ed817f0de2 0xa9416885191efa) (w 0xa4c05b82be80a3 0x3d4406f8050854b 0x1c7c06886c480a3 0x8340eb819f067e))) (q (q (w 0x7c428c8f510d26 0x15a42a9420d83de 0x8321aec38907f2 0x3062028c0510626) (w 0x146469c86930032 0x50c0528db0841b 0x5fc37c874d028e 0x2962e9851903a6)) (q (w 0xb601681171175 0xafc2548c190151 0x754152802d0922 0x3df45a68233014a) (w 0x83416880df0a32 0xb607180510ba6 0xe24395871d067d 0x1a8c69c8693081e))))) (q (q (q (q (w 0x2961a385d30a32 0x1c94396875506b9 0x3a2c42e833f0e3e 0x146435180a5041e) (w 0x7c41a385d3096e 0x6469c40a583de 0x83c00c885c81bf 0x14401680a501be)) (q (w 0x8c31586a3096e 0x146400983e1068e 0x14fc35d402d8412 0x72c36085690ae6) (w 0x373c34580a90cd6 0x1a8c1068f7d1832 0x146419480230c56 0x49400c80050ba6))) (q (q (w 0x194c0e54051868e 0x234c261834d076e 0x1cb439d8d3d0712 0xcfc38f87230e42) (w 0x6402881f103de 0x123409285c90ba6 0x82401687c3000a 0xf841a386a30026)) (q (w 0x1a34291899c8027 0x4c3e2402d8d1e 0x292c5dc8a2e8027 0x19741c781911042) (w 0x12d420187b30cc2 0x200c2c8865f0d02 0xd1c241855b0d76 0x4c19480231942)))) (q (q (q (w 0x296009815d0f86 0x37e1b48a250d1d 0xbcc18282f900e9 0x2941a386a301be) (w 0x100c23b866b0cc2 0x32842ad86bb0d02 0x1d601180130652 0x2b6a052c6910025)) (q (w 0x11ec30788a50786 0x1d603a80a481c7 0x204c04683d50015 0x2e011862b1006) (w 0x17843b3871d0679 0x296202862b0d1a 0x2bd4012c0250449 0x17bc32e87f5071e))) (q (q (w 0x1e942ee80a08287 0xe3c40340a18046 0x12d40508067011a 0x75c0ed81750286) (w 0xbcc168833b045e 0x197c32e86a3014a 0x1aec34084030cd6 0x1af4307800b1942)) (q (w 0xca4241855b15d6 0x574011862b0f86 0x2e1a3801300ea 0xc1403ac18f0551) (w 0x1f2c23b80df05e6 0x198433586810806 0x120c2ad8aeb0d76 0xca43e180231942))))))) (q (q (q (q (q (w 0x203c2f98074814b 0x308c0c7802480eb 0xdd2012c38f0bde 0x298c179807504fa) (w 0x183c3358661068e 0x156c57586bb0d7a 0x1d6011815d0f86 0x2943e184830f96)) (q (w 0xca4009815d0016 0x1aec2348a888017 0x32841a3855b0912 0x38c40c40a58046) (w 0x17242e980a506d6 0x2baa052c023068e 0x2c0ff87c30ab6 0xca4009815d014a))) (q (q (w 0x56c1b3400b8046 0x37e00587c50027 0x12e43dd40e38f7a 0x38c3e2851901ca) (w 0x1f1a071c0df0aa2 0x1f2c6b583bb1cba 0xc2c1a3800b0046 0x50e071800b06c6)) (q (w 0x17e41d180e91aed 0x6844c98b670582 0x51c5b986bc828f 0x39743344191962a) (w 0x8c2678023068e 0xbf4069821e83a7 0x9420140d3929a 0x1aec30a865d0d02)))) (q (q (q (w 0x203c5ea85070d7a 0x183c2f140258046 0x14647a880d3004a 0x18ac3518147015a) (w 0x74c1a382b30046 0x9600580e30286 0x10b42d383dd014d 0x39940d0899316ce)) (q (w 0xde43de40a7800a 0x15cc0a780a70f8e 0x1a8c28c8f510aee 0xd1c00580230c56) (w 0x158420184050a7e 0x74c01287c50abe 0x9600580e30286 0xd9a053c7e90045))) (q (q (w 0xd043de405580aa 0x9400580550d46 0x360c280823c80ab 0x8a0a1c7c7015b) (w 0x3ca42544147848a 0x345406886531ba2 0x39940d08b670576 0xacc01181430a32)) (q (w 0x3461a3800b028e 0x217c567844b0b11 0x1ad43de85730806 0x34429f85610abe) (w 0x9401181470a32 0x1f0c3e280df00aa 0x29c3e54025800a 0x2c1b182f30612))))) (q (q (q (w 0xc3c4664055804a 0xd1c0bb85510a32 0x29c28c8636814f 0x9402a87c50aa2) (w 0x140a387c2814f 0x37e145857c81a3 0x50e347820f0d15 0x65c0d0849b0045)) (q (w 0x14640a186530576 0x154012800b01a2 0x963e280a7068e 0x2c01182eb06c5) (w 0x2c1b1830b004a 0x1d0c2534055983e 0x36405040a78226 0x1f0c2ad80e5014e))) (q (q (w 0x2860128055000a 0x1f0c2ad80750321 0x29e0118347000a 0x29c3e382b30159) (w 0x2c0508347073a 0x9400280550f86 0xd1c67b80258046 0x2e44110882080ab)) (q (w 0xd1c2e980230143 0x8c24785aa814f 0x51e1a385d30b92 0x1ffc40780e5023d) (w 0x18ac1a385d30b92 0x1778046 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11419241682131789795780449785863671153231011323922),(1,30830006724629745713348627),(2,6980034645),(4,8523382169133892935827),(5,1148534458916790320),(8,508963939007668229),(9,53330676531248),(13,869299194304921649),(14,572025328839942191),(15,12953264180),(16,544757997271497801815258947657),(17,17114726612),(18,1148534460192038960),(19,563012082338471968),(20,1017921279536201861),(21,140203169316904),(22,309521886191296826383117172780),(23,2555893129225628389310410262913049),(24,631424986090597118972938084393),(25,34088551882759),(28,16174981321),(30,6862981519123384008744),(33,53332421566529),(34,8892371079507343696007),(36,9408879926766961352744),(37,8486398590298805567528),(38,1040449723704746024),(40,42373442545994497085525760328365170732),(42,1148544363044446256),(48,4169432557562009690129),(52,2109625640724954896890133483814928),(53,16980287575),(54,314473646348316744244521140240),(55,631424986385772037510161481862),(56,9408875411621320851508),(57,84121834545192),(58,5172571586028933144560743303610423),(59,110510113611816),(60,1017933926738911284),(61,738659064540209217),(63,84121834528808),(65,110510113595432),(66,84122371432488),(67,77077323003650206901657641),(68,62128917159961),(69,110511187370024),(70,1013416031312281672),(71,495228912380657396922425835560),(72,56630687997993),(73,1207024624592855044),(74,65289927318514504312086568),(75,1139534415212847257),(76,33853944704252141176717328),(77,1148550411634352311),(78,1013428127148482695),(79,738659064540209212),(80,77077913371525863542063176),(81,106115154231348),(82,9408852904069013774422),(83,9408879927317521989737),(84,68726725247027),(86,9408924972108479905833),(87,4612194978517433679918),(88,8522967767039607234585),(89,62871263855890825760309384),(92,314474552747736232912948224044),(93,130300651741281),(95,567522276753776686),(96,981903480318476494),(97,1080917243057479712),(98,2072663),(99,1013428127551529107),(102,15503040581),(104,9408794308889574809664),(105,2535541386516041477569866304397316),(111,562980193548214313),(113,9408848400462339555376),(118,14295834677),(120,4685936913317500477465),(123,8485894127209840713753),(124,9408979015305618972712),(126,3173083187703512612868),(132,1013427578131185728),(133,10801194546518085000943181022598676484),(136,62128246136873),(138,31132976130367742489731097),(140,544758604907153001020634963993),(142,11007057972),(143,869295340913229876),(144,8523364146484884848772),(145,569517405213601089508321861672),(146,53332153114692),(147,534838459649020275948580544521),(153,8301994206005082398760),(154,1139534415481471191),(155,1139516820878655560),(156,631418941572175005576693555252),(157,869299193499558033),(158,69827377766487),(159,77072858387118536748621849),(160,900789752046477365),(161,68727664771117),(163,9408807868067035480118),(164,1819489987813892140),(165,76473450416678704054173736),(171,12281454625),(174,15100207189),(177,4686035998007196393489),(178,3800421132488487018521),(184,1040449724912705576),(185,9408708772935536533544),(187,77077507457527367349043254),(190,2555893128923433728809661138010137),(192,1085463728470687784),(193,4685968447862754230310),(194,11611185192),(195,90718635196456),(196,72846562344937013403631668),(197,11074052136),(198,90167268843572),(199,11611185204),(201,11074052148),(202,9408807857626910064692),(205,391858251249393671),(211,309519165813135870675143671868),(212,569517707998593444808683348121),(213,1013431976379195590),(214,132506655056079),(215,106115153428520),(216,96218475716648),(217,127005338427432),(218,100616522227752),(219,127005875298344),(220,127004801294376),(221,15503646772),(222,62129319895125),(223,76775645023134608787054738),(224,819750800901324841),(225,76170813110873679494283305),(226,1035927981061619753),(227,4021773053624058290182),(228,1416249785051858071799064684793700401908359192),(229,391843407506776071),(230,97926828689894800309157892),(231,77077212327697060853112873),(238,4612194978515957227561),(239,1035937878343753792),(240,563017027187785773),(241,792724804889280552),(242,96768164659240),(243,468400752277372933),(244,91270472073256),(245,96768164429864),(246,96768030212136),(250,4648863265240792809516),(253,138551150108725),(257,311995045891603033039141576750),(258,9371981927318366642261),(259,2292184663456304618860934349520912),(261,2398342471099999207430),(262,37783064370525570580578348),(264,9335137999664616996916),(265,9408970011955728621740),(266,314474553079705560948094083081),(269,851277098207215656),(270,4169432591650964299855),(271,17531453724441157293981700),(272,9408979020804251091144),(273,572017632325853206),(276,9408924972107942797352),(280,33551454891329966674599942),(282,61026586763311),(283,2292169807571997514311327669174278),(284,76775054659769705311027350),(285,69827377668149),(287,224851335888900),(289,1135024214354395208),(291,90168947146804),(294,959366786456289334),(296,2535462151704176941920433815683076),(299,139104395755684),(300,4612194969170645196841),(302,4169459613796336648237),(305,14295441480),(306,37783101295548811868381239),(309,68726725287989),(310,106114751782952),(311,3837170494450902007814),(312,6752080350259691896919),(313,1148550411634532556),(314,4685981958108659130390),(315,106114751766568),(316,132505111207976),(317,9408924972110023557313),(319,106114751537192),(320,132504104607784),(321,69521204589672051367919750),(323,572019281593229374),(326,37782363308677425270931460),(327,549493036447866899),(330,684576833664253976),(331,12282388532),(332,12550823988),(333,12013690932),(334,4888617851880152186770992388702249),(335,824257148368265256),(337,9408924972110090608680),(338,3691298835),(339,34156213156219589218418733),(340,103366039732276),(341,12617924660),(342,11946721332),(343,103365100068916),(344,12617809972),(346,2089303612808252278287980057387012),(353,4169428079254102941764),(354,1080973871933104152),(355,9408857406568056324148),(357,1148518521837371432),(361,33539064520726),(362,314474553042879639991171342361),(364,14499703821029274386472),(365,77077507516134643362963609),(366,106113677393944),(367,4686036000755102965813),(368,5172638443557058415752511027879976),(369,69827377856565),(370,126454038577205),(371,76473450434699699970179112),(372,572025875844210733),(374,5152326320067437785970676999987248),(375,563017031214342189),(376,1080990364607520792),(378,311992325771687482215172071449),(381,31434100686038189755015191),(382,563003285439995957),(383,139103657705574),(390,631424986090092654239806840873),(394,1135039062995271720),(395,1035951073892573280),(396,139100906020916),(397,106115557072948),(398,15089905070641024368658),(399,9372085506265264292013),(400,139100167708724),(401,14905478154053365456928),(403,1135011022429847605),(409,9372026980363044241609),(412,436900845800923153),(417,1040455773166289031),(418,15101231191),(419,17114497064),(420,8781690634850322014233),(423,15502590004),(424,118211795427461),(425,119989651124386389173518340),(426,105565398417460),(427,33854018585813373099032620),(437,1035951623716372582),(438,1148544913740849359),(439,1736757),(440,38388006891179600975142974),(445,132506654711848),(446,1013416031648350361),(449,127007888285736),(450,36875632104527553310081096),(451,38388006963242141405921340),(456,14363033724),(460,123709353992278),(461,9408852904618971553945),(462,631417430045465645774994333737),(468,4169432578455213776903),(472,572025879065714767),(473,864791744037937204),(476,807168341448901064183173947460),(478,1144038014773264510),(479,972895731307323527),(482,8523332621290379026567),(485,110016861775406172570353708),(489,328789163828887559),(491,563017030140862524),(492,8522958762590473715752),(493,3800421132488084480022),(495,105014165512245),(500,71939609671691588635885593),(501,38083524748825525051768854),(502,16980295893),(504,68010121106633659432599604),(505,12550701108),(509,504453191883726920),(510,224306412503116),(511,76775645023134608787054745),(515,132506653720616),(516,1787976883573620761),(520,572025876515356719),(522,468430991934496847),(523,17593863946245),(524,9408979020803177160756),(525,1135037412252459180),(528,76775054691295452928295118),(530,68725651185700),(532,1080990917114363944),(533,140203169316969),(536,1139543212379766977),(537,68727664713793),(539,38388006927186405009727496),(540,572019280922140745),(542,8855446084306689687696),(543,42208120912555609662518156422310011015),(547,15101075580),(548,8191291231262276173935),(552,9408708772937080184977),(555,100609676525616),(556,557140117747445742427292835873),(559,508963937396793361),(560,62128917282833),(561,314474552378625695109095997484),(562,18611301549299293467516058235602255888),(563,562985690569449504),(566,123155503390753),(568,123709689569481),(569,2292073236158125441925010654543876),(570,72845713555983104425918504),(572,10268180532),(575,8892344075504449691793),(576,8264965561484491259945),(578,8523413627252484005913),(579,1080987069898621072),(580,1148550411634614487),(581,270246217769164845),(587,14757823148216879308818),(591,1148555909863891152),(592,1148557009375469783),(593,1017926779175133331),(597,4169450606599632183369),(601,117112082825309),(605,4686036001855420047430),(608,77077913294950920075657302),(611,4685968437415044980791),(615,9408924963312319299636),(625,14295834777),(626,968374537145212980),(627,100613635973172),(628,16174981192),(631,16980385985),(634,4685981958661636489263),(635,1040449724912705683),(636,4649079440771954163756),(638,132506654974148),(639,139102583701558),(640,140203907670151),(641,9408970005357451133102),(642,139104395731121),(645,1144046260170244201),(647,1080973873946370102),(649,15101247700),(651,1144046810798473288),(653,34155733477834273908514848),(655,16107765865),(658,1085494518890553545),(662,631418941572179510276503748808),(664,18777455033915313796304622396339535881),(666,9408708769088587333672),(667,1144040762612105321),(668,1148550411634270248),(669,35738289020960),(670,1135039063399112893),(679,3542202753600629358668),(680,1148534461534216256),(683,9408852907918848819360),(689,77077913344503165864124569),(690,18135842874295424141959174),(691,534855082268683806469490794558),(694,2109610787862814789968349610188870),(695,21103725755664602350500046195415957548),(698,4503227309700006360497964179464200),(702,562979093835259945),(703,68725987065873),(707,1085491219684565152),(709,1148541614467653792),(710,1463717709329129476),(714,572014334193311791),(720,132505447014564),(722,38388006931717495716503634),(724,69827377741871),(726,563017579560869933),(727,4058752127208774164559),(733,77077544414125840653402246),(734,279803768539697356875224891396),(735,77077802691065268636467366),(737,14295277620),(738,508963388110790697),(744,103366375276596),(746,37782510959200007860224032),(751,563003285440045109),(757,7969961822624330858628),(758,2535581007550171734135710301929516),(760,14905261975772955222054),(761,631416523351100934802643525673),(762,8302034749398523060377),(774,4169428084751191056391),(776,35737685008401),(779,18777434768837475046777791031938318354),(783,3800358077694784905233),(784,15053106167432971141196),(785,4381532826992848619902537696616486),(786,968378385771470900),(787,572017630178107414),(788,1085473625350602804),(791,139101174267956),(792,9408924967160811806772),(796,77076842856819609831997494),(799,563003285842657312),(800,132503634845736),(801,792724803009544232),(802,37783101264002721608179737),(805,1148550411634327676),(806,8892344071655152361618),(819,5172564159598545494521264617201705),(826,4685909884021946785817),(827,4685981958111276490793),(828,292764215503224854),(830,19647332212725034982252566),(831,20771459304200979194578020210173132841),(834,855784544783089796),(835,9408875425917187055816),(840,15101247573),(843,130300517253171),(845,1148557009375518903),(846,563003285440004155),(850,122106193763040056035655730),(851,12952436760),(854,127008761323727),(855,824250001341349928),(865,213856219611140),(866,216055242866692),(868,218254266122244),(869,1842040971433844782),(870,213858904293420),(871,222652312633348),(872,309512817070758266782334631940),(873,8523220012053610373207),(874,4685981958661636341798),(875,963886881375584320),(876,3350797),(877,4685981958111478079561),(878,4685981960860726730799),(880,1416249785051858071799064795492179242675150872),(881,3837314620635906121735),(882,3350807),(883,1148557008099082294),(884,67705454217577732002881601),(885,3350811),(886,9408924963863753515184),(887,1035937875659399192),(889,103363018915880),(890,3252517),(891,347129555149524108090932582295737228320823),(895,3252519),(896,8892366577557923397815),(897,4169256924873794723846),(898,129757540098088),(899,216057927548972),(900,572024230469156911),(901,217707194990636),(903,222105241501740),(904,224854020571180),(905,4685936913316292403225),(907,18610672678221916912980718385530798089),(908,216060075294796),(909,222657145061452),(915,508963389318750249),(919,3252549),(920,3318085),(922,77077913330979720786182196),(924,3252551),(928,26643054691),(929,118209782161460),(930,217709342736460),(931,26374619235),(933,3837359658831538552840),(934,3318097),(935,972878135564640401),(936,37783101318063511000547374),(937,4612240023311276949550),(939,3800452665382795665449),(940,4612194960923569856553),(941,727940178971566247381821734952),(942,3285359),(943,65289853454939626171441202),(944,124257967702056),(945,8892344072204908036229),(952,171520924371698959144977193805692927156242),(953,33249297426088228964261943),(954,864775246732394560),(955,572013783632502857),(957,1148550411634614478),(958,140202833862860),(959,720660063086321799),(960,140204578439220),(961,1135012122142801973),(962,1148518522240204950),(968,562985691240636452),(976,9408852906269715611783),(987,1148541612990799924),(988,106114818875444),(999,140202699579596),(1000,1787969185918369801),(1001,631416519255919238044610650153),(1003,468425493705203782),(1005,124807321936022),(1006,139103656788055),(1008,623994323614014656020375576624),(1009,53332421566486),(1010,69521167687169556727668870),(1011,69827377619015),(1012,140204713058492),(1013,4685909891720541552693),(1014,69827377504311),(1015,4058752127207096115207),(1016,8523849761),(1017,69827377635407),(1042,1017930623573082164),(1051,130857387352104),(1063,463922444504809545),(1064,7969952822020266737724),(1065,69826370822199),(1066,563012080190693401),(1068,69827377741886),(1071,140200686117036),(1072,549710364954037452123342520454),(1073,138548666662965),(1074,9408979007059281985743),(1075,3837386676579804168214),(1076,463922444504735766),(1077,1148557005481738280),(1080,572024230469492798),(1081,37783101318061311977275438),(1082,84122438541352),(1083,8892344074404938571983),(1084,139104395944149),(1086,1148541614467752086),(1087,121504423968819),(1088,34088551882774),(1089,9408979012556504358964),(1090,118211795779737),(1091,9298113876332685008950),(1092,222656809082886),(1094,140204713058524),(1095,123709488275652),(1096,1148548761762693172),(1098,106113677860960),(1099,8486322019207656554536),(1100,138552692973661),(1101,35737148137504),(1102,12281348136),(1103,563009333156831302),(1104,977365238222078024),(1105,123705863905344),(1106,1148555360108077246),(1107,4169401060405856100425),(1108,468430990793498671),(1109,97865460777000),(1110,684615318920396824),(1111,1144053407936053374),(1115,32989040255012),(1119,562985691509088288),(1122,67625804152854),(1123,1139534415010627648),(1124,139104060145843),(1125,3320765255823988736044),(1127,1148524020133732499),(1128,12617670708),(1129,47834259382294),(1130,968384434159108228),(1131,1148556456263917743),(1132,120960709206169),(1133,1135039062661013700),(1134,4686036006805034360880),(1135,8523368657784314855557),(1136,2287643987311497232388),(1137,963886880704430134),(1139,972890232944377992),(1140,123709488275589),(1141,11073388584),(1142,100617327526020),(1143,3837386676579804192790),(1144,140200551833772),(1145,9297843613625530097688),(1146,999917329072144537),(1147,127006882062376),(1148,123709756711065),(1149,1022439175633936537),(1150,9335137992517187469517),(1151,1148524020133584948),(1152,1148544913673674942),(1154,9371513496330056687701),(1155,563001085946994734),(1156,118207768879236),(1158,100615582834820),(1159,563003284903239712),(1160,824227458869370921),(1161,68727664812085),(1162,119861063303365),(1163,137997098688572),(1164,9298244507117942702185),(1165,8855400972984741339153),(1167,69827377725500),(1168,436896997912944662),(1170,1085498365838753873),(1171,571992890495336480),(1172,8302025744948517314766),(1173,571992890495352870),(1174,9408974517202073280565),(1175,117112150016204),(1176,968380035038740532),(1177,33854018585810625662386222),(1178,572008834085085222),(1179,140204713033950),(1180,12282265652),(1181,869295345074798742),(1182,572010484829167648),(1183,3320792278522472734724),(1184,1135039062660972740),(1185,139100905914420),(1186,1085494518957334568),(1187,572010484829143110),(1190,34088551882790),(1194,999917329072046233),(1195,562985691710447648),(1196,69827377856604),(1197,571992890495377446),(1198,8523413694331284504783),(1199,508960090381426720),(1200,3800358072196287201305),(1201,9408879931165410574376),(1202,4612122903329531928601),(1203,140204578291884),(1204,562985691106377760),(1205,9865429032),(1206,9408979015305619218625),(1207,4169401049959085973529),(1208,328784215422476295),(1210,30240126844950),(1211,563017031214399533),(1212,508960090515644448),(1214,4503227309700006360497964783501337),(1215,83015275585544),(1216,252568181091784311385539313736),(1217,684600474036781089),(1218,4361238031037185552546585131614233),(1219,1764730585858719101101665677361156),(1220,1017903684128571477),(1221,103912238432348),(1222,8523409190731657134287),(1224,123709756711113),(1228,33854018585804027250196524),(1229,68727664648261),(1230,4132561606655657492524),(1231,4132561614353581309996),(1232,139100100599860),(1233,77077507502624395243356350),(1234,963886880704495670),(1235,106115691372596),(1237,137997098778716),(1238,68725986893841),(1239,4169432588350818664516),(1241,8892344072205713907872),(1242,8523395679932774555780),(1243,68725651431484),(1247,11946795060),(1248,19647369106213182938324996),(1249,18135842874295424141901830),(1250,105559626096665),(1252,59927746158624),(1253,328793011515498503),(1254,571992889958408224),(1256,53332622934041),(1257,222105711386670),(1259,105007051874326),(1260,118761551593619),(1261,2361467000100808409132),(1262,127005875380399),(1266,900782054391398432),(1268,55313042188794999574552649),(1269,103366038814757),(1270,103366643712052),(1271,139103053717710),(1272,117112149426308),(1273,328801260268757017),(1277,391851654649405462),(1278,3800421132487614603289),(1279,108312969494662),(1280,68727060791341),(1282,120960776315013),(1283,2398324450103883145222),(1286,831929559901807477600748306448),(1288,1135039063399170237),(1289,999917878962200726),(1290,4649007398023202455628),(1291,980486292923918516938743005188),(1294,76471974546469242857127960),(1296,11946467380),(1297,138551351550127),(1299,120960776314949),(1301,118761685950660),(1305,4058752127208035762198),(1309,572024230469492830),(1311,106115691372716),(1314,1013430327178879126),(1315,7969952820925855989812),(1317,118209782145156),(1318,562985691106353184),(1320,896316943107244164),(1322,9372026980363782176934),(1323,118210990178457),(1324,3837386689776091471910),(1325,140203236188335),(1326,4058752127206894788649),(1327,4169401045560502591513),(1330,1085491218744737965),(1331,69827377872990),(1332,9408924968811622949024),(1333,1148541614467260563),(1335,4169432575156343152648),(1339,123709555384525),(1340,1139528367697559616),(1341,8322211925),(1344,563003285440143392),(1345,1148524020133937318),(1346,1013431976379195542),(1347,124807187562548),(1348,126457259827241),(1352,1035945576267300947),(1355,572025879736934494),(1356,15235055668),(1357,138553499295951),(1360,1144019321397625006),(1362,1135033563357347945),(1364,38085295888482371839295534),(1365,463918595878494230),(1366,4058752127208035786790),(1367,2398351479399168286743),(1370,1139516820879081524),(1371,2068956826090948387987620001529860),(1373,5152326320370185542513675290861574),(1374,572010483352526873),(1379,77077323008157111104757920),(1381,103912372674645),(1385,9408924972110023606472),(1388,8855337958878606925848),(1393,4685981958661636407358),(1394,118761685950597),(1395,69827377872958),(1398,1135033556780195901),(1399,1135017062092513341),(1401,131954817966121),(1404,9408979020803646873652),(1406,14647106647829904506884),(1407,824242854582960260),(1409,572025878663061551),(1410,4612122915423690072104),(1412,544757996422807953489852440646),(1413,4169401060404647960601),(1414,5172633476378964512527236532404272),(1415,4169432588350818648072),(1417,508960090381541455),(1418,140204712902846),(1419,1787959290313760772),(1421,69825498669118),(1424,508942496047636512),(1426,212944427136656475319624056836),(1428,572025876515315760),(1429,34088551653395),(1430,122610378350624),(1431,69825498669088),(1432,572010485097603104),(1434,9408979007059282010313),(1435,100065759117365),(1436,13221855373),(1438,1148536116775346377),(1439,27179294726),(1440,69822679752751),(1441,138003206545604),(1443,328785314934104086),(1446,4648867771589467684908),(1447,4648867771589669011500),(1449,68725651234869),(1450,8389361723),(1454,38387896246746154290192452),(1455,314470925970241356379577516064),(1456,1040453574143418569),(1457,12617965620),(1458,38388006967750141697253431),(1459,3837386676580274069545),(1460,8523368657784918974599),(1461,14942425702990713929806),(1462,68725651152941),(1463,68725651284027),(1464,468430992672219143),(1466,100065759371318),(1472,21103786568223535939442643953273323524),(1473,1148557009375043636),(1474,118209782268051),(1476,1013431426824708302),(1478,1148550411634589886),(1479,130857387614409),(1480,1148550411634532553),(1481,120960709206212),(1483,34155475169369098644021280),(1484,360328107062009881),(1485,572024229395554336),(1486,572025876515348512),(1487,3837359656632179695633),(1489,247720521641435143),(1491,122604070346814),(1492,436900846203641888),(1494,972895723387936791),(1496,1135030266232520901),(1497,9298167939327409692882),(1501,436889297707253777),(1502,631421964071223004235155488940),(1507,869298094457880751),(1508,1148548762098712766),(1511,999917329072046230),(1512,2576175541549215593437579004493896),(1513,1139540462862303419),(1514,1148550411030372524),(1515,9408911456361728368806),(1516,4612194960922965811241),(1517,1148550411634450625),(1518,549710667369639997507639894057),(1520,139104395690171),(1522,1824027674583752780),(1524,77078245336349749439611014),(1525,563003286044188704),(1529,124256760733748),(1530,16845668404),(1531,999917328869679127),(1533,8522967780235223162905),(1534,118211795820677),(1537,3837386668332997222436),(1539,9408979020254428250318),(1542,8191327264457543311495),(1543,8523395679932774531204),(1548,4132561604457372418052),(1549,123315045791160495952724012),(1550,463906499438460975),(1551,14362148949),(1552,2089231806845254059076751080964100),(1555,1139528367697231896),(1556,69827377766453),(1557,5172564151737207253092909745405990),(1560,123709890928846),(1562,436900845800595473),(1565,1040455769877831815),(1569,15033565217),(1570,9408911450314413629510),(1571,436896997912944672),(1576,1062973771504853198),(1579,563017027993190445),(1581,3837386660635610390535),(1584,5172564151739347282571593406758982),(1585,55313042283370591749333065),(1586,132506319167540),(1588,68725986951193),(1589,15839584420),(1590,15839584452),(1592,160531650773029),(1594,572019281391935567),(1595,563017029201076269),(1596,1148539963052540076),(1597,14227931223),(1600,37783433377475084505653256),(1604,137454457340082),(1605,563012082338439193),(1606,12282011700),(1607,131956832010345),(1609,123314270987379752888311884),(1613,309514329667076999896604573728),(1614,1148555360108077278),(1616,1148550411231813822),(1621,9335137995815655211208),(1622,127007888842916),(1623,129756667912356),(1624,4685968447310448222249),(1625,972895731106570390),(1627,118761551708365),(1628,9408879927867479834831),(1629,9408979020803647135957),(1630,4686035998007800373303),(1631,1035937877672665142),(1632,999917878962176135),(1633,139104396001444),(1634,132506654711860),(1635,3837386676580475330592),(1638,13429792697192867651637),(1639,35738289143833),(1641,572025879736934462),(1643,4649011904371877355596),(1644,139650258878516),(1645,8265010607926125445172),(1646,1085491218744549509),(1649,571992890830938160),(1653,563017031214440493),(1654,571992890495352854),(1655,1148550411634614491),(1656,999919528296767623),(1657,4169459613797343305769),(1659,15435898921),(1660,53330676531260),(1664,68726725124156),(1668,563017030140936269),(1671,34155733477830425617817632),(1672,752158319288533062),(1675,14161313844),(1677,2576175538829759720132764454305838),(1678,1035927981531652233),(1680,88859811125186252303917062),(1681,423386197419933718),(1682,255035295166724126634533765124),(1684,77077323026178108227592345),(1685,38386715538020300621275180),(1687,106115557081140),(1689,37783433377475084505653318),(1691,4686036001855554265096),(1693,131956831232073),(1694,1787976884513071108),(1695,14905478154053029838880),(1696,14295203927),(1697,38388006891177951707627582),(1698,563017029805056045),(1701,1080982119209836585),(1702,8302034750497363517593),(1705,563000534513369133),(1707,436884902009765913),(1708,8892402629995449065648),(1710,2576175541549842782730036271595564),(1712,572025873830690824),(1713,314470321470447071964445335577),(1714,4686036006805437251688),(1715,1148549861811642583),(1716,14430150857),(1720,140204578554060),(1721,140200484135007),(1724,1013416031782568089),(1726,572025879535558743),(1727,68725986951200),(1728,139104327958615),(1729,140203907670182),(1733,120960574963913),(1734,255033179546553311831286497284),(1736,423386197419933721),(1737,1139543211641413806),(1740,97926828689898649003040838),(1741,1013430876934627488),(1742,123709488275657),(1743,29319956398883713002291204),(1747,139103322169557),(1749,123155503644725),(1751,968379485283098676),(1753,65289669010055928600780935),(1754,47833453633555),(1755,463918595274121235),(1757,468430989786751023),(1758,4058752127208774099017),(1760,9408924975957911527607),(1761,9408924968811555397777),(1764,4649011904371877331020),(1767,47832447107091),(1768,563017029335531597),(1773,1013427027099984008),(1774,3837138962656105013255),(1777,9664471073),(1778,11006279731),(1780,508963937866604583),(1781,2535528999559530187260511503294468),(1782,999917878961823879),(1784,4169324478868675223593),(1786,314470926228392185669124931588),(1787,38386900045993434027507756),(1788,123709689569425),(1790,1135030266232520913),(1794,7896165820435117293640),(1800,4169459613798484222000),(1802,1819489987276906528),(1803,3837359664329499680836),(1804,68725987065921),(1807,4058752127205888040982),(1810,999917878961954963),(1811,139104395854000),(1818,999917329071923353),(1819,4686022496006420889679),(1821,1783478785128718412),(1826,1148555358832697527),(1832,963883583378350217),(1834,130857387704455),(1838,463904850171043881),(1841,37783101318059662709833774),(1842,463901001410486280),(1845,8522967767039405907993),(1850,8522967772538641825847),(1851,391851654649405465),(1853,38387232159450402621153321),(1854,1842007985816510510),(1856,436884902143983641),(1857,38387232159441056772317225),(1863,463904850170945558),(1865,1035941177416278183),(1866,69827377856572),(1867,4686036006804967137335),(1869,4058752127208505663561),(1872,17531453733450004876681220),(1873,68723436593188),(1875,2576143337577404545406726624821264),(1876,572024229798355023),(1877,3099395315889243996164),(1879,3837283095438514528281),(1880,3837206520499544596488),(1882,508942496182009897),(1883,860249655597301801),(1884,68726725271643),(1886,68726724976693),(1891,508967238012370989),(1892,68725987065881),(1894,391843405828792327),(1895,30829748429675369062522886),(1897,1819524072808636460),(1908,468430991934283783),(1914,468412297619251205),(1915,4362584112),(1916,436899746289295377),(1919,77077211823232327721869353),(1921,572025877991931983),(1926,28715419661567706930397188),(1934,572024230267854903),(1935,4686022496006420889647),(1936,6241656894),(1939,88255421988844984502124548),(1960,57177826205701),(1962,123705863905296),(1963,140203907670214),(1966,139104396042404),(1969,1245269),(1978,1639378441399410732),(1981,37782363340203724858834988),(1983,69823350923296),(1984,243207575561093124),(1986,563000536124137532),(1989,139103322218702),(1994,139104395952292),(1995,140203907670055),(2000,140204712902849),(2003,140204712779969),(2004,139101174472756),(2006,4169450606598088564777),(2008,807160482324201356930176049158),(2009,15502729255),(2036,14905541230836763295776),(2040,391835709717291015),(2043,4169459609948582846505),(2058,572010483352567863),(2059,463901001746030614),(2061,8855473044871222468647),(2066,126454038577237),(2071,1040455768535539844),(2075,436884902144081945),(2079,4169324488765286457369),(2083,69825095983126),(2089,1245237),(2093,864791188107345973),(2101,40133852315665),(2105,631406847849362325410199158806),(2106,8302025742199268319385),(2114,140195182403647),(2116,1035911484024823841),(2118,53331481927712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612076 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d5c45284411ae1 0x6463fa8b8d17b6 0x151435d866b0709 0x3d5c1d184bf0a7e) (w 0x64404d880d0a32 0x1ef20c8c48d14f6 0x64404dc0ad0136 0x1f0c1a385d307f6)) (q (w 0x5dc011862b028e 0x2a46e8899c828f 0x2c7cb894c8323 0x74e011805501c6) (w 0x183c0c485e704e5 0x1a5c15d41d58046 0xdfc6c1819718da 0x1f0c53d81250a32))) (q (q (w 0x1f1402a81d303aa 0x2c01180e30566 0x5bc03e87628017 0x3034712864d001a) (w 0x156c26c858b011a 0x18ac1b58a890ffe 0x8c1a385d30b92 0x370203ec00b004a)) (q (w 0x33bc056881908e2 0x174c03e860f0912 0x5740528023068e 0x15203ec00b004a) (w 0x29403e82b3015a 0xd1c012800b02ba 0x2cb4446400b8046 0x3942674025962a)))) (q (q (q (w 0xbcc67c40558046 0x1f2a03ec8030fd2 0xca403e88f11706 0x39401187c500aa) (w 0x28342268c1a80ab 0xf2c1b08a810af6 0x1b34388874d0ece 0x1f628c8b6f0e1e)) (q (w 0x18ac12582550f8a 0x2c1a3825f0046 0x146431c405580aa 0x1f0c3e280550aa2) (w 0x1f44224055800a 0x9543cb847d1c4e 0x5dc41d825f0496 0xd1c02a85c91512))) (q (q (w 0x2c12480230c56 0xd7c01287ca80ab 0x2c0118e5d0652 0x1fa2012c7c7068e) (w 0x8c01287cb0832 0x34402a87c5183e 0x8ac33f8b4c804b 0x2db407382fd01a6)) (q (w 0x92c03e408d8a32 0x1f628c8b6d04be 0xd1c011862b0016 0x19641488190814b) (w 0x2d3c34e40d18ca6 0x36ec06882bb169a 0x1f1c28c8b6d0342 0x8c31586a3014a))))) (q (q (q (q (w 0x943e283470016 0x2a415d402580aa 0x49402880191832 0x10ac01240518f86) (w 0x200c07281ba804b 0x940118b910442 0x29634d87ca80ab 0x940118055134a)) (q (w 0xd1c056864a80ab 0x1541598023004a 0x2a605684c080ab 0x34634084fd0805) (w 0x157c2b989250805 0x17a46ac40d38a7e 0x1a044b380d10806 0x34c3dd8a5b0d76))) (q (q (w 0x943078519035a 0x26c011800b0492 0x2c02a807d0f86 0x94002862b068e) (w 0x26ac35d409b8046 0x2b40c480d30bae 0x943078249035a 0x2343e182b30a32)) (q (w 0x2c02a809b0d46 0x14011862b068e 0x2943fd40558f8a 0x2a2046c023014e) (w 0x23415980a10b46 0x174c012802314f6 0xd3a046c34700aa 0x51c04680250bbe)))) (q (q (q (w 0x8ac5a7409b80aa 0x75402840a1929a 0x2db403e820d0142 0x23428c809b0566) (w 0x94011862b0d46 0x2c02a81d10ba6 0x8a012c7c5068e 0x1f0c3e580250942)) (q (w 0x2dd2028c02502ba 0x3d8a02ac78b1b86 0x97c07280550e86 0xd1c01280230016) (w 0x136c0e7879680ab 0x156c1a380231b86 0xe9c7bd8c2a811b 0x3bfc194832b06b6))) (q (q (w 0x92c3d781a1073a 0x1f1a04dc55b04aa 0x234028809b022a 0x2c1a3825f00aa) (w 0x21c3d3409b804a 0x23404d80d90f5e 0x9402a800b04be 0x940118489068e)) (q (w 0x1e5c6e1902480ab 0x8c02a85c90912 0x2c1a3825f004a 0x1ef202ac0250d22) (w 0x3942ad87bb0c62 0x9402a815d0f86 0xca403a40878046 0x1543e18051073a)))))) (q (q (q (q (q (w 0x1f1c1a3802502ba 0x29945ea4051810e 0x8c24487c280eb 0x203a043c02502ba) (w 0x1442e48a8900ea 0x1543e1855b010e 0x2c124802502ba 0x2e3e08023068e)) (q (w 0x9630780ad0d79 0x12644aa8cc100dd 0x3a44eb405189ae 0x1f3c265805100ab) (w 0x2c26b8499196e 0x154265406f8cf6 0x15600584991346 0x14fc3e4815b12f1))) (q (q (w 0x1f1400584d700aa 0x1d63dd87bd0f7e 0x330422189ff1121 0x25ac3e7840312aa) (w 0x1d444288d9083a 0x2c26b84990d0e 0x343a03ac00b09c6 0xbcc35085d70956)) (q (w 0x142427686f706ca 0x19ec34489790af6 0x2c5c690408788b6 0x52438586cf0dfe) (w 0xcbc35f85f91d8e 0x1c3a046c3290656 0x14ec3678253156e 0x23459590371d02)))) (q (q (q (w 0x21c2ba805700ba 0x19ec005849908b6 0x25fc5e7408782c2 0x1c5a04dc3a307ba) (w 0x1d43ce40a180c6 0x52406586ce80eb 0xca435e85f9054e 0x25e429f828b08e6)) (q (w 0xe9c6cc40a582c2 0x104c0a48a150e62 0x1af42fc86351d8e 0x14fc27686a30652) (w 0x1b3c1298d3e814f 0x15c0b08b2b1d02 0x1cc46cc405d80ba 0x33ac50a8149085e))) (q (q (w 0x1aec422866b121e 0x21c02e8329014e 0x13b429f85750f76 0x1a8c585845b12f2) (w 0x2c24c84b7094a 0x17603a8161191e 0x1f2203acdbb13a5 0x1ef43e287bf00ba)) (q (w 0x21e26a8b3480bb 0x2354006807707dd 0x2ff425689d91bfa 0x100c1c684d50932) (w 0x1de59e80871ace 0x1e7202ec00b00ba 0x29e00580879c6a 0x1e9a054c4d70351))))) (q (q (q (q (w 0x172068c7b10dd2 0xf7c09640d3814e 0x41c0548daf077e 0x2a600587e509ae) (w 0x174069853f01a2 0x2a602e80a90f5a 0x2a402e80d710d5 0x32c1d3853081a3)) (q (w 0x1f1c3e5890f142a 0x257c22d84ed0aea 0x126425286a312f2 0x1efc0b084b70016) (w 0xa5c4df8c7881a7 0x17406887c901a6 0x279202ec0a9191e 0x1743e481610a7e))) (q (q (w 0x1dc3de87c50152 0xcac3dd405d8016 0x1efc115890f1196 0x25a452683650c7e) (w 0x1a1c5d84077860a 0x2a626b888511b2 0xc2c70c85210ba9 0x32ec054879c81a3)) (q (w 0x2d0a069c00b00ba 0x32c05040e3873e 0x2a050c44d0aea 0x39e02e87cb1976) (w 0x456749804709a1 0x39c092c16101a1 0x32069c7c501a6 0x1e843d18a6b11d2)))) (q (q (q (w 0x2142073c4d30932 0x220419486bf0cd6 0x134c24c830501ce 0x6ac221887d01d2) (w 0x110c49b87cb0016 0x2c043800b0356 0xca407186be825b 0x29ac00687f51102)) (q (w 0x1e8409687a50fca 0x14b4221887d01d2 0x2c0d584d30932 0x1ec417981a681c7) (w 0xe7c0068a6b055e 0x12bc2848a2b11d6 0x4b624c84d30f42 0x341f18a6b0f4d))) (q (q (w 0x28ac1bf839f025a 0x2c24c84d30f42 0x4b63e58c8f0f8e 0x51e52582971155) (w 0x4b20b7c3510019 0x110c1d1893701c6 0x174269852d0356 0xf42071c00b0932)) (q (w 0x25626b8955012a 0x2192096cc070f66 0x12643d1880309ae 0x26bc54d8a2682ef) (w 0x1ecc26b89550746 0x3e9c41f88491042 0x323c071800b025a 0x2c04a879c825b))))))) (q (q (q (q (q (q (w 0x135c5d9409581c6 0x1e74200800b0932 0x2560968689012a 0x134c16d80550f45) (w 0x21c071800b012a 0x217c5de40958016 0x190a096c27704da 0xfe1e88e93007e)) (q (w 0x134408a803b0c85 0x121c2244115807e 0x190c124827f1c22 0x134402380410076) (w 0x323c00584990792 0x38c04a86a68077 0x1c0a04ac0d70083 0x200c4228867034a))) (q (q (w 0x19bc4c540e39026 0xa6c47585310552 0x15c071810d016a 0x12941f183e508aa) (w 0x28ac1bf80e90226 0x126426984af0a12 0x1f243df8c8f028e 0xe8c2218937012a)) (q (w 0x134c29687a10356 0x2c24c805d10fa 0x1b9c401405d8082 0x45c1f340e386b2) (w 0x126407484d10746 0x21820a3c45b0016 0x1264096803f022a 0x217c35f403f8016)))) (q (q (q (w 0xac45fa84430636 0x34086818709a2 0x12644b5803f0076 0x25409c80410226) (w 0x4e43e2800b00ba 0x1f24005805d012a 0x1efc02e8095035e 0x7b201dc00b1ad2)) (q (w 0x27bc257403f8316 0x10624c84d71972 0x5844e5808d08e5 0x1eec3de801108b6) (w 0x2d843df867b0b46 0x1e7401d87c90016 0x1f1401d800b0082 0x135c1c189b480bb))) (q (q (w 0x256005803b011b 0x82a068c15b01a1 0x94c02b81f50196 0x5846ab8a4d0aea) (w 0x1fd422d8965060a 0x1a8c40087f71006 0x2c5b0879d0932 0x43602e80950076)) (q (w 0x440b089cb0149 0x25340198236814b 0x2943de41159656 0xcac05088ca825b) (w 0x8ac100863f121e 0x5843c88965060a 0x4b440888490fc2 0x94209cc00b0932))))) (q (q (q (q (w 0x1e444b2816101b6 0x43409c8821100e 0xec0058b610f3a 0x1763e2805d012a) (w 0x6142cd821903c9 0x3464482a103fa 0x16e41e6861d0d66 0x2534074819709a2)) (q (w 0x2c1c184991102 0x258c086c3290b26 0x174287859306da 0x176005803b16c2) (w 0x253401981ff1d9d 0x8d435f832910be 0x4e675e86350bf2 0x108c0c5c9151725))) (q (q (w 0x1974340840318a2 0xca40cb85be8323 0x1344074888112ea 0x2c24c861b078e) (w 0x2c4b687ca834f 0x99a0d7c03b0353 0x159438a80ef1776 0x18ec115820305b2)) (q (w 0x4e435f85db0bf2 0x116c14583590d46 0x2c0c881150652 0x6bc01d85a3034e) (w 0xec0058b610f7e 0x1743dd879d0f92 0x26d202ec7c5012a 0x35c162409589ae)))) (q (q (q (w 0x2d8402e8383012a 0x3202ec00b0076 0xe641c184030012 0x17426987a1131a) (w 0x2c01d8499096e 0xb341e688ec80bb 0x4560db8a4b09a2 0x21e005808700b9)) (q (w 0x1f2c01d80f900b9 0x4561c1811481f3 0xec24c89650652 0x1ef402e800b010e) (w 0x452043c0f90f8a 0xec24c80870696 0x292a043c00b00ba 0xec043887d0706))) (q (q (w 0x1e7202ec00b00ba 0x6e41a140418082 0x322414d800d010f 0xdb42ce89150d02) (w 0x1741c188eb0b26 0xee00584990076 0xec01c80d30f79 0x135c829405d8016)) (q (w 0xe400587bb00aa 0x16e202ac00b0076 0x25d419481971792 0x135c26580e9057a) (w 0x34e145800b0932 0x1dc526832f0141 0x584182896506d2 0x34c3ce87bd0f7e)))))) (q (q (q (q (q (w 0x18ac24c87cb0f76 0xec151860f1976 0x1543e2800b16c2 0x28606887a480ef) (w 0x174140853517a9 0x1ef202ec0770076 0xa8c3e5807781a2 0x2c01d805d1976)) (q (w 0x35c377405d8f8a 0x17a40c2859b11f6 0x34e01d8bd50016 0x2f5418d8a8718c9) (w 0x1bbc475812503be 0x246402a80390152 0x17418b803b1976 0xe400540558016))) (q (q (w 0x3e665d87ca80bb 0x2a08ac00b0076 0x1a8c0be408d811a 0x2702092c03b0c56) (w 0x25a4100896501b6 0x11b405081250f22 0x45401d82a3011a 0x140c35d408d80aa)) (q (w 0x164c0d6810d0366 0xa8c04687f51b06 0x1f1400580550076 0x33140d982c6811b) (w 0x234050cd830b26 0x2c01d849900aa 0xdfc5cf879c80ab 0x23677c85091726)))) (q (q (q (w 0x9a4046817d0f4d 0x2c35182d90e2a 0xc141b483650456 0xec315846d149a) (w 0x4540058e350566 0xc4448b408d80aa 0x3af2086c7a51c8a 0x432092c1f1133e)) (q (w 0x38d408a808d01ae 0x2363e2800b00aa 0x35fa086c5e90e09 0x310c4318dab0896) (w 0xe5404183f708fa 0x13546608e25001a 0xec65d8499011a 0x20e02a800b1c6a))) (q (q (w 0x34c377817d03bd 0x1a8c48c831700ba 0x38d401d8cbb0c56 0x20c02a82b30016) (w 0x17602a803b0a72 0xd5415681871495 0x15402e8631052e 0x190437640558076)) (q (w 0x14b430a86b70d06 0x12242698d9d0932 0xee005803b00aa 0x416c4008eb70fe9) (w 0x1f2c33d806f00a2 0x2112028c03b0016 0x1447d38177202e 0xec26580e90226))))) (q (q (q (q (w 0x135c660895507a2 0x2a028c00b0932 0x138c02886890152 0x2fdc18640518016) (w 0x3fdc4074055a02e 0x17e402a8843103a 0x126433d8b370d7e 0x14401d8a890016)) (q (w 0x2084052881280bb 0x1be3d988031092 0x210c4078a5f0f5d 0x2cdc02e80550652) (w 0x2c24c806f0cf6 0x17601d8a8900a2 0x1ff441d867b00a9 0x3e9c6034055907e))) (q (q (w 0x405c5fb896e8107 0x200c42288491042 0x15402e80830f66 0x2a24028800b0932) (w 0x7743d240558076 0x19143fa405d8f62 0x29440740839002 0x20c2f98843103a)) (q (w 0x20e01d8a8900ba 0x20c3fe85f31075 0x15401d8a8900a2 0x32c28486d08107) (w 0x25f42e280db0232 0x1ffc306845b04b2 0x126440087f70f46 0x185c0d082a4811b)))) (q (q (q (w 0x2963d887af0f4e 0x2a2480b81470f7d 0x14245a940a98076 0x3a44408b4d0232) (w 0xe8c4be8df109a2 0x2a440e896f08b6 0xd6400584990d46 0x2a601d8a8901be)) (q (w 0x30843b48ccd16a5 0x76c0758b171b76 0x207c0d0901700ce 0x29406d80a91086) (w 0x12dc046828b01be 0x1f1401d8a890016 0x15602880550106 0x352c59b866705c9))) (q (q (w 0x15426a8cc1038a 0xec005849900a2 0x135c57289b480a3 0x25f202ac0510016) (w 0x38c22d87f502c2 0x126440087f70f46 0x23602a879c8107 0x116c046811912f9)) (q (w 0x2bcc0d389ef0932 0x14401d800b16c2 0x154041806f0f7e 0xec0058b6115e6) (w 0x1f2402881a900a2 0x1914403406f8f8a 0x1eec037805d025a 0x2c5b08af300aa)))))))) (q (q (q (q (q (q (q (w 0x1b3a02ec0510076 0x1d44067870f0752 0xc44290826b16aa 0x1cac640838a811b) (w 0x2d340cf86c30ce2 0x3a444089750196 0x25bc81f83a309a2 0x446f8879d00ce)) (q (w 0x126425286a308b6 0x2c5b08af301be 0x1743df83590076 0x2d8402a87bb00de) (w 0x1f143e480510016 0x116c4e2897c80a3 0x17606b80a680ab 0x2b94006405180a2))) (q (q (w 0x126447a406f8202 0x17cc3e340a58016 0xec2e9803b0f76 0x1443df803b004a) (w 0x17400580510072 0x20040188842804b 0x22141d1837f135e 0x174c00584d712aa)) (q (w 0x1f2c33d879d0076 0xbec22d901a8063 0x2c24c8b4712fa 0x20c0aa803b0ba6) (w 0x9400580310226 0x1f2a018c03b0ba6 0x281a020c00b0082 0x14601d81611746)))) (q (q (q (w 0x204422d815512f9 0x104089808300a2 0x174c00584990062 0x1efc00580f90076) (w 0xc844788c608063 0x25f408d809b01d2 0x210c44181570b1e 0x6ec02a88491022)) (q (w 0x38d424c879d00ce 0xec2e982970016 0x7d2020c00b01f2 0x3a0439382d11136) (w 0x163c40e8b2104c2 0x220c0dd8157103e 0x208440387a715f2 0xc41598e350082))) (q (q (w 0xec00584990d46 0x3e843e54031804a 0xc60058d690062 0x3ac4f980d51d55) (w 0x2d1c3a58ba30136 0x2c24c84a512fa 0xc2020c03b00ce 0x14601286a700ee)) (q (w 0x1443dd81550081 0x5ba020c03b0ba6 0x1043df40518202 0x1dc51081948083) (w 0xc46b48041052e 0x963e280250016 0x3f2018c9cb167d 0x39c012404192e2))))) (q (q (q (q (w 0x30c425740558016 0x126405287af131a 0x199c005802509a6 0x2c01284d300aa) (w 0x223a02ac03b0ba6 0xec02a89f306fe 0x2c01281ab0746 0x1ebc3c0830c80ab)) (q (w 0x27cc4c680e7014a 0x100c1d18a2b06fe 0x6ac257852b196e 0x174c02a849909a6) (w 0x176005803b004a 0x17400f8eff0f5d 0xdfc4c689f301ce 0x32dc515852b0806))) (q (q (w 0xec2e98055095e 0x6ac1d184d30932 0x2a2202ac00b004a 0x367401d8af30912) (w 0x207202ec00b004a 0x12bc618898d11de 0x367401d80550fee 0x21f407484d30932)) (q (w 0x2c01281ab0746 0x12c202ac0a700ba 0x126402a89f306fe 0x6ac1d184d30076) (w 0x36743df80250016 0x4ba012c00b004a 0x53c6f1803b810a 0x135c65b405589ae)))) (q (q (q (w 0x100c005805d8932 0x1e7401285610abe 0x15dc284818a8107 0x14fc005808302aa) (w 0x1f14012855f0ac2 0x1f34012c0250ab6 0x11d45c288748107 0x6c31d409b836e)) (q (w 0x1d6200dc3290d52 0x762052ccf309f2 0x2d7202cc0590346 0x5e44cf87310716) (w 0x3af46668ea30ed6 0x143428e866d03e2 0x2a61168998814f 0x23f409a88770805))) (q (q (w 0x203428c88128197 0x20a206bc80901a7 0x1ea206dc8450a32 0x156449440e391e6) (w 0x149c3e040e78aaa 0x3e629387a881d7 0x4bc094807f1211 0x14cc07380ca8203)) (q (w 0x21d409540cb89a6 0x33c0708b24822b 0x9040f141198516 0x6742ca81da825b) (w 0x15645c480e6826b 0x340828cb281cf 0x51e0738e348273 0xed20b7c3032029)))))) (q (q (q (q (q (w 0x34740f640ef81de 0x16a44ed417783ca 0x31aa0bcc54b10b2 0xa14228417d8bae) (w 0x62e2e58a58830f 0x6dc164829f0d5d 0x65669e88e08323 0x2454256866318a1)) (q (w 0x41d46948d9b0836 0x21d20cfc27702d6 0x24bc25740ff81fe 0x26cc3be847e8347) (w 0x17da0d3c16909c2 0x6a60f6859b04ee 0x204440786db100d 0x6be12687a28357))) (q (q (w 0x261a0e2c4e30f65 0xa2c2be80cf01c2 0x5a401d41cf8606 0x5a60e288208077) (w 0x151c1118d631a45 0x328430a8dc0838b 0x5f60be8e9483a3 0x74e30085490d55)) (q (w 0x75661a853f0ae9 0x116c2e9898512f1 0x93c758870883bb 0xee418e873e83df) (w 0x80e17f884483e3 0x3722104c5450ee1 0x113c5cc420b8926 0x41cc434420d874a)))) (q (q (q (w 0x37c4046420f8756 0x4622d82590022 0x24fa046c50d114d 0x8861f38015802a) (w 0x1ef2111c4470f79 0x231c416422589de 0x8b61d781cc8457 0x24fc3a28afd07c9)) (q (w 0x45c2c681cc8467 0x8d627787b2822f 0x32040f78df708c5 0x7be33682ef042a) (w 0x3e04261820b0989 0x8bc0ed83d307ba 0x2940fa844f08aa 0x9847a8875917b2))) (q (q (w 0x22a405b8000814b 0x17ec6698d651466 0xeac0de84390eee 0x57c22e81d483b7) (w 0x75604187c282bf 0x82e3fd80251009 0x85642380251065 0x1b4a11bccab05cd)) (q (w 0x3ecc4f9423d836e 0x31b40ba837f03b2 0x19c2e985e51eba 0x2054012880a8483) (w 0x18e031815e848b 0x57e41880251081 0x1cc436787d10459 0x8b62e3870f0e16))))) (q (q (q (q (w 0x732125c4ff1005 0x1be4361873100ae 0x125c32d424d8de2 0x2f945d4871a84a3) (w 0x56c12fd08d165e 0x31442978d9284cf 0x6b42c985e5128a 0x122c67142698862)) (q (w 0x171c05c42738602 0x36f421a884e8173 0x1f5c3278651051a 0x3d46a981e102f6) (w 0xeac1458ee9116e 0x3c8207ac30f0b8e 0x1ddc48f871b1da6 0x171c1d583b10976))) (q (q (w 0x3e141f1417b860a 0x251a13ec4530a3a 0x782142c66d18ee 0xeac14580f5118a) (w 0x174c0538b5281eb 0x1f9c3f983e2814f 0x1454636899f06fe 0xb8c48f85d70826)) (q (w 0x2b20f0c62b0622 0x2b4c235890103a2 0x2c0c053870e83a3 0x232a053c5d3000a) (w 0x11940928065026a 0x1c6c05385d30976 0x143bb83b10976 0x324a053c3ab0ba6)))) (q (q (q (w 0x144ce8d99113e 0x49638887330756 0x174c092831104f9 0x35cc0c541258756) (w 0x194232418b955a 0x12ec0538437050a 0x174c00287770762 0x31c445b40a78756)) (q (w 0x8ae1158826850b 0x212a146cd9d0f7d 0x20aa14fc835004a 0x22ba150c81f1b3a) (w 0x740c142a38016 0x762e48607033a 0x15bc358864f0b5d 0x208a0c1c3311e3a))) (q (q (w 0x20ba153c819004a 0x147431042bd8016 0x151420a8578858b 0xb2627487c8858f) (w 0x1f32166c5ad1a89 0x31d478142d18016 0x12342d242d98a9a 0xb9653d88ac85b7)) (q (w 0x136419980c7037d 0x405c5d68a5c818f 0x33741e741bf8cee 0x20d40c8890d0206) (w 0x23dc02684430f8a 0xdf2026d053106e 0x414c1408d790f06 0xb9e24f8c9c8207))))))) (q (q (q (q (q (q (w 0x2da40068a770945 0xe0c1bd849903fa 0x164c4a281ad09b6 0x35e4550837c85d7) (w 0xb7c3de42ef8502 0x414c012894505de 0x2542aa80e685fb 0x39441640958706)) (q (w 0x8de82982eb046e 0x2aec2dc85f910a5 0x9cc4ad8033032e 0x25c40882738662) (w 0x8dc14f88011092 0x8de012859320a6 0x1eea175c16b0b0d 0xbfe829809b05be))) (q (q (w 0xcc82981130231 0x7ec1be40338662 0x26c012828105de 0x2e1408a409ba0a6) (w 0x414c26d81b7020e 0x11ac2ae82e6822b 0x7ee17f87c88233 0x164c40882fd0fe9)) (q (w 0xb9c04d87c885cf 0x5c411b868903f6 0x1f343e19053009a 0x1363e180250f8e) (w 0x17dc0ff80030215 0x22dc0ba801718d6 0x1384344830514ee 0x1eea001c28b20a6)))) (q (q (q (w 0x164c0128273022a 0x42e11d87c08137 0x18ac3e1809b0f79 0x25c3e5404d809a) (w 0x1f0c04a810b009a 0x1f0c04187c720a6 0x24340c8404d8f8a 0x4cc3de4095a0a6)) (q (w 0x42e3dd809ba0a6 0x45682982290f99 0x1f2a04ac3830129 0x1ac04a87bb05be) (w 0x27740f54095809a 0x23dc52a84431ca2 0x6462c981b7106e 0x1ac1bd81030f79))) (q (q (w 0x25604a804d0f8a 0x138c04a81410f91 0x1dea04ad053009a 0x5063e681198232) (w 0x1eec024c0490321 0x138c3e280950282 0x646829804d096e 0x2540c881410005)) (q (w 0x13403587cb0f8a 0x46408188148007 0x4a4829410386f6 0x6de0dc8c3a8283) (w 0x16ea0dcc8a320a5 0x3a40db8975032e 0x13842c988150282 0x17d20dbd05309c6))))) (q (q (q (q (w 0x1e6a0f5c55d0d5a 0x208c285884b14de 0x12bc295840303d6 0x21d4042837f093a) (w 0x29dc6ed8941009e 0x40c0c881b9036e 0x138c27080950006 0x414c3e284b700d6)) (q (w 0x5743e08593009a 0xe3e3804d0f8a 0x2da400680090181 0x1f0c26b849912ba) (w 0x13682983830b26 0x12dc3dd81150091 0x8f43dd4049809a 0x1342d180030092))) (q (q (w 0x1f2a024d05309c6 0xc024804d960a 0x75404ac06b0b46 0x40e26b8a128183) (w 0x1242d1816f0005 0xa024c7bd0182 0x30433685a31226 0x45604a87c28183)) (q (w 0x12404a82690f85 0x30a024c0c10f96 0x2563df84af0a12 0x45426b849900aa) (w 0x414c2d180030092 0x1261b7905309c6 0x22dc1b482010509 0x38ec1fe86f51cfa)))) (q (q (q (w 0xa2c60e857108a6 0x15b2060c5410a8a 0x1a41f18ef9081a 0xeac82981130182) (w 0x116c2298aa88183 0xce42498069082a 0x3074060884f1d36 0x2a9410188131042)) (q (w 0x1248298113160a 0x306035828b094a 0x34946f582b51e41 0x30742e380f51dd2) (w 0x1e4400b83050516 0x1f2c00187bd0f7e 0x132060c0c100d6 0x67c411404d80d6))) (q (q (w 0x36346a980f50a12 0x22dc16780b5002e 0x9dc179832710ea 0xca46bc83771bb6) (w 0x3a4035828b1102 0x414c0b584e10282 0x323c1708536802f 0x83a05ac04920a6)) (q (w 0x213441088810652 0x50407480b5002e 0xc3e2816b09c2 0x414c03580c1009a) (w 0x414c27187c30566 0x4bc07f8140802f 0x14c1f2404da0a6 0x1d7c067837f1386)))))) (q (q (q (q (q (w 0x2d602487c680a7 0x1e240fa82d700a5 0x53c5268365198e 0xeac3dd803b009a) (w 0x1efc82984e1060a 0xb2c3ed810c80a7 0x32846188a05121a 0x11ac0d140c189c2)) (q (w 0x61413c85a10b02 0x14dc02680c111e2 0x13840298c8f197e 0x1ef405a80770f8a) (w 0x1f2c00b804920a6 0x14e82984e300d6 0x1e5a00bc0170f75 0x24ea03bc81d135a))) (q (q (w 0x233c43a82810436 0x414c024834b0e02 0x3a410787be8183 0x24b409d80770182) (w 0xa0482980490696 0x4cc3e2806b0f9a 0x1de8298053002e 0x19542fc8d1117ad)) (q (w 0x21a45558a330a7e 0xd2c07487bf0756 0xe7c01440c1816a 0x3406082cb0fb6) (w 0x5cc467834b10ea 0x17641354029a0a6 0x116c10e89af0442 0x208c42583ab011a)))) (q (q (q (w 0x12403b8029108e 0x5c09987c5094a 0x32014d05300a6 0x5cc4678875007e) (w 0xa464785370502 0x414c0298049002e 0x414c271806b0f96 0xa661480178f86)) (q (w 0x201c01fc0f50171 0xc3f680538fea 0x5ec3f889c880ef 0xc1403b87f71d2a) (w 0x5c014800300a6 0x1c62014c06b0f96 0x12ec3ad86fd0eee 0x1fdc53383ab0c0a))) (q (q (w 0x151c58287ff197e 0xfc3df40538092 0x14c00187c50216 0x1f2c0148359002e) (w 0xa682984e300d6 0x5ea01fcc630f7d 0xda43df878904b6 0xc440a7803b0136)) (q (w 0x1f1482984e1009a 0xa400b80b5007e 0x1ac3e5905309c6 0xa60ac825e802f) (w 0x20ba00bc0170f85 0x3143e5403b840a 0xba405c8816807f 0xc3e288e302ba))))) (q (q (q (q (w 0xac01d803f00a6 0x1f32001c049002e 0xae02480170056 0xd143e2403b9852) (w 0xee00b803b007f 0x66c25481c712b1 0x1ffc4148a9101b6 0xc1ea80170092)) (q (w 0x2692001c6890056 0xc58287f905b6 0xfc01580170a8e 0xe00b8391002e) (w 0x1b5a026c7eb1051 0x14e2a3880905b6 0x14c18283d70f81 0xacc00b8049009a))) (q (q (w 0xfc015866d0006 0x171c4f4403f802e 0x5c01f8390809b 0x9c40268136807f) (w 0x80c53d822b0a8e 0xfc1ac803b0f96 0x12400b80030056 0x5e04180038f86)) (q (w 0x1eea015c4e31045 0xcc3de403b8fda 0x1eec00184b7002e 0xce25b8032802f) (w 0x2ca01fc0ed06dd 0x117459c8789010a 0xa042bd831f0896 0x28ac02a80950a12)))) (q (q (q (w 0x12643e587bf095e 0x9401f836f09ae 0x30a482980170006 0x1f12029c0030106) (w 0x404001405589b6 0x414c02a9053112a 0x5e00b80530006 0x41c26e808b0255)) (q (w 0x14e0019053002e 0x1f9409181b50d5d 0x1241b784d70282 0xc8298017020e) (w 0x135c1b7400380a6 0x1eea024d053002f 0x12dc0ea87bd0066 0x126401284208067))) (q (q (w 0x38d408384991966 0x1241b7803320a6 0xee01d87ca8067 0x1f040838a45028d) (w 0xcc26d803b01ca 0x1844001403ba0a6 0xec6d3836e8093 0x1ef425b81d50066)) (q (w 0xee04081208067 0x14e2fd81bf0005 0x303c11c8445171d 0xf0426e8007020a) (w 0x13dc46f800c800f 0x1e26e80070076 0x405c074843f0505 0x414c04b80250006))))))))) (q (q (q (q (q (q (q (q (w 0x1f1c01f803310f2 0x414c3e5836f09ae 0x30a417587c48077 0xdbc01d803320a6) (w 0x1f2201dc4b703aa 0x5c01d87c700a6 0x1eec25b81d520a6 0x32cc2108102802f)) (q (w 0x414a01dc4d70932 0x9401d405180a2 0x12645b4805120a6 0x15ac82984d7002e) (w 0x14652280e68077 0x414c26b81030f8a 0x12645b4806f0076 0xdbc82984d7002e))) (q (q (w 0x38d46598420802f 0xdbc08384d70932 0x5c01290530ad6 0x136c094403b8f8a) (w 0x41c019803b02d6 0x1efa00bd053002e 0xc00b85d3007e 0xce6a087c2802f)) (q (w 0x1fb4405403b802e 0xa01fc1d5002e 0xec01f87bd039e 0x5c3e1403f8f76) (w 0x156131905280a7 0x102c13e84bd0ae5 0x87c3b689750bc2 0x33c0708b53047e)))) (q (q (q (w 0x154290831104d6 0xc14581cb01be 0x44131406f80a6 0x46829800300de) (w 0x8ca037c311015d 0x49c28a85291a6e 0x9bc06780e1123e 0xa2c0e590530622)) (q (w 0x5ac25280550006 0x414c00887c509c2 0x29a42b1407780a6 0x414c270816b0f9a) (w 0x1dc00887c50f92 0x285a03bc03b007e 0x176468040818d92 0x1ccc0e683a50102))) (q (q (w 0x33c0708127047e 0x1294131831104de 0xa2c02981cb02d6 0x1f14270800300ee) (w 0xec829803f0022 0x31ec02940118f76 0x59c3a740118022 0x26cc2ab8402807f)) (q (w 0x2b1c2b1407794d2 0x44c0688168810b 0x256029806b20a6 0x14c035824320a5) (w 0x1e5c20a8098812f 0x229429f857f0ae6 0x1dd41a581870d76 0x244c166802b0cd6))))) (q (q (q (q (w 0x25c290826b1852 0x1400890530f92 0x53204bc09500a6 0x1b642b881310126) (w 0xd2c58689810dd6 0x19bc127872707fa 0x1764015866b0c9e 0x11844db80e1019e)) (q (w 0x1bc3ba8b1316a6 0x14841358c291226 0x25404b803b0622 0x1f1400180050022) (w 0x1b8a049c05320a6 0x384067823f0716 0x311c1fe87450e5e 0x14021815b211a))) (q (q (w 0x24c02987c50006 0x4940ce85b28087 0x31ac40780958756 0x175c5a982cd0126) (w 0x5d4489864f04d6 0xc3e28521084a 0x10c029806b1026 0x93c1e98080812f)) (q (w 0x1bc58985d91bd2 0x33c04b806f88b6 0xc44290826b01c2 0x1f1403580031026) (w 0x10e021809300a6 0x1e5c0c5819d0249 0x443cd8c6b0696 0x24c4d68c290086)))) (q (q (q (w 0x9ac2eb8b53059a 0x1f14290842502ea 0x20602980030076 0x256001809500a5) (w 0x2040c38c6b108d 0x175c61480430022 0x254212817504d6 0xb345a989130c9e)) (q (w 0x1f14049803b0a42 0x1dfc3424081a0a6 0xd2c2cf839f121a 0x1e64425859302ce) (w 0x10c04a80811086 0x24c4d68c290022 0x9ac2eb8b53059a 0x10940ba89130c9e))) (q (q (w 0xec82987c50a42 0x9ac07080cf00de 0x24c01d83110a42 0x10e02980030f8a) (w 0x51444d8b9d1339 0xb8c48f84110a52 0x21ca037c3110006 0x247c20888dd065a)) (q (w 0x9843ac831105c6 0x1bc3e640818006 0x1243c4406f8076 0x414c021806f034e) (w 0x7840ff8a3e8093 0x443de87c7053a 0xc829804300aa 0xc01d8055014e)))))) (q (q (q (q (q (w 0x1d7a037c04900a6 0x213c1f2865906fe 0x414c02184e10756 0x24e188805300aa) (w 0x160a037c06f0f99 0x112c29f875f10fe 0xf941f3809306fe 0x203c3c683ab00ca)) (q (w 0x414c02184e10006 0x196188805300aa 0x414c270816b0109 0x2140e88064810b) (w 0x5c024806f034e 0x10c02a83d50022 0x1f24001803b20a6 0x44c5a980a4802f))) (q (q (w 0x15ac00882b320a6 0x15402980030086 0x51400b803b0102 0xec18880171642) (w 0xfc3cd40498006 0x201fc4e1102a 0x7bc3a081f3051e 0x76c2ec85150e8a)) (q (w 0x19b4171891f05b2 0x15400280110566 0xc01d8311002e 0x1ef2000c04900a6) (w 0x117c000803f0736 0x414c02480550006 0x1f040218011002e 0x98a000c053000a)))) (q (q (q (w 0xc82980118ba6 0x188a000c36f0002 0x4e2001c3310342 0xd4424c84d712d6) (w 0xf1c2f540178002 0x41c66c403b96d2 0x27bc4848cb2807f 0x135c24c88d906a2)) (q (w 0x79c36240438f96 0x3ec37086df04aa 0xb041d78291017a 0x68474186071256) (w 0xcc42e98cb10c0a 0x10e02180328093 0x24540fe800100f1 0x33140d689450ec2))) (q (q (w 0x1dc2029c0010b26 0xcbc3b98db70fc6 0x24842e383ab1cee 0x27c4050405581e6) (w 0x19600085010706 0x249c5a08aaf0cf9 0xcc40a98365060e 0xdc5c08df480df)) (q (w 0x2cac160860105a6 0x189c67190471cee 0x9847a880f30662 0x236c52340378b9e) (w 0x42c9839309be 0x46c00c811680f3 0x6603381650756 0x28440d488d1205d))))) (q (q (q (q (w 0x31ac1c18761083e 0x20600088eb0b26 0xd9a042c4e50145 0x11b4133901500ea) (w 0x18bc3d240758662 0x1eb437787af00ea 0x1ed447580cb00a6 0x1eac6b487a7004a)) (q (w 0x159a03ac00100d6 0x17ec198862701d2 0x11b48468b968127 0x1ec43d682871636) (w 0x943da87a50662 0x1eac6d3806b0f56 0xa4103409580d6 0x13d44298ec70e1e))) (q (q (w 0x252014c45b0bf6 0x1e9c47580750c5e 0x1f2c03587ab1ad2 0x10c14a80010086) (w 0x1a5464440758002 0x1efa04ac29b055e 0x415440979ad2 0xcc423683648133)) (q (w 0x3ea417980cb0f7a 0x23ac66186650132 0x26e03581d50002 0x209204ac0010129) (w 0x164c6358095010e 0x424c88eb1a76 0x1ac03781d4810f 0x7c204ac0750f96)))) (q (q (q (w 0x3540648549127e 0x2240148b2f12f2 0x1294408845b02aa 0x21c475862f00d6) (w 0x8943e240298002 0x10c04d8029010f 0x25403a80970f96 0xa431782448053)) (q (w 0x23ac3e5806b012a 0x444e40298002 0x99c4e98fe880eb 0x260c2bc8b5f04a6) (w 0x153a04ac80108b6 0x1ff204dc45509d6 0x1ac10580951b4e 0xa403a87ba812b))) (q (q (w 0x1e72014c7cb07da 0x19d43e640a18086 0x29e00084e6814b 0x226c4e98ed3206d) (w 0x2840b089cd04ce 0x1e2a057c029012e 0x18645e3864908de 0x18c154818f03fa)) (q (w 0x2f8446486a113de 0x179424c85051f52 0x2bc3de40638002 0x28401280a500c6) (w 0x1f2c04b80290ba6 0x20140538244815f 0x1ac0528063015e 0x174c05080250f96))))))) (q (q (q (q (q (q (w 0x772031c029012e 0x10479340a582aa 0x97c5a386f9016e 0x1ac33a815501aa) (w 0x10600085d300ce 0x257c01a842f1e19 0x3548468b4712f2 0x10414f896f02aa)) (q (w 0x2843e5806b00c6 0xaa201ac029012e 0x1bc4068fa91192 0x42f2896102ea) (w 0x226c7bf822c8083 0x55c08d80b701aa 0x944208067094a 0x18e06582411076))) (q (q (w 0x14147d489a706e9 0x1043fe8063101a 0x904420883b003a 0x25c05080350196) (w 0x43e580250052 0x1f2c0378086803b 0x2c82020c0350142 0x20f405b822d05ee)) (q (w 0x46c4e680d51076 0x55c44d81bb1b4e 0x174c03384a5012a 0x369c40640638002) (w 0x466d406380c6 0x10c020806309de 0xa404b80a1006a 0x57a00ec01d0f96)))) (q (q (q (w 0x1ac01a801d1b4e 0x24c200ec0330f96 0xa60008ab50326 0xce00088eb1f29) (w 0xd6000831917c1 0x100c00684fb19e1 0x2364020c351023a 0x102021c01709ae)) (q (w 0x5c26b88d900ba 0x5e00088eb0f3a 0x17400088eb0085 0x5e00b87c28083) (w 0x5dc0f6816d011d 0xa042c385c303ca 0x1046b488eb00a6 0x319419240438002))) (q (q (w 0x5f40d5405d8002 0xbcc14c805d197a 0x138c54c82b1055a 0x4475801d0d12) (w 0x18c65e87a480c7 0x4aa00bc017003a 0x3403981e3008e 0xa64192839f042e)) (q (w 0x345c156811d0962 0x7434484e10562 0x1e74023c00111d6 0x1a9a00bc0170f8a) (w 0x137c1f840638002 0x1ae00083931322 0x2bb200bc063002d 0x216448f853f17ba))))) (q (q (q (q (w 0x2452037c3310d12 0x2da400680090076 0xd4444284d70932 0x135c46c850900de) (w 0x1ef400b87c3003a 0xee09e801c8013 0x24ac0eb828913d5 0xbe405489990332)) (q (w 0x39ec1c38c5705e6 0x4198866d15ce 0x109c315801100df 0x138453b88f90806) (w 0x398c31e4011803a 0xd9c671845905f2 0x14fc2a5860304c2 0x2bcc42c8ae700de))) (q (q (w 0x100c21384e30022 0x1f142708a7711f2 0x1ef4198801d0076 0x263ce80170012) (w 0x22008c0211265 0x14f42ce400980c6 0x23ac00e868918d6 0x1743e440178002)) (q (w 0xac434482ad0532 0x7400f88eb1532 0x16c49f40218002 0xb0c034827d07ce) (w 0x1f1c22d83ab043a 0x323c1318021011a 0xbcc3e184e3094a 0x5c02080470f8a)))) (q (q (q (w 0x7c156829900ba 0x2a64158801d0d12 0x1d4a010c00111d6 0x9f201dc693065e) (w 0x1dbc3bc87190d96 0x15045b3832f0c16 0x1d5c1d58aad0a8a 0xb1202dc5d30342)) (q (w 0x175c346868b0d96 0x19ac10982270c8e 0x109c21d8be90382 0x360c28080ad0c1e) (w 0x46628ad31eae 0xacc02d87c70f9a 0x740ea84b709c6 0x2fc13e405b8c56))) (q (q (w 0x22a4305876f0e32 0x2ab42a2854116ce 0x174c0d087570756 0x12cc2cb82a880c7) (w 0x175c346868b05e6 0x1cd433582130c8e 0x110421d8be9188a 0x1404056860f0746)) (q (w 0x203c6628ad31eae 0x18ac02d881500c6 0x12dc271801f0566 0x16e000801d03aa) (w 0x1c6c02f81490329 0x18e70b8b0f0e8a 0x2c4c1d285091611 0x18c77a893f0a8a)))))) (q (q (q (q (q (w 0x23412c8fad0bb2 0x12943e4826108b6 0x75413185d300b6 0x16e00e80090042) (w 0x16c031c00108f1 0x3d5403b87cc80b7 0x1a623584e10c3e 0x1a43e681d10f8d)) (q (w 0x29dc20184b709c6 0x203a034c8f909c2 0x20542ae81d10fa6 0x12dc271801f00d2) (w 0x23e42708a770806 0x1a3a034c0010ba6 0x14241858eb50076 0x3d543c48df90b0a))) (q (q (w 0x1f342ae87c908be 0x138453b8403084e 0x1a400e85d311f2 0x75402d87c504c6) (w 0x7c3de80090042 0x1eda004c79d0002 0x255c03640218002 0x3a040b08c5702c6)) (q (w 0x207a01dc66d0662 0x13a402dc8351ad2 0x35940e98d1a80d3 0x3592036c66d1036) (w 0xcdc0368caf0bae 0x334c2fd8a97066a 0x1b600088eb003a 0x207455e8081100d)))) (q (q (q (w 0x743448d691036 0x18ac475806d1c0a 0x147a036c00100d2 0x1b42e08e051ad2) (w 0x4034862b11d6 0xec3de406983aa 0x91a01dc009003a 0x170c0f281770362)) (q (w 0x23ac159803b0502 0x3aa43e4803b8002 0x1f142d1801d0cda 0xec8448b9a80db) (w 0x19b4004811300a6 0x204201dc06d003a 0xec4218abd0102 0x1b4004801d0d12))) (q (q (w 0x20ec029883c8077 0x31aa01dc06d0076 0xec41888330176 0x400e88eb00da) (w 0x322c00e403b83aa 0x2401d80690f8a 0x3cc0e282d48077 0x1d12029c01d0f8a)) (q (w 0x46c20b805706a6 0x1540b0890f188e 0x82202ac0f30fc6 0xf6c43487731152) (w 0x77c40783ab1b6e 0x1f8c40a881100ca 0x14c02a83d501e6 0x379415f4055803a))))) (q (q (q (q (w 0x23ac14081e5032e 0x1f2402bc00101e6 0x2401d82c900aa 0xc5c17a883a80ab) (w 0x20f401c881b00ca 0x2402980551082 0x3b342de40538076 0x22406a811b0192)) (q (w 0xec02ac0f302aa 0xee3e280530012 0x752029c2a11069 0x741858ccf0662) (w 0x1a600487bd00cb 0x1a43e180430f91 0x207a021c03b0566 0x8c2034c4e900d6))) (q (q (w 0x315c1608291075a 0xcc478e8ced13f6 0x1b6079866d01e2 0x1f1a037c5c705e9) (w 0x1bc03bc7cd0232 0x15ac00e806900da 0x190402281fc80db 0xbcc157800d13da)) (q (w 0x39ac2eb83291d2a 0x203c635838306f6 0x4475801d01e2 0x77c09f880e808b) (w 0x1b402288150232 0x1f2403483d500ae 0x10e01d80090086 0xc8a022c06b0f7d)))) (q (q (q (w 0x2cfc38740318062 0xcdc19a8d650bb6 0x17ec02bc7ef0b9a 0x1142e6801d19a6) (w 0x3c7c71b890680d3 0x31ac2eb89591d2a 0x7433680690f8e 0x447580450b9a)) (q (w 0xc2034c1d5008b 0x1ac3df830b02a6 0x2fec5b24031803a 0x9b4096406d8f8e) (w 0x2fd469788d70d72 0x54408d804f0562 0x208c40387b70f1e 0xf2037c00101e6))) (q (q (w 0x17dc41281f90432 0x5c3b0841f055e 0x74344859318d6 0xf6000862b11d6) (w 0x34cc24985fd1b91 0xf6c5558773118a 0x173407983ab10d2 0x203c3db87968103)) (q (w 0xf48358081108e 0x3cc018804500de 0x15ac021806b00d2 0x2400e86890076) (w 0x22018c00111d6 0x234c7d8403b80ca 0x1b2424a8dcf1b6a 0x19c38580f30e72)))))))) (q (q (q (q (q (w 0x22fc20b8ff108ce 0x74079811b0cf2 0xbe01b802e807b 0x58400e84e90f92) (w 0x183c1f44037807a 0x1dc021c0011082 0xf40b080f70162 0xbc3e4803713fa)) (q (w 0x7401d803d02c2 0x942017c0310012 0x18243b7875d0e8e 0x19b469b8ae710b2) (w 0x6840cc8215006f 0x2dc17d82b9056e 0x403385d30236 0x4d41008ea68077))) (q (q (w 0x174c0d089611cca 0x161c41d403d80ce 0x161c0af40459066 0x544022803d0f86) (w 0x129401d814f02aa 0x75201dc2c9003a 0x66415c82b7006e 0x129408d80b705f6)) (q (w 0xb2403385d3003a 0xde000803b0b46 0x5543e185870f89 0xde3e48037029e) (w 0x50c5aa8d2b1ab9 0x9c2908b2f12b2 0xdc00e866d1736 0xee14687c4804f)))) (q (q (q (w 0x1cdc0774027804e 0x1f9c32b8707057e 0x35942da85b10bb6 0x334c2fd8335066e) (w 0xf62e788330342 0x9e01381550075 0x75400e8037007a 0xbc01387c28077)) (q (w 0x362a013c0090062 0x1e4c1e28825093a 0x236c03080250846 0x5d43e689410b32) (w 0x9c1538393195a 0x18ac344803b0b26 0x2401780370b9e 0x9e0008031003a))) (q (q (w 0x153c4be862d1d71 0xae457388590a7e 0x320469b811b05f6 0x42e780670cda) (w 0x134c0288a848077 0x2943f8803a807b 0xde00e80370932 0x350c2788b3f0d49)) (q (w 0xae415b8ae710b2 0x32044e5811b05f6 0x42e780670cda 0x9c01b87c28077) (w 0x7540048031005e 0xde0798d60804f 0x267c205899b1d5d 0x174c33689590286))))) (q (q (q (q (w 0xb240338036808b 0x1e43df4037803a 0xdc2e7806c80a3 0x256201bc01d0e26) (w 0xc2030c5d90a52 0xde0048027006e 0x3a3c70f90851b21 0x9ec544881d0342)) (q (w 0x1f2401c8517100e 0x46a032c0f3096e 0xdc032806702aa 0x9c0798031005e) (w 0x7443e640698012 0xf543e484b70086 0x1a403289fd0f8e 0x24013802f0062))) (q (q (w 0x1540134043806e 0xfaa032c0430012 0x17fc32980bf12ee 0x68470f82c1057e) (w 0x18d2034c5cf01e6 0x175c2fc8eb919ae 0x25042cc8349080a 0x1a2440d8393090a)) (q (w 0x1442c9862b003a 0x1a2403280690f8e 0x740048027005e 0x10c2e7862b006e) (w 0x1543e240518062 0x2600480270086 0x1ef43e680210f11 0x173c22f80370012)))) (w 0xc4017804300a2 0x13 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,65289926931155452428738601),(2,6980034645),(3,9371986444118107168921),(4,1744951),(5,2089172),(8,20098022715547772491840848487296644177739951710254),(9,53330676531248),(10,3320792278522472734729),(11,8855477611153617035304),(12,257522661221325985209353764889),(13,3914970567321262461349009656774719),(14,1745020),(15,12953264180),(16,140202833617041),(17,17114726612),(18,2089175),(20,139102650900663),(21,1144031413609152584),(22,309521886191296826383117172780),(25,139104395952168),(26,16980517051),(28,16174981321),(29,21104030014089462212486397405918658585),(30,123709488275606),(31,1144032515134267444),(32,118211795427368),(34,2576175538526901044396057459761177),(35,1013427027032875048),(36,2576143349365575092878768225984536),(37,8486398590298805567528),(38,6752080344761731047497),(41,8855450526875166343240),(43,21104030014093694117072953147476336665),(44,3837386678228132069383),(45,1080981016074174536),(46,9298244504917510693050),(48,69827377897549),(49,1253440),(56,9408875411621320851508),(57,84121834545192),(58,1499176),(61,738659064540209217),(62,37783064370525570110726185),(63,84121834528808),(65,1761406),(66,968380035039117364),(68,62128917159961),(69,110511187370024),(70,4612194978517702336585),(72,56630687997993),(73,534855081420070523736198488119),(76,12617924772),(77,542251892903603425081272418377),(78,1013428127148482695),(79,738659064540209212),(81,106115154231348),(83,12281937985),(99,9372026980363715403977),(102,15503040581),(104,8389402689),(105,9298167925025503092800),(107,9298167936027263213632),(113,9298113859840010592280),(117,14228103261),(124,954846692275626008),(126,3173083187703512612868),(132,1013427578131185728),(136,62128246136873),(140,140203907670241),(142,11007057972),(143,869295340913229876),(154,4685941425711475925000),(161,68727664771117),(165,76473450416678704054173736),(171,12281454625),(174,15100207189),(184,1040449724912705576),(187,8486322025807276703784),(188,314474552268048816757071593516),(192,1085463728470687784),(193,21103725755664602350473020748891275308),(196,72846562344937013403631668),(198,90167268843572),(199,11611185204),(201,11074052148),(215,959366781020323864),(216,96218475716648),(217,127005338427432),(221,15503646772),(222,62129319895125),(224,819750800901324841),(225,76170813110873679494283305),(228,1416249785051858071799064684793700401908359192),(234,1032278),(244,91270472073256),(246,96768030212136),(261,100064014549046),(262,4169356017261548478489),(264,9335137999664616996916),(266,126452293746774),(270,4169432591650964299855),(273,15100510272),(282,1013416029232005144),(290,105561572687936),(293,117659959001142),(294,725464298191924627090016714756),(299,139104395755684),(302,4169459613796336648237),(306,37783101295548811868381239),(307,1824027674583572545),(314,4685981958108659130390),(318,37782769222615993248432188),(319,106114751537192),(331,12282388532),(332,12550823988),(337,139102583947390),(338,3691298835),(339,109959619199048),(341,12617924660),(342,11946721332),(344,12617809972),(350,14228111444),(353,4169428079254102941764),(355,3837386691425358962720),(356,14295105608),(360,1736830),(366,106113677393944),(370,83571205922840),(374,5152326320067437785970676999987248),(376,1080990364607520792),(381,31434100686038189755015191),(394,1135039062995271720),(427,33854018585813373099032620),(440,38388006891179600975142974),(451,38388006963242141405921340),(473,864791744037937204),(478,1144038014773264510),(491,563017030140862524),(492,8522958762590473715752),(505,12550701108),(509,504453191883726920),(511,76775645023134608787054745),(515,132506653720616),(516,1787976883573620761),(532,1080990917114363944),(537,68727664713793),(542,8855446084306689687696),(555,100609676525616),(559,508963937396793361),(563,562985690569449504),(568,123709689569481),(576,8264965561484491259945),(611,4685968437415044980791),(625,14295834777),(628,16174981192),(631,16980385985),(639,139102583701558),(647,1080973873946370102),(649,15101247700),(653,34155733477834273908514848),(658,1085494518890553545),(679,3542202753600629358668),(744,103366375276596),(758,2535581007550171734135710301929516),(760,14905261975772955222054),(786,968378385771470900),(787,572017630178107414),(788,1085473625350602804),(799,563003285842657312),(800,132503634845736),(870,213858904293420),(871,222652312633348),(874,4685981958661636341798),(875,963886881375584320),(878,4685981960860726730799),(882,3350807),(889,103363018915880),(890,3252517),(901,217707194990636),(903,222105241501740),(930,217709342736460),(944,124257967702056),(954,864775246732394560),(962,1148518522240204950),(988,106114818875444),(1006,139103656788055),(1015,4058752127207096115207),(1016,8523849761),(1065,69826370822199),(1066,563012080190693401),(1068,69827377741886),(1080,572024230469492798),(1091,9298113876332685008950),(1092,222656809082886),(1099,8486322019207656554536),(1100,138552692973661),(1102,12281348136),(1104,977365238222078024),(1125,3320765255823988736044),(1128,12617670708),(1130,968384434159108228),(1134,4686036006805034360880),(1139,972890232944377992),(1141,11073388584),(1151,1148524020133584948),(1154,9371513496330056687701),(1156,118207768879236),(1158,100615582834820),(1160,824227458869370921),(1165,8855400972984741339153),(1167,69827377725500),(1173,571992890495352870),(1176,968380035038740532),(1178,572008834085085222),(1180,12282265652),(1182,572010484829167648),(1185,139100905914420),(1196,69827377856604),(1208,328784215422476295),(1220,1017903684128571477),(1224,123709756711113),(1230,4132561606655657492524),(1232,139100100599860),(1234,963886880704495670),(1235,106115691372596),(1254,571992889958408224),(1256,53332622934041),(1260,118761551593619),(1261,2361467000100808409132),(1270,103366643712052),(1280,68727060791341),(1294,76471974546469242857127960),(1296,11946467380),(1297,138551351550127),(1309,572024230469492830),(1317,118209782145156),(1320,896316943107244164),(1322,9372026980363782176934),(1323,118210990178457),(1331,69827377872990),(1340,1139528367697559616),(1341,8322211925),(1344,563003285440143392),(1345,1148524020133937318),(1347,124807187562548),(1348,126457259827241),(1356,15235055668),(1381,103912372674645),(1388,8855337958878606925848),(1393,4685981958661636407358),(1394,118761685950597),(1395,69827377872958),(1398,1135033556780195901),(1399,1135017062092513341),(1407,824242854582960260),(1409,572025878663061551),(1421,69825498669118),(1428,572025876515315760),(1432,572010485097603104),(1443,328785314934104086),(1450,8389361723),(1457,12617965620),(1461,14942425702990713929806),(1464,468430992672219143),(1486,572025876515348512),(1491,122604070346814),(1512,2576175541549215593437579004493896),(1513,1139540462862303419),(1522,1824027674583752780),(1525,563003286044188704),(1529,124256760733748),(1537,3837386668332997222436),(1555,1139528367697231896),(1557,5172564151737207253092909745405990),(1579,563017027993190445),(1581,3837386660635610390535),(1588,68725986951193),(1589,15839584420),(1590,15839584452),(1605,563012082338439193),(1606,12282011700),(1607,131956832010345),(1613,309514329667076999896604573728),(1621,9335137995815655211208),(1624,4685968447310448222249),(1630,4686035998007800373303),(1633,139104396001444),(1634,132506654711860),(1641,572025879736934462),(1659,15435898921),(1668,563017030140936269),(1685,38386715538020300621275180),(1691,4686036001855554265096),(1702,8302034750497363517593),(1714,4686036006805437251688),(1716,14430150857),(1726,572025879535558743),(1728,139104327958615),(1742,123709488275657),(1743,29319956398883713002291204),(1753,65289669010055928600780935),(1774,3837138962656105013255),(1782,999917878961823879),(1802,1819489987276906528),(1804,68725987065921),(1819,4686022496006420889679),(1821,1783478785128718412),(1834,130857387704455),(1841,37783101318059662709833774),(1850,8522967772538641825847),(1853,38387232159450402621153321),(1857,38387232159441056772317225),(1867,4686036006804967137335),(1872,17531453733450004876681220),(1892,68725987065881),(1897,1819524072808636460),(1915,4362584112),(1939,88255421988844984502124548),(1966,139104396042404),(1978,1639378441399410732),(1989,139103322218702),(2040,391835709717291015),(2118,53331481927712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612076 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x9e03a80410f45 0xbe000889d035d 0xf9c161827d0029 0x116c10e808d0756) (w 0x5c400850f0ffe 0x1f1414c82f300ba 0x24e415682b11532 0x1a24252801f008e)) (q (w 0x41ea88eb003a 0x9c3e1802f0f3a 0x1e74000803e802b 0x243e180250f76) (w 0x9600487ba802f 0xac7698b6b1935 0x119c163863f06ca 0x63c0ab878505e6))) (q (q (w 0x24345b1881d1512 0x138c49c8775191a 0xa5c0dd84a5003e 0x543ce8001003a) (w 0x14344888010804f 0x247c684880f0a12 0x35f45818547009a 0xbcc00f85d30cda)) (q (w 0x2bfa008c00116c6 0x443e687850766 0x7c49c8c8d031e 0x414b81bb003a) (w 0x543e280270f3a 0x4600b8009004a 0x434484e10385 0x940dd80110f3a)))) (q (q (q (w 0x40048015003a 0x27442a180448023 0x562e980671a6e 0x22406a8ff11b3d) (w 0x276a00bc1551d92 0x153c2ed851516aa 0x334c2fd8a3b1aca 0x1022013c0610cda)) (q (w 0x18410687450fe2 0x2b9449888068057 0x21543e180011b3a 0xbe2528053003a) (w 0xc600e885500b5 0x8bc0eb81750ba1 0x18b43198ae713b6 0x2d5448f895905e6))) (q (q (w 0x400e85211402 0x23441798c2a806f 0x23fc541810f032e 0x269c3dc88390f0a) (w 0xdc10a82451ad2 0x1d414b81bb0226 0x3b2429f8c690a42 0x1f243df8001003a)) (q (w 0xc627480750062 0x35a441884df005d 0x206c269802e806f 0x13a401880371032) (w 0x934793402f80ea 0x1f1c07e8971075e 0x55c08d80b701aa 0x912018c00100ce))))) (q (q (q (q (w 0x2d1c00a80e90146 0x56000852102aa 0x134c01e8ae51495 0xdc042880c806f) (w 0x1f0c01bc001052e 0xf600e862b002a 0x9a00acc8b0029 0x8441c8d37026a)) (q (w 0x246c418880b0f26 0x5401b8833106a 0xbc0338031007a 0x1d40dd801d094a) (w 0x40048011004a 0x1d442a82c8802b 0x47c4034027803a 0xbe000862b0072))) (q (q (w 0x1f2400e801700e9 0x543e28027005e 0x3200bc011004a 0xa5c4d38a211b66) (w 0x1ef4000839313b2 0x9c26f899108e2 0x1efc00b8011004a 0x55c00c87c6802f)) (q (w 0x10248468e3a804f 0x5400b8ec902aa 0x74008802500ea 0x1f1c0a78018805f) (w 0x6ec3de80010c52 0xc63e48001094a 0x5e2017c02f0f89 0xac28a8b551402)))) (q (q (q (w 0x12940dd80270062 0x2403a8015002e 0x400e8011004a 0x53c03887cc8013) (w 0x6600081bb0032 0x643cb8021108d 0x117c01780090f7a 0x5400b80270062)) (q (w 0x9403a81bb094a 0x210a004c0010022 0x173c2e48a890072 0x940dd80750012) (w 0x151c70c40098002 0x560c689588023 0x2a646614017813e 0x27a00cc00111d6))) (q (q (w 0x76004881715de 0x1cc0f683f30c81 0x225a010c00111d6 0x20ba012c00d00fe) (w 0x84012402780f6 0x23ac08e84070043 0x38c00b402b8002 0x2401587a90f6a)) (q (w 0x400c87cb11d6 0x10f200cc0090016 0x27b40fe402b8156 0x7a44d081b11286) (w 0xbe000807303da 0x1bcc0f481b31285 0xbc006802500fe 0x146a017c001023a)))))) (q (q (q (q (q (w 0x1f2a018c81f02b6 0xde00088eb005e 0x37b41fa88e70055 0x940f681e90096) (w 0x4740b8808b14ae 0xae26e800111d6 0x212a00bc001002d 0x5c105821504ca)) (q (w 0x242908c8f05da 0x7b41248521003a 0x23ac08e802500e6 0xdc0008689062a) (w 0x15ac3e180190056 0x740048022803b 0x75200cc79d0032 0x1724601401d802e))) (q (q (w 0xae06887ca8047 0x1cfa01cc0030f8d 0x2dc41da80fb0dca 0xb0430285a70526) (w 0x32c40248e831256 0x385201ec3310342 0x7f201fc15b04ce 0x8c3e3404197a6)) (q (w 0x146403e801d02ea 0x1c3e0862b0f96 0x76004800b0ad6 0x3446a81050999) (w 0x330c12b8663072e 0x3600084dd023a 0x764484804f0255 0x1f1c26e85c90342)))) (q (q (q (w 0x7400681750326 0x15ac004800b000e 0x752003c7bb0002 0x17946358a89007a) (w 0xfc40e400d8c56 0x1794635800d042a 0x17c15286ce801b 0x17c401e82a700b2)) (q (w 0x2a240d0802303b2 0x250c020401d8f8e 0x7465582110c26 0x17940068175031e) (w 0x1c004862b0056 0x1f0c00c87bb0002 0xffc01c40078f3a 0x754004800b09ba))) (q (q (w 0x1f0c00380190f3a 0x7600487c0801b 0x2c6c00e803f0061 0x1c00c800d0662) (w 0xf5a003c7bb03aa 0x2440480d7002a 0x36000866d0ad6 0x7a2003c00700c5)) (q (w 0x1c3ce40158362 0x1cc0c08942800f 0x3d746618025150e 0x6600088eb023a) (w 0x1f2c44c8011004d 0x2400588eb0032 0x1f72011c001000e 0xcc473d80279cea))))) (q (q (q (q (w 0xc42e480268063 0x9e65e87cb0662 0x19b42e983fb17a1 0x13fc4d28887091a) (w 0x2401387f90496 0xaa013c62b096e 0x12dc01180270546 0xda011c0070012)) (q (w 0xf6442340118022 0x212c48287cb037a 0x12dc00882a3105e 0x4600080090016) (w 0x1f2c6c082610025 0x2002009ccbd0662 0x212a013c7f90222 0x9c009882f0222))) (q (q (w 0x2c00380230022 0x32f417240118012 0x2c00887a30f6a 0x32008c0070012) (w 0x205425b8a7911d6 0x7c4048a7b0016 0x203a006c0010012 0x17242548959019a)) (q (w 0x2c40a86d7001a 0x20240698a7b091a 0x12dc00f8a790ad6 0x1c3ce80010012) (w 0x2416840078022 0x4606c801c801b 0x41584007800e 0x7f430982108027)))) (q (q (q (w 0x331400487cb006a 0x11ac0a540238002 0x643d680331f16 0xa5a00cc001000e) (w 0x40bf40278002 0xc600081928057 0x2a1a019c0011285 0x415540358002)) (q (w 0xe60008c8c806f 0x2fca01ec0011439 0x40dd403f8002 0x10e00081888083) (w 0x1d82022c001023d 0x447540478002 0x7e000801e8097 0xeca026c0010239))) (q (q (w 0x418a404f8002 0x14e000842880a3 0x101a02ac0010901 0x417d40598002) (w 0x6000862480b7 0x12c026809d0049 0xcc039801480bb 0x12c0268013004a)) (q (w 0x1f2c2d180190f62 0x6626e8002802b 0xa012c0491035 0x1f0c00c802509b6) (w 0x54003801d14f6 0x1e9a00cc01f0f7a 0x1e9400184d90092 0x643d68c27046a))))))) (q (q (q (q (q (q (w 0x29ec3e580070012 0x75200ac015003a 0x5600a801d14f6 0x12c2d1804d0041) (w 0x1c3e240198f3a 0x136c00180828043 0x315c0e4400380c6 0x32c430386051256)) (q (w 0xef4084866d0662 0x7c0d0800b02ba 0x6401080030012 0x1f243ce801d002a) (w 0x5601187c68007 0x211c0bb82491651 0x12c00980591446 0xd5a009c01f0d12))) (q (q (w 0x216457382f90612 0x2bb41c34019870e 0x702011c3310d12 0x16e472a8019044e) (w 0x8c2c98ae70bf2 0x2400580130662 0x5740ea8003002a 0x7c3de8021003a)) (q (w 0x2b9c19b899c8027 0x10c1d085f9080a 0x50c2eb803118da 0x3e45aa89591312) (w 0x1ed43d5866d0a4a 0x1ebc2c9811902ba 0x7400480150026 0xba001c0210006)))) (q (q (q (w 0xc3e440138096 0x1f041b880168007 0x5619880070012 0x82001c0110005) (w 0x2428940118446 0xe00187ba802f 0x8e0d0805b04e9 0x20a402e8c8f0125)) (q (w 0xc01084db0c56 0x4c3d440258012 0x24a017c7cb0012 0x17426c87af05e2) (w 0x13bc001862b007a 0x228404940318042 0xf625b87a7100e 0x1d9c31a8f750951))) (q (q (w 0x232c36684550702 0x194433983a7034a 0x9744388ae30daa 0x10e2fd88530662) (w 0x84277803d0446 0x18ac3e58031191e 0x1f1c003802f0006 0xcc14480988063)) (q (w 0x16e40cb81b31256 0xdfc3d284c70bf2 0xc42c980470026 0x843e584ef0096) (w 0xd42cd4013805e 0x1a2c34785d705e6 0x8402e879c805f 0x19b421980248063))))) (q (q (q (q (w 0x2b62012c01f0f7a 0xbcc1b9801b04fe 0xca416e80f9123e 0x3a5c53387a519a6) (w 0x323c01287af0bf6 0x4c31580070012 0x1a2402880310006 0x4e001862b0026)) (q (w 0x13643e385c10125 0x6e00180210446 0x19b400480eb005d 0x60a00dc04b0036) (w 0x9743e081a50086 0x241988e970daa 0x323c00880030bf6 0x12dc00d80030c56))) (q (q (w 0x17ec02b8816804b 0xbe001800919a6 0x1efc38787ef1111 0x17ec4298d650bb6) (w 0x940178cd3066e 0x6c001862b191e 0x24d200dc7c70026 0x65c1f184030136)) (q (w 0x16dc2dc83a3078e 0x9625b85f90c02 0x97431388531d41 0x88c19886dd004a) (w 0x4c00387bf0b9a 0xe84007837f0bae 0x24025859b083e 0x18ac01086a3018e)))) (q (q (q (w 0x6c2c980470006 0x38dc69582ba801f 0x201c29185110b9a 0x2400a89591012) (w 0xa240cb80030cda 0x7dc0ff803f14aa 0x107c00786890bee 0x14c2cd80470bae)) (q (w 0x12c00d8593018e 0x8435180030c56 0x31c3df400f896e 0x9841988ef68027) (w 0x4400ac00f0006 0x1f1c2e780228023 0x3c00a80630f3a 0x8435180130006))) (q (q (w 0xea009c0030c56 0x202400f87a90fe2 0x5425b80070012 0x4c001800f0022) (w 0x364031879c8007 0x82001c0150006 0x1eec0068003002e 0xa003c0750007)) (q (w 0xc2c016400f814e 0x27345ce84670cda 0x1c0018157003a 0x459887ac8023) (w 0x23742f683291cc6 0x4413085cf08ae 0x744e68b9d08ce 0x46003800302ae)))))) (q (q (q (q (w 0x20ec02a8c5b1111 0x4e00380030082 0x4c5408be517d5 0x1bd400880dd0056) (w 0x2e744e6870b0e1e 0xc00e815708ce 0x29446a64011800e 0x2e9c00180270072)) (q (w 0xc000804f0652 0x600883590f3a 0x316c6ee835b0031 0x1bd4015870f1112) (w 0x19b401680dd0e16 0x44e68b9d08ce 0x1c0018157003a 0xc003804119ee))) (q (q (w 0x173c6ee88888023 0x1bd4015801104c2 0x273406e870b0e1e 0x55c0008467173a) (w 0x340038003003a 0x2444234001801e 0xaf400380030082 0x43e1400d8012)) (q (w 0x24f40ae87c48003 0x32007c00302ae 0x2400e800f0016 0x2e3de80018002) (w 0xa401b8acb0f95 0xc01387c30016 0x114407400b803a 0x44400285c90ba6)))) (w 0x1c0018041003a 0x24168800b0002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h58 h59 h64 h79 h92 h114 h116 h122 h123 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) u128 128)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u60 := (R (R (R Z3978 u15 15) u79 79) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2612076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4061,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),(R u101 Z1895 101),Z2814⟩,⟨Z182,Z1226,Z2059,(R u121 Z3143 121)⟩,⟨Z542,Z1511,(R u101 Z2313 101),Z3503⟩,⟨Z920,Z1723,Z2476,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4112,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R u101 Z1938 101),Z2852⟩,⟨Z370,(R u121 Z1280 121),(R u121 Z2106 121),(R (R Z3210 u122 122) u128 128)⟩,⟨Z600,Z1544,(R u14 Z2345 14),Z3609⟩,⟨Z945,(R Z1760 u97 97),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3923⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4140,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1168 85),(R u101 Z1995 101),Z2901⟩,⟨(R u65 Z446 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u14 (R u10 Z678 10) 14),(R Z1578 u15 15),Z2383,Z3661⟩,⟨(R Z983 u81 81),Z1799,(R u60 Z2652 60),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z158,Z1200,Z2031,(R u121 Z2941 121)⟩,⟨(R u14 (R u10 Z476 10) 14),(R u85 Z1475 85),Z2262,Z3425⟩,⟨Z796,Z1620,Z2425,Z3773⟩,⟨Z1027,Z1831,(R (R Z2776 u50 50) u53 53),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4068,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R u37 Z1907 37),(R Z2829 u53 53)⟩,⟨Z186,Z1235,Z2063,Z3158⟩,⟨Z554,Z1515,Z2329,Z3519⟩,⟨(R u114 Z924 114),(R (R Z1735 u33 33) u50 50),(R Z2485 u128 128),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4117,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R Z2858 u117 117)⟩,⟨(R Z377 u136 136),(R (R Z1336 u92 92) u122 122),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3231⟩,⟨(R (R Z614 u74 74) u92 92),Z1553,(R u14 Z2349 14),Z3613⟩,⟨(R Z957 u17 17),Z1772,Z2607,Z3929⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,Z2009,(R Z2909 u128 128)⟩,⟨(R u14 (R u10 Z460 10) 14),(R (R Z1391 u92 92) u123 123),(R Z2217 u123 123),Z3321⟩,⟨(R u14 (R u10 Z689 10) 14),Z1584,Z2390,Z3670⟩,⟨Z989,Z1809,(R u60 Z2656 60),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z162,Z1205,Z2043,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z512,(R u85 Z1484 85),(R Z2274 u124 124),Z3446⟩,⟨Z821,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2433 u79 79),Z3813⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R Z1844 u44 44) u164 164),(R u114 Z2792 114),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4075,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1086 21),(R u37 Z1912 37),Z2838⟩,⟨Z190,(R u57 Z1248 57),(R u57 Z2074 57),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z564 u79 79),(R u14 Z1519 14),Z2335,Z3525⟩,⟨(R u114 Z928 114),Z1751,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3907⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),(R u37 Z1970 37),Z2869⟩,⟨Z404,(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R Z2167 u74 74) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z644 u5 5) u15 15),Z1560,Z2366,Z3639⟩,⟨Z968,Z1782,(R (R Z2616 u59 59) u179 179),Z3936⟩⟩,⟨⟨Z147,Z1190,Z2019,(R u57 Z2924 57)⟩,⟨(R u14 (R u10 Z466 10) 14),(R u21 Z1449 21),(R Z2222 u123 123),Z3327⟩,⟨(R u14 Z788 14),Z1597,(R Z2406 u15 15),Z3752⟩,⟨Z996,(R Z1814 u97 97),Z2666,Z4018⟩⟩,⟨⟨Z174,Z1216,Z2048,(R u57 Z3112 57)⟩,⟨Z521,Z1496,(R u37 Z2287 37),Z3488⟩,⟨(R (R Z825 u78 78) u79 79),Z1646,Z2444,Z3821⟩,⟨(R u21 Z1046 21),(R Z1867 u116 116),(R u114 Z2796 114),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4104,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1106 85),(R u101 Z1933 101),Z2842⟩,⟨(R (R Z326 u5 5) u15 15),(R u121 Z1268 121),(R u121 Z2093 121),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u10 Z576 10),Z1533,Z2341,Z3559⟩,⟨Z941,(R u114 Z1755 114),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3914⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4132,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1157 85),(R Z1983 u167 167),(R Z2882 u184 184)⟩,⟨(R u10 (R u1 Z414 1) 10),Z1358,Z2181,(R (R Z3259 u123 123) u128 128)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z1574 u15 15),(R Z2377 u78 78),Z3645⟩,⟨Z972,(R Z1791 u33 33),(R (R Z2642 u116 116) u123 123),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z151,Z1195,Z2026,(R u57 Z2928 57)⟩,⟨(R u14 (R u10 Z472 10) 14),(R u21 Z1461 21),Z2254,Z3380⟩,⟨(R u14 Z792 14),Z1606,Z2413,Z3757⟩,⟨(R (R Z1013 u28 28) u148 148),Z1822,Z2767,Z4024⟩⟩,⟨⟨Z178,Z1221,Z2052,(R Z3129 u53 53)⟩,⟨(R Z533 u15 15),Z1504,(R Z2299 u173 173),Z3495⟩,⟨Z897,(R Z1656 u128 128),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3825⟩,⟨(R u85 Z1062 85),(R u37 Z1873 37),Z2806,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4063,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1078 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2815⟩,⟨Z183,Z1227,Z2060,(R u121 Z3144 121)⟩,⟨Z546,(R u14 Z1512 14),(R u101 Z2316 101),Z3505⟩,⟨Z921,Z1725,(R Z2482 u128 128),Z3871⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4113,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R u101 Z1939 101),(R Z2853 u117 117)⟩,⟨Z373,Z1288,(R u121 Z2109 121),Z3211⟩,⟨Z609,(R Z1547 u78 78),Z2346,Z3610⟩,⟨Z946,Z1765,Z2594,Z3924⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R (R Z2906 u116 116) u128 128)⟩,⟨(R u65 Z447 65),Z1384,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318⟩,⟨(R u14 (R u10 Z683 10) 14),(R Z1579 u15 15),Z2385,Z3663⟩,⟨(R Z985 u81 81),Z1800,Z2653,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z159,Z1201,Z2034,(R u121 Z2942 121)⟩,⟨(R u14 (R u10 Z477 10) 14),(R u85 Z1478 85),Z2264,Z3427⟩,⟨Z797,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2430 u79 79),Z3774⟩,⟨(R Z1036 u92 92),(R (R Z1839 u44 44) u164 164),(R (R Z2778 u50 50) u53 53),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1082 21),(R u37 Z1908 37),(R Z2830 u53 53)⟩,⟨Z187,(R u57 Z1239 57),Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z558,(R u14 Z1516 14),Z2330,Z3521⟩,⟨(R u114 Z925 114),(R (R Z1737 u33 33) u50 50),(R Z2486 u128 128),Z3902⟩⟩,⟨⟨⟨Z88,Z4120,Z88,Z88⟩,(R u21 Z1131 21),(R u37 Z1960 37),Z2859⟩,⟨Z399,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2144,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z615 u74 74) u92 92),Z1554,Z2356,Z3632⟩,⟨(R Z959 u17 17),Z1773,Z2610,Z3930⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1187,Z2011,(R (R Z2910 u116 116) u128 128)⟩,⟨(R u10 Z462 10),(R (R Z1392 u92 92) u123 123),(R Z2219 u123 123),Z3322⟩,⟨(R u14 (R u10 Z690 10) 14),Z1586,Z2394,Z3689⟩,⟨Z990,Z1810,Z2657,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z163,Z1206,Z2045,Z3105⟩,⟨Z515,(R u85 Z1487 85),Z2276,Z3449⟩,⟨Z822,Z1634,Z2435,Z3816⟩,⟨(R (R Z1040 u92 92) u116 116),Z1845,Z2793,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4077,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1102 u150 150),(R u37 Z1913 37),Z2839⟩,⟨(R Z270 u5 5),(R u57 Z1251 57),(R u57 Z2076 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z565,(R u14 Z1520 14),(R u14 Z2336 14),Z3545⟩,⟨(R u114 Z929 114),(R u114 Z1752 114),(R u121 (R u114 Z2516 114) 121),Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1143 21),(R u37 Z1971 37),Z2875⟩,⟨Z405,Z1341,(R (R Z2168 u74 74) u122 122),Z3252⟩,⟨Z663,Z1562,Z2367,Z3641⟩,⟨Z969,Z1785,(R (R Z2618 u59 59) u179 179),Z3938⟩⟩,⟨⟨Z148,Z1191,Z2022,(R u57 Z2925 57)⟩,⟨(R u10 Z469 10),(R u21 Z1452 21),Z2250,Z3328⟩,⟨(R u14 Z789 14),(R Z1600 u79 79),(R Z2408 u15 15),Z3754⟩,⟨Z1005,(R Z1817 u97 97),(R u60 Z2667 60),Z4019⟩⟩,⟨⟨Z175,Z1217,Z2049,(R u57 Z3117 57)⟩,⟨Z522,Z1500,(R u37 Z2290 37),Z3489⟩,⟨(R (R Z827 u78 78) u79 79),(R Z1653 u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3822⟩,⟨(R u21 Z1050 21),(R Z1868 u116 116),(R u114 Z2797 114),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4105,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),(R u101 Z1934 101),Z2849⟩,⟨Z336,(R u121 Z1271 121),(R u121 Z2096 121),(R (R Z3206 u122 122) u128 128)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1537,(R u14 Z2342 14),Z3560⟩,⟨Z942,Z1756,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3917⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1159 85),(R u101 Z1985 101),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u10 (R u1 Z415 1) 10),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2183,(R (R Z3260 u123 123) u128 128)⟩,⟨(R u14 (R u10 Z672 10) 14),Z1575,(R Z2379 u78 78),Z3647⟩,⟨Z980,Z1796,(R (R Z2644 u116 116) u123 123),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z154,Z1196,Z2028,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u10 Z473 10),(R u21 Z1462 21),Z2256,Z3384⟩,⟨(R u14 Z793 14),Z1608,Z2414,Z3765⟩,⟨(R (R Z1014 u28 28) u148 148),Z1824,Z2768,Z4025⟩⟩,⟨⟨Z179,Z1222,Z2054,(R u121 Z3132 121)⟩,⟨(R Z534 u15 15),(R u14 Z1506 14),(R u101 Z2304 101),Z3496⟩,⟨Z900,(R (R Z1657 u92 92) u128 128),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u85 Z1066 85),(R u37 Z1875 37),Z2811,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4064,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1079 21),Z1905,Z2823⟩,⟨Z184,Z1228,Z2061,(R u121 Z3150 121)⟩,⟨Z547,Z1513,(R u101 Z2322 101),Z3506⟩,⟨(R u114 Z922 114),Z1727,Z2483,Z3872⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,(R u101 Z1941 101),(R Z2855 u117 117)⟩,⟨(R Z374 u136 136),(R u10 Z1305 10),Z2117,Z3225⟩,⟨(R (R Z612 u74 74) u92 92),(R Z1550 u78 78),(R u14 Z2347 14),Z3611⟩,⟨Z954,Z1770,Z2600,Z3925⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1170 85),(R u101 Z1998 101),(R (R Z2907 u116 116) u128 128)⟩,⟨(R u65 Z449 65),(R (R Z1389 u92 92) u123 123),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319⟩,⟨(R u14 (R u10 Z684 10) 14),Z1580,Z2387,Z3665⟩,⟨(R Z986 u81 81),Z1801,Z2654,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z160,Z1202,Z2035,(R u121 Z2943 121)⟩,⟨(R u14 (R u10 Z478 10) 14),(R u85 Z1481 85),Z2267,Z3430⟩,⟨(R Z802 u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2431 u79 79),Z3800⟩,⟨(R (R Z1037 u92 92) u116 116),(R (R Z1842 u44 44) u164 164),(R u114 Z2790 114),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4070,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1083 21),(R u37 Z1910 37),(R Z2832 u53 53)⟩,⟨Z188,(R u57 Z1242 57),(R u57 Z2067 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z559 u79 79),(R u14 Z1517 14),Z2332,Z3522⟩,⟨Z926,Z1749,(R Z2487 u128 128),Z3903⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),(R u37 Z1961 37),Z2862⟩,⟨Z402,(R (R (R Z1338 u74 74) u92 92) u122 122),(R Z2164 u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z616 u92 92),Z1557,Z2358,Z3633⟩,⟨(R Z962 u17 17),Z1774,Z2613,Z3931⟩⟩,⟨⟨⟨Z139,Z4167,Z139,Z139⟩,Z1188,Z2016,(R (R Z2911 u116 116) u128 128)⟩,⟨(R u10 Z463 10),(R Z1393 u123 123),(R Z2220 u123 123),Z3323⟩,⟨(R (R u14 Z695 14) u142 142),Z1588,Z2399,Z3694⟩,⟨Z992,Z1811,(R u60 Z2664 60),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z164,Z1213,Z2046,(R u57 Z3106 57)⟩,⟨Z516,(R u85 Z1490 85),(R u37 Z2278 37),Z3470⟩,⟨Z823,Z1635,Z2437,Z3817⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z1865 u116 116),Z2794,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4078,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u37 Z1915 37),Z2840⟩,⟨(R (R Z297 u69 69) u78 78),(R Z1256 u17 17),(R u57 Z2080 57),Z3193⟩,⟨(R u10 Z566 10),Z1527,(R u14 Z2339 14),Z3546⟩,⟨(R Z930 u81 81),Z1753,(R u114 Z2574 114),Z3909⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4129,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R (R Z2880 u64 64) u184 184)⟩,⟨Z406,Z1352,(R (R Z2169 u74 74) u122 122),Z3257⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1566,Z2369,Z3642⟩,⟨Z970,(R Z1787 u33 33),(R (R Z2619 u59 59) u179 179),Z3939⟩⟩,⟨⟨Z149,Z1193,Z2023,(R u57 Z2926 57)⟩,⟨(R u14 (R u10 Z470 10) 14),(R u21 Z1456 21),Z2251,Z3351⟩,⟨(R u14 Z790 14),(R Z1603 u79 79),Z2409,Z3755⟩,⟨(R (R Z1010 u28 28) u148 148),Z1818,(R Z2670 u50 50),Z4022⟩⟩,⟨⟨Z176,Z1218,Z2050,(R u57 Z3118 57)⟩,⟨Z528,Z1501,(R u37 Z2291 37),Z3491⟩,⟨Z883,(R (R Z1654 u92 92) u128 128),(R (R Z2457 u44 44) u176 176),Z3823⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1869 u116 116),(R u114 Z2798 114),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4107,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R u101 Z1936 101),Z2850⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 Z1274 121),(R u121 Z2100 121),(R (R Z3207 u122 122) u128 128)⟩,⟨Z596,Z1539,Z2343,Z3606⟩,⟨Z943,(R u114 Z1757 114),(R (R (R u114 Z2591 114) u116 116) u122 122),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),(R u101 Z1986 101),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u1 Z420 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2188,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u14 Z674 14),(R Z1576 u15 15),(R Z2380 u78 78),Z3649⟩,⟨Z981,Z1797,(R (R Z2645 u116 116) u123 123),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z156,Z1197,Z2029,(R u121 Z2939 121)⟩,⟨(R u10 Z474 10),(R u21 Z1467 21),Z2258,Z3385⟩,⟨Z794,Z1609,Z2416,Z3767⟩,⟨(R (R Z1015 u28 28) u148 148),Z1825,Z2769,Z4027⟩⟩,⟨⟨Z180,Z1223,Z2056,(R u121 Z3137 121)⟩,⟨(R Z538 u15 15),Z1507,(R u101 Z2310 101),Z3500⟩,⟨(R (R Z906 u17 17) u50 50),(R (R Z1658 u92 92) u128 128),Z2465,Z3866⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2812,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R u37 Z1906 37),Z2824⟩,⟨Z185,Z1231,Z2062,(R Z3155 u117 117)⟩,⟨Z548,(R u14 Z1514 14),Z2325,Z3517⟩,⟨Z923,Z1730,(R Z2484 u128 128),Z3895⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4115,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,Z1958,(R Z2856 u117 117)⟩,⟨(R Z376 u136 136),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u10 Z2135 10),Z3227⟩,⟨(R Z613 u74 74),(R Z1551 u78 78),(R u14 Z2348 14),Z3612⟩,⟨Z956,Z1771,Z2606,Z3928⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4153,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1180,(R u101 Z2000 101),(R Z2908 u116 116)⟩,⟨(R Z455 u74 74),(R (R Z1390 u92 92) u123 123),Z2211,Z3320⟩,⟨(R u14 (R u10 Z688 10) 14),Z1583,Z2388,Z3668⟩,⟨(R Z988 u81 81),Z1808,(R u60 Z2655 60),(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨Z161,Z1203,Z2042,(R u121 Z2944 121)⟩,⟨(R u10 Z479 10),(R u85 Z1482 85),(R Z2270 u124 124),Z3445⟩,⟨Z820,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2432 u79 79),Z3810⟩,⟨(R Z1038 u116 116),(R (R Z1843 u44 44) u164 164),(R u114 Z2791 114),Z4035⟩⟩⟩,⟨⟨⟨⟨Z35,Z4072,Z35,Z35⟩,(R u21 Z1085 21),(R u37 Z1911 37),Z2837⟩,⟨Z189,(R u57 Z1245 57),(R u57 Z2070 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z560 u79 79),Z1518,(R u14 Z2333 14),Z3524⟩,⟨(R u114 Z927 114),(R u114 Z1750 114),Z2488,Z3906⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4123,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),(R u37 Z1969 37),Z2863⟩,⟨Z403,(R (R Z1339 u74 74) u122 122),(R (R Z2166 u74 74) u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z617 u74 74) u92 92),Z1558,Z2361,Z3635⟩,⟨Z967,Z1775,(R (R Z2615 u59 59) u179 179),Z3933⟩⟩,⟨⟨Z141,Z1189,Z2017,(R u57 Z2923 57)⟩,⟨(R u14 (R u10 Z465 10) 14),Z1447,(R Z2221 u123 123),Z3325⟩,⟨Z777,Z1592,(R Z2404 u15 15),Z3703⟩,⟨Z995,(R Z1813 u97 97),(R u60 Z2665 60),Z4017⟩⟩,⟨⟨Z172,Z1215,Z2047,(R u57 Z3111 57)⟩,⟨Z520,(R u85 Z1493 85),(R u37 Z2281 37),Z3471⟩,⟨(R (R Z824 u78 78) u79 79),Z1640,Z2439,Z3820⟩,⟨(R u21 Z1044 21),Z1866,Z2795,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4103,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1104 85),(R u101 Z1932 101),Z2841⟩,⟨(R (R Z298 u69 69) u78 78),(R u121 Z1265 121),(R Z2086 u33 33),Z3204⟩,⟨(R u10 Z567 10),Z1530,Z2340,Z3547⟩,⟨Z936,(R u114 Z1754 114),(R u114 Z2586 114),Z3911⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4131,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),(R u37 Z1974 37),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u10 (R u1 Z408 1) 10),Z1355,Z2170,(R (R Z3258 u123 123) u128 128)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1571,Z2372,Z3644⟩,⟨Z971,(R Z1788 u33 33),(R (R Z2641 u116 116) u123 123),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z150,Z1194,Z2025,(R u57 Z2927 57)⟩,⟨(R u14 (R u10 Z471 10) 14),(R u21 Z1458 21),Z2253,Z3352⟩,⟨(R u14 Z791 14),(R Z1605 u79 79),Z2411,Z3756⟩,⟨(R (R Z1011 u28 28) u148 148),Z1819,Z2753,Z4023⟩⟩,⟨⟨Z177,Z1219,Z2051,(R u57 Z3124 57)⟩,⟨Z532,(R u14 Z1503 14),(R u37 Z2296 37),Z3493⟩,⟨Z894,(R (R Z1655 u92 92) u128 128),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u85 Z1060 85),(R Z1870 u116 116),(R Z2803 u117 117),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4110,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),(R u101 Z1937 101),Z2851⟩,⟨Z353,(R u121 Z1277 121),(R u121 Z2102 121),(R Z3209 u122 122)⟩,⟨Z598,Z1541,(R u14 Z2344 14),Z3608⟩,⟨Z944,(R u114 Z1758 114),(R (R u114 Z2592 114) u122 122),Z3922⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4139,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R u101 Z1987 101),Z2889⟩,⟨(R u65 Z443 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3263 u123 123)⟩,⟨(R u14 (R u10 Z677 10) 14),(R Z1577 u15 15),Z2382,Z3651⟩,⟨Z982,Z1798,(R Z2646 u123 123),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z157,Z1199,Z2030,(R u121 Z2940 121)⟩,⟨(R u10 Z475 10),(R Z1470 u157 157),Z2260,Z3424⟩,⟨Z795,Z1614,Z2420,Z3769⟩,⟨Z1016,Z1830,Z2773,Z4030⟩⟩,⟨⟨Z181,Z1225,Z2057,(R u121 Z3138 121)⟩,⟨Z541,(R u14 Z1510 14),(R u101 Z2311 101),Z3501⟩,⟨(R (R Z908 u17 17) u50 50),Z1712,Z2474,Z3867⟩,⟨Z1076,(R u101 Z1889 101),Z2813,Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
