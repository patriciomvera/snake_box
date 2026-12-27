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
private def s2613720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659958689846) (lf 57349) (lf 57349)) (lf 11611185293) (lf 5436465223) (lf 62129722499121)) (node (lf 110511187435657) (lf 12282388627) (lf 120960776315090) (lf 140204578824383)) (node (lf 819738705199775878) (lf 139100905971885) (lf 8389369947) (lf 3195179)) (node (lf 30239724216359) (lf 12027664488512367419398) (lf 56631493189671) (lf 3309947))) (node (node (node (lf 13221568645) (lf 117661166649416) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 8781650092566125265038) (lf 2056419)) (node (lf 2951695233922430500872) (lf 34638307581975) (lf 118211661586583) (lf 16980517057)) (node (lf 118757994471560) (lf 140200686117047) (lf 1008927827197329612) (lf 3350935)) (node (lf 127004935774343) (lf 1035945575865442438) (lf 66527500755017) (lf 100065759117336))) (node (node (node (lf 13355835527) (lf 131955757547606) (lf 13355835527) (lf 13355835527)) (lf 62126769446957) (lf 123709085573321) (lf 13946306041455445753914)) (node (lf 5704458259) (lf 4228341787) (lf 123709622493385) (lf 3227907)) (node (lf 4362346521) (lf 12953575601) (lf 140202833862863) (lf 3293515)) (node (lf 468400752277372936) (lf 119310502109321) (lf 16175177901) (lf 1736788))) (node (node (node (lf 40134926016521) (lf 138555109113976) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607917) (lf 5704933395) (lf 16980484317)) (node (lf 47830433718291) (lf 35738221977645) (lf 6376087635) (lf 3277083)) (node (lf 24741763391493) (lf 14295834821) (lf 15101305041) (lf 3211625)) (node (lf 12483674284) (lf 6241787981) (lf 140203907735783) (lf 136350717116456)))) (node (node (node (node (lf 1204357) (lf 138550679928886) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 7449731143) (lf 508966138500743216)) (node (lf 7379454313395251101828) (lf 4094074917) (lf 1761367) (lf 17114833121)) (node (lf 2214797335) (lf 69823350956091) (lf 68725987057741) (lf 3326251)) (node (lf 56628540153895) (lf 127007486189767) (lf 468430992672604198) (lf 92368640737296))) (node (node (node (lf 1543577607) (lf 136352864600136) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 62128917192783) (lf 1859763)) (node (lf 7674638256168252850312) (lf 34088551759894) (lf 999917878962077846) (lf 16711950529)) (node (lf 270363) (lf 1144019871287689390) (lf 69825498701915) (lf 3293509)) (node (lf 819750800968704134) (lf 57729796874311) (lf 66528037642281) (lf 117657945423896))) (node (node (node (lf 7305658333200028598407) (lf 126458870415456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446929) (lf 132505178579145) (lf 17114816731)) (node (lf 204805) (lf 12819341499) (lf 119311307448473) (lf 3326211)) (node (lf 6510092321) (lf 12953460897) (lf 1144037465621479630) (lf 3293521)) (node (lf 96768366002340) (lf 972888033719779464) (lf 1135039063399170220) (lf 1966192))) (node (node (lf 79791760605864921497911300) (lf 8855301943827497320616) (lf 14430150867) (lf 2089087)) (node (lf 47832446984211) (lf 68723839311917) (lf 14967087323) (lf 3178789)) (node (lf 1315079681447600132) (lf 13758931077) (lf 1892579) (lf 3342701)) (node (lf 3288702989) (lf 5167947789) (lf 140203773452495) (lf 105565196386356)))) (node (node (node (node (lf 73733) (lf 117660629778496) (lf 73733) (lf 73733)) (lf 4228243495) (lf 4058707078566841466894) (lf 1085498367919390896)) (node (lf 1216014783430647814) (lf 12617949362) (lf 51682885648454) (lf 17114800321)) (node (lf 88520954929289) (lf 69823216705591) (lf 6241820749) (lf 3277107)) (node (lf 10846928735012546469894) (lf 127007083520135) (lf 130857387704518) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 123159530176596) (lf 4764917767) (lf 4764917767)) (lf 26941189333009) (lf 53331750395921) (lf 2040024)) (node (lf 679955) (lf 100617260679318) (lf 136903762043093) (lf 1144052860462039232)) (node (lf 499745) (lf 35738356260897) (lf 69825364451415) (lf 3227975)) (node (lf 1384489) (lf 468418346611163204) (lf 1941613) (lf 136349643374616))) (node (node (node (lf 22541666164743) (lf 139653010145376) (lf 22541666164743) (lf 22541666164743)) (lf 106114751783081) (lf 132505178546321) (lf 2072701)) (node (lf 5704458245) (lf 9224227824150620029082) (lf 136904298930329) (lf 3326221)) (node (lf 53330676293649) (lf 42336097181701) (lf 53332690051105) (lf 3293535)) (node (lf 96768365985928) (lf 745549) (lf 62129856897071) (lf 100066832859176))) (node (node (lf 110511187370119) (lf 3557187603) (lf 14430134419) (lf 69827176546398)) (node (lf 10256777044238822162438) (lf 8389107765) (lf 16846119067) (lf 3309861)) (node (lf 12148088997) (lf 47834058006599) (lf 15839543460) (lf 3260783)) (node (lf 7315234853) (lf 14832771277) (lf 1144046262788341966) (lf 123157382692916)))) (node (node (node (node (lf 565253) (lf 136352327729216) (lf 565253) (lf 565253)) (lf 11879702695) (lf 16040714439) (lf 811091)) (node (lf 26940249612297) (lf 1499191) (lf 119311441748167) (lf 16980582641)) (node (lf 972865490711134344) (lf 11732696719070832541742) (lf 139103053766869) (lf 3244351)) (node (lf 96218610196615) (lf 127008023044231) (lf 1071983720075411622) (lf 136349106503696))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (lf 35737416605737) (lf 62128917192721) (lf 8389615675)) (node (lf 12013756563) (lf 4228358203) (lf 123709622509721) (lf 3162371)) (node (lf 761917) (lf 35738289143840) (lf 12913288357382577635406) (lf 3162443)) (node (lf 57727112224777) (lf 468418346611146760) (lf 1639371844329504812) (lf 1474612))) (node (node (node (lf 40133852209157) (lf 139653412798566) (lf 40133852209157) (lf 40133852209157)) (lf 106114751766697) (lf 8855446076609772716176) (lf 563017030879117372)) (node (lf 696373) (lf 68723839311931) (lf 9150593986187708924056) (lf 3227927)) (node (lf 123708011454617) (lf 1459212463857246212) (lf 53332622934048) (lf 3195235)) (node (lf 163831125229612) (lf 1794255) (lf 69826438291503) (lf 117659019165736))) (node (node (lf 92919001325701) (lf 12282405043) (lf 6241820741) (lf 17114816751)) (node (lf 118207768879239) (lf 139100906021045) (lf 68725987057755) (lf 3260711)) (node (lf 11611185285) (lf 47833655336967) (lf 1892455) (lf 3252619)) (node (lf 11879686309) (lf 13758931085) (lf 62129856946257) (lf 139650057355316))))) (node (node (node (node (node (lf 155655) (lf 123157516910646) (lf 155655) (lf 155655)) (lf 15906218149) (lf 6376005711) (lf 508967238281003088)) (node (lf 110512261177481) (lf 12550824083) (lf 118761551708356) (lf 1148555359906676926)) (node (lf 963853893275631750) (lf 1135012671898730668) (lf 53332555767885) (lf 3244331)) (node (lf 25841275035655) (lf 12027736546106405347334) (lf 61029808136231) (lf 3342715))) (node (node (node (lf 13221798021) (lf 123158724870216) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 1712209) (lf 2056403)) (node (lf 2951695242168969052172) (lf 34088551858214) (lf 999917878962176198) (lf 16980385985)) (node (lf 1270064576834265106) (lf 140200686117039) (lf 1135030266232520908) (lf 3178821)) (node (lf 127005875364007) (lf 1646665) (lf 66527500754985) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 136353804124246) (lf 11208417415) (lf 11208417415)) (lf 35737416572945) (lf 132505178595529) (lf 17114833147)) (node (lf 434195) (lf 8254906427) (lf 136904298930389) (lf 3252619)) (node (lf 6509830169) (lf 12953575585) (lf 140202699612375) (lf 3342667)) (node (lf 468400752277356552) (lf 972891882211819716) (lf 16980484301) (lf 1753174))) (node (node (node (lf 40134926082057) (lf 139654620758136) (lf 40134926082057) (lf 40134926082057)) (lf 106114751733905) (lf 6107619411) (lf 16980484285)) (node (lf 30238247673863) (lf 4362575925) (lf 8255168603) (lf 3326235)) (node (lf 29139809902597) (lf 117111478853765) (lf 8302034753247350751392) (lf 3178861)) (node (lf 1417261) (lf 7315529805) (lf 132507192058063) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 139650191573046) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 5302181903) (lf 16175194349)) (node (lf 9887797121270329483268) (lf 32988906012708) (lf 52232641470535) (lf 17114833089)) (node (lf 1677910025) (lf 35738356211759) (lf 6510321741) (lf 3178801)) (node (lf 56627600613383) (lf 113812943986823) (lf 495453140528185382) (lf 100065222246416))) (node (node (node (lf 2617319431) (lf 138551887888456) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 53331750395977) (lf 1728691)) (node (lf 1204243) (lf 100617327796375) (lf 999917328870719638) (lf 16175079617)) (node (lf 4093911067) (lf 1144019321196298414) (lf 53332690001999) (lf 3342661)) (node (lf 1035923583082487942) (lf 44535120453641) (lf 62129453998121) (lf 123155503644696))) (node (node (node (lf 1122313) (lf 131956428636256) (lf 1122313) (lf 1122313)) (lf 91880723694654925561987088) (lf 114912724066449) (lf 17114816699)) (node (lf 434201) (lf 16845873339) (lf 136903762026649) (lf 3350935)) (node (lf 35736342700049) (lf 869299194305052832) (lf 1144037465621446862) (lf 3277139)) (node (lf 792726454291169416) (lf 972891882211819656) (lf 1957999) (lf 2031736))) (node (node (lf 84122371432583) (lf 1466419) (lf 14698586323) (lf 69827243663455)) (node (lf 47832446984199) (lf 8389140541) (lf 16846135515) (lf 3195173)) (node (lf 99517413531813) (lf 14295801989) (lf 15906660517) (lf 3162479)) (node (lf 7315267629) (lf 7315628109) (lf 140203773452463) (lf 109963242962996)))) (node (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 14027448519) (lf 1007715)) (node (lf 113811198713999) (lf 12148162724) (lf 51682885648406) (lf 17114734817)) (node (lf 119307280507017) (lf 69823216672815) (lf 8389369941) (lf 3309875)) (node (lf 10847144907794660253702) (lf 127008023109831) (lf 130857387704486) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 126458065109076) (lf 4765048839) (lf 4765048839)) (lf 62125695688745) (lf 62128917192777) (lf 2056315)) (node (lf 3422740499) (lf 104465886920854) (lf 119311441764505) (lf 1144052859925168320)) (node (lf 761889) (lf 35738356162593) (lf 69825364418639) (lf 3260743)) (node (lf 26940786663461) (lf 360328107062231048) (lf 68727060930637) (lf 138548666662936))) (node (node (node (lf 40133852209159) (lf 131956831289446) (lf 40133852209159) (lf 40133852209159)) (lf 132503030849705) (lf 8855446076609906966728) (lf 68727664902236)) (node (lf 5704687641) (lf 1548349) (lf 136903761928345) (lf 3211535)) (node (lf 10625756967207516176400) (lf 46734143692805) (lf 53332689952801) (lf 3318163)) (node (lf 385069) (lf 181425459019852) (lf 69826572574799) (lf 105564391079976))) (node (node (lf 110512261111943) (lf 3959873587) (lf 14698569875) (lf 69827176546366)) (node (lf 100615582834835) (lf 8389107757) (lf 9224371956933029675162) (lf 3326245)) (node (lf 11342749829) (lf 56630151028807) (lf 15168209060) (lf 3285391)) (node (lf 7315365933) (lf 15906513101) (lf 1080995317645164718) (lf 126455917625396)))) (node (node (node (node (lf 4630814725) (lf 138551351017536) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 13893165199) (lf 811059)) (node (lf 44532435656713) (lf 34638307680295) (lf 119311441748119) (lf 16980582625)) (node (lf 118757994471574) (lf 106115691405495) (lf 123709890928845) (lf 3277119)) (node (lf 127005338443943) (lf 1035945575865450695) (lf 66528037642343) (lf 139647641436176))) (node (node (node (lf 13355786375) (lf 139652204838996) (lf 13355786375) (lf 13355786375)) (lf 26941055115281) (lf 101553310987325458780586000) (lf 8523833435)) (node (lf 945853788618670227) (lf 4094124083) (lf 136903762043081) (lf 3187075)) (node (lf 414364153214615564) (lf 35738289045536) (lf 123710025195735) (lf 3195211)) (node (lf 216195324652584968) (lf 114912455614661) (lf 1639378441399271468) (lf 1490998))) (node (node (node (lf 40134925950981) (lf 136355548954736) (lf 40134925950981) (lf 40134925950981)) (lf 97318390276241) (lf 1728595) (lf 68726725247036)) (node (lf 5704687621) (lf 4094124085) (lf 1794139) (lf 3277079)) (node (lf 123158188531856) (lf 117111747322053) (lf 436900847076114464) (lf 3228003)) (node (lf 1433773) (lf 14631420108) (lf 13503521126143398363182) (lf 123156577386536))) (node (node (lf 110511187370117) (lf 12550840499) (lf 50583239802948) (lf 17114718399)) (node (lf 118209782161559) (lf 106115557138605) (lf 6510321755) (lf 3309863)) (node (lf 12148056197) (lf 56629748359175) (lf 61029942616135) (lf 3187075)) (node (lf 12685025453) (lf 15906611405) (lf 62129856946225) (lf 105565330604086))))) (node (node (node (node (node (lf 141838207991812) (lf 126456051843126) (lf 141838207991812) (lf 141838207991812)) (lf 15906349229) (lf 7449747535) (lf 508967238281003056)) (node (lf 110512261243017) (lf 837769598330101906) (lf 120960574963908) (lf 17114833145)) (node (lf 963870385950048390) (lf 1564735) (lf 68725987057749) (lf 3260715)) (node (lf 56628003282983) (lf 12027736550504854511622) (lf 495453140528414790) (lf 83572547584016))) (node (node (node (lf 882795696314450053) (lf 126457259802696) (lf 882795696314450053) (lf 882795696314450053)) (lf 12819226767) (lf 53331750412361) (lf 2056371)) (node (lf 7674638247921714299016) (lf 34088551858198) (lf 999917878962176150) (lf 16712081633)) (node (lf 14631002258) (lf 140200551866551) (lf 1826911) (lf 3195205)) (node (lf 127005338427527) (lf 44535120453701) (lf 57731273269289) (lf 109961363914776))) (node (node (node (lf 13355901063) (lf 138552827412566) (lf 13355901063) (lf 13355901063)) (lf 62126769446953) (lf 123709085573265) (lf 16980599003)) (node (lf 696339) (lf 8254873627) (lf 123709622493337) (lf 3260675)) (node (lf 4362346513) (lf 12953559217) (lf 140202699579599) (lf 3178833)) (node (lf 97318121808009) (lf 7969930299079227113608) (lf 16980484269) (lf 1835104))) (node (node (node (lf 79790579942186610048679940) (lf 139654889193596) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132504104607913) (lf 5839151123) (lf 16980353213)) (node (lf 47830433718279) (lf 68723839311925) (lf 8255135771) (lf 3211553)) (node (lf 29140078338053) (lf 13490495621) (lf 1859683) (lf 3244397)) (node (lf 3288703013) (lf 6241755205) (lf 132507192058031) (lf 139649252048936)))) (node (node (node (node (lf 9798992004) (lf 109964048269376) (lf 9798992004) (lf 9798992004)) (lf 4228259887) (lf 7449862223) (lf 16175194321)) (node (lf 112161729937549) (lf 103915996995749) (lf 52232641470487) (lf 17114800369)) (node (lf 2214797321) (lf 69823350956087) (lf 8389402717) (lf 3211569)) (node (lf 56628540203047) (lf 127008023060679) (lf 127008828350631) (lf 105562780467216))) (node (node (node (lf 4764803079) (lf 139651399532616) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 62127843418185) (lf 137454121795762)) (node (lf 188435) (lf 104465887019174) (lf 123709622509781) (lf 1144052860462170336)) (node (lf 499739) (lf 1581121) (lf 69825498701911) (lf 3162439)) (node (lf 1035927981128999046) (lf 57729796874309) (lf 66527500509225) (lf 126454038577176))) (node (node (node (lf 22541129293831) (lf 136354475212896) (lf 22541129293831) (lf 22541129293831)) (lf 91882494582086001678942224) (lf 123709085556881) (lf 16846119099)) (node (lf 696345) (lf 12550824091) (lf 136904298930377) (lf 3178761)) (node (lf 53328528744465) (lf 1613893) (lf 1843297) (lf 3211615)) (node (lf 92919873962120) (lf 972891882211803272) (lf 69826572574823) (lf 2064508))) (node (node (lf 110510650499207) (lf 3691421747) (lf 14295916691) (lf 69827243532351)) (node (lf 10256632912558071889926) (lf 4094074925) (lf 14832853147) (lf 3227941)) (node (lf 11611218085) (lf 954875284611965060) (lf 15906414757) (lf 3211631)) (node (lf 4094009381) (lf 7315496973) (lf 131407143362735) (lf 116560312827956)))) (node (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (lf 4228243471) (lf 16040730831) (lf 1007699)) (node (lf 113261375774854) (lf 103366241173668) (lf 47834259308566) (lf 17114734785)) (node (lf 119307817394313) (lf 11732417495893935570990) (lf 8389369933) (lf 3162431)) (node (lf 10847144912193109417990) (lf 118211393151111) (lf 127008761233574) (lf 126453501706256))) (node (node (node (lf 9597689991) (lf 131955623329876) (lf 9597689991) (lf 9597689991)) (lf 35737416622097) (lf 53331750363153) (lf 8523849851)) (node (lf 12013723795) (lf 855784546461073558) (lf 123709622509769) (lf 1144050660901912768)) (node (lf 499725) (lf 35738221944865) (lf 12913153249393756520526) (lf 3293511)) (node (lf 22542605918217) (lf 468414498119122952) (lf 68727060930605) (lf 139648178307096))) (node (node (node (lf 40134925950983) (lf 136354877866086) (lf 40134925950983) (lf 40134925950983)) (lf 106114751783057) (lf 8855446076609906966672) (lf 68727664902204)) (node (lf 434181) (lf 35738222026805) (lf 9150593986187843240136) (lf 3244303)) (node (lf 106113677861009) (lf 46734412128261) (lf 53332622934096) (lf 3342687)) (node (lf 483373) (lf 1695949) (lf 69826572574767) (lf 109962437656616))) (node (node (lf 84122371432581) (lf 3691405331) (lf 981902380739747986) (lf 69827176415294)) (node (lf 118207768879251) (lf 106115557187765) (lf 1810525) (lf 3211559)) (node (lf 99517413499013) (lf 43435608825863) (lf 129757540286628) (lf 3309935)) (node (lf 7315234829) (lf 14832738501) (lf 1144046262788145326) (lf 131953475846196)))) (node (node (node (node (lf 9463472261) (lf 139650862661696) (lf 9463472261) (lf 9463472261)) (lf 16040468655) (lf 16040845519) (lf 679987)) (node (lf 44533509529617) (lf 34638307680279) (lf 122610110881943) (lf 16980582593)) (node (lf 118757524684936) (lf 140200686117051) (lf 139103322218709) (lf 3309887)) (node (lf 100616656707719) (lf 963883583378350214) (lf 62129454243913) (lf 1245208))) (node (node (node (lf 10134610055) (lf 123159664394326) (lf 10134610055) (lf 10134610055)) (lf 62125695672361) (lf 101553901283135817486237712) (lf 8523833403)) (node (lf 204819) (lf 8254890043) (lf 119311441666201) (lf 3195139)) (node (lf 1318945) (lf 35738154827808) (lf 123710025162959) (lf 3244363)) (node (lf 468400752277372964) (lf 110514274869385) (lf 16980517101) (lf 1572928))) (node (node (node (lf 22541666230281) (lf 138554572243056) (lf 22541666230281) (lf 22541666230281)) (lf 132503030833321) (lf 5839167571) (lf 16980599021)) (node (lf 1237015) (lf 68723570860085) (lf 6376104027) (lf 3326231)) (node (lf 1351717) (lf 13758963909) (lf 53332622835744) (lf 3309923)) (node (lf 1532077) (lf 1679437) (lf 13503584177088541343790) (lf 126455112319016))) (node (node (lf 110512261111941) (lf 12148170899) (lf 121510599237843) (lf 17114587327)) (node (lf 118209782145171) (lf 139101174472885) (lf 68725718605909) (lf 3326247)) (node (lf 810742502202318980) (lf 56630687948871) (lf 61029808365639) (lf 3195259)) (node (lf 15906250925) (lf 15906480269) (lf 62129856716849) (lf 109963377180726))))) (node (node (node (node (node (lf 1106053) (lf 131953610063926) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 6375989319) (lf 508967238012370992)) (node (lf 7379382255801213173892) (lf 1482805) (lf 120960776315076) (lf 17114833137)) (node (lf 1253401) (lf 35738356244535) (lf 6510321749) (lf 3309867)) (node (lf 30239321546759) (lf 118211393167559) (lf 495453140528414758) (lf 1179664))) (node (node (node (lf 1105927) (lf 131954818023496) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 62127843434569) (lf 1859795)) (node (lf 7674638256168252850316) (lf 30239925518358) (lf 972895731106496662) (lf 16712081601)) (node (lf 14631256219) (lf 140200551833775) (lf 53332690034775) (lf 3227973)) (node (lf 127005875298439) (lf 40136939708425) (lf 66528037642313) (lf 116558433779736))) (node (node (node (lf 13356032135) (lf 139652339056726) (lf 13356032135) (lf 13356032135)) (lf 62125695639569) (lf 123709085556937) (lf 16980598971)) (node (lf 5704687635) (lf 4501284810151336230938) (lf 136903762026697) (lf 3293443)) (node (lf 6509830161) (lf 12953559201) (lf 1144037465621479638) (lf 3211601)) (node (lf 792726454291169416) (lf 936859236700815496) (lf 15906480301) (lf 1884262))) (node (node (lf 79791760533807327459983364) (lf 132503030800529) (lf 12470404365078758055954) (lf 1139548160517701820)) (node (lf 47832447000599) (lf 4362575917) (lf 4501428942933745877018) (lf 3244321)) (node (lf 1315075283132653572) (lf 14295867589) (lf 23757373539) (lf 3309933)) (node (lf 4094042157) (lf 7315497029) (lf 140203907735727) (lf 100067638165556)))) (node (node (node (node (lf 1089541) (lf 116561118134336) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 7449731087) (lf 16175177905)) (node (lf 112161729912964) (lf 103366241173668) (lf 52232641372183) (lf 17114800353)) (node (lf 17593863946248) (lf 69823350956079) (lf 68725718556749) (lf 3326257)) (node (lf 56628540137479) (lf 118210990497927) (lf 131407143297191) (lf 109960827043856))) (node (node (node (lf 2617434119) (lf 117661971955796) (lf 2617434119) (lf 2617434119)) (lf 35737416622121) (lf 62128917192781) (lf 2039929)) (node (lf 417811) (lf 104465887019158) (lf 119311441764553) (lf 1144052860462170304)) (node (lf 761883) (lf 35738356260913) (lf 69825498701903) (lf 3211591)) (node (lf 1035927981531652230) (lf 44535120437257) (lf 13282196226605860044840) (lf 131951596797976))) (node (node (node (lf 40133315338247) (lf 138553498501216) (lf 40133315338247) (lf 40133315338247)) (lf 91882494649641645491191824) (lf 132506252353737) (lf 1144052860663316666)) (node (lf 3556974597) (lf 16845856923) (lf 123709622395033) (lf 3211529)) (node (lf 53330676293657) (lf 46734412161093) (lf 53332690051153) (lf 3277151)) (node (lf 96768366002312) (lf 647245) (lf 62129856897103) (lf 2080894))) (node (node (lf 92919001325703) (lf 3959857203) (lf 14698602707) (lf 69826438225983)) (node (lf 10256777027746147745798) (lf 68723570810925) (lf 14967070931) (lf 3260709)) (node (lf 99517145063557) (lf 1630279) (lf 15839543492) (lf 3244399)) (node (lf 3020201997) (lf 14027432133) (lf 140203773255855) (lf 117659824472116)))) (node (node (node (node (lf 303109) (lf 131954281152576) (lf 303109) (lf 303109)) (lf 7449600047) (lf 14966972615) (lf 1007667)) (node (lf 1187857) (lf 12617949348) (lf 51682885550102) (lf 17114603713)) (node (lf 87971199107208) (lf 11732696719620923932718) (lf 123709890978005) (lf 3211583)) (node (lf 100617059377319) (lf 127007486173319) (lf 130857387475110) (lf 131951059927056))) (node (node (node (lf 10134560903) (lf 136353669906516) (lf 10134560903) (lf 10134560903)) (lf 62126769446959) (lf 62127843385361) (lf 8389615707)) (node (lf 14161207443) (lf 1531963) (lf 136904298930391) (lf 1135043461647171776)) (node (lf 761869) (lf 35738289143856) (lf 12913288357932669026382) (lf 3342663)) (node (lf 26940786663433) (lf 468418346611163144) (lf 62129722466349) (lf 1376296))) (node (node (node (lf 40133315338245) (lf 138553901154406) (lf 40133315338245) (lf 40133315338245)) (lf 132504104607919) (lf 8855446076609906933904) (lf 68727664771132)) (node (lf 696325) (lf 4362575931) (lf 8265118743802991411352) (lf 3211543)) (node (lf 123705863905425) (lf 1459208065542299652) (lf 436900847076114464) (lf 3162467)) (node (lf 483375) (lf 1794253) (lf 69826438291535) (lf 116559507521576))) (node (node (lf 110510650499205) (lf 11289668611578937106450) (lf 1744981) (lf 69826371108926)) (node (lf 100615582834823) (lf 139101174472891) (lf 53332555817045) (lf 3227943)) (node (lf 12148121765) (lf 56630687899719) (lf 15839297700) (lf 3342703)) (node (lf 3984766962290204639244) (lf 15906480325) (lf 1974385) (lf 138550545711156)))) (node (node (node (node (lf 11074084997) (lf 116561655005256) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 16040714383) (lf 67076786634802)) (node (lf 1771031555610981269512) (lf 30239992635415) (lf 119311441649815) (lf 16980517089)) (node (lf 972865490711134344) (lf 106115691372719) (lf 139103053717709) (lf 3326271)) (node (lf 127005875314855) (lf 1035941177416278150) (lf 62129454243881) (lf 92369177608216))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 35737416605713) (lf 101553901350691461298487312) (lf 8255135803)) (node (lf 3556974611) (lf 4228341811) (lf 136903762043033) (lf 3219847)) (node (lf 2214797329) (lf 12953575613) (lf 140202833862871) (lf 3260747)) (node (lf 468396903785332744) (lf 119310502125705) (lf 16175177933) (lf 1638472))) (node (node (node (lf 40133852274697) (lf 139654083887216) (lf 40133852274697) (lf 40133852274697)) (lf 106114751766673) (lf 6107603027) (lf 139105067180221)) (node (lf 30238247673875) (lf 8389107771) (lf 6241869907) (lf 3244315)) (node (lf 29140078370853) (lf 112713432342661) (lf 53332488618016) (lf 3342691)) (node (lf 1532079) (lf 5436448837) (lf 13503584176538181550126) (lf 131952670539816))) (node (node (lf 92919001391241) (lf 12550856883) (lf 990910679573217476) (lf 140204578824415)) (node (lf 118209782145159) (lf 139101174472877) (lf 6241869909) (lf 3162411)) (node (lf 1368103) (lf 56630687883271) (lf 61029808365607) (lf 3219847)) (node (lf 12684992677) (lf 1695823) (lf 62129722695761) (lf 116560447045686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1242433c3770921 0x201a434c37d0a56 0x32435c8050b36 0x9e4157486d80ea) (w 0x21c631a867490df 0x11ea439c45d0925 0x78243ac6530c2a 0x19d218ec31d0646)) (q (w 0x1ec00643238c2a 0x1514251487780e2 0x162430d82a690f3 0x21f61bb849690f7) (w 0x76418981810545 0x1b0c374870302ce 0x1435c86c10d76 0x2206314859290ff))) (q (q (w 0xa52441c5cd0ce5 0xa92442c62b02e2 0x187424948878c2e 0x222e13682a49113) (w 0x223629e83870951 0x1be2447c3630905 0x16f43fb46f98ee6 0x131c40748918fea)) (q (w 0x207a449c819101a 0x20da44ac4cb09a6 0x225644a88290992 0x1ec43d284c70f4d) (w 0x1a1440d4895912a 0x1a7440e48978d22 0x1cea44bc89710ca 0x5643e248998efe)))) (q (q (q (w 0x20c244ec11f1137 0x207a44fc8230992 0x227e44f84cf098a 0x228641184bd1079) (w 0x228425c84cf1041 0x228e0ac87bc9143 0x229640684c9101d 0x48a453c19f0b29)) (q (w 0x129a162c4e5058a 0x185433844e5871a 0x11fa455c4911153 0xe3c254435b86b6) (w 0x22be1868674915b 0x782458c6d701d9 0x1b5c07748b382d6 0x22de12c81e0916b))) (q (q (w 0x22e627a85b10ccd 0x185c13786710631 0x1c1c3a987409177 0x78245ec1d907a6) (w 0x67415845e78bce 0x230613e8290917f 0x103e205840f1155 0x1c22461c38f0019)) (q (w 0x1202384c1d90d96 0xc8c24848c588d2 0x23260ce82b2918f 0x1b62465c3050675) (w 0x1b2c36e46d98ef2 0x23360fc81e08dbb 0x233e25e84d31085 0x233c41484bf1041))))) (q (q (q (q (w 0x2346140800c919f 0x782469c1970565 0x14143d948d5864a 0x236613281d091af) (w 0x19d2456c53b1159 0x191427948db8c76 0x1c1e38381d889e7 0x67c1c888d10561)) (q (w 0x237e191849291bb 0x238607c80f50019 0x3cc00648e38f86 0xdac00648e581ee) (w 0x1434178865691cf 0x23ae1b383da91d3 0xcea476c3610905 0x23c618688ef848a))) (q (q (w 0x1a1434c88471082 0x23d62d8857091e7 0x120a47bc081023d 0x18d432b48f986d6) (w 0x23f61f9856e91f7 0xcea47fc45307de 0xd9c23f4901861a 0xc34151490387b6)) (q (w 0x87c10c834a920b 0x242617288fa920f 0x1722485c68d1075 0xd842b9490d87ee) (w 0x244623583da921f 0x18c2326c64d0c59 0x77c3274913898e 0xf4c44c876c922b)))) (q (q (q (w 0x22ba48cc5db122f 0x2476482891b8c2e 0x1843c2491f8a5a 0x248e3bc86c09243) (w 0xd62492c0050e06 0xf4c39c86bb0e46 0x15cc10185c8924f 0x80c0e849298ade)) (q (w 0xa5a495c5c903fa 0x24b60b885710cc6 0x24be17c830103c1 0x248c39e49318522) (w 0x22c2491c3d3000a 0x1afe00286bd0d7e 0x24a2458c8b30525 0x9b4145493386d6))) (q (q (w 0x24de13c8292926b 0x78249cc52d0921 0x170c2b7493b84f6 0x24fe13682a2927b) (w 0x2524a0c177051d 0x1b2c36440958442 0x7f4307890c8443 0x5c42b881d10ae6)) (q (w 0x1b2647a86528c1f 0xd5a365c27f0c59 0x1ce447ac6bb0e46 0x9fc0f0490d87a6) (w 0x251622e84909287 0x24fa4a3c6350ca5 0x170c1ed4949861a 0x25364a288109297)))))) (q (q (q (q (q (w 0xce24a7c4330abd 0x192c0f0495185ca 0x53c172833c92a7 0x16ac12281c092ab) (w 0xeda4acc06312af 0x18c4adc5ab0866 0x257e07387ba92bb 0xa9a4b0c0e7092d)) (q (w 0x14b44b0496384da 0x19524b2c80712c3 0x10cc2ae49678b6a 0x25ae116833c92d3) (w 0x43a4b6c5ab0381 0x1b04002496f81ba 0x5742bb46c18d86 0x21d24b8c5b10d87))) (q (q (w 0x15c42b985b1069a 0x25d6169865692e7 0x25324bbc14f11e1 0x43a4a6c8110a5a) (w 0x39c24a497980ba 0x25f629687c292f7 0x19324bfc3ef06d9 0x8c0be498188de)) (q (w 0x261638487769307 0x16e24c3c3e70ca5 0x1ce435d89898ec6 0x250c157498b87a6) (w 0x9e4147498d8346 0x264613e800c931f 0x1ee24c9c19b03c1 0x24940ec499581a6)))) (q (q (q (w 0x26564ca879c924b 0xa5c148817b1321 0x26660bb898e932f 0x844cdc3f706d9) (w 0x5c430785710ae6 0x267e35387bc933b 0x157a4d0c94f0fbd 0x10cc1d849a3886a)) (q (w 0x1c0e38181d8934b 0xed24d3c61b0545 0x1cf41e949a980c6 0x26ae17a81e08e7b) (w 0xa5c148816f1321 0x189416588b09323 0x26b621a879a9163 0x11ec4d7c6150cad))) (q (q (w 0x26ce2e385709363 0xdb2495c0211255 0x257440b49b58046 0x1eda4dbc80d0fa6) (w 0x7fc14849b992b2 0x26f637481669377 0x26fe00286b90d76 0xa124e0c14f0f79)) (q (w 0x10e43c740b98172 0x171433342858866 0x27162e285709387 0x19d24e3c2e30679) (w 0x26740d449c98c2e 0x1aec35c80049397 0x1ae24e6c0e30d77 0x156235cc00511ea))))) (q (q (q (q (w 0x50c2ac48f58a0e 0x27462968944939f 0x15624e9c0dd092d 0xbac32d49d58a4a) (w 0x276613c829093af 0x1e724edc6910f79 0x38c08749dd819a 0x278634e87bc93bf)) (q (w 0x1f3a4f1c7170629 0x247c3dd49e58d0a 0x27a622e849493cf 0x26124f5c0e70f85) (w 0x19d410b85db0612 0xe243df49ed8ce2 0x27c625887c293df 0x12024f9c9dd0f81))) (q (q (w 0x14641ed49f589ea 0x120c24083f513ef 0x27de28f89f693f3 0xe4c258846913f1) (w 0x2564410497d92fa 0x256640888410fb2 0x67c0bf89b913dd 0x1b2a4dcc047073a)) (q (w 0x26da4f7c1e10cba 0x26de26386990d3a 0x131c4db89b90f91 0x27cc34c836f0962) (w 0x26de318819f0f3a 0x5fc4be891d0f75 0x26dc4f9869d0f7a 0x24bc4c8497d93ca)))) (q (q (q (w 0x9e449849b78336 0x8400649318352 0x744315827d090a 0x26440b581fb0526) (w 0x27ce236800c9373 0x24ec149862d02de 0xf541ec85231372 0x22c425884c7073a)) (q (w 0x16340cd89910c62 0x5ec00648b1808e 0x26e6316846d1323 0x27ee24a861d054d) (w 0x344fec36b0ae5 0x2806149827d13ff 0x1634500828d1371 0x187424a4a01808e))) (q (q (w 0x281607389fa9407 0x193c348868d12b2 0x1e740bf836f1402 0x77c2a6897d1162) (w 0x11c489839d07b2 0x18c24acc1a30f76 0x25664ac8a018962 0x265a503c0230019)) (q (w 0x26e24acc04712b2 0xa440ff81e10596 0x25640d48279126e 0x1634023854d1162) (w 0x22c64ee87c112fa 0xa9a4acc0cb0f39 0x14b42aa497d81ba 0x282621987be9373))))))) (q (q (q (q (q (q (w 0x11fa505c3610799 0x18c3db4a0d86c2 0x282650487c8941f 0x28463ec852d0fc9) (w 0x284e23682810c59 0x1ee250ac52d0ab1 0x22c64588a1792b2 0x28663fd819f0fa5)) (q (w 0x22c450dc4cb0c61 0x117449c87f8943b 0x1fb43fb87ef0d0a 0x18c425f8a1d06de) (w 0x27443ff47ed9162 0x23ca48fc7cf123e 0x1843c880a9027a 0x210440089570096))) (q (q (w 0x18bc48f88cf0fb2 0x233e3428699097e 0x233c407894d112d 0x26dc49882190346) (w 0x104c1b7817f0d3a 0x134c25f839d0836 0x106e45880470c62 0x225e41c89d1112d)) (q (w 0x76c0ef8303132d 0x225c4ce832d0352 0x225e2c6804706de 0x21bc31680f308e9) (w 0x7fc0f082c90596 0x9e40d189370522 0x1fb420d8845112e 0x12fc269839d07b2)))) (q (q (q (w 0x22c42c680470c62 0x12fc318441b943a 0x27ba44bc8b10fdb 0x242b889c508ea) (w 0x18b2467c36d0046 0x5f413f800908ea 0x15cc32e85c503c2 0xa1c3e688cf0ade)) (q (w 0xe741ec83d50346 0x67c2c68897008e 0x134c318441b8836 0x286c20d88b10cbb) (w 0x260c2b7441b9162 0x1f0c0bf89e6919f 0x27944f088970836 0x23ce10285c88837))) (q (q (w 0x1f0a20dc41b0f99 0x176a48fc631097e 0x274448f4931930a 0x1f024a6c8b106de) (w 0x261645889579436 0x11a4252494d929a 0xb3c166862c933b 0x16d41778654859f)) (q (w 0x25364a687ce936f 0x22661e988990e99 0xc9434149e78a72 0x27be0ef864b0352) (w 0x1e1a50ec0850241 0x90c19e4a1f82a2 0x157c21c87869443 0x25364ed894c9447))))) (q (q (q (q (w 0x1f224c2c0d91309 0x10cc2aa4a258866 0x26164c287b8944f 0x2514514c52d0f9d) (w 0x26ae17d89aa9457 0x27bc516c1ff0605 0x11c0cf893713b2 0xa4a4f7c6910b1e)) (q (w 0x77c1814a2f82f6 0x28ce1968a3183b6 0x17dc35989ef1395 0xcb420b854d0b1a) (w 0xe7420d86511466 0x11c44b863109a6 0x25344588a1b130a 0x20d450a890a93df))) (q (q (w 0x106c286814913de 0x286c44b882f129a 0x16c432d490b9162 0x1a0c359861113df) (w 0xb4c19686510c4a 0x28d64c882929467 0x24a43468a2b0f85 0x28cc51a800906da)) (q (w 0x16341b78219043e 0x265c48585051436 0xf5420b8413129a 0x225c31884d3073a) (w 0x153432889851162 0x242e20d80470b1e 0x26344a6c0b708e9 0x78416582c90c5a)))) (q (q (q (w 0x163413c893703fe 0xf644cb890b1396 0x261431884d3073a 0x163402388971436) (w 0x106e20d86511162 0x5f22c6c5d50ce1 0xfdc2b848978b8e 0x24a44c185709163)) (q (w 0x1344318490b8b92 0x26161a684869307 0x1f124e5c5b10c09 0x28ae3e7868f0836) (w 0x25b2519c4690905 0x18642c2496d80c6 0x19c251bc495146b 0x15a42ca4a398b9a))) (q (q (w 0xc6c18f81e09477 0x28f62f581e08637 0x128a51fc53d0945 0x129a520c46f0a76) (w 0x32521c0fd08e2 0x1743c74a4581fa 0x1dfc3924a4780c6 0x11402382b08e4b)) (q (w 0x292e20c85f49493 0x29362eb85d91179 0x164a527c6190b11 0x6242c54a518ad2) (w 0x295601c811e94a7 0x295e090801f0525 0x195a52cc6130b09 0x18d43384a5b8a26)))))) (q (q (q (q (q (w 0x297e1b7859894bb 0xb245164a618b96 0x1252516c2930522 0x144c47d4a63949e) (w 0x299e19082ac94cb 0xa5a534c4ad1339 0x168c4124a6b803e 0x16c42ba4a6d8b5a)) (q (w 0x20cc22e883e94df 0x233610d88cc94e3 0x2972539c03b0b29 0x18a41474a758b9a) (w 0x29e61a683b894ef 0x1253dc6290525 0x1841dc42218442 0x29fe1bb849494fb))) (q (q (w 0xca2540c3770b15 0xc9c46a43298592 0x2a0e11182ac91ab 0x9e4437821f0561) (w 0x2a1e1b78490950b 0xca64378a850651 0xa4a544c3910795 0x14fc25249bb9376)) (q (w 0x5fc18282b29517 0x2a3e2e68604951b 0x1e5a548c5cb0d05 0x21ba549c2450486) (w 0x7e41344a9591aa 0x9e4194829083f3 0xca61698a6484d3 0x1e3a54bc32110dd)))) (q (q (q (w 0xab254cc827048e 0x10dc3c24a9b8086 0x2a7e28e8480953b 0xbde17f82f703c1) (w 0x120a17fc5690b21 0x18d43394aa18042 0x1e1c1758a209547 0xbac4044aa58f9a)) (q (w 0x2aa61758856954f 0x209a555c5b31219 0x412556c5ad0b52 0x252557c27904fa) (w 0x12d4446403f807e 0x2e616680b8812b 0x103a166c4b31465 0x9b445d440f8a66))) (q (q (w 0x1b1e3638004911b 0x1235ec6bd0009 0x1bfc0ec40058d8a 0x1bfe38081d88d8b) (w 0x9da0ecc70503b1 0x1c4c13b47018e22 0x1c1639c83d284ef 0xf4a388c73b07a5)) (q (w 0x1d041e947138e7e 0xf4e3a183d28e73 0x159a233c74b08cd 0x1d7c2b3473b8eb6) (w 0x1d063ac85668e7f 0x159a3a1c75d0acd 0x1e0c32045678eae 0x1d5e3be86408e97))))) (q (q (q (q (w 0x1c52320c7810c81 0x1dec39647158ef6 0x1d663bd876a8e5b 0x1c12362c77b0d89) (w 0x1dec2b347058ef6 0x1bae3bf86ea8acf 0x1bfa35ec77f0d79 0x1dfc38846ff8efe)) (q (w 0x1d063bf87408e23 0x1bb23abc77f0ead 0x1de437b46ed8ef2 0x1c9e3bc87268def) (w 0x1cea398c7790e61 0x1dcc377473b8ef2 0x1d6e3b987708ddf 0x12399c7730e65))) (q (q (w 0x1dcc0ec40058ee6 0x1c4e3b9871283b3 0x1cd2394c7530e51 0x1d4c3a447358ea6) (w 0x1d463a987508e93 0x1ce2363c7530d8d 0x1c8438f47398ea6 0x1bce39086f28e3f)) (q (w 0x1bf2371c7210dc5 0x1c8436846fd8e42 0x1c3e390870e8da3 0x196a390c98d0565) (w 0x13d4313875394de 0x282a3aec4870906 0xd941e6475f889e 0x1704181476b889e)))) (q (q (q (w 0xa5c149857104f6 0xa423b8c17114f6 0x189432589bb0606 0x5c413e82928ee7) (w 0x1dee46a82ae8ef3 0x125c23283790d81 0x92419d477d8926 0x1e0607b800c8eff)) (q (w 0x1e0e13c816f0525 0x121245dc9f30901 0x53c4a7498d869a 0x118422f89229417) (w 0x2ace21983b89563 0x249255ac5250955 0x78255bc1850316 0x1b0212fc25f04aa))) (q (q (w 0xc141a54ab981be 0x2af629488da9577 0x2afe214842f07a5 0x22e62af88b90c11) (w 0x2b0608782a10381 0x1b6a561c2450679 0x3c60788ac5800a 0x2b1e39c87670b75)) (q (w 0x37c564c2750549 0x2b3627b847a9597 0x13dc567c5290ab1 0x1eec19087ce89ef) (w 0x2b4e2a183da95a3 0x7e256ac61d0549 0x13ec5674ad7843a 0x2b660c48588959f)))))))) (q (q (q (q (q (q (q (w 0xd6a56dc38710f1 0x2f4363435b8a3e 0x2b7630b82a28a3f 0x180a56fc187054d) (w 0x10bc2af4ae18b62 0x2ae60718ab895c7 0x157a572c063021d 0x76438d4ae78a0a)) (q (w 0x2bae15c8ae9862e 0x195a576c4af0901 0x2bc616f8aef8c72 0x19ca522c0ff1489) (w 0x19da579c20d041e 0x2bca57ac20d041e 0x2b76106820b15ba 0x93c57bc6c50e15))) (q (q (w 0x1d16382874495f3 0xc441514afb887a 0x2bfe1c684a295fb 0x24ba57ec27315f9) (w 0x186c2c44b018446 0x83410582a89607 0x2c1e10682a2960b 0x2bba584c1e70cb5)) (q (w 0xc42c44b0b85b2 0x2c3e17e8294961b 0x2c46203840d0b09 0x2c32589c2fd13b1) (w 0xc141514b0d805e 0x2c5e1618316962b 0x263a58cc4250e79 0x1a844034b1b85fa)))) (q (q (q (w 0x1b0258ec8090ff6 0x2bb258fc73d017a 0x18f433a4aed88d2 0x205a591c3091643) (w 0x217a592c6870d16 0x2c9440e8b278d42 0x206c34a88649653 0x1642594cb2910ba)) (q (w 0x2cb62f08b2b871a 0xce2597c4690909 0x18c1db4b3185a6 0x157420286709667) (w 0xc2419c4b358a5e 0x2ce602889de966f 0x2c2259dc017037d 0x178435b4b0983d6))) (q (q (w 0x14942544b3d8d06 0x2d0606e8b3f86de 0x148a5a1c63d0ce5 0x21d25a2c48307ea) (w 0x195a5a3c3df07c6 0xb6459b4b498c6e 0x8bc11c8706966f 0x2d36187833a9697)) (q (w 0x2d3e2f281a30b25 0x12aa18cc71b0631 0x2c8c45e4b5188d2 0x4b609684e696a7) (w 0x199a5aac45f08f5 0x246c1524b578c8e 0x2d660c481be9237 0x2bfe257846915fd))))) (q (q (q (q (w 0x2d6e06e836f0951 0x195a0c1c1830381 0x14a439c4b5d85d6 0x14a439e4b5f8a5e) (w 0x117c5664b618a5e 0x11a4258848088bf 0x2d8e20c8682959b 0x157a5b2c5050ab1)) (q (w 0x14342ac4b678862 0x98412b81e096d3 0x986312829284af 0x2dae06e836f0955) (w 0xf6a5b6c5051011 0xba419e4b6f870e 0x246e186891a96e3 0x16542c882230351))) (q (q (w 0x1b422883ca96e7 0xf2c01083c296eb 0x2de60c481bc96ef 0x1dc1af844b0789) (w 0xd7e2e687c680ef 0x17d25bdc4710019 0x14c0874b7d882a 0x2c46588855c96ff)) (q (w 0x1d9a5c0c0330701 0x2e0e2dc83570e52 0xa8a5c2c1f30032 0xa9a5c3c30b031a) (w 0x1b1c55c8b89831e 0x16125c5c7070e06 0x2c445c6c4050802 0x2e3e11f833c9623)))) (q (q (q (w 0x128a5c8c1970559 0x172c2c34b938a86 0x195c31986130d06 0x16445158592972b) (w 0x19525cbc6691457 0x10641cf4b9985ca 0x146c28b83da9737 0x26263628988973b)) (q (w 0x199a5cfc4350ab9 0x740474ba18b7a 0x23d200ec0a70152 0xc3419c40a78292) (w 0x5fc06e82b29747 0x2e9e20b83a0974b 0x4825d4c0710019 0x14942484bab80f6))) (q (q (w 0x2ebe28e8486975b 0x15da5d8ca8d0ce5 0xe45394bb38b62 0xac401c811c94e7) (w 0x88c2c781aa976b 0x1d4090458f808e 0x2ee620b839e976f 0x2eee23884a7094a)) (q (w 0x47a5dec5cd0ced 0x1f725dfc06b01f2 0x4825e0c7d50b42 0xa5a5e1c11b006e) (w 0x840118121068e 0x2f1e53d8572978b 0x5fc527ca4f10cd 0x21f418280dd0566)))))) (q (q (q (q (q (w 0xddc2d088711793 0x17040bb85709797 0x2f3e2d387de979b 0x2f462c8841b0b25) (w 0x15ba5e9c5690ae1 0x89c5414bd58ad2 0x2f5e23484a69507 0x28ea5ecc361090d)) (q (w 0x2a6c4374bdb834e 0x15a45e84a9b84f2 0x2f7e2e9867097bb 0x2f8607080e50441) (w 0x2f8e39e83d30efa 0xdc4207c40f0821 0xd3423f44118ba6 0x2f9e25d863097cb))) (q (q (w 0x28324a0c2fb1281 0x13045ec4a0d8982 0x13e4293855897d3 0xba4584833c97d7) (w 0x2fbe2b4862c97db 0x281a5f8c1430abd 0x281e14b829104fa 0x14b40534bf3890a)) (q (w 0x2fde262848097eb 0x17a41c4c3890b21 0x2fee0b8829697f3 0x4725fec20302f9) (w 0xe341e44bff810a 0x300e37681669803 0x15da602c569121d 0x105c2534c0786c2)))) (q (q (q (w 0xfd42414c09894a 0x2d142404c0b8902 0x21e61c98878968b 0x22ba606c2430675) (w 0x9b430f4c0f8c6a 0x304e28d84869823 0x305625180450949 0x15c260bc3950951)) (q (w 0x17c0874c198b7a 0x306e1b0856e80bf 0x1d7260ec52d181d 0x30523aec28b02ba) (w 0x50419c4c1f8c46 0x111c1ae83c49843 0x30962e68aa29847 0x3d413e84710175))) (q (q (w 0x25445683da8177 0x22b607c8c16812b 0x2523b5c07b0ed5 0x1c407c838f1846) (w 0xe3e10385c8812b 0x15ca60bc46d11d9 0xc3419b4c238ad2 0x259e1748966984f)) (q (w 0x9b4614c30d0549 0x92421b86069857 0x30be2378c14985b 0x1392618c2450c0d) (w 0xd845ea44e588e2 0x30d60a483389867 0x73261bc39f0945 0x13245ec4c398342))))) (q (q (q (q (w 0x30ee282847a97b3 0x1292462c4b31189 0x189c2b74c3d88de 0x15cc5fe856e987f) (w 0x113c1e64c418c4e 0x31160cf81cc9887 0x2ed2623c071023d 0xc1419b4bb581ee)) (q (w 0x312e0bf85889893 0xf32626c3210565 0x147423f4c4f810a 0x314e0cf82b098a3) (w 0x152262ac0210239 0x14942b14c5787ae 0x316e37b819498b3 0x2cb262ec171126d))) (q (q (w 0x22241534b2d8ad2 0x12941cc8b7a98bf 0x2b44924b7b8952 0xa8c5c382a7060e) (w 0x318e10e85f498c3 0x31960b8827b051d 0x22f245bc251116d 0x642633c3110626)) (q (w 0x31a62c285890426 0xec2635c569114d 0x16cc216865307ca 0x31be0a7879c98db) (w 0x31c606380db0441 0xf6a639c5051361 0x214a63ac441088e 0xa9263bc5a10b4e)))) (q (q (q (w 0x2e4a63cc0e71112 0x18d4474446f88de 0x31ee17786569727 0x31f604284c90241) (w 0x214c63fc38d1475 0x59a640caad0b46 0x1b1c37680eb15be 0x196a641c7070e06)) (q (w 0x3216177828b03e2 0x3ac15380330929 0x32262008382990f 0x237e186852d11bd) (w 0x2c6a07fc0ff117d 0x68c52848bf82e2 0x322e398876e94a3 0xa4a454c8a90925))) (q (q (w 0x5dc4e24c8d8c56 0x11a425788ec991f 0x16c416986669923 0x157c304833d09ea) (w 0x324e124843902a2 0xec2595c5691655 0x14b43384c9587ce 0x14342af4c978c6a)) (q (w 0x326e17a8c649933 0x177264ec3a50aa9 0x10641ce4c9f922e 0x45a651c5931943) (w 0x172c3014ca580de 0x32a61b08484994f 0x2e5a655c0e718bd 0x133c50e4cad8bc2))))))) (q (q (q (q (q (q (w 0x45c04284d4943b 0x13d45d044d58236 0x140c5714ba188f6 0x32c61b78938995f) (w 0x2cd420086151271 0x32d6211855c9967 0x18a424b8a611151 0x14b415982ad01ba)) (q (w 0x32de03c812094c3 0x2a7a272c0f509c9 0xe3a65cc469095a 0x132460b438f87fa) (w 0x139625e84e49977 0x1daa3afc4c10ebd 0x190c3b9476b899e 0x2eee0058bba8ee7))) (q (q (w 0x320204ac4bd0129 0x9045b84c818b52 0x10462998410997b 0x115e22c83d508ad) (w 0x11662a383d90a95 0x10422a3c50f168d 0x5ac58d4411884e 0x147e064851e8a97)) (q (w 0x1e9258dca6d1781 0x187a490ca471242 0x3a414e82210e7e 0x124c438837906ee) (w 0x11ec22e83530922 0x1440df4a4788ba 0x39c4394b478316 0x1d9e3a487669783)))) (q (q (q (w 0x12521fac3f51369 0xddc070c46501c2 0xae415d82a2936b 0x8344d38586997f) (w 0xddc2c249a7841e 0xec422d898c9983 0x190c316498d8922 0x331601581909987)) (q (w 0x331e037819d0399 0x3326388874d0a6d 0x1ae41e984fd08f5 0x9d41534ccb8442) (w 0x261c23d4ccd81d2 0x84c2ef4ccf8a1e 0x251420183b699a3 0x7940b4494586e2))) (q (q (w 0x335607a811a99a7 0x335e26281590241 0x27f266cc223038d 0x33760b78cdb94f6) (w 0x18b266fca290f85 0x5c40e346798cf2 0x338e3bc800c99c3 0x6646714ce580de)) (q (w 0x26ac66e8ce519c2 0x33765fd82f5116e 0x1662670c1470f0d 0x10d44134a3d947a) (w 0x84c3034ce58872 0x18545ef4ce78416 0x181c0f58ac697bf 0x13842334ce98c06))))) (q (q (q (q (w 0x52e0a58b8e88cf 0xa94151802f01dd 0x10c02384a8971f 0xdc01d84a899d7) (w 0x29061c68a4099db 0x33be31d85310ce1 0xe0a678c8870ce5 0x14cc45e4cf38e6e)) (q (w 0x11141ed4cf58a62 0x189c2424445889a 0x15741f08558889b 0x1b1c37d819299ef) (w 0x33ee274854899f3 0x33f64108c05107d 0x164a67fc8810561 0x1b32680c569033e))) (q (q (w 0x1bdc0c84d038d76 0x10cc3034d058e06 0xcf41838b4a9a0f 0xdc41d84d098672) (w 0x5245b44d0b884a 0x343e219890c9a1b 0x3446153861b0b0d 0xc4c49f4d138312)) (q (w 0x3f42524d15831a 0x18a45374d1788e2 0x346603e800c94df 0x2a763d78a9d0f49) (w 0x26fa68dc0fb1339 0x15da4dfc28b002e 0x100c3014d1d82f2 0x124268fc5d30ce2)))) (q (q (q (w 0xc62690c53306e2 0xe642ca41d983b2 0x14ac293873c8633 0x349610785da9a47) (w 0xabc4a1c1971285 0x250c3bd4d278566 0x235434149438566 0x34ae103808c9a53)) (q (w 0x314696c34f1245 0xdc422e847b01ae 0x13242434d2f86f2 0x39c152436386c6) (w 0x337c4384d3184da 0x34d601d839c9a67 0x164269bc62b0905 0xe0a69cc593008e))) (q (q (w 0x1cf269dc73d0e62 0x3ec1584d3d8e76 0x15fe2bf82a29a7f 0x291e31a852d148d) (w 0x157a6a0c5070abd 0x16d445e4d43828e 0x351e0c481c09a8b 0xec26a4c66f0551)) (q (w 0xdbc2cb4d4b86ee 0x33ce1108cf29a9b 0x274e15a836f13a5 0x353e153861d12f5) (w 0x187a467c8cf0ae1 0x1cec30f4d5188ca 0x355607484929aa7 0x246a52ac04314a9)))))) (q (q (q (q (q (w 0xa8a48dc52d01ce 0x2b544bd4d579392 0x123c1544d5981ce 0x357613e828e9ab7) (w 0x357e16a82e10e11 0xcea6b0c32310cd 0x2c0c4824d63829e 0x88439b4d658312)) (q (w 0x22d635e88b49acf 0x19a527c377149d 0x3ac5314d039a06 0x1bb43814a6386fe) (w 0x18dc27e86529ad3 0x62458182a29ad7 0x35b62928d569607 0x1afa6b7c0630385))) (q (q (w 0x356c6ab4d71818e 0x356e0c4830d1aca 0x19526b9c047073d 0x14b44b44d758c6a) (w 0x35e61868c249aef 0x33026bdc4f91499 0x47a6bec8670c32 0x2fc5c54d7f80d6)) (q (w 0x360e0ae85749b03 0x2f2a6c2cab90e05 0x9bc1454bcb8a5a 0x362613982a29b0f) (w 0x19c26c5cafd15f1 0xd626c6c52f0bae 0x2d526c7c2210e56 0x1d1421f4d9189fa)))) (q (q (q (w 0xee41f2855e887f 0x2f7c24847458856 0x18c1dc4d938802 0x365e10881c09b2b) (w 0x366638181870d81 0xc146cdc245066d 0x367e23286c09b3b 0x368631b84dd0ca5)) (q (w 0x2afa6d1c10910e5 0x36962ac855d09f2 0x369e31c82dd0ca9 0x22f26d4c5d50e05) (w 0x1141ce4dab83ce 0x36be0f586029b5b 0x53c4a84db18c0e 0x36ce28689ce92a3))) (q (q (w 0x353a6dac5030abd 0x36de073802d0056 0x180a6dcc6ff0de9 0x36ee2d9865307c2) (w 0x1c1a6dccdb90325 0x220a6dec30f0612 0x11746674dbf94b2 0x370e01084869b83)) (q (w 0xaa21dec3bd0aed 0x7941454dc582fe 0x372630985869b8f 0x293a6e5c5cd1472) (w 0x14245b34a4f8312 0x373607586c096cf 0x298a6e7cc030e05 0x85c2c34dd1831e))))) (q (q (q (q (w 0x6cc1454dd38422 0x2e3a6eac337127e 0x12f45ff4ac5958a 0x2ffe0f98608971f) (w 0x1b02606c1511819 0xcc0e04dd781b6 0x181a6ecc383005a 0x36f26edc40d0806)) (q (w 0x70a6eec33d05ce 0x4c419b4ddf8036 0x101c24a4de18676 0x359e6b38c889bc7) (w 0x12526f2c0eb0441 0x379e5f0822106fe 0xf4c1ab84dd16a9 0xaec19b4de98e56))) (q (q (w 0x297213bc277057e 0x14cc2488deb8812 0x14cc6928b429bdb 0x2d226f7c7031b7a) (w 0x137458f4df189fa 0x70c10581949be7 0x1740e14df5837e 0x37de01981be80bb)) (q (w 0x19c26fcc717062d 0x1f126fdc6670c66 0x18e432a4dfd8d12 0x7040e981949bff) (w 0x6566fa8cd302d2 0x1f346fac6a30f89 0x380e1ef855e9c03 0x6fc31e85830ce5)))) (q (q (q (w 0x1bc46698b4b0666 0x7b433683369c0b 0x9dc2c081690c3e 0x1bc470281c10386) (w 0x9de20386c719e6 0xce42be82bb0c3d 0x2d2c6de863d1686 0xc343394e058472)) (q (w 0x1906320861e9c0f 0x1b1c37a86f10329 0xd3c6794e098d7a 0x356c154818707a6) (w 0x12542038531061a 0x329c3414e0b88ba 0x351c66981be994f 0x1b1c67986f10312))) (q (q (w 0x383e29883d29c1b 0x38460df8cd30381 0x1ae2709c34f07a5 0xaa270ac015074e) (w 0xcea70bccf10b06 0x37041e94ddd9bba 0x386629885330c6a 0x157a70dc3df0d71)) (q (w 0x113c1e14e1d829e 0x388634f885e9c3f 0x1cfc37486fd0329 0x9e41584e238ace) (w 0x389e0b481bc9c4b 0x248a6ffc2d91bfd 0x1f32714c35306e2 0x316c3814e2b8d46))))))))) (q (q (q (q (q (q (q (q (w 0x377e00a8dde98b7 0x2b86200840915c1 0xaba716c4091a75 0x2a345de4e2f8642) (w 0x69c2ca4e319b96 0x38d618d82ae9c67 0x35c27f85111245 0x2cee0088b3a9c6f)) (q (w 0x70a71cc0d70d7d 0x38e271dc011002e 0x11742488031015a 0x4cc6844e3990e6) (w 0x38f606b86c70272 0x38f271fc1570f0d 0x11742488031015a 0x3343de8e3910e6))) (q (q (w 0x28f62b48a3c9c7b 0x199c4258ae11c6d 0xa4431286a30d42 0x117424884f505fa) (w 0xdc4267882a95c3 0x1ecc0ac8e370236 0xc42898ae1109e 0x38f406e80ad0922)) (q (w 0x2b86066845d10e6 0x390624880310d7d 0x8843958e2906ad 0xc345a58de09c87) (w 0x1b1c72087bd1646 0x2b8423d8019015a 0x21cc22e84910062 0x85c3814e45819a)))) (q (q (q (w 0x21c457882f31c8f 0x3902532ca6514ba 0x200a720c87308ba 0x1c0a724cb130d46) (w 0x37d472242318462 0x393653287b29c97 0x21c45788b091c8d 0x29944274e4794ba)) (q (w 0x38a415088da94cb 0x1b1c378834f1c22 0x21cc22e84910062 0x236c723882a91b7) (w 0x124401886c108f6 0x21c2723c87308ba 0x391c41581c10542 0x45c267804b11b6))) (q (q (w 0x21cc06e81590236 0x3904532845d08f6 0x1b047228e4b1c9a 0x11ec24880190062) (w 0x33422e8873015a 0x35c2532cae1050e 0x29943dc4ae181b6 0x35c631d83d294cb)) (q (w 0x390633b86750812 0x2992722c1eb0385 0x647044a6581b2 0x12441d388da9c13) (w 0x28c68148db88ba 0x2c82723c1c30147 0x57c43f4e4b8622 0x236c70d4e4d84da))))) (q (q (q (q (w 0xc4283847b0aaa 0x21cc056845d0922 0x1dd469248db9c72 0x18f43848739047a) (w 0x19dc33a8e410812 0x2bd415081890a06 0x38ec0df847b08be 0x236c0088019002e)) (q (w 0x124443980cd1c72 0x19d2281ca6508ba 0x140a46dc63d0572 0x178417f450381b2) (w 0xdc41bb8d3c94cb 0x386c39c86409c37 0x1d0c30f464186e2 0x8f411987029c83))) (q (q (w 0x39461f585ba9c9f 0x394e28784fd0e79 0x15da118c23b0461 0x340c0df423b8b7a) (w 0x1b0438182310416 0x361e16e8d869cab 0x38261bb83a71c11 0x11ea051c0a30381)) (q (w 0xb5c19c4e579c6e 0x396e05686be9cb3 0x318271cc0cd1c71 0x384c23d4e5d8312) (w 0x397e1f3865a9c27 0x1b047298ccb08f6 0x70c1d38e569ca7 0x4f408b879c9caf)))) (q (q (q (w 0x11ec35c83df0146 0x24471b81890096 0x124406e8cf31c1a 0x3a436086d508ba) (w 0x187a730c87301d6 0x39961518e638586 0x399e4098df5109d 0x187c0a982c50275)) (q (w 0x284150829f066e 0x11ec1d383a51c22 0x7bc0e980911c6e 0x1b5472b816903da) (w 0x1bc436086e70dbe 0x18fc71441ef8d8e 0x384414f861f1696 0x38f423d83a7069e))) (q (q (w 0x1d0c0f786f1065a 0x3641b886c706ee 0x21cc07480eb0922 0x1b5622e80cd1c72) (w 0x7a472bc1530275 0x18fc381823103ce 0x60414f861f058a 0xe9c1a78e291c22)) (q (w 0x7bc36a8e3708f6 0x3641b883770e86 0x1b9c36f845d0922 0x3a436386f10d82) (w 0x38e443980eb019a 0x6240e98e2683d3 0xf3c1f48cf31cc2 0x1bc422e84910d72)))))) (q (q (q (q (q (w 0x21cc07580e90d8e 0x187c0ea874a83df 0x391c3a1829f02d2 0x1004205837d0146) (w 0x4dc27f81331c6e 0x117424881ef08f6 0x3a436386f10442 0x1ae2051c87301d6)) (q (w 0x38f4706847b079e 0x3a419682431a06 0x3640f480a301d6 0x38e4439845d0922) (w 0x4ea051c0cd0a06 0x9cc65f82a30582 0x62468180990462 0xf3c1f48cf31c1a))) (q (q (w 0x26636084790d72 0x399c09bce2b0f79 0x4b2051c0a303d3 0x144c22e8df10c6e) (w 0x6241798e26825b 0x2641e78dd91ca6 0x11ec0968d2f0d72 0x124406c80a30a26)) (q (w 0x1bc4110873708ba 0x3ac06680e90d8e 0x194a04cce3910e6 0x35c04c40a38c2e) (w 0x4b611d88168133 0x396a0f7c5070131 0x340a160c0310032 0xf7c7068557028e)))) (q (q (q (w 0xb0464e86b9079e 0x11ec24880190062 0x33422e8873015a 0x2660f780d90132) (w 0x7be34486871095 0x1f34160c6870f91 0x13fe1db83568817 0x140e1a783791c51)) (q (w 0x6fa2abc02d1bed 0x155c24a802f0052 0x1a7c35088128aaf 0x214236ac7c90c7f) (w 0x1b7e3de868b0d46 0x337c373c68b0f79 0x34be6fa87bc993b 0x33ca6fac0e90929))) (q (q (w 0x37de24782a70312 0x22f402a8b4b0305 0x1b120c1c90d0e72 0x16e40e08763045e) (w 0x12546188029005e 0x60c2038403081a 0x38360c2858a8307 0x389e2b485e10b25)) (q (w 0x37c432d83e70305 0x12520c1c45d1616 0xf4c36d840701da 0x36c22e8c71000a) (w 0x1541da46db818e 0xe9c0ca4e2986f2 0x21420cac49514fe 0x388661881ef1c42))))) (q (q (q (q (w 0x377612181451bb9 0x19ae33585cd1c81 0x38441ab87290de1 0x1254014802f076e) (w 0x38e600084070806 0x154708802f0929 0x1ce448686f106f2 0x2a5271ec0011c72)) (q (w 0x390651789bb11ca 0x1ecc404886504f2 0x1bec0ca4e538fee 0x12520cac0ad0de2) (w 0x6422e86bf1c12 0x1f3a730c6b91c13 0x3822733ce531bfa 0xd3c71e8739032a))) (q (q (w 0x24340cac45d0032 0x38140e14e698032 0x1254033838304ee 0x1afc366872f1bba) (w 0x155c35d86bd0d8e 0x14cc14980c502ba 0x640ca845d04f2 0x19e3dd85310a66)) (q (w 0x155c0cac0c51c6d 0x9e422e829302ba 0x19c3dd845d08f6 0x19e3dc8e670a66) (w 0x19c3dc8e490f79 0x36404c80cd0f9a 0x9de0a4855e80cf 0x149c2958e6907be)))) (q (q (q (w 0x141c23d4ddd88f2 0x377622e8ddd1c0b 0x37743dd8b130f79 0x33403387cd0f72) (w 0x187a033c0d90132 0x16f42b74ddd8cda 0x216442f85691c93 0x9146ed4e6783de)) (q (w 0x101c2068a531cce 0x2b260748ac89ccf 0x2b22735c6890f9d 0x6fa6eec2751bba) (w 0x3334110801b002a 0x39be1228de09cdb 0x39c600c850319e5 0x3842739c0110771))) (q (q (w 0x39de0c38e75805a 0x3ac0c38e750929 0x5f273ac6eb0d7a 0x9143044e798b8a) (w 0x39f60c483829cf7 0x1c8c73b8e6d0e5a 0xf446f483570de6 0x70c2d88d828e5b)) (q (w 0x217a6c1c2450c12 0x21642b48d831c92 0xe9453f83a71bfa 0xd3422e848f0e5a) (w 0xa7473743a58032 0xa7639f81ef0c3e 0x397430481f10379 0x7bc30d83af048a))))))) (q (q (q (q (q (q (w 0x640c485891c22 0x1ba406c8221053a 0x125407580ad0d76 0x1ae43e7801908ba) (w 0xe9424a80ad01d6 0x26422e83d109c6 0xe0a0f7c01901b2 0x624664829d869e)) (q (w 0xc0748ccd092a 0x1d343a78e750e66 0x26422e81ef0a6e 0xd34733801901b2) (w 0x33220f7c09900ce 0xe9626e84070a22 0x14dc3a680d71ce9 0xe9424a80ad09ba))) (q (q (w 0x38821d2c45d08f6 0x7bc1d28403081a 0x7be04c80d900ce 0x382c15481870441) (w 0x37ba1d2c30d1592 0x1b1c6f0822f0472 0xe940758e6f0d82 0x117400c8e750eda)) (q (w 0xe966ad830d1592 0x144609c81330671 0x117418683a508f6 0x360c0f787cc9b07) (w 0x7be04c80d900ce 0x22463f9889117a9 0x2c1411881e515f1 0x39dc6ec82730dda)))) (q (q (q (w 0x39c42818c870aae 0x6422e8e750e5e 0x1cd414e87389b07 0x360c0018ddd0e86) (w 0x123c299853108ba 0x9cc3768e4e853b 0x1cbc6438e771bb2 0x39d473885031bd3)) (q (w 0x1812281c01908ba 0x1c0c72787390b6e 0x19bc18887430e76 0x33345648ddd0302) (w 0x14c422e829d0a06 0x1b7a14ec6df0a66 0x38da6eec65103de 0x14cc24a80eb015a))) (q (q (w 0x19c23d80991bba 0x187a6f7c45d0ca2 0x1d0431e8dfd84e6 0x8f439787350e0e) (w 0x471d8383160a 0x39d46f48cf29c17 0x38a40ca4de99c16 0x382c6f486d49c17)) (q (w 0x117423d8ddd0a66 0x19c0f78def091e 0x31404c80d90ca2 0x1fc435187e88dab) (w 0x19ac1398e4e9bd3 0x8c26f7c6030c12 0x1b0468181b715fa 0x8c40f38e56836f))))) (q (q (q (q (w 0x187c31e82c51caa 0x334c0db8e11053e 0x1ba400286e10d82 0x4c40fb4afd8d76) (w 0x6d404887071c8e 0x18f433682a30302 0x4b20fbc6c70c3e 0xa7c0de815d161e)) (q (w 0x2840a9466d84d6 0x6040f680910276 0xb140e181c110fe 0x19b430f81f70c7a) (w 0xf9c1f48def15fa 0xd341e983df069e 0x1b1c360822108f2 0x6405680050dc2))) (q (q (w 0xf7c1f38dee8123 0x1cfc048889107a6 0x1b0436386d30dca 0x2b40758e750442) (w 0xd3400c829d092a 0x364033845d0daa 0x14c432881ef019a 0x24604c8ddd0a66)) (q (w 0x37dc151866f14a5 0x4b417e829504d6 0x6dc6f781bd02ba 0xf4c1ef834f07ce) (w 0x14cc29881ef08ba 0x1b04736834d1bba 0x1aec3748e110d8e 0x2440c48ccd14c6)))) (q (q (q (w 0x33404c80d90032 0x3646f4865100ce 0x11ea050c65103de 0x62453180a1032a) (w 0x11746ee85330122 0x24632880670132 0x187a050c2731cc9 0x2843a582310cda)) (q (w 0x8843288e111a06 0x28635d86e90d82 0x51c681824f0385 0x75415e81690276) (w 0xa7c30f874b058a 0x88432880a10302 0x1aec37480050dc2 0x182410785de800b))) (q (q (w 0xf9c1f480050c06 0xf4c24a83df069e 0x14ac1108e710e7e 0x26404885270a5a) (w 0x1db43868479069a 0x194403380191cea 0x1622e80cd01b2 0x3ac24a85031b05)) (q (w 0x19c06c845d000a 0x244293852b0ca2 0x2c5c30f40058132 0x1cdc3a0871f0143) (w 0x398c320412d8e5e 0x4b41c1834f1c36 0x333456484950302 0x1400180e9015e)))))) (q (q (q (q (q (w 0x19c06c845d0f72 0x149c296852b0ca2 0xa8a002c0990122 0x16242ee861b042e) (w 0x340a096c18914a6 0xf4c1ef834f1a86 0x26404885270a56 0x1ba47088e6d08f2)) (q (w 0x3346668a630d76 0x19c00c818901b2 0x117470280050ca2 0x380c1e940058122) (w 0x54e00c82210292 0xd3c2af83331bb1 0x38f424a82a907be 0x1cbc0a980eb030e))) (q (q (w 0x19c06c845d1cea 0x264293852b0ca2 0x6423c8091000a 0x1d043ab861e836f) (w 0xe0c1a7864083db 0x125418381ed0e5e 0xc07480af1592 0x1944033845d036e)) (q (w 0x244293852d0a56 0x117470280050132 0xebc35c41b78122 0x11ec2af8e1107be) (w 0x1aec28381490dd2 0x6246668a631676 0x19c0488005036e 0x1606c845d0ca2)))) (q (q (q (w 0x60405780a11591 0x1c7c00c8e6d0442 0x348c39d8e3d0123 0x149c296852b07a6) (w 0x196c098855e8143 0xf7c1f387cd036f 0x11740508479000a 0x6da050c0d90132)) (q (w 0x39a40dbc3df07ce 0x36406680a100ce 0x11e404c85270a56 0x7b60f881688143) (w 0x11740508c3b0f99 0xaec38040a1800a 0x1ba437785670c3e 0x138c6d08df103da))) (q (q (w 0x6403380cd1cd2 0x36471c85570006 0x388a0fbc45d0132 0x2bc24a861f074e) (w 0x33422e8e09015a 0x187a118c01901b2 0xd5c05787230ace 0x39a427182311996)) (q (w 0x33406c809908ba 0x2be0fb801900ce 0x7dc0578e5b1bc5 0x117406680190132) (w 0x7de0148e10815f 0x334c6ec8495005e 0xe0c24a42318aae 0x1bac39982311cb6))))) (q (q (q (q (w 0x251c29b874d0e9e 0xf3c1e8834f07ce 0x264066845d015e 0x6423c806701b2) (w 0x8cc30440af8142 0x11ea14ec6030bbe 0x19c05782bd8a26 0xde4396406788ba)) (q (w 0x11740758e3d092a 0x16e2057c0d90132 0xb163298df103e6 0x6f2199c89b022d) (w 0xb14727829d03da 0x36414f8e11075e 0xb16139809909c6 0xbcc32c81f11c89))) (q (q (w 0x385470881810e0e 0x187c13982c5092a 0x1cfc1e986e909c6 0x1b1c35c87691c32) (w 0x2bc11086c10d76 0x36473a876d0132 0xccc3ce40af88ba 0x3744a2804b0f7a)) (q (w 0x101c71c84950d72 0x36422e80c5015e 0x19c0508099019a 0x143e6801908f2) (w 0x1ccc1188090815f 0x1d3c3aa86eb0e82 0x24600c85370e9a 0xf9c04889470f99)))) (q (q (q (w 0x2bc1e783d1069e 0x1406c809908ba 0x19e23c80670142 0x14048c5130f99) (w 0x19e22e806708f6 0x16e2050c6391bf9 0x184c329865705e6 0x1543b18b0d12b6)) (q (w 0x1c141108a7f06ee 0x3140db83d3121a 0x141404c85270a56 0x2be22e8c3b0032) (w 0xd2c0ae822d0379 0x2bc03341b7852e 0x37c2057c0050f9a 0x2b440db823185a6))) (q (q (w 0x62c73042c59136 0x36404c8cc9058a 0x11ec06b80c5019a 0x1252162c45d0a26) (w 0x1af41bf818b03ee 0x1a543d741f78dd6 0x14dc1e882c50f6a 0x35c0fb874d0132)) (q (w 0x117406c80cd018a 0xcce44d879c858b 0x16d41698ab7036d 0xb146d08df115e2) (w 0x1d3428980990a6e 0x36406280d703ee 0x3341998ad108ba 0x38e472d8494836f)))))))) (q (q (q (q (q (q (q (w 0x1ef20fbc3cf080e 0x7dc0578067036e 0x36406b851308f6 0x1ee422e80cd0132) (w 0x370473441b781b2 0x6dc29885330c6a 0x33422e851308f6 0xc5a0dbc0d90132)) (q (w 0x4b457882a30ba2 0x294c2c4840d0c36 0x1cb429b412d8312 0x2bc096840706ee) (w 0x39d43b6874d0e2e 0x11ec04c82211c32 0x298c06c8b3b0a26 0x6dc0338189199a))) (q (q (w 0x1600287cd08ba 0x60a033c22d0695 0x524175815317da 0x264293852b018a) (w 0x30ec00c80050a0a 0x38f473040af88ba 0x11ec6f8865b07ce 0x31406b851305d6)) (q (w 0x33406c809908ba 0xa840de412d800a 0x1ba45a581ed1bc2 0x101c35d86c7092a) (w 0x1d3430b8537190e 0x39d46f886570cb6 0x35c2898af105d6 0x36404c845d018a)))) (q (q (q (w 0x2be09680af000a 0x2bc09683a50579 0x1406c809908ba 0x4b61858706815f) (w 0x2d2c684833b05d2 0x31471e81528307 0x141c2af847b07be 0x14ac06c845d0292)) (q (w 0x2bc0f780990a4e 0x2a0c6944005800a 0x2be1368c868133 0x343a0a9c0851885) (w 0x196a0dbc55f195e 0x5c4169829314de 0x5c45e341ef97f6 0xb1606687aa83ef))) (q (q (w 0xdfe23d834d03dd 0x329a1d2c0050f6d 0x15d419f86250b62 0x5c45fd8a7b0526) (w 0xd3400c81b70aa6 0x1174295852708f6 0xdfc42741b78a4a 0x6de34b845d036e)) (q (w 0x6de0db86950f91 0x1ee21bfcc85137d 0xe940db83a781b2 0x1a2c0dbc7bd0f9e) (w 0x138e64d88b687d3 0x6dc1f48a290dbd 0x179c34141b78f7a 0x1c1a1f4c62504f6))))) (q (q (q (q (w 0x9b41bf450397da 0xdfe17280af018e 0x31a2281cb0b0a05 0x32146014557961a) (w 0xf9c30b8d230516 0x159e172865b0cae 0x140c19e820d0671 0x179e172865a8a07)) (q (w 0x2022320c7e71012 0xd340fb41ef83de 0x196622e81f788f6 0x185c145466d874a) (w 0x1ee42b387cc8da7 0x11ec00c80050cda 0x1f422b3c1b708ba 0x11ec1a6800503de))) (q (q (w 0x1fc3c741ef88ba 0x135408b8945143a 0x5141d2813d00ca 0x1aec36386cd0a06) (w 0x37405680eb05d6 0x122423b8407092a 0x11ec00c80050c5e 0x37c2281c10708ba)) (q (w 0x7bc2818cc905d6 0x27743e68567036e 0x11ec1f389d683df 0x7bc32c87e308ba) (w 0xa2a0f7c1b7000a 0x16c432b86170d86 0x1f9c32082e50a07 0x6dc0f7847b069a)))) (q (q (q (w 0x11741bf464188ba 0x7bc00286410f72 0x79419b437f836e 0x1c1a320c28b137e) (w 0x1fda32cc2d505c2 0x7be0f7837f01b2 0x9e40028e410fc9 0x27740f78c5d03de)) (q (w 0x1eac06987f086ff 0x1b3636986568d87 0x13fa1bfc37f0f71 0x125437880290e52) (w 0xa2c203840302ce 0x1b6c30b8cc9190a 0xb941f386571be2 0x2774083837f0bce))) (q (q (w 0x1422e847b0032 0x7bc14c8567036e 0xde424a41b78f9a 0x54e267815283df) (w 0x2fec53d86630ae9 0x11ec1a683a502e2 0x2620dbc1b708ba 0x6dc3dc40998c86)) (q (w 0x7be07581ee836f 0x1e120dbc0d9036d 0x263a1bfc55f0872 0x141c0db44ff82e2) (w 0x213c50e882a8acf 0x13543ed46d58fc6 0x1b8634487cc8db7 0x159c0db85130f8a)))))) (q (q (q (q (q (w 0x159e16c8338836f 0x2e42372c1711845 0x133c08e46ef91aa 0x3dc4644701810a) (w 0x94c12e81e08e5b 0x1d2e14389948e7f 0x1f3a3aac68b1011 0x37443941b7836e)) (q (w 0x1fc654b87bc8eaf 0x640188da30d7d 0x2b423d84910ab2 0x6dc283845d10e6) (w 0x21fe5e0879c8d7f 0x135235fc1b70d7e 0x122423b8559027a 0x250a448c54d0c5e))) (q (q (w 0x37444848c991aa 0xe94448c50710e6 0x1fc235fc1b70d7e 0x21cc3dd87b901ba) (w 0x1fc60db887f036e 0x122423b869709a9 0x3743de889b0c5e 0x1afc3f883a510e6)) (q (w 0x18dc72147f1836e 0xbac32d865707ce 0xc423d80ad01ae 0x144c439845d0922) (w 0x19b633687b890ff 0x1f1434481071ca5 0x6dc35f87f110fe 0xdc40ca47f193ba)))) (q (q (q (w 0x1edc38087bf10ff 0x21cc06e80eb0922 0x1422e87c50fe2 0x19b40db86bf13ba) (w 0xf9c1ab41b781b2 0xc40698ae08cdb 0xddc63587c68d7f 0x250e1408c528fe3)) (q (w 0x181a0dbc1b70f9d 0x9e462949458ba2 0xc2c11b833a93af 0x314c31488a6943b) (w 0x29be12489c694c7 0x2b2455bc2110325 0x10041e94ad1999a 0x157427b8cf717c2))) (q (q (w 0x1e74296810901a2 0x6dc49c852d10e6 0xca45fd410988ba 0x1ee40db83a509ef) (w 0x2bf635187b295c3 0x2c3e4018b13109d 0x2b847004b139c56 0x73a084c7bd0212)) (q (w 0x13dc0db4ae18e7e 0x6541108e1289ef 0x1b5406b80c503de 0x13dc5898bfb05fa) (w 0x14cc298800508ba 0x13de0db852d1136 0x5c464d88b703a1 0x42427b83a48dab))))) (q (q (q (q (w 0x226a27bc7b90f7a 0x13dc08483a51122 0x21cc06e84d49123 0x18bc24484770a9a) (w 0xa5c0e2834a89ab 0xc1406e81170652 0x22440db887110e6 0x7161d2810909ee)) (q (w 0x122423b87570db5 0x71471580050c5e 0x42427b889109aa 0x1bc0e34109874a) (w 0x4243de41c58332 0x21fc23d41098f72 0x1af439a83550706 0x64c37a86fb0e22))) (q (q (w 0xaa42c182130066 0xca622e849519e2 0x39ca1a9c3531a59 0xd541c185db085a) (w 0x1c4435e87350eee 0x64c37a86fb0dfa 0x18ec20485830426 0x22bc07486771aae)) (q (w 0x12440188005061a 0xd560db887308ba 0x13561d28c5d0f75 0x14cc29880050651) (w 0x160db830d1592 0x19ca194c0e70f39 0x6540fb44f78baa 0x141d280eb08ba)))) (q (q (q (w 0x6dc29984d50212 0x656469892e800b 0x424002835509a9 0x292c68040058f72) (w 0x364002410998d6 0xefc13f8ae0800b 0x6de0cf8a6318a6 0xcda0fbc1f10515)) (q (w 0x1ef21aac6731a4a 0x2bcc19b43a58d46 0x1b6e2ea860489ab 0x298a3abc6ff13c5) (w 0x1bc006487f91ba 0x22be1f083b09123 0x18c2469cca30b29 0x292c2c948dd899a))) (q (q (w 0x2b8662e87b893c7 0xe3e2bb838f0049 0x9e44dd8e3504d1 0x2c5e00287ca9627) (w 0x28525c8c5251521 0x5ac4c74a158a0a 0x2f1e69a81ce9783 0x10640f0825d036e)) (q (w 0x229c31882271496 0x9fc31482b31102 0x5b44e241b78562 0x30ee29688729807) (w 0x268a621c5e50b25 0xf8c1d84c6982a2 0x29dc4e281e09947 0x74410c892f18ca))))))) (q (q (q (q (q (q (w 0x5c40428c65839a 0x291e2828a46994f 0x1722669c0791121 0x8141fb83030d4e) (w 0xa4c2b9857104f6 0x343e0b88bfb14f6 0x2c5a4cdc99b0ae1 0x1b046914d0f9a1e)) (q (w 0x31960b88c649a5b 0x343c669c77919a6 0x368e57986da9b07 0x8141fb86a50b91) (w 0x29ec14b85730ae2 0x18c426b869b02e2 0x360c58b848908ee 0x30e60398c389b07))) (q (q (w 0x22ca6eec20903c1 0x22ce148829704f6 0x21626f1cdb7021d 0x21c26f4c8150d22) (w 0xf043074def8a5a 0x35162d98d449bef 0x380632b8dfd8c6e 0x23d261dc0e71875)) (q (w 0x1f467148f58a5a 0x360c6878c6500e6 0x84c3394ce38f72 0x360e6738cf89a1f) (w 0x380e30484050c09 0x3062704c36d1251 0xe2c1ed4e0b8ad2 0x106439f8bc69c27)))) (q (q (q (w 0x314c531827f1102 0xc3c26a4a63833e 0x1b6e11b86da89ab 0xe725e3c5cb0b2d) (w 0x67c4694e158bd2 0x338e06c8ce291a7 0x314c159867b1101 0x2924006467b833e)) (q (w 0x386e10c81ae9c33 0x2742710cc1d0f9d 0xddc51b4e2386ee 0x13f445e4e358b9a) (w 0xb4c55d4e378a1e 0x38e61088aea9577 0x38f60a684390abd 0x3906025836f078d))) (q (q (w 0x67c45383bf039d 0x390e34687ce877f 0x2f1a722c18f1249 0x5443bf4bc786de) (w 0x391e20a83da8eff 0x3926183830b1249 0x1f12096c3070259 0x1aa43e24e538d36)) (q (w 0x39360b18e4c9cab 0x38c272bc42b0771 0x1ee2718c49301ba 0x32845b94e5d85fa) (w 0x25e60a689789943 0x28ea730c18918bd 0x39961b78e6382fe 0x1f2a58bc9e1162d))))) (q (q (q (q (w 0x39e42b949e193c2 0x5ec2b94e678ade 0x2ab43ea4e6986ca 0x1f242d487b69cdb) (w 0x39c645b81ce9cdf 0x39ce3f285a910bd 0x1eba73ac5eb0b25 0x382a73bc79f0b52)) (q (w 0x264c0e44e7982e2 0x326c0b88c03116e 0xc46b34e7f8ad2 0x21cc2aa80ad01ae) (w 0x141c296845d1272 0x39cc351884b10e7 0x1f6a6b3c6a10d16 0x16a46b34e8190e6))) (q (q (w 0x1a2c73986a31d02 0x16a44294d678d42 0x359c58b47dd8fba 0x5cc6114d6793c2) (w 0x39fc1d34e7386ca 0x1f226b3c7c71ace 0x359c2d38e818d42 0x3a0258bcb1713c2)) (q (w 0x2c5c4f080050b36 0x2c5e10e8a5093c3 0xab24f1c9e30b29 0x67c2a58d678636) (w 0x27843de454b84f2 0x7844c98e7493c3 0x24f61ae893c9ceb 0x329c3d14e8387b6)))) (q (q (q (w 0x178c1c44ca78fa6 0x3a160bf8bc68713 0x18843238b4f03c1 0x3a2632e87b49d0f) (w 0xa2a745c65d0f39 0x39341454e8d911a 0x3a46028810e9d1f 0x16ac5ee85cb1861)) (q (w 0xdb47334e938866 0x3a5633786069ccf 0x341a74bc05512b5 0x196274cc2450b56) (w 0x17ac5284e9b846e 0x3a7e0a8833c9d3b 0x702750c15f0515 0xe5c2ca4ea380aa))) (q (q (w 0x34ae1fe8d2a9d4b 0x346a520c4b51481 0x9e45174d1b8966 0x2a3e2cd8a8e9d4f) (w 0x2626a3c5a31a8d 0x6344d3409983b6 0x2b460018ad0934f 0x332a6c9c4031b25)) (q (w 0x29245ed4ab19562 0x332e1ae83da9493 0x10b4491c05b1245 0x3aae12287c89d53) (w 0x3ab62d585a510a5 0x1a6c3e28bf513c1 0x5c460c4eaf93ca 0x3ace31282b49d63)))))) (q (q (q (q (q (w 0x31ac53184191b59 0x1144644a639a02 0x36b675787ca9193 0x3abe2e985cd19e5) (w 0xed2645cc8b0bb5 0x3aa62d583b11d52 0x2f0275ac59f0379 0x239408f4bc1925e)) (q (w 0x3ae60a48ba29d6f 0xf1a75dc189054d 0x214a75ec10f0096 0x17a45cb4ebf8312) (w 0x3343d24b978ad2 0x3b0e0c487c69d83 0x2122459c92f1165 0x1eb2762c7db0b46))) (q (q (w 0x1f7a763c79f0b46 0x2162764c59b0b46 0x39b2765c7e50b46 0x24e25e7caad179e) (w 0x117429684930d7e 0x355c74286768d7f 0x27b26abc52d1272 0x14b449c8dfb0812)) (q (w 0x199c31989e108ba 0x15a41c48e829bf7 0xeee1dd897e9cdb 0x355a4bfce6f0009) (w 0x3a1c5d04e83861a 0x15bc1a68c8f125e 0x2d3e2b48b4f0b7a 0x2142743c5ad1045)))) (q (q (q (w 0x15bc1a68e050d0e 0x38162de845d0ad2 0x1470286871d95 0x39b47434e059b5a) (w 0x2e846fd86450fb6 0x15e42fb81e303fe 0xd3423d84f517a6 0x142de85690ade)) (q (w 0x7fe6d68e0508ba 0x1442439c57910e5 0xe8c4398803061a 0x38142b7834d08f6) (w 0x15a40ff88cf169e 0x2e8622e89e10b7a 0x3a0c43985ad0fa1 0x36b400289e1169e))) (q (q (w 0x3a1c3ed47d188ba 0x7fc4678ba10fa2 0x16f46d680050ad2 0x18a415741ff9c0a) (w 0x7fc5fa8ec48fa3 0x36b44f08e05000a 0x7fe6d6897f0d3e 0x19da3edc3910019)) (q (w 0x18a42e582b5060a 0xdbc06e85950b2e 0x21ce29689390926 0x21fe472887f14c5) (w 0x39d22bdc57b0921 0x2354156862904fe 0x89c08449e1833e 0x75416a89be8213))))) (q (q (q (q (w 0x2e862cd87c8969f 0x2fd63d78085104d 0x27726d6c0cd0f5d 0x7fe1d381ff19a6) (w 0xe9e413859b1049 0x1ce464484df0921 0x32cc2ae44df8e6a 0x37ee13582b49913)) (q (w 0x381619c8e9b0675 0x6de0cf867b036d 0x19ee4698045114d 0x36f2736c42517c5) (w 0x5cc4fe4e838482 0x22044e94e878ad2 0x19c418285cb0b2e 0x14b443986150646))) (q (q (w 0x4260848d0090e7 0x274e16b82e70e0d 0x3a0e19c8e830679 0x14c4231863b09cd) (w 0xb6c176870689cf 0x166431482ac85b7 0xc8c1b785cb060a 0x3a6e24984971152)) (q (w 0xc8c2e58a5f0921 0x35346ac4a5f8cee 0x37140738cf10b96 0x119467c4cf181ce) (w 0x371674288a89a9b 0x3532742c96118be 0x31e462f84930626 0x39c7424d4d81ce)))) (q (q (q (w 0xc8c6ab4e858a5a 0xcc24b4d578a5a 0x3b3607582a71d8b 0x16542c9841907b5) (w 0x1914242899306ce 0x19162b486230c8e 0x34041b785cb1155 0x2a4c3db464798d6)) (q (w 0x3b3e0a783389157 0xed2768c0450565 0x3947484ed387be 0x2dfe0728b7e9d23) (w 0x22a4204846315f5 0x14b424b89790926 0x3b5606587b892f3 0x353276bc30d1aad))) (q (q (w 0x35360738c5f1d8a 0x3652762ca730019 0x38cc0064ed98b56 0x272e10b89ca9db7) (w 0x124a76ec6271279 0x3b862988edf88c6 0xa2c56e81b30325 0x1af437a82e31bc2)) (q (w 0x6ce4a4830d04da 0x182430385b71b51 0x36a639e8e4f085a 0x2c626aac4651aa9) (w 0x2c6667b855d159e 0x19dc0bf8bc71271 0xc3429689050646 0xc4c0c0893e9dc7)))))))))) (q (q (q (q (q (w 0x3b9e12287b69dcb 0x108c475841d0ac5 0x12c01d83b90b32 0xd3407b81a70232) (w 0x32774c4c5090e 0x4f40908eeb80f2 0xab45da83050672 0x9243c44eed833e)) (q (w 0x22ac4e34789848a 0x239a455c13d02ae 0x121c5e788ab1dd2 0x11b41718eed08d6) (w 0xe8c262862b0c4e 0x69c62482b491cf 0x1f8412288e5001a 0x3bb4473836b10b6))) (q (q (w 0x121c315846d05c6 0x1f8628e84c50902 0x1f12473c0f31285 0x1efa3f0ca170fc2) (w 0x250e07b800d06c6 0xad41828ee71bc1 0x11b4315800d034e 0x8445581189893)) (q (w 0x22ac62487c89157 0x147450b89431dda 0x2a7c236862b175e 0x7fc3f0889f05c6) (w 0x1f141d287c5142e 0x42415647e18f72 0x1f245378e3e913f 0x30c0d948ab827a)))) (q (q (q (w 0x1eec3e7802701aa 0x11b462a8579001a 0x13143f08a9f175e 0x131408d41b3942e) (w 0x1ee450b81b31146 0x11b424481048367 0x250e50b84c5153e 0x158a1f7c3ef1c8d)) (q (w 0xfbc24985251156 0x250c02280430b32 0x2ebc22d862708d6 0x131428e87e1153e) (w 0xe940d980dd142e 0x3ac56f41b38f72 0x1a7c0d987c487df 0x30c06a86c68367))) (q (q (w 0x394c0d987c48fc3 0xb6e3f082da8367 0x23b23f0ced7100d 0x250e2de8361187e) (w 0x146628c846b08fd 0x1242537c26d1d75 0x10d43df4adf8c32 0x5ac1474c3f8f0e)) (q (w 0x76c0ee832a9893 0x315617187fa8657 0x9b477283ef05b5 0x394e22183ca9c8f) (w 0x1dba75dc13f00bd 0x13241ad4ee58dee 0x3b9e0c48a0486b7 0x3ba60c483771409))))) (q (q (q (q (w 0x17b40d283970b31 0xe9e63b83a6872f 0x2122776c0610f25 0x167c4124eef86ee) (w 0xf4a756cead104e 0x139c2aa842b084a 0x1b0458c81290266 0x355414580170442)) (q (w 0x1eb2094c26d1d9a 0x274c6844ef18286 0x3bce285855e9a13 0x8bc19d4ef58856) (w 0x3426684830b1def 0x118c31d886713d9 0x3be60648be093db 0x1e7272cc3091cb1))) (q (q (w 0x374c4e94efb8286 0x2bec1218c0d067a 0xe0a606c1490e72 0x160c10984091916) (w 0x19dc4e482a31272 0x237c18680eb0646 0xb9c0a549c98a5a 0x32cc0a5cafb117a)) (q (w 0x2c8c2ae8cf7159e 0xc3c77b4b238a5a 0x35541888e8e9917 0x39326e9c26d07de) (w 0x374c14583ef1642 0x1e12590c26d1aaa 0x2a1c1e24dd3828e 0x1324040845b150f)))) (q (q (q (w 0x33bc39c4e4d86b6 0x3a3e19e8e830bfa 0xf1277bc2170c09 0xb0c18a4efd8102) (w 0x2982161cbbd1472 0x384c0064a618346 0x39341b18519078a 0x2294040c0811976)) (q (w 0x3936406836103fe 0x38c651c86151c61 0x3bfe51c861510cd 0x34de14884c91a6d) (w 0x3c061b084c908fd 0x2c862968e471641 0x10f2723c1891b95 0x32cc3a4873913da))) (q (q (w 0xce42ae8cf71b7a 0x14b419e82390486 0x2b3c659873893db 0x8e46de855d19ee) (w 0x3c0e296833d0672 0x202709ce130789 0x762040c3610992 0x17346894f05842e)) (q (w 0xcfc53082f69e0f 0xce4120812c85ef 0x3245f1433f867a 0xc3c57a8d6294c3) (w 0x32cc5308b239646 0x2f8e5678cf70aba 0x17dc34387e51422 0x784c1490912)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(14,62871669684270893737582734),(31,13825794191),(46,3837138962656105013265),(47,328780366661992465),(51,869299194304921649),(59,7969916788280344584325),(64,5131994387724132829900924389146711),(72,16912195669),(74,1013428127148482695),(76,9408979010355669123247),(80,563003834994483255),(81,68726725247027),(83,53332622876737),(87,391858251249393671),(92,100067639189659),(93,968373436022988947),(112,47833453633555),(120,3173083187703512612868),(127,968374537145360519),(132,9372026980361433440425),(148,314466089897991983743042510901),(150,1819489987813892140),(155,15100510272),(165,18611017558423014092934938014148575257),(169,8892344063958235553945),(193,122106119759861839340838944),(202,76471568704654251964833942),(217,76776124638478873618284631),(219,9187518997881305768086),(226,6494042136800291659911),(236,4648863265240792809516),(244,8322285632),(246,1315111018065862660),(247,391858252457369607),(251,490925348289396781),(252,8855301943827497287845),(255,16979255381),(272,224851335888900),(280,103912238178389),(285,139104395755684),(299,132504104681649),(303,106115355779217),(304,16845807780),(308,1144019870750777494),(315,53332488618049),(322,900799097895395409),(334,7423673909982550660257605707481129),(350,68725181661252),(352,17114833008),(353,787368252549702702413459669038),(354,123155503644757),(358,118211795779737),(359,124258908332187),(365,33538661793798),(379,626467482465779657329093648471),(383,15973802182),(396,1040455773166289031),(397,106115691372716),(398,140200686117036),(401,69825297276990),(404,83568722632727),(405,139650796011693),(409,106113677393944),(415,14905478154053365456928),(425,27203967239142594794635270),(426,7423676388582859890083266424193084),(429,9335011883480142913689),(431,126452360945775),(433,990909029500002437),(447,45944494316609227370790936),(452,1085494518957596873),(455,9298239984823329423493),(459,1040455772629491847),(466,16980385856),(467,1080990367828877417),(477,954878033323925636),(478,1062960026334036105),(479,69823804988457783896965289),(489,224306412503116),(500,77077913330979720920457388),(503,391843407506776071),(506,995412079304810661),(517,17113776240),(519,38387453479846891496267846),(520,572019280922140745),(525,1121523314164293729),(543,33853465129440271045066768),(546,123709689569425),(550,124809335447748),(555,1080987069898621072),(556,139653010940118),(559,53332421550148),(563,14757823148216879308818),(567,1148538315999994054),(618,572024227247915055),(623,67294236325151776657194310137004228614),(625,106115020234921),(626,1040449724912705683),(627,572007736318550042),(633,9335052421375286984858),(635,572024230469156911),(639,103366375415977),(641,7231686686777123766325),(648,6241656894),(652,1139531116745236676),(655,27179294726),(675,68725181653069),(677,9335092938926110187689),(683,727940178971584252433408524311),(691,562985691710447648),(701,4095650118955552137298),(703,4095641109555126394930),(710,572024230469419055),(711,131404995559591),(755,563009333223759925),(775,1135031363059392648),(799,139104394936384),(800,160950945671151469604966121478),(802,76473819396602771992314025),(803,8523220013702877790295),(806,1017933926403367090),(812,1819489987679658030),(814,16711753881),(821,122106193763040056035655730),(822,1459226207484157956),(828,1148549311787319474),(829,69823804974946435258982551),(860,2804229396311381688324),(861,213856219611140),(862,216055242866692),(863,4685909891720541552693),(864,218254266122244),(865,1008905282778824789),(866,213858904293420),(867,222652312633348),(868,1017903684128817244),(869,1126024165750956215),(870,563000534983155748),(872,3350797),(873,67623992074276),(874,106115020169352),(876,3252503),(877,4685981960860726730799),(878,3350807),(879,139096677417024),(880,17114603644),(881,3350811),(882,127006747828393),(883,17114832960),(885,3219749),(886,3252517),(887,9408663734191960457385),(889,3350821),(891,3252519),(892,3285287),(894,3350823),(895,216057927548972),(896,1013420428419604630),(897,217707194990636),(898,213861052039244),(899,222105241501740),(900,224854020571180),(903,3350833),(904,216060075294796),(905,220458121805900),(906,3187007),(911,3350847),(912,1040435979809554582),(914,3219781),(915,3252549),(916,3318085),(918,855784545856987271),(920,3252551),(921,3285319),(922,3318087),(924,222657145061452),(925,26643054691),(926,217709342736460),(927,132503634845865),(928,26374619235),(929,27112816739),(930,3837359658831538552840),(932,3318097),(933,10201243701),(936,3318111),(937,8338811117012024787004),(938,1148524020066385974),(939,2361467000100808409132),(940,3187055),(941,3285359),(942,65289853454939626171441202),(943,1085491219550249096),(947,2990417),(949,1085491218744549509),(952,1135039610134896809),(953,140204578439349),(956,12148088979),(957,1148518522240204950),(958,14647138180724011745284),(959,508960088569397265),(960,824242854582960260),(961,100617462030469),(964,756683909819277361),(1000,124807321936022),(1005,1040442028197036164),(1006,8855473075661977755750),(1008,594281041038252138348533178433),(1014,16711868569),(1016,7305734904835362857031),(1075,463922444504809545),(1076,463924093772251215),(1077,8855473083358559150134),(1078,689131017068421254),(1079,104465887043734),(1080,69827377741886),(1081,8523220012053610373207),(1082,563009333223923780),(1083,110511187443849),(1084,9408879927867479834831),(1085,3837386676579804168214),(1086,463922444504735766),(1087,72846303991414398502772868),(1088,130857387319462),(1089,572024230469492798),(1090,116011094679721),(1091,67624126308374),(1092,51682885394454),(1093,34088551882774),(1094,96113661366432238636785710),(1095,972894631594893445),(1096,761192459464155268),(1097,8006751685094735937600),(1098,977347095474798616),(1099,8744680027829260558468),(1100,192970331111500),(1101,106113677860960),(1102,7969862718693315772512),(1103,76775645023116464361906342),(1104,977365238222078024),(1105,123705863905344),(1106,8006751703236677795904),(1107,1040455772025577641),(1108,572017632124526614),(1109,8855450553817697361973),(1110,8191327264457945718919),(1111,3837341644433029382212),(1112,124258572869796),(1113,139100369043625),(1114,3172948079714691497988),(1115,106115355779241),(1116,5132068656567198261872026636910624),(1117,990910679572594820),(1118,3320765255823988736044),(1119,1139516820879220905),(1120,12617949331),(1121,968384434159108228),(1122,120960709206169),(1123,572008835561603134),(1124,9408735794534576103559),(1125,105007722922016),(1126,105015844151461),(1127,1062973768954380456),(1128,100617327526020),(1129,69823804974946435258982534),(1130,140200551833772),(1131,9297843613625530097688),(1132,1085473624411111560),(1133,69825297096763),(1134,16711950537),(1135,4685909891719199383574),(1136,118207768879236),(1137,84122774044758),(1138,100615582834820),(1139,1040432130579177619),(1140,68727664812085),(1141,119861063303365),(1142,118761551708361),(1143,508942496181854240),(1144,4685981937217938202656),(1145,1135039063399170237),(1146,572010484829167648),(1147,7969898751338826875025),(1148,118761551708293),(1149,69827377725500),(1150,124258841370820),(1151,8855455092055700259016),(1152,571992890495336480),(1153,8117549295912521187534),(1154,571992890495352870),(1155,869298093920936096),(1156,572025878327337013),(1157,76171182090802696644034728),(1158,3320765255824928448516),(1159,124259109773476),(1160,117112150016204),(1161,16711852233),(1162,1144052860663316655),(1163,201766424133708),(1164,33854018585810625662386222),(1165,4685909891719199383577),(1166,572008834085085222),(1167,16711360598),(1168,900803498021822473),(1169,222852783929084819268595425286),(1170,2140029502323630850052),(1171,3320792278522472734724),(1172,1135039062660972740),(1173,76171182140342293685936261),(1174,139103388999849),(1175,139100905971886),(1176,33854018585804027250196524),(1177,9298240001319292731525),(1178,32989040255012),(1179,12282405028),(1180,572010484829143110),(1181,99517816225964),(1182,139103389196489),(1183,34088551882790),(1184,106115020243117),(1185,1139543211373142217),(1186,4169432591649823129647),(1187,69827377856604),(1188,571992890495377446),(1189,139104127500494),(1190,981902380739747991),(1191,508960090381426720),(1192,4612122903329531928601),(1193,140204578291884),(1194,4612122903328927907865),(1195,16711360596),(1196,1245237),(1197,4169401049959085973512),(1198,4169401049959085973529),(1199,100061396803607),(1200,4685909891719534927897),(1201,30240126844950),(1202,594266229667752448791673356313),(1203,563017031214440493),(1204,508960090515644448),(1205,97311141625888),(1206,4169292949822187552793),(1207,83015275585544),(1208,13154230309),(1209,1017903684128571477),(1210,103912238432348),(1211,38387564173810036329750553),(1212,21103766303147813216090663786872250390),(1213,391858252256043033),(1214,83016819294246),(1215,1080956277666537557),(1216,1017933926738911410),(1217,16711950489),(1218,120960776314949),(1219,563017029805252677),(1220,4132561606655657492524),(1221,4132561614353581309996),(1222,544757996422807953489852440646),(1223,103366375415972),(1224,99516876472454),(1225,1040433780048076967),(1226,12080840789),(1227,12617949318),(1228,103366375415981),(1229,8338883194402104443012),(1230,999917878962200726),(1231,16712081472),(1232,72541747719786263180804128),(1233,436899746289025041),(1234,4169432588350818664516),(1235,468430989786751023),(1236,3837251568591855493145),(1237,106115557138606),(1238,9371594577066536345673),(1239,68725651431484),(1240,563000536661000252),(1241,124258572673188),(1242,463918595274121235),(1243,563017031214342189),(1244,572010485164728400),(1245,12148162733),(1246,1747420847360221188),(1247,18135842874295424141901830),(1248,105559626096665),(1249,1139548159443697837),(1250,139103388934308),(1251,35737685065760),(1252,38387527280333984679600183),(1253,8744265654875053228079),(1254,14351814601070975533060),(1255,53332622934041),(1256,572010484829167686),(1257,222105711386670),(1258,122602056810528),(1259,1040432131384615062),(1260,12617965749),(1261,17114800192),(1262,1245269),(1263,247715573369208839),(1264,1148544910854815913),(1265,9372026980363782176934),(1266,16980582526),(1267,4649007398023202455628),(1268,47834460635158),(1269,117651435364375),(1270,314470623480495998646658342944),(1271,130300517253180),(1272,136903762026582),(1273,117112149426308),(1274,118761551708253),(1275,139103053717710),(1276,1139529467276443854),(1277,391851654179504150),(1278,124259109470341),(1279,1017930624781140102),(1280,16711868629),(1281,47833453846550),(1282,391851654179504153),(1283,108314513285254),(1284,131954817900625),(1285,4169401060404647960601),(1286,1013430876733325513),(1287,92363875885065),(1288,9371909852130196578344),(1289,1126024165952250003),(1290,4686035998007800537120),(1291,1474712),(1292,8523260544995784310824),(1293,16711852185),(1294,508942495712141344),(1295,79171347292193),(1296,292766963879641105),(1297,648580475258634272),(1298,131947905556553),(1299,508960090515800137),(1300,139644487065687),(1301,1121527164602957950),(1302,1135012672032907442),(1303,12148162693),(1304,138551351550127),(1305,118761685950660),(1306,495453140528291910),(1307,4058752127208035762198),(1308,572024230469492830),(1309,15503769766),(1310,9408879917969928716454),(1311,8302007728900404797638),(1312,1040455223679312073),(1313,972895730301067411),(1314,118209782145156),(1315,38388006895679902000422967),(1316,127005875388551),(1317,1144046262788087982),(1318,38387490413869084560539692),(1319,31435871762645741338026025),(1320,130857387352239),(1321,4058752127206894788649),(1322,972869339471618183),(1323,7969808689242353901701),(1324,554003234286264390),(1325,68727664713788),(1326,69827377872990),(1327,69823804758733514997424190),(1328,28413077566733106960474137),(1329,8892371092703093907625),(1330,140203907670214),(1331,1148524020133937318),(1332,1013431976379195542),(1333,103366240837765),(1334,1035937873579024425),(1335,463901001746030614),(1336,1035945576267300947),(1337,127008760733831),(1338,572025879736934494),(1339,124807187701924),(1340,887266306565939208),(1341,15235195044),(1342,3837283095438514528273),(1343,463918595878494230),(1344,4058752127208035786790),(1345,131403921899695),(1346,100617462079638),(1347,534852968530378137404810387538),(1348,8523368653936024158343),(1349,9408852906269715611798),(1350,100615380787239),(1351,4686017992406793510960),(1352,1148555358832672879),(1353,1080943079768596521),(1354,1148518522441531542),(1355,1148524020133961878),(1356,8855337954475728314409),(1357,104465887043719),(1358,8855337958878606925848),(1359,1139534415280120018),(1360,972894631594369157),(1361,69827377872958),(1362,1134986275296976928),(1363,1135007166018068534),(1364,1135033556780195901),(1365,309519165997544756919897989124),(1366,1080973869852729385),(1367,963869838073323654),(1368,309510702373046268248740380676),(1369,4169432588350818648072),(1370,968389381894357087),(1371,10847144917140509089798),(1372,1787959290313760772),(1373,869291495843684413),(1374,69825498669118),(1375,1837530776884428881),(1376,257510570782376071020819980296),(1377,508942496047636512),(1378,212944427136656475319624056836),(1379,4575283472122610548780),(1380,47832917008403),(1381,34088551653395),(1382,136903963369685),(1383,69825498669088),(1384,10847144930335655264275),(1385,1148540514956067020),(1386,45633893752854),(1387,8855513621256522236069),(1388,3837386691973973729321),(1389,9408812373322977894601),(1390,69822679752751),(1391,54432134520902),(1392,12282306612),(1393,508960090381459488),(1394,328785314934104086),(1395,563003285440167968),(1396,4648867771589467684908),(1397,4648867771589669011500),(1398,120960709206217),(1399,68725651243067),(1400,8389361723),(1401,69827176046639),(1402,69825296998447),(1403,167679415926828),(1404,33852284393686771224117264),(1405,33853243727977340482420752),(1406,1013416029232005144),(1407,1040453574143418569),(1408,1139542110049312935),(1409,3837386676580274069545),(1410,30239858483222),(1411,247725470584791078),(1412,68725651152941),(1413,68725651284027),(1414,468430992672219143),(1415,8265010639264086229046),(1416,3837386691975785865248),(1417,139650259132566),(1418,105007051849766),(1419,127005875380399),(1420,14610393316863263711264),(1421,1035937876733272169),(1422,819723309419069494),(1423,3320765255821773815812),(1424,4685909891718528278569),(1425,2576143347552481574416247561650201),(1426,140204712001600),(1427,1144053406526062704),(1428,69277554966592),(1429,130857387614409),(1430,1148550411634532553),(1431,120960709206212),(1432,103908211408928),(1433,3837283095438648746009),(1434,572024229395554336),(1435,572025876515348512),(1436,247720521641435143),(1437,57177356419077),(1438,5172638446277990141194655717916862),(1439,972895727079120967),(1440,972895723387936791),(1441,69826370846779),(1442,9298167939327409692882),(1443,3837386660635610390535),(1444,68725651497020),(1445,1819489987478298665),(1446,571992890025566240),(1447,19647221523256692541898758),(1448,999917329072046230),(1449,314465183056012789434441646124),(1450,50583642480708),(1451,1139540462862303419),(1452,3837386668332527419400),(1453,999917878961037335),(1454,68727664771137),(1455,1824027674583752780),(1456,1783495277937418316),(1457,9408965499558397796542),(1458,563003286044188704),(1459,563003284902903825),(1460,68725987065888),(1461,999917328869679127),(1462,9297978721614351212598),(1463,981902929958609095),(1464,562985690770808864),(1465,8523413684433464918150),(1466,8892303531561723240583),(1467,972891882211819653),(1468,3837386668332997222436),(1469,8523395679932774531204),(1470,1144046262788169902),(1471,391853301903335431),(1472,12027664488512367419431),(1473,33853944681730844303654916),(1474,4132561606656597205053),(1475,463906499438460975),(1476,463901001544548359),(1477,2089231806845254059076751080964100),(1478,468430992672694351),(1479,968384432145899670),(1480,1148555356684542047),(1481,69827377766453),(1482,5172564151737207253092909745405990),(1483,140204444541135),(1484,563017030878896181),(1485,1076486768202145926),(1486,123709890928846),(1487,436900845800652817),(1488,131949516365927),(1489,571992890830938144),(1490,104465885880343),(1491,1035950524204638342),(1492,905307647540011140),(1493,972888031169290373),(1494,122601385640006),(1495,1139534415280120004),(1496,6752183940748978012199),(1497,13154680941),(1498,972878136772599943),(1499,972865490711093381),(1500,1035950523265114246),(1501,8486475169636828758163),(1502,572019281996005438),(1503,7969961801733610020999),(1504,9334876759546322591913),(1505,118757994471559),(1506,7969880755084138324101),(1507,127004733988935),(1508,453117490250211826354417614911),(1509,453124442385452955703035224137),(1510,132506319233197),(1511,1080973873006977129),(1512,1121527164602957921),(1513,15839584420),(1514,15839584452),(1515,972895731307823254),(1516,120960574890137),(1517,127006882062471),(1518,136905171460193),(1519,572019281391935567),(1520,1842020078028251140),(1521,314470623480527535939013312537),(1522,990910679573217349),(1523,16711868617),(1524,123709823819977),(1525,563003285842878496),(1526,563000535318634528),(1527,137454457340082),(1528,53332488618009),(1529,8117526774614171492486),(1530,8855198339041673674776),(1531,1013430876733325465),(1532,1148544913740783817),(1533,12617949353),(1534,1067452079008948356),(1535,4169432579004164341805),(1536,8523368657784315347080),(1537,139103388934313),(1538,127007888842916),(1539,129756667912356),(1540,972895731106570390),(1541,118761551708365),(1542,1248983305698152368386322155472027576663810089),(1543,572025878461554743),(1544,549493036112338997),(1545,1013428677710028996),(1546,999917878962176135),(1547,118761551634579),(1548,139104396001444),(1549,129757540425929),(1550,4686035998007800373303),(1551,1130525566757953671),(1552,35738289143833),(1553,15503753380),(1554,572025879736934462),(1555,571992890830938160),(1556,571992890495352854),(1557,571992890495377430),(1558,4169459613796873543697),(1559,999919528296767623),(1560,4169459613797343305769),(1561,129757875970249),(1562,53330676531260),(1563,569519521424225367597751271558),(1564,1040442026183917703),(1565,4685909891720541560857),(1566,999919528296767638),(1567,109960827248721),(1568,950367285595668612),(1569,1085494518957334694),(1570,1040432130579267720),(1571,7969898751338826875015),(1572,846776247694762153),(1573,752158319288533062),(1574,1148524020133838998),(1575,7969930299079092674713),(1576,9335065929974743187652),(1577,1040432131183288470),(1578,864791188107345973),(1579,1144037465621381325),(1580,8302025743848535490655),(1581,30829748465705265861550086),(1582,12282405033),(1583,423386197419933718),(1584,255035295166724126634533765124),(1585,1144046262788145329),(1586,139100369002632),(1587,38386715538020300621275180),(1588,436899746289295377),(1589,127006882062505),(1590,37783433377475084505653318),(1591,83569393803297),(1592,224855832567814),(1593,563003285440069692),(1594,123709689569481),(1595,1080990362527146057),(1596,423386197889835033),(1597,563017029805056045),(1598,959377232891216025),(1599,127008023060646),(1600,8855405520568055570473),(1601,1764713253186827332293595865694212),(1602,563000534513369133),(1603,391858251249369095),(1604,4685909895568966672416),(1605,571992889958408224),(1606,14161453220),(1607,139103388999853),(1608,14430150857),(1609,76473781971626089083576337),(1610,4021858626415561875526),(1611,572025879535558743),(1612,68725986951200),(1613,106115422920873),(1614,1139528359979245632),(1615,38085295888482371839295534),(1616,591805162583386717836973244550),(1617,4021858624766025973828),(1618,761196308224721031),(1619,76471974546533565092659224),(1620,120960574963913),(1621,423386197419933721),(1622,1148554810352263394),(1623,508960089911697440),(1624,896286151345365074),(1625,4685909891720273322016),(1626,114905475432480),(1627,972870438983245957),(1628,139103322169557),(1629,117111478493331),(1630,563012080190726176),(1631,33539064520742),(1632,4058752127208774099017),(1633,1148557008368713906),(1634,10846928735012546469897),(1635,824251651548455047),(1636,4649011904371877331020),(1637,119860593500357),(1638,47832447107091),(1639,563017029335531597),(1640,13503584176538181550119),(1641,139100369002649),(1642,972895727750684819),(1643,1013427027099984008),(1644,8818336396986193051784),(1645,117110136406149),(1646,959372835650085017),(1647,139652338819167),(1648,9664471073),(1649,92915712581717),(1650,1080973868241920017),(1651,508963937866604583),(1652,307043285955930541509908742220),(1653,999917878961823879),(1654,999917878961578119),(1655,69826371084375),(1656,8522967767039405907993),(1657,30830486416546749686530052),(1658,38386900045993434027507756),(1659,53332622811168),(1660,30829305680793252013326340),(1661,1144037465621504206),(1662,7896165820435117293640),(1663,1071983717189468310),(1664,130857387352233),(1665,21761550277852453192908804),(1666,17531416839961858464342022),(1667,4169459613798484222000),(1668,1819489987276906528),(1669,3837359664329499680836),(1670,68725987065921),(1671,572024227046481959),(1672,4058752127205888016406),(1673,4058752127205888040982),(1674,572013781216305199),(1675,999917878961954963),(1676,905316443633033350),(1677,999917329071923353),(1678,129755526832261),(1679,4686022496006420889679),(1680,572004986935435337),(1681,1783478785128718412),(1682,13503521126143398363185),(1683,855784546058444950),(1684,9408965508355497320620),(1685,15905980557),(1686,29319956398883712532529156),(1687,16979329088),(1688,391847256133115929),(1689,9371909829592087273534),(1690,963883583378350217),(1691,7859218306690127929497),(1692,130857387704455),(1693,30830929165428868883472390),(1694,459421593857802316),(1695,968374537145335961),(1696,53332018855968),(1697,53332488618001),(1698,37783101318059662709833774),(1699,4464575966839121977352),(1700,4685972946511357853718),(1701,3837386685927331012676),(1702,314467601055266492132563820548),(1703,3210048751038498021398),(1704,549493036447842323),(1705,1787996129121157170),(1706,51682885427219),(1707,8522967772538641825847),(1708,391851654649405465),(1709,38387232159450402621153321),(1710,103366241058963),(1711,1842007985816510510),(1712,4685936917166730846270),(1713,436884902143983641),(1714,38387232159441056772317225),(1715,869295345343234214),(1716,161082346160172),(1717,68726725238869),(1718,1004372540053184550),(1719,3837251556495415607321),(1720,1837538475210555468),(1721,1035941177416278183),(1722,69827377856572),(1723,4685981954812271992864),(1724,4686036006804967137335),(1725,2576175538225075449395465706487852),(1726,4058752127208505663561),(1727,7969714099905612619911),(1728,2089231806845364757556692634509316),(1729,2292169807571370176393482675994628),(1730,17531453733450004876681220),(1731,68723436593188),(1732,34088820334630),(1733,2576143337577404545406726624821264),(1734,572024229798355023),(1735,3099395315889243996164),(1736,68725584339012),(1737,572019280922157135),(1738,3837283095438514528281),(1739,3837206520499544596488),(1740,143617668984422448746939432964),(1741,508942496182009897),(1742,860249655597301801),(1743,1787976886391980036),(1744,68726725271643),(1745,4686022496006420889647),(1746,15053106176229332729888),(1747,68726724976693),(1748,8032148673972031706720393975250985),(1749,27203708975711765798461486),(1750,131951596798037),(1751,4169459613797343174701),(1752,508967238012370989),(1753,68725987065881),(1754,436895898468458528),(1755,391843405828792327),(1756,30829748429675369062522886),(1757,4612235519711716900941),(1758,1819524072808636460),(1759,38387564232378275183771710),(1760,563017029469773901),(1761,990910679572619397),(1762,69820151979125755559075862),(1763,270245118056210477),(1764,554003234286264358),(1765,4685981958661636603942),(1766,14647106637931078631428),(1767,2140029502325107499012),(1768,468430991934283783),(1769,684626314707345432),(1770,19647332235249081842548777),(1771,1787975784867184646),(1772,807168341448865030987638505513),(1773,508963938873499696),(1774,12483657775),(1775,468412297619251205),(1776,4362584112),(1777,3209981184398831304711),(1778,15089828495700107870212),(1779,123616465476733266517180420),(1780,1121522759509000256),(1781,572025878461669447),(1782,572025877991931983),(1783,572025878663061566),(1784,68725584339004),(1785,28715419661567706930397188),(1786,391858252256043027),(1787,76170665541434588003737769),(1788,14462814842529937571886),(1789,855784545655636019),(1790,37783470270965980770811950),(1791,68726725025851),(1792,309519165997553764118347333678),(1793,508966138500735024),(1794,14905478154053499658272),(1795,572024230267854903),(1796,76171182090807096301387908),(1797,139104396042404),(1798,4058752127206894723113),(1799,15053115173532311601228),(1800,88255421988844984502124548),(1801,539807146797449369332682391687),(1802,77077839584549018143350918),(1803,4685936904520669257750),(1804,896316943107244164),(1805,1035927981732978822),(1806,436899746759057433),(1807,8892344072204908544196),(1808,9371508992730026483767),(1809,4685936918815998386249),(1810,100617462005910),(1811,140203907670182),(1812,3837314620635906121735),(1813,15101075580),(1814,33551455035462749084246022),(1815,1148524020133937302),(1816,55313042229327946379411543),(1817,1040455772025577607),(1818,38387564205356126590017558),(1819,37782363340203724858834988),(1820,4648867771589668995111),(1821,57177826205701),(1822,508960090381033489),(1823,123705863905296),(1824,936859236565573641),(1825,16712081534),(1826,255033179546521786635035754500),(1827,38387564205356127059632169),(1828,19647369106213181461676036),(1829,69825297080375),(1830,344402313414542096879673174172614062047296),(1831,1783487578738401321),(1832,1639378441399410732),(1833,8892303534860459884680),(1834,16711688288),(1835,3837359658831538847752),(1836,69823350923296),(1837,243207575561093124),(1838,139101174472756),(1839,563000536124137532),(1840,3800452665381587591190),(1841,15503769639),(1842,15502729255),(1843,626465972009548977187404972164),(1844,124258304303237),(1845,16980385918),(1846,1967626491485638722245902460985348),(1847,131952670613609),(1848,869296994006646920),(1849,127007083274373),(1850,9408879933363091505321),(1851,8855193843688987762712),(1852,1139543212379513001),(1853,4169450606598088564777),(1854,807160482324201356930176049158),(1855,1139537712271237289),(1856,16980123760),(1857,14905541230836763295776),(1858,8522967772538641768473),(1859,127007888580741),(1860,1144051208039677976),(1861,16711753752),(1862,787363113913812902760973451300),(1863,2576145820409765940264110351941664),(1864,391835709717291015),(1865,75264155175732809044598825),(1866,38387564205351728073662512),(1867,4169401049959085973511),(1868,4169459609948582846505),(1869,69822218338743175975985174),(1870,140203236188335),(1871,436884902009765905),(1872,270245118056177705),(1873,3837251556495415623687),(1874,1040455772629418119),(1875,12282404997),(1876,2292135137996457148764911801876486),(1877,131945757810729),(1878,1080990367828746281),(1879,314470926228392185669124931588),(1880,1139543212043968681),(1881,1130507972356915350),(1882,4169428057811008667684),(1883,7969817686545534091396),(1884,572010483352567863),(1885,40133852315665),(1886,62871559102898828831039510),(1887,8855473044871222468647),(1888,109961364021320),(1889,126447528517671),(1890,1040455768535539844),(1891,8486258962214796730392),(1892,1080956277666685031),(1893,9371981909726180876393),(1894,423386197420032007),(1895,436884902144081945),(1896,896320791733649543),(1897,3837287601237500936200),(1898,1474585),(1899,8522967772538641850423),(1900,4169324488765286457369),(1901,8523413684433531846788),(1902,139102382563529),(1903,51683154124822),(1904,69825095983126),(1905,69820151992636554038665266),(1906,3006759),(1907,3800421130838347161625),(1908,3800421132487614603289),(1909,761192459464155270),(1910,8264789916149677891593),(1911,8486511133005321936967),(1912,1035911484024823841),(1913,53331683287072),(1914,53331481927712),(1915,4169450606596947574831),(1916,224855966556183),(1917,10201341985),(1918,65289669010057028514816145),(1919,4685981958111276752969),(1920,990909030104375449),(1921,38386973832963681685938208),(1922,4649079440771954163756),(1923,38387564205356124442271766),(1924,626470503857577106270115397657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613720,get4 s2613720 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613720 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c4e989cb0ccd 0x272e0a4833d1ac6 0xb4c39c842f1171 0x272e0a4833d1396) (w 0x25e2785c42f1de5 0x32cc53083d31df2 0x50c5678cf70aba 0x1a2c66f49798a5a)) (q (w 0x45a77cc4891967 0x25e43d74f0d80d6 0x35546f249799652 0x37944448ecc9bcb) (w 0x882444cd550442 0x2f8408780bd00a2 0x3c2c787c3d30192 0x3c4e3da8f118286))) (q (q (w 0x3c4c3458f110f45 0x2d4a788c6511652 0x32241738c8b159e 0x2d4e0a4852d1e06) (w 0x27b60a482e313d9 0xcec184830f0295 0x2b3c2ae8afb0486 0x32220a5c14f0a5a)) (q (w 0x8e419e4afb8a5a 0x52467b4f0385ce 0x13ec4e54f138a5a 0x8441614f1589ea) (w 0x1ef2161cdcb177a 0x85c2ed4dcb8d42 0x18541918f178ce2 0x116c0388a869e33)))) (q (q (q (w 0x1e6a543c47f001a 0x1e32040c82d0102 0x391c1614e4d9c9a 0x157421487130e36) (w 0xc5278dc55909f6 0xc141a5825f056e 0xade30a83230b1a 0x124424980311a75)) (q (w 0x1ff417b82b68b1b 0x1fac41281551642 0x157421c89690f1e 0xbf47868bf2856f) (w 0x3c043c782b702aa 0x17f46ec849701ba 0x163430a845b0ce2 0x1c4438d872f1e36))) (q (q (w 0x393434580810e26 0x1f244b484390852 0x157427a84fb0846 0x16c1ac40818ab2) (w 0xade219895b0762 0xa742ef81d3158d 0x1c8c3b682b706ee 0x10cc67487050e22)) (q (w 0x3be437386b4853b 0x206040854d0c5e 0xade2ac84fb1e21 0x21bc0de82a10f41) (w 0x1eb46028a1702ba 0x125c06e8f0f0f4a 0x19c418285fd1bb2 0x163439786150646))))) (q (q (q (q (w 0x10a415b8f1b0e22 0x15744bc84fb0866 0xade04086510ab2 0x2f40288de719e5) (w 0x3245f08495021e 0x3c42191c3d305ef 0xadc296852b0a4e 0x28942ae40818102)) (q (w 0x1edc6e58080856f 0x33dc2448c9c8103 0x19845ec40818102 0x1f741b085690ade) (w 0x30cc40a45df979e 0x1c1635085bd101a 0xbf44ec8e85100d 0x1f742ef8a171cee))) (q (q (w 0x16b45948705102e 0x1edc04085a90b46 0x4cc2aa40818ca2 0xd344b847058866) (w 0x18453e86090386 0x1c147404713848e 0x12243458cdf0102 0x1ce43ba8f188f1f)) (q (w 0x1e3e3c787bc92e3 0xddc22d8be50769 0x3a043de497990ce 0xd8422d8482944b) (w 0x3bf43c34a7d8992 0x2f6427a85550846 0x132453e849106de 0x51c3c787bf06c2)))) (q (q (q (w 0x1ef42448cb30102 0x1772040c0811df6 0x25a4160478f830a 0x18642ab849694fb) (w 0x1f3a590c86706ee 0x20453e87b716a6 0xa743e44a7d9dea 0x7fc32886870f6e)) (q (w 0x149c295852d1dea 0x122453e8cdf14fa 0x149c27d8558853b 0x2f665638ef694fb) (w 0xcec17382d70e12 0x9145618abf0852 0x20b25f2ccf70aba 0x2f944138b530d0e))) (q (q (w 0x2fce53e865119ee 0x2a1a14ec29d0f7d 0x157427a842306c6 0x32ec26483610ab2) (w 0xcb44a186b486c7 0x2f644e94a878992 0x2b0c39c833b05ce 0x3c2c5ecc7b7048a)) (q (w 0xd8c2958a870582 0x18bc3288a7d053a 0x298214ec0810a9a 0x298641387af084a) (w 0x2fca543cf090f3d 0x2d4c3da80c91cda 0x29f45308687150e 0x3032530ccf70aba)))))) (q (q (q (q (q (w 0x15942b488591622 0x16f4543856f16a6 0xe8c1b087c90d0e 0xa742ae8cf714c2) (w 0x43a530c08114fa 0x18c06483d317c2 0x20b43da8b539dea 0x14b453e8687150e)) (q (w 0x2d4c3d74bf38a56 0x29f45f988270fbe 0x367c6914b538a56 0xc8e064852b0646) (w 0x16142c487770f1d 0x2fce232848b0442 0x30361b7848f1d79 0x30342c2878f0b11))) (q (q (w 0x108c5f982f70eee 0x2d1c191850b0abe 0x3242b2856910b2 0x2a1c3da856f02ba) (w 0x29f434385bd0476 0x2d4c1d1852b0a5a 0x29845a983610f92 0x2c7a17bc081053a)) (q (w 0x2f840878497005a 0x29f43cf8abf0192 0x2f942ae84291e16 0x2f62191ca7d0ca2) (w 0xbdc78583230a56 0xa74040865114fa 0xa740a48080853b 0xdac4728268853b)))) (q (q (q (w 0x27242b787eb0ffa 0x2c6c416856913da 0x2041b185ad065a 0x1edc2de86870bee) (w 0xbde0408149053a 0x177a191c5ad0f7d 0xbde14e82f71d92 0xd8e17b8a870101)) (q (w 0x52e7898afb0295 0x1eb22efc7a5105a 0x15bc2b48ecb0296 0x16b42d185df06c2) (w 0xa7404083630292 0x16f434385f705ee 0x19844888ca88297 0x15a449e856f17f2))) (q (q (w 0x2f3c35a87dd06c2 0x1534317814b1d92 0x20614e8081065a 0x16b42b48c1b1059) (w 0x1a1c2de8a111d96 0xa74040852d1cde 0x1c144b440818912 0x156427d8abe8297)) (q (w 0x118c4b8429d8aba 0x1bdc6c6873c85ef 0x219c590861508c6 0xcfc50e89d286c7) (w 0x5243de45df8e72 0x1a8406a87e88cc3 0x33dc66983d31112 0x156427d855d084a))))) (q (q (q (q (w 0x222406a87b88f1f 0x109427d8cd307a6 0x2042ae855919ee 0x33bc1768c669113) (w 0x2ca42e581290cee 0x108c21584250c22 0x1fa413381330aaa 0x16f466986a10f1a)) (q (w 0x52404086510bee 0x1f22094c889028e 0x1ee2094c1290296 0x191c40a414b97f6) (w 0x1fca176cb1d1652 0x371a3c6c7e714c6 0x834692824d111a 0x1e3417189c70672))) (q (q (w 0x1c3c3b68b2105da 0xf4c388871f0dfa 0x109421a84fb0d42 0x19442ae855919ee) (w 0x334c1d181b10912 0x5246e542ed8bee 0xbb6094808105da 0x234c60188c910bd)) (q (w 0x214c2b4864718d6 0x201c1e986fd1642 0x33dc4b4842509f6 0x6c4244855d0ab2) (w 0x33743dc46478746 0x191c38287c88e1f 0x4a6094808105da 0x20344528361189d)))) (q (q (q (w 0x13241e642ed8d42 0x2fd4413864786c2 0x4a43df4705820e 0xd842648c4e8f1b) (w 0x1574211878d1113 0x2724416478d8102 0x1efa446c5f70d0e 0x4cc2aa84231112)) (q (w 0x4a609480810f1a 0x22240ff888d05d9 0x31743fa478d8102 0x31743fe488d900e) (w 0x25c609e8c7c9193 0x1ee24f6c0e91b99 0x274c19f48b39166 0x3bd4530c7391423))) (q (q (w 0x2a1e3e488b30412 0x4a4244868719bd 0xec400a83589637 0x33441534b1d876e) (w 0x33a458e848f06ee 0x348c38887270eda 0x10cc293852b0a5a 0xa9c73187c69643)) (q (w 0xec41b7848f06ee 0x2c84219855f07ca 0xc1c37f4b218f92 0x7fc3288b20968f) (w 0x2c86094826d1636 0x2d4e66986870ff1 0x1c3c5a98a870f79 0x14ac29680811642))))))) (q (q (q (q (q (q (w 0x262543c1290a4e 0x1eec3dc88b304f2 0x2c743938d228133 0x2d4e1d883e51643) (w 0x157c5a9836f0fe1 0x1eec34387c90866 0x2a1c094808103fe 0x1b9a3f8c1291452)) (q (w 0x11946fa4a878292 0x1fc654387f096a7 0x1943678b530d79 0x37441d883b7002a) (w 0x18842cc406586ee 0x4a43f88a2896a7 0x28a665387e88fe3 0xb8c2858739067d))) (q (q (w 0x1a1c21187c90abe 0x14ac04087bf1112 0x1b9c3f881290a4e 0x1ce432c833e8a17) (w 0x1b9c0a4850a97b3 0x8247858a608a17 0x177a459c8b30f92 0x1a1c4594a619e16)) (q (w 0x4a4293852b0102 0x337c543850b0dce 0xce2285c1290912 0x59a459c30505c6) (w 0x9bc1458167802e 0x90469188bd0dda 0x271c1718f0b046e 0x1f24293852b0362)))) (q (q (q (w 0x20409486e71636 0x25c64b887be84df 0x2044b8826f0131 0x142c3f881290a4a) (w 0x266244812919be 0x348c2ae83ab092d 0x13ec58f41299dea 0x156467b84970802)) (q (w 0x10c4779426f8aba 0x4a4034826f1a46 0x2f436086bd0d9e 0x6472b40698022) (w 0x64c02c86f50e22 0xcc1bb837119f2 0x9be04c879c8253 0x43c04081b100d1))) (q (q (w 0x9bc073810f1b6e 0x64a218c6e70292 0x10242c18f191dca 0x2040d887cf1152) (w 0x39c24b80330926 0xe0c39a86fa89f7 0x1f3c5ef8a390326 0x1854231812909f6)) (q (w 0x125c24982110066 0x6c463c8c5f1aaa 0x9bc07384310102 0x4a6218848919be) (w 0x24ba0c9c361078d 0x10c613c83010dde 0x67c44f44fb89fe 0x1c5c67787108a17))))) (q (q (q (q (w 0x10a43e782c30b9a 0x4a42ae8cf7144a 0x26450b42c38dce 0x1b3e0398d188133) (w 0x43c24b802d00d1 0x13ec34587fa80d3 0x1bee27d87fa8ddf 0x64c0c8836f0b15)) (q (w 0x3c5437e85fd046e 0x108c2ac81b1053a 0x1e2c041855d0852 0x190c4b487fd1926) (w 0x1bec03480e50582 0x6c404c81290d16 0x2a52072c26f0102 0x3740728a851782))) (q (q (w 0x20404c81b100d2 0xd8c59140e584de 0xb0c67b81291016 0x9bc04081b101ca) (w 0x656182819486c7 0x17f627f82d31d9e 0x33bc19786331395 0x17347478a39177a)) (q (w 0x17f4405836315f6 0x33dc03484f501ba 0x394161855d0ab2 0x9bc09480810362) (w 0x4a43dd40e58132 0x20404c84fb0587 0x39624480e519be 0x275c197c6a110a5)))) (q (q (q (w 0x20521b1c0dd0f7a 0x3a6c40e432f865e 0xd8c197819f0a96 0x20407281290dde) (w 0x2354156432f8132 0x263c40a8a1902d6 0x9e40d884310d16 0x39445f881486c7)) (q (w 0xd8c28580810132 0x394094832f0bee 0x4a604c82790102 0x214c4eb80dd00d1) (w 0x2f8c42c432f8362 0x1a1c03480dd13ae 0x1ad2034c1b1065e 0xcb403485f709f6))) (q (q (w 0x9bc2a6862f0252 0x20404c82c301ca 0x1a427d8cde80d3 0x26404084890586) (w 0x2c92034c26f0286 0x2c9a04cc0690b36 0x1c12072c0690b36 0x16842cd87af196a)) (q (w 0x112428c83da8253 0x203417683610886 0x4a435087a3114a 0x1a42d0808103fe) (w 0x26604c80e484df 0x26440b86871039 0x1a42cd826f0a5a 0xd843ed83c88133)))))) (q (q (q (q (q (w 0x3a1c26480851976 0x169c04087bf01cb 0x285c74087c700d2 0x394406426f8132) (w 0x1e3c04042c38b4e 0x3c6465842ed8a5a 0x137c04287750796 0x108c17688a5101a)) (q (w 0x3b342ae855919ee 0x1a1c40e852d1912 0x1fec13682c3102e 0x285c13787e9102a) (w 0x1a404081ff0132 0x166c16040999daa 0xf745ec426f80d2 0x15741ed852b0a4e))) (q (q (w 0x108c1e485190826 0x2144448361143a 0x1fcc1d388530992 0x2640348081100a) (w 0x201c2d387fc8583 0xbb62d387be8587 0x20407287c900d2 0x3942d387ea865f)) (q (w 0xcbc16043638fea 0x9be1378a170d0e 0x108c444878d0ff9 0x250a197c0810aba) (w 0xcbc296882d0992 0x1ed2197c0690b42 0x4a226fc7a11392 0x137c197885f0a5a)))) (q (q (q (w 0x1a4040859b0b42 0x231a094c26f0132 0x2724186855d0752 0xcbe40288590a5a) (w 0x137e13682e30515 0x33dc1d482f70921 0x1ff42968afb0aba 0x2f4c0ae84df1016)) (q (w 0x2042de832f01ca 0x285c137809900d2 0x1fca17bc5f70252 0xbdc3f387f91dae) (w 0xbde094826f0132 0x20b2197c7e110bd 0x2041368ee301ca 0xea407287fc8753))) (q (q (w 0x1a4040832f0b4e 0xbdc160826f0132 0xb041b18129142e 0x2040948a1705ee) (w 0x29da04cced500d2 0x5c475887a305fa 0xd8411d412999a6 0x334c0b887a504df)) (q (w 0xb0603485a10102 0x8ec1b086a11019 0x1a42d0808102e2 0xd8446f882c85ef) (w 0x20407381710476 0xb0417b80690b42 0x9ba160c0990d0e 0x168416087fd02e2))))) (q (q (q (q (w 0x9be04c80690102 0xb0604c81290101 0x1f1c74286a11039 0xcbe35087fa85ef) (w 0x9bc34382c105ee 0x39e466987ac8583 0xbde13780990102 0x39c34388df10b1)) (q (w 0x20121b1c0811cf2 0xb0417b83631cf2 0x9be04c808104de 0x5c417e8a77121d) (w 0x166c1d388170583 0xb041d342f78af2 0x205a160c2f7102a 0x39fc40642f79cfe))) (q (q (w 0x5c460282f70b4e 0x166c3d742c18582 0x2e8403442f78f5a 0x224463243638f8e) (w 0x137e3d783a98ef2 0x137c2d383a90f49 0x9ec442862c8753 0x137e3218e7505f2)) (q (w 0x137c41644fb90be 0xea474284fb0b4e 0x15a47438c05191e 0x1a4040817106c6) (w 0x169c1b087fc89f7 0x13ec43588070dca 0x1a4040809904de 0x1a42d087be8133)))) (q (q (q (w 0x146422183da84df 0xd84264888906b6 0x142e35087a289f7 0xd842b7862709f6) (w 0x2042de87c704de 0xa2a137c0990286 0x1a843f4826d0262 0x4a42de8bd302ba)) (q (w 0xcbc13780810132 0x4a473c8ed48253 0x262094c08104de 0xd6a094c1290292) (w 0xf2420983db1dba 0x132404288890a32 0x50c17b426f86c2 0x1a404083a704de))) (q (q (w 0x1f22197c1290132 0xd6e07282ed85da 0x20419782c1142e 0xbda160c12900d2) (w 0xd6c197c3a704de 0x4a404c82c1029e 0xea21adc08100d2 0x285c0b88e87180a)) (q (w 0xb040a7832f06b6 0x1a404080990252 0x20542d0880c8133 0x39e443f8a168253) (w 0x168441642c19d0e 0x16843f5435b90b2 0x172c74643a98fe6 0x36f438f861103ca)))))))) (q (q (q (q (q (q (q (w 0x1ce4211822d15ea 0x33dc19e833907a6 0xb8c53e8afb0aba 0x1e9227dc52d0292) (w 0xd6a2a5c7ad0b42 0x1a41d4868709f6 0x1fe2034c5bd1b96 0x1ee21d4c7b50196)) (q (w 0x9bc34383a909f6 0x2042de8dcb00d2 0x1cfc0cb81c880d3 0x5c427f82f9125e) (w 0xb0404c808100d2 0x1a604c80810912 0xb0640b859b1029 0x42217cc06906c5))) (q (q (w 0x5c450b436391aa 0x1cb2072cc0501ca 0x1144eb8a1706c6 0x106460180e5073a) (w 0xbe46808c6b0ad2 0x1224040809900d2 0x20677487c680d3 0x1f1204cc3771351)) (q (w 0xbe634f80e580d2 0x162c06e86131761 0x294c3fd8a371982 0x205c40685cd06ee) (w 0x1a8c36f87d3102a 0x39417c8bcf00d2 0xea65f0872a86c7 0x2a3c30383e30e21)))) (q (q (q (w 0x34140c882410dea 0x220c184830f061a 0x162c6778613005e 0x10442e68cc1146e) (w 0x13ee1bb87df0fca 0x108c0ab8c5910cd 0x3304618879b0c32 0x189c62845fd985a)) (q (w 0xec42d8834d0ade 0x2c3449146df9cf6 0x25e430c846308ca 0x158c292886710fa) (w 0x10b421b879b02ae 0x17f42e786df0846 0x17f61bb851d098a 0x10b40c5801b1b1d))) (q (q (w 0x264599896d0386 0x6e1bb89b500c6 0x91400d85fd0f69 0x3b22fec1ff10be) (w 0x62c1e986dd015a 0x162c6778c3107c6 0x1734547801b146e 0x356c3e482450822)) (q (w 0x7fc1bb84fb0bfa 0x70a00dc689179e 0x7c421d833d0136 0x1c44563874703e6) (w 0x2a3c61883e31b26 0x20b42e6824519de 0x1a2400d87d5104e 0xbe45e780690ca2))))) (q (q (q (q (w 0x6e3e3836301ca 0x26e1e6803b0785 0x3b6072851d17d1 0x2b5453f401b8036) (w 0x1b1c4f68b8885f3 0xd8e183812d0e06 0x10ee309848f0b09 0x39c1868e171ab1)) (q (w 0x50428f8a1089f7 0x1b7e73580e48bfb 0x1bbe51b82a10b15 0x173433986131981) (w 0xe961d280e48df7 0x33d41d883510d8d 0x14942b184230cb2 0x9b45c383771ac2))) (q (q (w 0xb841868ac91ba2 0x220c21d8bbc8cb3 0x2d3c32c88270b9a 0x374456488ab0c82) (w 0x10ee1868c2b04da 0x341421182410c0d 0x162c292802f0ac6 0x201c2e68eff146e)) (q (w 0x19061bb830f0612 0x173451b8ba50b15 0x6c41bb86410f92 0x19063df8305098a) (w 0x116c53f80dd023d 0xec4025834d18a2 0x14942b18423076e 0x131428e83771ac2)))) (q (q (q (w 0x10ec45586410f7e 0x9bc262851d0362 0x39434f83a50dbe 0x16dc547443b8036) (w 0x341437a82410e22 0x28dc2c5802f0322 0x173467783770822 0x1e720c8c30f0612)) (q (w 0x9bc3d5443b8876 0xcbc2d0869f1046 0x2a7c0b88c8c865f 0x1f222dbc4c50ff2) (w 0x2fda320c30d0df6 0x19663f58171191a 0x22340c8c1910df5 0x1a242db86590c82))) (q (q (w 0x10ec0d8826f074a 0x1a7c28e8069065e 0x243a137c01b01ca 0x1e72197ca0d0c4e) (w 0x19bc24b426f84de 0x10ee0738d59146e 0x217a197c171065d 0x1be466245b78d12)) (q (w 0x14dc216874f076e 0x186423185891992 0x19061bb887d14fe 0x19661a880590769) (w 0x1af236fc0cb04dd 0x14dc664874d0cb2 0x28dc24b8463081a 0xddc0738dd112f6)))))) (q (q (q (q (q (w 0x173c3204659936a 0x19061bb8a370ba2 0x13fc16981950671 0x190406e814112be) (w 0x1a432c85b70f72 0x656072869f0362 0x1faa2dbc1710f71 0x1efa320cbe91192)) (q (w 0x14740ca87b9065e 0x644320419581ca 0x1b7c0ca84fb0f92 0x39434f851d0362) (w 0x64613783a50036 0x11b43678c750799 0x13041b08a0d0a32 0x147434f8191074e))) (q (q (w 0x6e3e3801b01ca 0x1720c8cde30bf9 0xc34678405d848e 0x504755833c832b) (w 0x5040c8426f85a6 0x15b414a419181ce 0x1a240d9432f8cce 0x24ba034c01b00d2)) (q (w 0x23ac197800d072e 0x18ac236846b06d6 0x13145fb8baf0c46 0x1e720d9c51d0ad2) (w 0x6cc34f87b704de 0x6c07283a500d2 0x18c75581c284df 0x2f3c0ae87b70f3a)))) (q (q (q (w 0x6cc137869f052e 0x6c07283a500d2 0x1a407241b38f7e 0x23ac0d08ea480d3) (w 0x2ebc236846b001a 0x13147438569153e 0x220410e81ca84df 0x344c981e114e6)) (q (w 0x217a0e5c27d04f6 0x8243ce81950322 0x3a0c5bf851e8323 0x1e84403880b0282) (w 0xcbc169892f0322 0x9bc28e8c5d0c8a 0x39434f84df074a 0x1a40b886e50396))) (q (q (w 0x15a40d98e871806 0x6e07687bf0036 0xaca034caf70499 0x12b425140e59ae6) (w 0x178c17f40ed88d2 0x6ce5bb800c8323 0x36620e5c0130379 0x140439e424d8302)) (q (w 0x23ec3e7426f8d82 0xfb404542ff8a1a 0xcbe1f385b88117 0xe5e5c6840315bd) (w 0xa9a1d2c1510ab9 0x2fc067824d1572 0x11c0d443ed84da 0x1f0a26fc5930b22))))) (q (q (q (q (w 0x2dac1db44fb83fe 0x6c3e04519821e 0x178e02382b48a3b 0x128a320c1ff0a39) (w 0xfcc1ed4387870e 0x372433946458826 0xe1a36fc5cd0d9f 0x2baa1c3c53d096a)) (q (w 0x152237cc2eb05e6 0x13be25484a709de 0x152629785d30ced 0x164237dc59d1a95) (w 0x26fa37ec5e90726 0x2f1c24847058b6a 0x44087472d94ba 0x1d1e11c8b708e7f))) (q (q (w 0x2c2c381474d829e 0x190c35a474f97da 0x11c71347758cce 0xbbc750478d94ca) (w 0x1f6e0bd8cda8f1f 0xcea3f0c4f907a5 0xac49247e5960a 0xaa439f810f04e6)) (q (w 0x1f9e56587e5054a 0x1ffa3f4c62b0945 0x20423f5c80103fe 0x10dc38947f1800a) (w 0x1c243b485ba886f 0x1c4e2968efe8b77 0x68c390822719fd 0x2bc4700472183b6)))) (q (q (q (w 0x18e46fe47f38a1a 0x1fe617283368feb 0x21ae231853110cd 0x67c0e68cc71dd5) (w 0xb94145487f91ce 0x138e27181c6910b 0x1c0a444c54515a5 0x22ba446c3810e62)) (q (w 0x226429a489187ca 0x346c5dc84a68a6b 0x2266259846901f6 0x9b406380db1589) (w 0x22960638dd6913f 0x22ae0c7837b0b15 0x22be0868a79165d 0x2d0a45fcaf70495))) (q (q (w 0x16cc43a48c78622 0x40425548c9869e 0x156427a8aec91bf 0x161c5c0858491cf) (w 0x25b629f8a689247 0x23224b8c2791985 0x34436348c98a1e 0x12b424149798182)) (q (w 0x164411185f49353 0x167c72349c78b2a 0x272e256847e9393 0x12124ebc5050aa9) (w 0x9e4316448589ea 0x11fe263847e9423 0x28662318da10921 0x289621985270aa9))))))) (q (q (q (q (q (q (w 0x11ea53cc6150929 0x23f44944a8588ba 0x5f400f83c691fb 0x24a42b7820307e6) (w 0x376c2e98a5c87e7 0x35141798654950f 0x23e40064a8f8e12 0x12cc2528c1501ea)) (q (w 0x2a5c0218a6691f3 0x2fc35e4a9584f2 0x28860a88a20952f 0xbcc28085151179) (w 0x182c5ea4a9f85be 0x2b4e284855e958f 0xe4c0c84ad58856 0x2b7e1b08c408323))) (q (q (w 0x23b257ac5bf0add 0x91475a4adf95be 0x1fe612287f895ef 0x23aa57dc52b092d) (w 0x2dec25384e9082e 0x10742514b0588d2 0x18c5ac4b1b8b22 0x14e629c8554963f)) (q (w 0x2c8e029802f021d 0x1494592c0630a31 0x28fe1c98a3e964f 0x2d3e0f981eb0679) (w 0x222a4efc05313bd 0x11b42414b71860a 0xe4403683c696ef 0x2e062038d3a96ff)))) (q (q (q (w 0x2e3617985b50cb5 0x22125d2c51f1a11 0x16b46b74baf84da 0x1564201843c9763) (w 0x14344d14bb98abe 0x9bc5a449a3828e 0x25f408c4bc18e7a 0xd6208cc04b036a)) (q (w 0x51419e41b587be 0x14ec61e497d85d6 0x2f3e0a1855c978f 0x387a5ecc2650391) (w 0xbf44794be1871a 0x28ae2b48a2a85fb 0x157a5f1c2eb1745 0x129a5f2c5050a8e))) (q (q (w 0xf642914be981ea 0xd9c6094bf387aa 0x1c845258cfe97eb 0x33e465f449f893e) (w 0x15cc1fb892a97f7 0x932495c1730ae2 0x8f43044c0384e6 0x13c43274c138b56)) (q (w 0x18b2167c2cf0c5a 0x120c2758b05016a 0x2d62b484690902 0x2d2275c5bf17a9) (w 0x23ac24140b58012 0x11bc617839e89e3 0x16402986c0960b 0x11a425984a29837))))) (q (q (q (q (w 0x30b60b9890e9857 0x30ce532878d0739 0x1874230824d054d 0x313e2e08bd488c3) (w 0x9da628c5cd1b7d 0x2c345c442778866 0x2dbc72983da9713 0x11ec00c890c96df)) (q (w 0x3176739800c98b3 0x31f631582ab0955 0x11a45768adb13ed 0x15a4111859495b7) (w 0x2bb62f885f5071a 0x315a443c8871c0d 0x5c0b44c5787aa 0x327678b86749913))) (q (q (w 0xec41dc802d0709 0x14bc2128554870b 0x32c61cc84a6994f 0xac25d1c14f1745) (w 0x64a659c28101fa 0xf6a0c9c0730716 0xba418a4cb58a36 0x297410b88db117a)) (q (w 0x1ce438e86350cea 0x330e393835891b7 0x2e8c662c1e70675 0x331e0a7830d0fce) (w 0x2c6202fc14d00bd 0x6d41da4b1996c2 0x306c39e41b5876e 0x23e04780a496c3)))) (q (q (q (w 0xab254bc0cf152d 0xe5a668c6830c4a 0x119475443978802 0x185c3c7440188c6) (w 0x32c3d44cd392ce 0x124430c855699b7 0x105c5b14557892e 0xe447194b63873a)) (q (w 0x15c4102898e8723 0x193266ec56902ee 0x89c15a464d88e6 0x2762528c1a314a2) (w 0x2dc43742c98592 0xb2c4ec42c98592 0x9e42b482c90c5a 0x68c66e81e08593))) (q (q (w 0x81414a42cb8592 0x782102c1770ae2 0xb2c2c982051506 0xb2613c85690592) (w 0x15a45178e191db5 0x27fa164c2c904f2 0x16b41da42cb9322 0xe64719499180c6)) (q (w 0x3376659800c93ff 0x33a60bd83690ae9 0xa52679c0050f85 0x17d214ac1770602) (w 0x266267bc64f07b2 0x9a24ccc31b1356 0x9a613c89bb0ef6 0x26ee3d381ff0f51)))))) (q (q (q (q (q (w 0x33e63eb81ff0fb1 0x1652682c4fb0f81 0xbac5614d19808a 0x18b434082b49a4b) (w 0x34ee475856e8d03 0x2f523f7c0d90fdd 0x2ff64758c2317fa 0x1f026a5c0050f81)) (q (w 0x11ac2414d6f81a6 0x34ec44b8c229b27 0x2f5244bc56911d6 0x256a1fec3fd07f2) (w 0x24863d287af1242 0x1e7c4908ad70149 0x245648a8a4a9243 0x17ec20684dd1231))) (q (q (w 0xcdc33a8673041e 0x23ec31a8b9907d6 0x9fc46645fb85ca 0x23361b08c4e8ceb) (w 0x196c10683e31179 0x2fb4585833d0672 0xb401589fa95af 0x32474886c08057)) (q (w 0x2f541fa8e0a93f7 0x185c48243f58b7a 0xd541f58916989f 0x137431a88fb0caa) (w 0x21c420686350cae 0x18740f743559546 0xa9455b82a6922f 0x251c1a88ca29b33)))) (q (q (q (w 0x293438388910d8e 0x7ac32a43518bb2 0x282651c2e9066e 0xd4424682730afe) (w 0x21c456482f90a62 0xd42050cdd106ee 0x19bc6aa886708c6 0xddc6e880a10622)) (q (w 0x1ce420885b88143 0x251c1f18c9486a3 0x118c1a8448d9122 0x1c2467a87690922) (w 0x85c52e43518e0e 0xbac19b457f90e2 0x3b243ee4ac9861a 0x22e0fa808a8fbb))) (q (q (w 0x2fa20fac2fb1891 0x12d45f04be988e2 0x26a623489a897c3 0x2c6a4ccc31f1331) (w 0x169404c4b1b8726 0x2bee1b88afa8133 0x1f9258fc5a5163d 0x167c78347e58616)) (q (w 0x16ae2d58da89893 0x325641585a110ad 0x201261ccc3918b9 0x1b5262ec7fd0b42) (w 0x166c42b46d5810a 0x2e865d087c69b3f 0x179a6d4c3e70d71 0xb941a684790a06))))) (q (q (q (q (w 0x367e6cf885c8a07 0xdbc24a80dd0e01 0x144c23d834d0792 0x25fc04284cf08ba) (w 0x5c43bc8c388e03 0x1c046cf80d90fee 0x1c064bf81ff000a 0x1e723fbc1ff0f99)) (q (w 0x2f62380c0cd0e02 0x2f340b88c9b1326 0x37ec30f497f8ad2 0x2a8c4f4830501ba) (w 0x34f24c9c45d0c6a 0x33bc31a89931b82 0x1f3422e84910a66 0x144c62c499383fe))) (q (q (w 0xaf622e82bc93d3 0x35ac5ecc5b117a9 0x11746f685790b1a 0x30e429889e89873) (w 0x37041d182bd069a 0x1f3422e8ded0c6a 0xd7427542bd83fe 0x35ac5c28b5489d7)) (q (w 0xf461e884fd1be2 0x18442c9821909bd 0x2d5634987ce93d3 0x11ea15ec2bd0e02) (w 0x7fc0a9834d0122 0x3162048c70108ba 0x1f1a0a9cdc11bda 0x30e63db8b858b46)))) (q (q (q (w 0x1fda2bdc57b14b9 0x2444ee4c598a26 0x3b2c31a81528123 0x11740028c590d26) (w 0x17dc1e882bd0122 0x2463fb83a30e02 0x18844a982190b25 0x1c0604887be857b)) (q (w 0x169c62cc6930f91 0x187a380c0050e02 0x5c44cd4d3d9a7a 0x124cdc5690dca) (w 0x31c41e94d9f85da 0x1cb46e08ded0a62 0x9c3fb861708ba 0x298c4054dbf8342))) (q (q (w 0x172c4c94a638912 0x15e46358d0106de 0x371e29887389327 0x187c3a18d210e5a) (w 0x1ff440486351b82 0x7fc5318dbf1326 0x6842bc8d9f08ba 0x1cb46f68dc69327)) (q (w 0x18d46e0861f0e86 0x6843fb857908ba 0x244380899304da 0x266c3dc87010f9e) (w 0x1cb6003809108ee 0x1edc04883230009 0x383c64e43238e5a 0x31ec2dc472d8eee))))))))) (q (q (q (q (q (q (q (q (w 0x31c41378769128e 0x1d0e31a80db018e 0x24424488d30f75 0x16b43db85690646) (w 0x1efc22e81ef000a 0x1c043e741ef8122 0x1c063a187b88647 0x37b42fb81ff0ee2)) (q (w 0x1edc31a8dc108ba 0x1c023a1c0050b5a 0x11746f685f712fe 0x7bc3a186351b82) (w 0x1edc19180911b3e 0x2443df80050b5a 0xc8e4bf877083df 0x1f32380cd710e59))) (q (q (w 0x16843e381ff03de 0x24604887bf000a 0xbbc6ba81f11269 0xf4c31a8a8e83df) (w 0x1d0e28286568e5b 0x2f840c88a411995 0x18dc26e86568ee3 0x25fe2158db491a7)) (q (w 0x206440780911021 0x290658381bc9327 0x85c2fc84051261 0x21c452e8555149a) (w 0x298e1b28572949b 0xa92547c0f90019 0x305215dc2bb0572 0xeec4f44b078a7e)))) (q (q (q (w 0x15a42c8817b02e2 0x124a1ddcbd517a6 0x27a6073897b1702 0x60e74889790305) (w 0x2e060ff801b1065 0x23ea5f0c4071bd5 0x332e0988c718266 0x1016202840314b9)) (q (w 0x348610882170b15 0x26a26b8c39d138d 0x62443d4db586d6 0x11ac28b8a0c9b7f) (w 0x371e2c188a8941b 0x10641df849f1a69 0x18c445388b71ce2 0x1a44314827f1102))) (q (q (w 0xf7c48643bf833e 0xf540038e08914f 0x372e2b489c716e6 0xd8a6e6c39d16e5) (w 0x14b47304363970e 0x58c1104dd781ce 0x376616487b882c7 0x6942cb80410455)) (q (w 0xae014802a8b2f 0xa7216dc2db1269 0xa7636082211a46 0x2fde235851717ed) (w 0x2a86550801f1919 0xddc2968bc91ac1 0x3e425e8c469793 0x358666a800c988f))))) (q (q (q (q (w 0x378e25e8bab188e 0x12e407a84711515 0x2b7428f89d29517 0x2e8c66380e31202) (w 0x14243294cc7829e 0xf4c55f8ad29bcf 0x2b4e6d2852b0a4e 0x139c2ac812b11f5)) (q (w 0x15fa095c52d09f2 0x2e4430344e78a5a 0x3b4c1db4b918aaa 0x1db43b787111836) (w 0x9244be476f8bba 0x23de0aa88f68493 0x161a4bec14f15cd 0x358a2e8c5d1030a))) (q (q (w 0x280c1524da5846e 0x310400f890e9407 0x14144a74deb8c4e 0x37ee28487389beb) (w 0x2dca6fec1491931 0x2a12700cd3514e6 0x2e5c6194a858a0a 0x385e212855c9c1f)) (q (w 0x38662f989530d05 0x1da41e985b91ad5 0x38ce5a78d749c3f 0x335a599c5ad1665) (w 0x5b443f4dc39b86 0x21c0108d1c90ff 0x311412d81fd077a 0x27840b6887f0392)))) (q (q (q (w 0x21e0cf8c6b008a 0x1a0a12dceb30d05 0xef6311845b175a 0x10cc43fc50d17e1) (w 0x7844a986ca93c3 0x254e32186b68d97 0x157a5d6c39707a5 0x83c2c54ad795ae)) (q (w 0x2fc6690833b0416 0x96a622c5150cb5 0x16142c485cb02fe 0x15541f1865284b7) (w 0x153c5904c6b8a12 0x2c863848e1e8a9f 0xd5a68ec30b0d89 0x16d46094e478032))) (q (q (w 0x39362948d449827 0x168c6b28b5b0551 0x6ba5adc30d0312 0x9d46cc41af8072) (w 0x181c0f588be9ca7 0x352465541eb8c06 0x19141e448bf81ce 0x60452046458ade)) (q (w 0x17842b484de9483 0x26ae4d587b89a93 0x1ee272bc4070b09 0xf944c34c9b9936) (w 0x6246278672930f 0x6c3e64c4f861a 0x2c663a28b189cc3 0x2f32735c6c10b55)))))) (q (q (q (q (q (w 0xc441634e6d8ad2 0xfba163c63d04e6 0x2ae4572463d922e 0x18c0a18b190192) (w 0x2c662838838922f 0x262a737c14f0679 0x19cc20688bd09ee 0x21c0844e7190e2)) (q (w 0x21e0cf82ad18a6 0x1ee2084c0f91961 0x9d460147738ee6 0x314e2c189609807) (w 0x1f32658ca0d07b5 0x17845154e7589f6 0x133626687c49457 0x1f3273bc6a70f91))) (q (q (w 0xb745774e798d3a 0x2e0e1f38b8295df 0x36c23d8c850cb6 0x9b428287430c2a) (w 0x2d4e5a986829cff 0x222c15382111c89 0x150c61e4e4584da 0x3a1e1c583c2987b)) (q (w 0x157a696c0bd1a59 0x281c5194e8d8806 0x3a865f28bb89d1f 0x3542752c7dd0009) (w 0xe41e2427184e2 0x1141e24d51808e 0xf166a882b3006e 0x1f026a8c2f11ae9)))) (q (q (q (w 0x24441d4ea98122 0x3aa43e14eab908e 0x3ace06c87c09d63 0x16e275ac6ab0f91) (w 0x10f61f1843d0ece 0x1ee432b82d313b1 0x1d9e3e6850d0c6a 0x4ac4a38c6b1499)) (q (w 0x18d447d82f305be 0x13940d5412b8a1a 0x5d60ba829693b3 0x29364388abb11f5) (w 0x1f124ecc9d90019 0x1f3a3b3ceb50ece 0x1f243b38abb8d2a 0x20fa3b3c7c90d42))) (q (q (w 0x14246bd4ebd9702 0x3b263ab88709af7 0x3b2e35386910be9 0x308c2b883670b91) (w 0x252c69d4ecd8ad2 0x3b360be8ecc9297 0x1ee417289ef119d 0x15c40bd88ce93df)) (q (w 0xf5449485c906da 0x16440ed81a5073a 0x233e2b484df0b26 0x266a769c34d18e5) (w 0x37de2b486e51bee 0x69e0d38ed117b5 0xb243dc826b1109 0x337c6864ed182ba))))) (q (q (q (q (w 0xc144a840fd81fa 0x292400680fd055e 0x15bc2b880231da2 0x15a45e88cad0c16) (w 0xf6a011c2c90f72 0x132c3ce40fd8c9a 0x3b4c2b7464d8f82 0xb942b48bd10c16)) (q (w 0x8c32682c90f72 0x1efa011c6310f9a 0x2fc4df464d9d26 0x1f2432687b69493) (w 0x140e28189b08c9b 0x2ff63248b9717f9 0x33da0dbc67b036d 0x76c2b48a1317fa))) (q (q (w 0x19ee1648ecd03ba 0x8c2b481b70c99 0x19242398bee836f 0x5f405b8d2688e7) (w 0x308c2e388d50d96 0x11cc1ed835d17aa 0xb242b48b971d3a 0x31bc5b440b78502)) (q (w 0x18c43e684d319be 0x6dc1c8800d016e 0x106c25540b78ad2 0xf542fa86810cfe) (w 0x11c4528862d1c12 0x27fc522800d0502 0x2f4405b84bb0962 0x2de31880230ad2)))) (q (q (q (w 0x2354315849b055d 0x6de2b48e9d0d96 0x20aa20dc0d31069 0x11ce4aa87e31d26) (w 0x294490841b0f12 0x271c631822906de 0x12fc25881b70bea 0xff4318832d17a2)) (q (w 0x15a42a683d511fe 0x7c5ea85c70046 0x2dc1b48c2302e6 0x3a7a0dbc2c90f72) (w 0x11cc3e6878505ca 0x1ee461181730f12 0x1b2c23a84cb0592 0xda45ea85c7138e))) (q (q (w 0xf541ce85950346 0xf5c0118569000e 0x18c405b8009036e 0x1e5c1728a2088e7) (w 0x5cc239885d0fbe 0xda416487b91846 0x292239c0b70046 0x68c0fc8473007e)) (q (w 0x7c0db839d0b2a 0xda447f8c2302e6 0x15342b483d507fa 0x2dc0038023065a) (w 0x7e620a8452836f 0x31ca1fec41b0f5d 0xd343e687c105ca 0x1ee40db89291266))))))) (q (q (q (q (q (q (w 0x2dc01185690592 0x106e28289ee836f 0x1e9c3eb824512a9 0xff43e681790836) (w 0x134c2638e7314c6 0x8c31880b7036e 0x8e16487b90ad2 0x127a05bc2c9142d)) (q (w 0x2dc3dd41b78b1e 0x18c425f8d0487fb 0x8e3dd802307fa 0x1eec0118a1b016d) (w 0x2de35380238f7a 0x2f6c499867b0019 0x15a47658a4b07aa 0xe721fec6910d3a))) (q (q (w 0x17b41138a3b034e 0x12c448983fd0346 0xb2476a41a38c62 0xefc04341a78f76) (w 0xefe3f6879c810f 0x1ed43d48ce11429 0x19741e080a9112a 0x38241a183410746)) (q (w 0x11d44a68009055e 0x77467b862d077e 0xf6420f890b1252 0x2a0c7658b7d07aa) (w 0x1a4431882c90c5e 0x15a45e880870346 0xfca004c69d0f9a 0x27441b28a6306de)))) (q (q (q (w 0xe443da87a9001a 0x2a616485690cba 0x5f41ea80071ae1 0x2f5461189290406) (w 0x337c5b2417d8ad2 0x16541558117027a 0x8448581db1496 0x15a45e882c906d2)) (q (w 0x80e04386910d3a 0x23941ea87210be9 0x135c0be82031c12 0x18c42a682c90152) (w 0x2f4404381a30d22 0xa0434e87cd0ad2 0x107463e40a98012 0x2a40db8595138e))) (q (q (w 0x68c0d380090f82 0x8c3188691010e 0x1eec2b48bd1016e 0x8e25b87c48013) (w 0x35bc3ce40878c62 0xb243dc84c30153 0x1eec00486310f8a 0x3414082ae8013)) (q (w 0x286c75940b791ca 0x1eec16487b90012 0x5f626187c48013 0x1c220d1c6a50f89) (w 0x3cc43641a785d2 0x6de08d81211786 0xe41e5860d16f9 0xa6451d8b730446))))) (q (q (q (q (w 0x22f2101c5690012 0x8430742ab8a8e 0x15a44cd86e5125a 0xd062938ede8593) (w 0x15c21b4cbc50f71 0x50469243918c16 0xf2e47982968783 0x15a42b88c2306ce)) (q (w 0x36921fec17107e7 0x53c56987090616 0x107e34687c88837 0xba420f82410679) (w 0xc1c2b34453829e 0x126e0a7841b08e7 0x1f3420f800908a6 0x1a443e787bd0d0a))) (q (q (w 0x24ac6fb44538f9e 0xde424b449f8ad2 0x255c3ce40eb81d6 0x338c2ff89b88b1f) (w 0x1a443e786350ca6 0x1f343e1858f0a0a 0x171e72a8e770d3a 0x30422f6c6a50f91)) (q (w 0x338c2d787610e82 0x240d885790c5e 0x1a343e7863508ba 0xc8c3dc45af9096) (w 0x17b4425883d0b5e 0x26522d7c6510b1e 0x1f142c7863109a2 0x17d624f86308bdb)))) (q (q (q (w 0x19442c784770bda 0x20f22d7c5af0bee 0x1f340ff89bb1306 0x16be2c784770b5e) (w 0x140e28282e50a05 0x1a3424f45ed8b1e 0x11dc0048a470f9e 0x1ee43df858f0ca2)) (q (w 0x16bc31884d30bda 0x127a2ffc5c70f7a 0x1fbc191865108ee 0x18c42c786510bfe) (w 0x17fe017889e8647 0xc8e2c783231ce9 0x1f3c20f85f70be9 0x242e387a3183a))) (q (q (w 0x163c23b89bb0f66 0x107e19187a90b5e 0x1e8c20f85ed0f71 0xc8c4dd87b30b8e) (w 0xc8e2d7858f08ee 0x9b415285ff0545 0xc8e1df8322883f 0x16be1528c030551)) (q (w 0xb942e3c26d1ba9 0x17fe5df800c8bdb 0x1f12305ca8f16f5 0x1ee2306c79d1306) (w 0x3d45bd460f9d1e 0x5dc4d9460b8c16 0x19ee73c87bc8c9b 0x172c3488c970f9d)))))) (q (q (q (q (q (w 0x1ef4306891f17ba 0x37f233dc79d0cf6 0x2b1c704467f8866 0x15a43288a1b06da) (w 0x19e2340c60d17ba 0x308a33cc5eb1276 0x29cc54446e59162 0xa4614887b88e43)) (q (w 0x9b42e383ef1c91 0x1ee444b8eb28b8f 0x1d861ea83d70646 0x1acc23a864d0cf1) (w 0x1a041eb87611436 0x3a2c650800b000e 0x153419180090532 0x1e74328867b065a))) (q (q (w 0x2e3068bdd0ad2 0x19ec2b48cad1c41 0x1f0c00580090c1a 0x1f3a005c79d0fda) (w 0x1a143e644759456 0x8044e2464d8016 0x8b454980a5011e 0x1a6474c88408403)) (q (w 0x1f3467c81ff1042 0x172c33d800b0646 0x163c23b860d17ba 0x13ac35943bf877e) (w 0x80c20c83db127a 0x1534191856917ba 0x134c33d832d0c1a 0x80e3ce864d077e)))) (q (q (q (w 0x23c1008a1f0675 0x271c63181f90082 0x399c5ea8c8f0b7a 0x132c3e68cf906da) (w 0x373470080070c62 0xc8c2a682991d16 0x19343e7830d0016 0xf643ce867b0012)) (q (w 0x2f742b4820307ae 0x2e3ce87ed0c1a 0x11cc20d82e91585 0x1b422a408f829e) (w 0x7e61e183c907e2 0x1f643ef849b0fc5 0x18d470388108403 0x91e12381c28407))) (q (q (w 0x245432781df09bd 0x382413e83d717de 0xa646e58569001a 0x9146b141df8012) (w 0x209c4bb88228647 0x24005880d0faa 0xf5e7038008877f 0x2c08386a509ad)) (q (w 0x15a4372441b8c62 0x203c0ff88108937 0x172c1eb87bc89a7 0x1f3424f8635119e) (w 0x106c347869b0f9e 0x41c004829909ae 0xf5e31887b90016 0x21c1eb84cd0c61))))) (q (q (q (q (w 0x2ce40688924810f 0xc3459b8c8b1596 0x204c25b881087af 0x18c40be80868837) (w 0x5f62b4892c810f 0xff63dc86a707f9 0x5ec24d83cb0ae1 0x372c24c839903be)) (q (w 0x21e72a808683bf 0x2414c81df09ad 0x1534318800b020e 0x1a442b486a7010e) (w 0x27c40efc7b90d3a 0xf2e1d186310362 0x18c43ec84b103bd 0x17d21e5c3cb0746))) (q (q (w 0xff43dc869d0d4e 0x1f3a1e5c3cb0d3a 0x21c1e586911d0a 0x1e5a1e5c0090016) (w 0x283c08743fd99ca 0x2704005800901ce 0x12661e5800b010e 0x15a40b8839117b9)) (q (w 0x21121c8c7b9010e 0x383c34c87cf0406 0x2f7474985cb1082 0x2424c88110fb2) (w 0x80e1e583a3010e 0x20e224cc6351c0d 0x20d224dc499019a 0x126c3e78a2b1b5a)))) (q (q (q (w 0x172c00581070012 0x126e0438e9317ba 0x126c34c80cd1069 0x80c74986310962) (w 0x203a24dc0870016 0x2c1e5849b019a 0x126e31882030962 0x1f8c24cc4990f9d)) (q (w 0x2f7434c8cad0b96 0xf2c3e980090ad2 0x50c4d0849b010e 0x1f5c00580870a0e) (w 0x18c410184b10936 0x147a1c8c3910407 0x1aca24dc9d301c6 0xf2c043854d02fa))) (q (q (w 0x5f61c882030f72 0x18c40b883f3093d 0x5f434281718f72 0x20d20bec2030722) (w 0x2082101c827098e 0x131c258882b183a 0x5f404386310012 0x2f9c60e882e8723)) (q (w 0x1f3c1c8881f1072 0x21c004868d0d32 0x39dc449820302fa 0x80e318862f02fa) (w 0xe4641384bb1081 0x5f431881ff0d32 0x172c24c43cb8406 0x242b48bdd195a)))))))) (q (q (q (q (q (q (q (w 0xe4404383cb0f9a 0x114a1c8c63102fa 0x80c00580091876 0x11d2101c391010e) (w 0x203425d88111d0a 0x2473b8203102e 0x5f404386310016 0x16bc2da80a28407)) (q (w 0x276c3e74391854a 0x32f40c182008797 0x17dc1e5814f08e6 0x122404382030ca2) (w 0x1f5a0c1c0090016 0x18bc0c18893011e 0x21c101817d0c62 0x1f3c34880090016))) (q (q (w 0x224c04787d48307 0x1a440c18477098e 0x80c0be86310c5e 0x1f3c004800b010e) (w 0x2400580871d0a 0x80c32885f702e2 0x131c2588820811f 0x19442fb81708307)) (q (w 0xf0440641718406 0x2c10187d503be 0x5f4047818302e2 0x33441741718c62) (w 0x5f40c181710976 0x23e047800b0c62 0x5c63ea84bb0fb1 0x15340ef83bf13c9)))) (q (q (q (w 0x1f3410185f7010e 0x12ec0be808f08ee 0x11dc3dc82c90c62 0x5c20c1c6310976) (w 0x1a74408814f11e2 0x23c3e681ff0306 0x18c4043820302fa 0x31920b8c0090016)) (q (w 0x1dfc3c881710106 0x208434287cf061a 0x1a7440880090406 0x23c3e681ff0f72) (w 0x26043818302fa 0x18c400484c70f81 0x2a004c17d0f7e 0x2600482871daa))) (q (q (w 0x278a005c143129d 0x15e40bf8db90412 0x23e14180fc810f 0x1c0a07ece771019) (w 0x18040e0417187da 0xbbc0fb865482fb 0x9b43c781708307 0xbac6388be282e3)) (q (w 0x7de34787ce83bf 0x2bda100c0090f8d 0xc1c68e42038312 0xb2629689ce8507) (w 0x26fa1dfc36b1465 0x195c30a80c3190e 0xf2e13682f1190a 0xfb6214852b0aa9))))) (q (q (q (q (w 0x38e21e5c50d0795 0x188c24143f3990a 0x111c2208cb088a7 0x21c463388da8883) (w 0x14cc189872c888f 0x297455188c71b76 0x36f223ac63519de 0x234c29b44999c66)) (q (w 0x12ee1868886893f 0x385a266c9b516c1 0x21bc3dc44d78a56 0xf642a18b0489bf) (w 0x9f613e87b88a6f 0x181a2a1c4f90ab1 0xcea2c7c5d515e6 0x168421d45f59d2a))) (q (q (w 0x794369443b86ee 0xb845a7833d1732 0x261c21683b88c1b 0x34f405984948c9b) (w 0xebc3608d210802 0x163c2d58dbb0756 0x18d42d685d509ee 0x100602d80550822)) (q (w 0x251c2d5c5150e59 0x100620884011a8a 0x1c0c36380b31aa5 0x124c1d58c130e0e) (w 0x14c42488eff0afe 0x15431a840108c6 0x5ac3dc440180b6 0xa3e14787b882d7)))) (q (q (q (w 0x1ee2149c2930f71 0xbec3dc42f585ea 0xa5e14b87b885f7 0x1ee20b7c16f0f71) (w 0xa343dc427984f2 0x9ee13d87b8851b 0x1ee20bbc1770f71 0xc043dc417b82f6)) (q (w 0x193e4c787b88603 0x2e233cc9370f71 0x29ac3dc40b9850e 0x1a0651687b88cf7) (w 0x1ee2359c92f0f71 0x28bc3dc46d394ae 0x1d8653b87b88dcb 0x1ee23bfca7b0f71))) (q (q (w 0x2abc3dc47838f06 0x1de63bc87b88f0b 0x1ee23c4cb010f71 0x281c3dc47d39536) (w 0x2ee05d87b88fab 0x1ee23ebc2871881 0x38943dc47df9d4e 0x21b658987b88fdf)) (q (w 0x1b0a437cb0f0f71 0xfa43dc46c3850e 0x13fe27f87b887d3 0x1ee2443ce690f71) (w 0x10c43dc41f583ea 0x224e69b87b88863 0x1ee23edc7db0f71 0x28443dc44e389c6)))))) (q (q (q (q (q (w 0xbf617e87b8912f 0x1ee244fc8c10f71 0x25c43dc48b1952a 0x233e4cc87b89183) (w 0x1ee2134c2690f71 0xb2c3dc48db99d2 0x81610287b88597 0x1ee2478cbcd0f71)) (q (w 0x265c3dc4295852a 0xeee1dd87b891ff 0x37aa130c2610f71 0x32343dc490b850e) (w 0x248655087b8922b 0x1ee2492cd5d0f71 0xa1c56f417582ea 0x1b5636a87b8850f))) (q (q (w 0x1ee2495ce6d0f71 0x16a412347b99282 0x21c42068534848f 0x22da496c6350ce6) (w 0x2f841db48b79936 0xdd4363492f880a 0x1fd43008707076e 0x24ce32b865b0c72)) (q (w 0x36aa49bcccb021d 0x18146d082b915e6 0x29745518d751a3e 0x1a0a49dc6351b76) (w 0x9ec316494192a6 0x13b4093464b8c96 0x12b42348902824f 0xb2c31388ec89db)))) (q (q (q (w 0x2ddc1e183cd0076 0x25363bf85729207 0x2fe20d3c2d9034d 0x128e1c684a30c4e) (w 0x254e1268ea30d8d 0x7b62da8d6903d9 0x147a4aac1591755 0x30d47818dbd1d22)) (q (w 0x11a447649578292 0x371424b4971896a 0x22fc688497798be 0x33c43378976917f) (w 0x236c046497781ce 0x1dfc0aa82fb1a56 0x1ec1b28297004a 0x1b32046c17b1756))) (q (q (w 0xc3c0f448db85e2 0x263e5768b2a83d3 0x296a4cac0fb04d1 0xd7457a499785e2) (w 0x26661f585b886bb 0xd2a4cdc5b70aed 0xa4a12ac25502aa 0xa0c4de49a184d6)) (q (w 0x26e6283894e9367 0x85e1098217127d 0x195c64286391b9d 0x8cc10b8606937b) (w 0x9d407749c58b52 0x2c0c48282a90062 0x24c436c81890b46 0x369a36cc30d0e06))))) (q (q (q (q (w 0x245a4ccc1d51332 0x81c01249178b5a 0x2042012c1790aea 0x143432d417985c6) (w 0x32ec43b8646840f 0x251611989448c8f 0x189c26483610c89 0x191c65d887708d6)) (q (w 0x10e621c8d428c8b 0x283428d8c751c25 0x340388f0106c2 0x1324322888f1976) (w 0x18c447b86b68c8f 0x104c02289f708aa 0x223c65d800d0c8e 0x191478083f10992))) (q (q (w 0x32ec00680710792 0xd8432284c9111e 0x32ec0068071079a 0x1914264888f06c2) (w 0x11565d483cc87e3 0x1f14323cce10abd 0x1144227842309ea 0x3c0465d888f08aa)) (q (w 0xd8426483f10c8a 0x115647d885087e3 0x157a264c0cb0f55 0x13241f880cb1ba6) (w 0xf0c211844f08a2 0xf0e27a83f106c2 0x148c227c46b11d9 0x6c5f983a109d6)))) (q (q (q (w 0x19162a683c30912 0xfc43228c9119b5 0x19141f884c88c8b 0x191660b800c8993) (w 0xd8403e890b11d9 0x1f2c264875f0c8a 0x1a9434c8bf280fb 0x324403e80090742)) (q (w 0x1d7c291407d8786 0xa1c313807306ba 0x1c6c988ed1286 0xd84243836100fa) (w 0x34221819280e7 0xd8423683db0fae 0xf6c2218e8680fb 0x64c224809a8327))) (q (q (w 0x221c313888e8137 0xd8404d86448327 0x2002039c0730326 0x1ca04dc95f13d6) (w 0x5343c34073889e 0x5361f8855f0f3a 0x53427a846b1951 0x11241ed842308a2)) (q (w 0x1a543de414d8886 0xa1e4a387ce8327 0x1cc260814d0f89 0x1cc26087c4829b) (w 0xe401b82b48743 0x1142f143c3878e 0x17040bb85768887 0x2f842c189188893))))))) (q (q (q (q (q (w 0x13e465589611152 0x37bc4a383130a12 0x17dc3e680e70a5a 0x251a227c5bd0b62) (w 0x113c3d984518a1a 0xfc42de85b10742 0x113c2288844889f 0x16c41d08073095e)) (q (w 0x371c6a6444f8b7a 0x14b40738cab12c2 0x21143508178890f 0x1ecc067848682f3) (w 0x5e60d881790036 0x121c41f8d151715 0x111a243c26d019e 0x14b42318d8d18d6))) (q (q (w 0x2c424387a90f5a 0x18d40f78d870c3e 0x266c136828b02f2 0x1cc25783f10362) (w 0x15bc2b28bd50742 0xd84227857702ba 0x5e609587b28163 0x6240df8e410b11)) (q (w 0x1f6441f85a3088f 0x168c0c488be890f 0x61c71644c981ce 0x31ac4b083411152) (w 0x132442b863518be 0xe8c3db80e70a5a 0x6c29681790036 0x15940ae80b1090e)))) (q (q (q (w 0x113c2b78bd50aee 0x1cc25783f106c2 0x1f1a058c3a1029a 0x1edc0a68361088e) (w 0x379c42b41799872 0xa9c1a0858113d2 0x184c30d80e712f6 0x32fc6d544478c32)) (q (w 0x19540de850909f2 0x6244348a410ca6 0x1e7c3d68ec70f66 0x321c2b785b1088e) (w 0x186c30986190aca 0xe841b083a302f2 0x1bfa0bcc01b07e2 0x1a543b687a31bfe))) (q (q (w 0x7044d381e50bba 0xdbc1be83c70096 0x1ecc0c48ad90b0e 0x1e7c3da87ad1d8e) (w 0x154460644478bee 0xa9c30e80a312f6 0x1eda227c0e71956 0x1f342d8844f1d86)) (q (w 0x15dc2b285b1088e 0xd840bc815d121e 0x2c41d0814d07e2 0xfa431641798036) (w 0xf6c442863309d2 0x113c05186530f46 0x5fc10f84f50d2a 0x352471389111952))))) (q (q (q (w 0x5743e785b117f2 0x13ac5ea88cd0f9a 0xd840bc8569180a 0xa6405883a1029a) (w 0x12bc3e1801b07e2 0x2ebc2db417980e6 0x12bc3e1444782ba 0x27ac3ce448780e6)) (q (w 0x196c37c82a489d7 0x63422684f50146 0x1e743e687c7089e 0x5342bb85b109d6) (w 0x121c2b4801b0162 0xfc403984af0742 0x111c0c942a586c2 0x111c1f941938f9a))) (q (q (w 0x16dc136815d0516 0x5e40c982a487e7 0x1f3a0c9c4870036 0x1f20c9c1930162) (w 0x2a5c6fc407d88d6 0x215c5c5818f05c2 0x389c65484f507e6 0xa2c10882b902fe)) (q (w 0x2fc0678d3112c6 0x2c43e7815d0036 0x243c2db807d04da 0x64c1ae8179185a) (w 0x58c48701ce 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(4,2040039),(5,508960090381426713),(13,139102516093015),(14,62871669684270893737582734),(17,136903762042976),(18,1017921279536201861),(21,47832446869511),(31,13825794191),(46,4169432557562009690129),(47,436889297707253777),(50,2109625640724954896890133483814928),(51,869299194304921649),(52,33852062992223840661471248),(57,132505648406729),(59,7969916788280344584325),(62,72845639895128493096206389),(64,8485894127209840713753),(67,5152326320370185542513675290861574),(69,1207024624592855044),(70,7969898769480768593972),(71,1017926779175133331),(72,123703179010133),(74,1013428127148482695),(76,3800421132488487018521),(77,117659958190103),(80,2576175538225112369901912153579564),(81,68726725247027),(83,53332622876737),(84,14228324405),(87,391858251249393671),(88,8892290020757673009177),(90,8523382169133892935827),(91,855784544783089796),(92,100067571884085),(93,968358592548855860),(112,47833453633555),(114,69520835587228885514117270),(117,423386198628032519),(118,1013431976379195590),(120,3173083187703512612868),(126,1121506265894813760),(127,968374537145360519),(132,8523368657784918974599),(140,534838459649020275948580544521),(147,14832582811),(148,8486403099393105141824),(149,572025878663118935),(150,1819489987813892140),(155,15100510272),(165,12617850932),(166,132505447047369),(169,2576175541549215593437579004493896),(177,15089675365617135403014),(179,160531650773029),(181,95119098552372),(183,92919806599220),(184,37781071932996831668412441),(186,103365703934004),(187,11611185204),(188,8892290020760827666487),(189,11074052148),(190,34156176262740237086933000),(193,563017027187785773),(200,132506655056079),(201,8892353077754895212599),(202,8522967767039607234585),(209,16712081504),(211,1842040971433844782),(215,1035927981531652233),(217,7969930299079226704006),(218,97926828689894800309157892),(219,972878135564640401),(226,6494042136800291659911),(229,3837138962656239099909),(236,4648863265240792809516),(239,69827377504311),(244,572025328839942191),(245,2292184663456304618860934349520912),(246,309519165997400627436425879556),(247,572025875844210733),(250,869292596228595764),(251,16711950462),(252,4868332968815122207110636991185031),(255,16979255381),(256,2039910),(257,4169428067157797052452),(258,124256760733748),(259,68726725287996),(267,61026586763311),(272,224851335888900),(280,103912238178389),(285,139104395755684),(291,4464620995138008784904),(292,68727060570129),(294,17531453724441157293981700),(298,7121298999746925633681),(299,132504104681649),(301,5172564151739347282571593406758982),(303,106115355779217),(304,16845668404),(308,105565398417460),(311,37782363308677425270931460),(312,549493036447866899),(315,508960090381426753),(316,12282388532),(317,12550823988),(318,12013690932),(321,1751935993403334700),(322,900799097895395409),(323,139646366220380),(326,103915862663220),(327,103366039732276),(328,12617924660),(329,11946721332),(330,139100167708724),(331,12617809972),(334,279803768539697356875224891396),(341,309512213788597724866498904108),(347,1080917243191697440),(349,33539064520726),(350,9408970011955728621740),(352,8855473088856117289024),(353,8855337975369738035254),(354,123155503644757),(355,571990141984759834),(356,572010485164728345),(357,1017930623573082164),(358,118211795779737),(359,9372081020809457844379),(365,247727119650816006),(374,131954818097257),(378,106115557187636),(379,8855473066865884733464),(380,3800421132488084480022),(381,106115557072948),(382,8855504620655411175476),(383,139646366130236),(384,139100905906228),(396,1040455773166289031),(397,106115691372716),(398,140200686117036),(401,4169401045560502591513),(404,83568722632727),(405,139650796011693),(407,1639371844329447468),(409,106113677393944),(415,14905478154053365456928),(416,53332421566486),(424,2576135916889267167259876921819180),(425,27203967239142594794635270),(426,38388006963242141405921340),(429,9371981927318366920809),(430,132506319429833),(431,126452360945775),(433,2089303610390326816050881071562756),(436,7969880755082259111988),(447,45944494316609227370790936),(450,807168341448901064183173947460),(451,1013428127752904905),(452,1085494518957596873),(455,9298239984823329423493),(456,309519165370229344977742381060),(459,468430991934496847),(464,132505446981728),(466,436900846270685201),(467,1080990367828877417),(468,1463717709329129476),(477,72846562344937013403631668),(478,9408911450314413629510),(479,118761685950597),(480,563012080190693401),(481,515043812170947292655898738823),(482,65289669010055928600780935),(485,4612122915423690072104),(488,563011532180070472),(489,224306412503116),(491,2576175530365655480172649411510297),(500,77077913330979720786182196),(502,508960090381541455),(503,391843407506776071),(504,14295834777),(506,9335137995815655211208),(510,8855337954478413062225),(512,2576175541247758888266520236204041),(514,69827377635407),(517,17113776240),(519,38387453479846891496267846),(520,572019280922140745),(525,9187455935386055524416),(527,3173222820734921252888),(536,9408978992213727191092),(539,508963937396793361),(540,62128917282833),(541,38387859348748909282779161),(542,33853944704252141176717328),(543,33853465129440271045066768),(544,123709354025161),(545,896320791733747847),(546,123709689569425),(548,132504305901620),(550,124809335447748),(552,69827377856609),(553,138003206545604),(554,9371954864486903152700),(555,1080987069898621072),(556,139653010940118),(559,53332421550148),(560,210474894029341685010047090692),(563,14757823148216879308818),(567,1148538315999994054),(569,562985691509088288),(570,38388006967750141697253431),(575,9187469457737461080260),(578,117112082825309),(579,132505446981718),(582,4686036001855420047430),(588,122106193817057960648998944),(589,2398351479399168286743),(591,105785658358789363949223996),(593,77077544396112542662516937),(605,572017630178107414),(612,38387859348748908074704921),(614,255042852133814457168388366345),(617,1139528367697559616),(618,572024227247915055),(619,436896997912944672),(623,104465886789684),(625,7121204412059384610868),(626,1040449724912705683),(627,572025878663061551),(630,8302025744948517314766),(631,76775054659769705311027350),(632,981903480318476494),(633,9335052421375286984858),(635,572024230469156911),(637,16980295765),(639,103366375317556),(641,563003285440045109),(645,1139543207076954136),(648,6241656894),(652,4503227309700006360497964179464200),(654,139096341798996),(655,27179294726),(666,3542202753600629358668),(667,9408875425917187055816),(668,866596112242166784197556568142),(673,563003286044237856),(675,68725181653069),(676,572019281593229374),(677,8486403077402872586264),(679,2109610787862814789968349610188870),(683,727940178971566247381821734952),(691,562985691710447648),(701,38388006931717495716503634),(703,69827377741871),(710,252568181091784311385539313736),(711,4686022496006152257583),(715,8781690615065086386311),(725,314474553079732591893049458734),(727,2287643987311497232388),(731,11342749748),(733,4575283464424686731308),(739,1764730585858719101101665677361156),(744,4169432591651031081001),(751,34155475169369098644021280),(755,563009333223759925),(758,4611978786491718869033),(762,314470925970241356379577516064),(765,4686036000755103023157),(766,4169256924873794723846),(767,65289927079801733359214724),(773,8523395679932774555780),(774,562985691106353184),(775,7969961830873016877108),(798,391853303446970375),(799,139104394936384),(800,16979533911),(803,79171347513424),(805,1148542163887808564),(806,37783433377475084505653256),(807,103366375276596),(812,311992325771687482215172071449),(814,16711753881),(816,12885696545),(821,122106193763040056035655730),(822,1459226207484157956),(826,860288146155643045),(828,12282265652),(829,103363288014900),(831,563012082338439233),(832,1135012672032882740),(857,139100905914420),(860,2804229396311381688324),(861,213856219611140),(862,216055242866692),(863,4685909891720541552693),(864,218254266122244),(865,1008889885857849397),(866,213858904293420),(867,222652312633348),(868,1017903684128817244),(869,9408857406568660320428),(870,563000534983155748),(871,4685968447862754230310),(872,3350797),(873,7969795168547397214260),(874,905329639316201524),(876,11602018593863498179444122817326170702677121769496),(877,4685981960860726730799),(878,3350807),(879,4685981958661636341798),(880,17114603644),(881,3350811),(882,11946467380),(883,17114832960),(885,3219749),(886,3252517),(887,33249297426088228964261943),(889,3350821),(891,3252519),(892,567522276753776686),(893,4169428079254102941764),(894,1148544913740849359),(895,216057927548972),(896,123315119578146137243762764),(897,217707194990636),(898,2535581007850779731441294495596550),(899,222105241501740),(900,224854020571180),(903,959372834844647476),(904,216060075294796),(905,4685981958111478079561),(906,3187007),(911,3350847),(912,8523413694330814668935),(914,3219781),(915,3252549),(916,3318085),(918,314474553079719074496963362862),(920,3252551),(921,3285319),(922,3318087),(924,222657145061452),(925,26643054691),(926,217709342736460),(927,17593863946245),(928,26374619235),(929,563017030140862524),(930,3837359658831538552840),(931,562985690569449504),(932,3318097),(933,10201243701),(934,4612122903328390979609),(935,14610384306913283522592),(936,3318111),(937,8338811117012024787004),(938,1148524020066385974),(939,2361467000100808409132),(940,3187055),(941,3285359),(942,65289853454939626171441202),(944,124807187562548),(947,106115153920052),(949,1085491218744549509),(951,171520924371698959144977193805692927156242),(952,1085494518890553545),(953,140204578439220),(954,626472622134718654160500687036),(956,11342602292),(957,1148518522240204950),(958,14647138180724011745284),(959,15235055668),(960,824242854582960260),(961,100616656429108),(962,963868736682508340),(964,1139542110049198132),(966,140203907670151),(967,562979093835259945),(988,106114818875444),(1000,124807321936022),(1001,104465886666804),(1002,108314512900148),(1005,14295277620),(1006,1080990365681393769),(1007,12282011700),(1008,15053106167432971141196),(1010,292764215503224854),(1011,19647332212725034982252566),(1012,999917878962077875),(1013,1139528367697477686),(1014,16711868569),(1015,100616455241780),(1016,7896071221203576725568),(1017,37783101318063511000547374),(1018,4612240023311276949550),(1019,8322211925),(1020,4612194960923569856553),(1075,463922444504809545),(1077,572013783632502857),(1078,139650258878516),(1079,8265010607926125445172),(1080,69827377741886),(1081,8523220012053610373207),(1082,563009333223923780),(1084,9408879927867479834831),(1085,3837386676579804168214),(1086,463922444504735766),(1087,68725986951193),(1088,130857387319462),(1089,572024230469492798),(1091,124258303909940),(1092,140202699579596),(1093,34088551882774),(1094,212949263467218826628199448582),(1095,972894631594893445),(1096,468425493705203782),(1097,7859218306690127700020),(1098,977347095474798616),(1099,1126024165750923316),(1100,69521167687169556727668870),(1101,106113677860960),(1102,7969862718693315772512),(1103,12617670708),(1104,977365238222078024),(1105,123705863905344),(1106,218258762801158),(1107,3320778767723322187780),(1108,572017632124526614),(1109,4058752127207096115207),(1110,8191327264457945718919),(1111,544758604907153001020634963993),(1112,1148524020133584948),(1113,105007722962976),(1114,3172948079714691497988),(1115,106114751733812),(1116,5132068656567198261872026636910624),(1117,990910679572594820),(1118,3320765255823988736044),(1120,9408979012556504358964),(1121,968384434159108228),(1122,120960709206169),(1123,69826370822199),(1124,563012081533165641),(1125,105007722922016),(1127,106115691372596),(1128,100617327526020),(1129,68725852823612),(1130,140200551833772),(1131,9297843613625530097688),(1132,1085473624411111560),(1133,68725651185700),(1134,16711950537),(1135,549710364954037452123342520454),(1136,118207768879236),(1137,84122774044758),(1138,100615582834820),(1139,7933059328923166031904),(1140,68727664812085),(1141,119861063303365),(1143,508942496181854240),(1144,132506319167540),(1145,1135039063399170237),(1146,572010484829167648),(1148,999917329072144537),(1149,69827377725500),(1150,1135039062661013700),(1151,12617564212),(1152,571992890495336480),(1153,7969952820925855989812),(1154,571992890495352870),(1155,869298093920936096),(1156,572025878327337013),(1158,3320765255824928448516),(1159,124259109773476),(1160,117112150016204),(1161,16711852233),(1162,14161313844),(1163,38387859321719613729087513),(1164,33854018585810625662386222),(1165,4685909891719199383577),(1166,572008834085085222),(1167,16711360598),(1168,972894626695389236),(1169,807170154911494033511581073480),(1170,103365100068916),(1171,3320792278522472734724),(1172,1135039062660972740),(1173,132506654711860),(1174,38388006891177951707627582),(1175,4686036001855554265096),(1176,33854018585804027250196524),(1177,1393950399819842318176291569739425253869813764),(1178,32989040255012),(1179,572025873830690824),(1180,572010484829143110),(1181,4686036006805437251688),(1182,139103389196489),(1183,34088551882790),(1184,631424382291869182459486142654),(1186,4169432591649823121449),(1187,69827377856604),(1188,571992890495377446),(1189,1139534965170151630),(1190,13154680884),(1191,508960090381426720),(1192,4612122903329531928601),(1193,67294276837966923028887300281303449604),(1194,8302007721202682110085),(1195,38386973832963681685938201),(1196,1245237),(1197,4169401049959085973512),(1198,4169401049959085973529),(1200,4685909891719534927897),(1201,30240126844950),(1202,594266229667752448791673356313),(1203,563017031214440493),(1204,508960090515644448),(1205,97311141625888),(1206,1148541614467752086),(1207,83015275585544),(1208,123709488275657),(1209,1017903684128571477),(1210,103912238432348),(1211,8522967780235223162905),(1212,222656809082886),(1214,4612122914325856264217),(1215,436895898267099168),(1216,1017933926738911410),(1217,16711950489),(1218,120960776314949),(1219,68727664648261),(1220,4132561606655657492524),(1221,4132561614353581309996),(1222,544757996422807953489852440646),(1223,9372026980363044241609),(1224,4464440867097980248089),(1225,9150598488138068787264),(1226,968379485283098676),(1227,68727664713781),(1228,13429792697192867651637),(1230,999917878962200726),(1231,16712081472),(1232,11006279731),(1233,68725986893841),(1234,4169432588350818664516),(1235,468430989786751023),(1236,123709488275652),(1237,106115557081140),(1238,9371594577066536345673),(1239,68725651431484),(1240,563000536661000252),(1241,19647369106213182938324996),(1242,463918595274121235),(1243,563017031214342189),(1244,508960089911664672),(1245,1139528367697231896),(1246,2535528999559530187260511503294468),(1247,18135842874295424141901830),(1248,105559626096665),(1249,1139548159443697837),(1250,36574175367821401210085417),(1252,4685981958111276490793),(1253,8302025743299115630788),(1254,14351814601070975533060),(1255,53332622934041),(1256,572010484829167686),(1257,222105711386670),(1258,122602056810528),(1259,563003286044188752),(1260,532374971835372787530464280708),(1262,1245269),(1263,328793011515498503),(1264,563012082338439193),(1265,9372026980363782176934),(1266,16980582526),(1267,4649007398023202455628),(1270,1787976884513071108),(1273,117112149426308),(1274,118761551708253),(1275,139103053717710),(1276,1139529467276443854),(1277,14647106630235101274130),(1278,124259109470341),(1279,1040455773166428295),(1280,16711868629),(1281,391851654649405462),(1282,391851654179504153),(1284,131954817900625),(1285,4169401060404647960601),(1286,123709756711113),(1292,563009333156831302),(1293,16711852185),(1294,508942495712141344),(1297,648580475258634272),(1298,4169401060405856100425),(1299,508960090515800137),(1300,76471974546469242857127960),(1304,138551351550127),(1305,118761685950660),(1306,495453140528291910),(1307,4058752127208035762198),(1308,572024230469492830),(1309,15503769766),(1310,9408879917969928716454),(1311,8523409190731657134287),(1312,3837170492802037260324),(1313,972895730301067411),(1314,118209782145156),(1315,38388006895679902000422967),(1316,18135842874295424141959174),(1318,58337164770965571198763100),(1319,31435871762645741338026025),(1321,4058752127206894788649),(1322,972869339471618183),(1324,554003234286264390),(1326,69827377872990),(1327,69823804758733514997424190),(1328,34155733477830425617817632),(1330,140203907670214),(1331,1148524020133937318),(1332,1013431976379195542),(1334,1035937873579024425),(1335,463901001746030614),(1336,1035945576267300947),(1337,127008760733831),(1338,572025879736934494),(1340,67625804152854),(1342,53332421566496),(1343,463918595878494230),(1344,4058752127208035786790),(1346,563003285574426692),(1347,4686036006805034360880),(1349,1148541614467260563),(1350,100615380787239),(1351,968358042658816132),(1352,1148555358832672879),(1356,8855337954475728314409),(1358,8855337958878606925848),(1359,563001085946994734),(1361,69827377872958),(1362,1134986275296976928),(1363,1135007166018068534),(1364,1135033556780195901),(1365,309519165997544756919897989124),(1366,1080973869852729385),(1368,309510702373046268248740380676),(1369,4169432588350818648072),(1370,968389381894357087),(1371,10847144917140509089798),(1372,1787959290313760772),(1373,16174817406),(1374,69825498669118),(1375,1837530776884428881),(1376,257510570782376071020819980296),(1377,508942496047636512),(1378,212944427136656475319624056836),(1380,572025876515315760),(1381,34088551653395),(1382,136903963369685),(1383,69825498669088),(1384,10847144930335655264275),(1386,563003284903239712),(1387,309514329667076999896604573728),(1388,3837386691973973729321),(1389,9408979007059282010313),(1390,69822679752751),(1392,12282306612),(1393,508960090381459488),(1394,328785314934104086),(1395,563003285440167968),(1396,4648867771589467684908),(1397,4648867771589669011500),(1398,9372026984761090752713),(1399,68725651234869),(1400,8389361723),(1401,69827176046639),(1404,33852284393686771224117264),(1405,436896997912944662),(1406,1013416029232005144),(1407,1040453574143418569),(1409,3837386676580274069545),(1411,9408852906269715611783),(1412,68725651152941),(1413,68725651284027),(1414,468430992672219143),(1416,3837386691975785865248),(1418,105007051849766),(1419,127005875380399),(1420,1135023662652203101),(1421,8523413694331284504783),(1422,97926828689898649003040838),(1423,3800358072196287201305),(1424,309518862880592093428566048812),(1425,328784215422476295),(1426,4503227309700006360497964783501337),(1427,4361238031037185552546585131614233),(1428,69277554966592),(1429,130857387614409),(1430,1148550411634532553),(1431,120960709206212),(1432,103908211408928),(1433,4464472393944773500953),(1434,572024229395554336),(1435,572025876515348512),(1436,247720521641435143),(1437,57177356419077),(1438,5172638446277990141194655717916862),(1439,972895727079120967),(1440,972895723387936791),(1441,69826370846779),(1442,9298167939327409692882),(1443,14499433610549794291756),(1444,68725651497020),(1445,1819489987478298665),(1446,571992890025566240),(1447,59927746158624),(1448,999917329072046230),(1449,77077802691065268636467366),(1450,16175079550),(1451,1139540462862303419),(1452,3837386668332527419400),(1453,4503229787092090940668270696914985),(1454,68727664771137),(1455,1824027674583752780),(1457,77078245336349749439611014),(1458,563003286044188704),(1459,563003284902903825),(1460,68725987065888),(1461,999917328869679127),(1462,9297978721614351212598),(1463,72845824385093275844419720),(1464,105007051874326),(1466,8892303531561723240583),(1467,118761551593619),(1468,3837386668332997222436),(1469,8523395679932774531204),(1471,8523332621290379026567),(1472,1139537157682937943),(1473,4132561604457372418052),(1474,126451958226985),(1475,463906499438460975),(1476,3837386691972967055367),(1477,2089231806845254059076751080964100),(1478,68727060791341),(1479,968384432145899670),(1480,5172633476378964512527236532404272),(1481,69827377766453),(1482,5172564151737207253092909745405990),(1484,563017030878896181),(1485,1076486768202145926),(1486,123709890928846),(1487,436900845800652817),(1488,131956831363177),(1489,4685909879624235933721),(1490,2398324450103883145222),(1491,1035950524204638342),(1494,123314270987379752888311884),(1495,562985691240636452),(1496,4464440855001540362265),(1497,13154680941),(1498,972878136772599943),(1499,972865490711093381),(1500,831929559901807477600748306448),(1501,8486475169636828758163),(1502,572019281996005438),(1504,980486292923918516938743005188),(1505,118757994471559),(1507,1013430327178879126),(1508,55313042188794999574552649),(1509,453124442385452955703035224137),(1511,53332622835737),(1513,15839584420),(1514,15839584452),(1515,972895731307823254),(1516,15503753325),(1519,572019281391935567),(1520,69827377619015),(1521,572025876515315744),(1522,563003285440143392),(1523,16711868617),(1524,972895730300821651),(1525,563003285842878496),(1526,563000535318634528),(1527,137454457340082),(1528,3837386676580475330592),(1529,138553499295951),(1530,123709555384525),(1531,123709756711065),(1533,2068956826090948387987620001529860),(1535,4169432579004164341805),(1536,8523368657784315347080),(1538,127007888842916),(1539,129756667912356),(1540,972895731106570390),(1541,118761551708365),(1543,572025878461554743),(1545,4612194969170645196841),(1546,999917878962176135),(1547,118761551634579),(1548,139104396001444),(1549,1787969185918369801),(1550,4686035998007800373303),(1551,1130525566757953671),(1552,35738289143833),(1554,572025879736934462),(1555,571992890830938160),(1556,571992890495352854),(1557,999917329072046233),(1559,999919528296767623),(1560,4169459613797343305769),(1561,9408924972110023606472),(1563,569519521424225367597751271558),(1566,1148538315999994006),(1567,109960827248721),(1569,1085494518957334694),(1570,68726725124156),(1571,968384431541919879),(1572,4685981958108659130390),(1573,752158319288533062),(1574,1148524020133838998),(1575,4685968447310448222249),(1576,4685981958661636407358),(1577,314470321470447071964445335577),(1578,864791188107345973),(1579,139653010940109),(1580,17114603632),(1581,30829748465705265861550086),(1582,8486403093895547002934),(1583,423386197419933718),(1584,255035295166724126634533765124),(1587,38386715538020300621275180),(1588,436899746289295377),(1589,563017030140936269),(1590,37783433377475084505653318),(1591,83569393803297),(1593,563003285440069692),(1594,123709689569481),(1595,1080990362527146057),(1596,423386197889835033),(1597,563017029805056045),(1599,127008023060646),(1600,8855405520568055570473),(1601,1764713253186827332293595865694212),(1602,563000534513369133),(1604,160532187676709),(1605,571992889958408224),(1608,14430150857),(1609,76473781971626089083576337),(1610,9298194951023394496617),(1611,572025879535558743),(1612,68725986951200),(1613,106115422822452),(1614,110621398517234025747955790),(1615,38085295888482371839295534),(1617,563017027993190445),(1618,761196308224721031),(1619,572010485164662857),(1620,120960574963913),(1623,508960089911697440),(1625,118209782268051),(1626,1013431426824708302),(1627,972870438983245957),(1628,139103322169557),(1630,563012080190726176),(1632,4058752127208774099017),(1633,1787975236655292420),(1634,292768064733552672),(1635,572010483352526873),(1636,4649011904371877331020),(1637,8523849761),(1638,47832447107091),(1639,563017029335531597),(1640,9408911456361728368806),(1641,4612194960922965811241),(1642,972895727750684819),(1643,1013427027099984008),(1644,8818336396986193051784),(1646,968374536339767428),(1647,139652338819167),(1648,9664471073),(1651,508963937866604583),(1653,999917878961823879),(1654,999917878961578119),(1656,8522967767039405907993),(1657,117655865196629),(1658,38386900045993434027507756),(1661,1144037465621504206),(1662,7896165820435117293640),(1663,1071983717189468310),(1664,130857387352233),(1665,21761550277852453192908804),(1666,16980295892),(1667,4169459613798484222000),(1668,1819489987276906528),(1669,3837359664329499680836),(1670,68725987065921),(1671,572024227046481959),(1673,4058752127205888040982),(1675,999917878961954963),(1676,1040455769877831815),(1677,999917329071923353),(1679,4686022496006420889679),(1680,468430990793498671),(1681,1783478785128718412),(1682,563012080190693408),(1684,9408965508355497320620),(1686,29319956398883713002291204),(1687,16979329088),(1689,9371909829592087273534),(1690,963883583378350217),(1692,130857387704455),(1693,1062973771504853198),(1695,968374537145335961),(1696,53332018855968),(1698,37783101318059662709833774),(1699,4464575966839121977352),(1701,116556353568855),(1703,3210048751038498021398),(1704,69827377856565),(1706,51682885427219),(1707,8522967772538641825847),(1708,391851654649405465),(1709,38387232159450402621153321),(1711,1842007985816510510),(1712,7969961801733609930884),(1713,436884902143983641),(1714,38387232159441056772317225),(1715,869295345343234214),(1717,68726725238869),(1718,1004372540053184550),(1721,1035941177416278183),(1722,69827377856572),(1723,4685981954812271992864),(1724,4686036006804967137335),(1725,314474553005990655443782287404),(1726,4058752127208505663561),(1727,7969714099905612619911),(1728,2089231806845364757556692634509316),(1729,2292169807571370176393482675994628),(1730,17531453733450004876681220),(1731,68723436593188),(1732,34088820334630),(1733,2576143337577404545406726624821264),(1734,572024229798355023),(1735,3099395315889243996164),(1736,68725584339012),(1738,3837283095438514528281),(1739,3837206520499544596488),(1740,88859811125191751070040070),(1741,508942496182009897),(1742,860249655597301801),(1743,1080973869852581973),(1744,68726725271643),(1745,4686022496006420889647),(1747,68726724976693),(1748,4021714505176212094980),(1751,4169459613797343174701),(1752,508967238012370989),(1753,68725987065881),(1754,123709488275589),(1755,391843405828792327),(1756,30829748429675369062522886),(1758,1819524072808636460),(1759,3837386676579804192790),(1760,563017029469773901),(1761,68010194893609953733582981),(1764,554003234286264358),(1768,468430991934283783),(1769,684626314707345432),(1771,38387195238940656766623769),(1772,15503646772),(1773,508963938873499696),(1774,12483657775),(1775,468412297619251205),(1776,4362584112),(1777,118210990178457),(1778,15089860038491833032708),(1780,1121522759509000256),(1782,572025877991931983),(1783,572025878663061566),(1784,68725584339004),(1785,28715419661567706930397188),(1786,4612194978517299568672),(1789,14942425702990713929806),(1790,68725986951233),(1791,68726725025851),(1793,508966138500735024),(1794,14905478154053499658272),(1795,572024230267854903),(1797,139104396042404),(1798,4058752127206894723113),(1800,88255421988844984502124548),(1802,77077839584549018143350918),(1803,436900846203641888),(1804,631421964071223004235155488940),(1805,1035927981732978822),(1806,436899746759057433),(1807,123315045791160495952724012),(1809,4685936918815998386249),(1811,140203907670182),(1812,3837314620635906121735),(1813,15101075580),(1815,1148524020133937302),(1816,55313042229327946379411543),(1818,38387564205356126590017558),(1819,37782363340203724858834988),(1820,4648867771589668995111),(1821,57177826205701),(1822,508960090381033489),(1823,123705863905296),(1825,16712081534),(1826,255033179546553311831286497284),(1827,178125984563269),(1829,69825297080375),(1830,2576175538829759720132764454305838),(1831,1783487578738401321),(1832,1639378441399410732),(1833,88859811125186252303917062),(1834,16711688288),(1835,4058752127208774164559),(1836,69823350923296),(1837,243207575561093124),(1838,139101174472756),(1839,563000536124137532),(1840,117106310848599),(1841,15503769639),(1842,15502729255),(1845,21103786568223535939442643953273323524),(1847,436884902009765913),(1848,2576175541549842782730036271595564),(1850,14362312789),(1851,16711688304),(1852,16711688316),(1853,4169450606598088564777),(1854,807160482324201356930176049158),(1855,309518863323345474196097916981),(1856,16980123760),(1857,14905541230836763295776),(1860,1144051208039677976),(1861,16711753752),(1862,436901396831920160),(1864,391835709717291015),(1867,4169401049959085973511),(1868,4169459609948582846505),(1869,69822218338743175975985174),(1870,140203236188335),(1872,6815199145690284639452817552310288),(1873,3837251556495415623687),(1874,8855473075661977608277),(1876,123709286195287),(1877,9371959417022582866041),(1878,1080990367828746281),(1879,314470926228392185669124931588),(1880,123709421158521),(1881,1736757),(1882,15101075568),(1883,7969817686545534091396),(1884,572010483352567863),(1885,40133852315665),(1886,1139537163924217958),(1887,8855473044871222468647),(1888,109961364021320),(1889,126447528517671),(1890,1040455768535539844),(1892,314474552378625695109095997484),(1895,436884902144081945),(1900,4169324488765286457369),(1904,69825095983126),(1907,3800421130838347161625),(1908,3800421132487614603289),(1910,8264789916149677891593),(1911,8486511133005321936967),(1912,1035911484024823841),(1914,53331481927712),(1917,10201341985),(1919,4685981958111276752969),(1921,35737148137504),(1922,4649079440771954163756),(1925,62128917159968),(1926,720660063086321799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613720 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16dc05883cb0f65 0x121c00d8193121e 0xe841f881790362 0x5e61f8879c8163) (w 0x63e31986530f99 0x202a0c9c0cb02f1 0xfc440087a10592 0x13d405883a1095e)) (q (w 0x6c3e1428b80e6 0xa2c3b386b1054b 0x130426384af0bee 0x225a145c19300e6) (w 0x1cc23e84f5031e 0x16c414586870326 0xb4c32d87cc831f 0x1a1c0c7856b052e))) (q (q (w 0x16c427a81930516 0x196c17587bc831f 0x149c4c542c989ea 0x15645f68b1107c6) (w 0x1f1c63785a30abe 0x1ef427a85650f6e 0x15bc3e685f70592 0x37641b087c3031e)) (q (w 0x1d9c1f88ae1095e 0x1a1c1d081930bee 0x2c43dd80730516 0x2c605887ba831f) (w 0x1c22145c4430785 0xbbc1e98d7b1c1a 0x35d42d184f90a12 0x20fc3ec8da7128e)))) (q (q (q (w 0x34a43e78939108a 0xf1c1b78ba70832 0xffc1c48007003e 0x5cc2d885bd0b82) (w 0x188c22d891100fa 0x32a4487856f06ba 0x1cc2578361089a 0x2c40c783a1029a)) (q (w 0x206c09c895680fb 0x15643d988450fc6 0x10842e58ce11546 0x337c22c806d006a) (w 0xc1446a83c70f9e 0x16f4006828b0716 0xd74443846d1222 0x11346548ae10ade))) (q (q (w 0xe840a684c107e2 0x1d9c1b08449031e 0x2c403e82790bee 0x114201ac073095e) (w 0xd43e5406d8b62 0x137a01ac073098e 0x17e452c4073948a 0x124203ec65b0cae)) (q (w 0x14ac2e7837d146a 0x4e629688a88163 0xce2095c52d0255 0x39c18a414d8932) (w 0x1c04231871f0926 0xb4110418f9232 0xb2621a83a48517 0x240a18ac5290a85))))) (q (q (q (q (w 0x7cc19b435d98ea 0x2d7219bc2410c0a 0x38dc5a443898a26 0x10cc4eb438b917a) (w 0xe960f289348743 0x180a1e1c4031c3d 0x3e408b43c7884e 0x34c20f43f380d6)) (q (w 0x163c6738dc8883f 0x331419c44358b9a 0x184c39789228887 0x111e5a186730dfe) (w 0x1126579820b1b91 0x11362018daf1bb5 0x222a227c5d91545 0x3212017c93f005e))) (q (q (w 0x34448644518c2e 0x1fda1efc47b07be 0x16b47514459983a 0x1f0c27d851c88b7) (w 0xe1e238838688d7 0x1f2a23ec2010f95 0x397414844878d4a 0xa5a24cc27d0923)) (q (w 0x172c21044eb82de 0x7404981e08843 0x254c383401d87aa 0x1bd41858b468127) (w 0xc0568d991116 0x119453f400384da 0x24a1b1c3630542 0x38d2049c30b060e)))) (q (q (q (w 0x343c49f44fb81ce 0x291c3fb451d8626 0x9e421882908a47 0x175c299840e8863) (w 0x2254318440f880a 0x15ae68087b68aa3 0x1eda2bbc9f50cad 0x11e458544ff89fe)) (q (w 0xec4008828a88f3 0xb1c641428b8772 0x147449a80d5025e 0x9b431a88fb03de) (w 0xc342fd412f85e2 0xee625082b4858f 0x1ffa250c0df1399 0x143458c451d96da))) (q (q (w 0x20ec0ff88468b03 0x164c70a85948b07 0x16561b28c008b1f 0x200c3ff80911001) (w 0x18b62db87b68bc7 0x14861ea83d90a41 0x5340d38af31699 0x2d9c18a873907a6)) (q (w 0x2ea0a6c63502a2 0x1f5400682f5024e 0x2f5a093c2cd118a 0x3e408e81518076) (w 0xdac09343158966 0x1f0c322c2cd062a 0x7460e887b68d63 0x1d4a380c17b052d)))))) (q (q (q (q (q (w 0x8438fc5130efe 0x1f0400f867b05a6 0x1a8c25c81210f9a 0x1ac43e187c502b2) (w 0x12e40ac8d608ea7 0x1e7e3bc87b68ebf 0x227c00647d58b5a 0x24cc0e147d78ea6)) (q (w 0xa4c3db8b8d02ba 0x1a5442580d70ef2 0x82428988fb10a2 0x1f543eb82d31356) (w 0x335408b88a10096 0x12443e680ab11c2 0x1d7c418800d04fa 0x226c35887c30ea6))) (q (q (w 0x227c1a38cd48fab 0x343ea884d097e 0x1d4e3e187530ebe 0x47c676852514b9) (w 0x212c2e6889b01f2 0x1a4442486a710a2 0x2425f869d0f9a 0x1f5646780728ebf)) (q (w 0x2c0a3ebcccf1641 0x52c3db47d98b42 0x233c40147e38b5a 0x21de314829090d3) (w 0x144c47d8a3d10a1 0x397417d82f50f9a 0x1d8418c488585a6 0x70412f8eec910f)))) (q (q (q (w 0x221c147817f04f6 0x221e3db822d1046 0x221c0ae8e630379 0x52c11683990f6e) (w 0x213441187e30696 0x2212443c75f188e 0xe6444389ab034a 0x2e3438341a59062)) (q (w 0x221606286c715e2 0x214434a884b01ae 0x1f34104851311f6 0x221e1698e5d1356) (w 0x97c44bc27b051d 0x6f4030815d0f26 0x168411681891a8e 0x97c45b87b684bf))) (q (q (w 0x69442488870696 0x3e401384df1006 0x1d7c4268c471046 0x19f419541a59062) (w 0x138c31580470956 0x326c0f0816b03ea 0x7d614c80f900de 0x624151826b0521)) (q (w 0x7d618281f50f6e 0x3e408b887714e5 0x7d60d281f51092 0x97e1cc88770b31) (w 0x12c0378b590f6d 0xdbc3ec862c8657 0x138e0ae832b0092 0x624151826b051d))))) (q (q (q (q (w 0x212427181c50f6e 0x89c112821b04be 0xc1407c81f5120e 0x311c41187e3034a) (w 0x694434875f109a 0x1f0c35887531136 0xc742898454838b 0xb4c72e82fb0f9a)) (q (w 0x20c444d81a5038a 0x6963a986b10f86 0x6940ac84b91785 0x1e6a0d2c7c30ea6) (w 0x15642aa8a4d013a 0x716116806b0a1a 0x27400680750f35 0x8b42ac8555149a))) (q (q (w 0x7d628287c0813b 0x2484093409d813a 0x33540e2809d0437 0x23ec38f883a813b) (w 0x19ec01082d30a1a 0x33b410d800d003e 0x27666a809d0a4a 0x71641689a30f35)) (q (w 0x1d4169850d11f6 0x35c499421b8cf6 0x26ac578820915f2 0x1414584829105a6) (w 0x20ec41680ab04fa 0x176a112c32d001a 0x93c0c4870b0eb2 0x57433985f7037e)))) (q (q (q (w 0xd2c14b83050d5a 0x2c2447d8ca705a6 0x1944317854d065a 0x1efc56e8635045a) (w 0x22404b822503ea 0x274259821b0096 0x18ac148421b8f6e 0x293416985250956)) (q (w 0xec0e281f511f6 0x12cc089821b00d6 0x1efa04ec22d013a 0x2740aa87871346) (w 0x196c00c866c813b 0x207c47f82d318e6 0x1d472781270e4e 0x2bc454c87c900d6))) (q (q (w 0x2ad2089c6950a1a 0x15541b780f508e2 0x716219895b001a 0x195c0fac2d3051d) (w 0xa8c0ae826b0c2e 0x12c105820d037e 0x7145788af88437 0xcb404b806b00ea)) (q (w 0x2be204bcb090096 0x2c241968af11346 0x8941428646844b 0x25e089821b012e) (w 0x25c27a88c50b01 0x5dc18e40978ca2 0x1edc04b809c8227 0x11c44ea84a4812f))))))) (q (q (q (q (q (q (w 0x378c09e8111001a 0x1c425e807b0a1a 0x25e0d287c3012e 0x1c400684e50f8d) (w 0x44613e8292813b 0xe2c3e0421b82ba 0x18e40f8840307c6 0x195c32d85590abe)) (q (w 0xb4c166850d19c2 0x89633d802100ea 0x604112821b0019 0x1edc02581c30382) (w 0x149448a84aa8437 0x338401d80f90ab2 0x57410d806b0a1a 0x25c02587b70386))) (q (q (w 0xdb204bc1a50f86 0x15cc2df8021024e 0x29b42b48a7317a6 0x3210dc5a90f92) (w 0x444006422589ca 0x86c03d8071044f 0x168c04e421b8f6e 0x27610d801f0f6e)) (q (w 0x9f423882cf0175 0x15a4539800d0d2a 0x86c00f809d14da 0x1f0c04b85a90f92) (w 0xa4200fc6510f6e 0x202c47d809785a6 0x3428e869504fa 0x1e2a04ec651024e)))) (q (q (q (w 0x86e03a80bb9346 0x27428e81c5100d 0x19443fe821b024e 0x137a04ec7b70096) (w 0x27407d81c5919e 0x1fbc05d87fc813b 0x27407c806b0072 0x137c18f89d8813b)) (q (w 0x1c43dd80fb0fde 0x1f0c00f809d00f6 0xbec0ba401f834a 0x1f0c25e808c813b) (w 0x12f408e87c311c2 0x1f02046c01f0f86 0xd345d940bb8c8a 0xb4c0bac9b10cb6))) (q (q (w 0x14140bd82970437 0x45c07a80f9001a 0xa141fe424f8176 0x55461f855e84bf) (w 0x2ec282824f027a 0x6943e1801f011a 0x14942838554803f 0x3e408b803b0956)) (q (w 0x18ac13e817b001a 0x97c72e8491052e 0x23409e8d40811b 0x69400f87cd04be) (w 0x7c3e686a10f86 0x39741f988fe811b 0x7c3e6808d02aa 0xc54307408d8f86))))) (q (q (q (q (w 0x39743e084b30177 0x93e00f87cd0f86 0x1a843e485071445 0x2346f1813d02aa) (w 0x7c3e681a5049e 0x3364341401f8f86 0x98424e89ab068a 0x1e465b84eb063a)) (q (w 0x3e4006809d02de 0x33842ac408d81ea 0x1e43bc800c849f 0x23408b828580de) (w 0x45e12f855e811b 0x2340aa86d5027a 0x1a5434587cd0a1a 0x2363e1801f034a))) (q (q (w 0x7c2db88d9003d 0x3292142c01f050a 0x3974275800d01f2 0x141c3e042cf8932) (w 0x2e3a1c5c70f063f 0x126472e84eb151e 0x4f40aa811687e7 0x45e16783f30716)) (q (w 0x45c317854d0d59 0x1f0c00f808d050a 0x2363e5801f834a 0x17fa08bc315024d) (w 0x12fc0aa8cd5176e 0x93e2c0824e824f 0x3e408f8ced0a4a 0xa1608b8cd5001a)))) (q (q (q (w 0x156a167c27b05a1 0x78212fc25f0b02 0xb3c020822b0f72 0x12a42f881250c56) (w 0x30bc60a8ceb183e 0x2f9c12f8525115a 0x45c093869d0012 0xd0c1a484bf027a)) (q (w 0x1a9c44f800d01f2 0x1a7425f8285068e 0xe7c3f44041824e 0x15d42e483d518ae) (w 0x378c3698629051a 0x2741b48701068e 0x1a743538041000e 0x1f0c0468009097e))) (q (q (w 0x1a0a020c1a50a9a 0x1a443e5408d9736 0x7e00f8041013b 0x1fda020c1551afd) (w 0x18941484117950a 0x208c1b08892824b 0x14123883100c2 0x18600f815d0b52)) (q (w 0x49e328824f1061 0x25a40d2c3f10f7d 0x16a4002812719c2 0x49c0308792824f) (w 0x5dc18e81e104aa 0xa4413d801f0d2e 0x52c3db8297013a 0xc7434185250f92)))))) (q (q (q (q (q (w 0x1a5414b812502ee 0x1e52030c68b0f9a 0x496025832b048e 0x12406e8ec3054d) (w 0xfc41cd87bb024a 0x5743ee87b70912 0x3a943e487c111fe 0x88c11485ef0296)) (q (w 0xa5c0f082550bd6 0x9e413d826b003e 0x18434a809d0522 0xa5c089829702ee) (w 0x186320801e8093 0x1f34030869d0f95 0x7c389847c80c3 0x1f2c32e87be813b))) (q (q (w 0x1f243e787c5013a 0x18bc356409d8092 0x1240308651013a 0x27675487ca80c3) (w 0x1e141484113803e 0x7c2448bc30236 0x44a092c06102b2 0x18409284c509a2)) (q (w 0x1f142448d3280c3 0x9ec12b834b060a 0x1f3402482910f9e 0x49600f80610d42) (w 0x12243e28cdf16d1 0x7c0248125027a 0x12435087cc8093 0x12603086ab00c2)))) (q (q (q (w 0x25540068c170225 0x1aa426781591786 0x44e04887ca80c3 0x7c3548ea9106d) (w 0x24845e18088824b 0x2260ac8cd7098a 0x7c35481130249 0xf6a030c0610112)) (q (w 0x22ec5fa8561003a 0x13145fb807500d6 0x18408987c119ae 0xbec00f86a9068a) (w 0x760ac804905ea 0x7c24487790209 0x740ac8bc30236 0x74262809c803b))) (q (q (w 0x1f2200ec6a9003e 0xfb43f94061929e 0x12035c50d0cb6 0x743e240898b52) (w 0xb4c03587c8803b 0x7c00e8e5d0f9a 0x12434a89ab0412 0x1f34169801d05fe)) (q (w 0x263200ec0491cba 0x3200fc533080a 0x137c3e980f30fbe 0x7402482fb0636) (w 0x1262d18004803b 0x12082c59b0009 0x1eda092c86306b6 0x36400e406f80de))))) (q (q (q (q (w 0x52e31a8996824f 0x1efa111c3f11055 0x14b448f42298e26 0x8ae73c8a751caa) (w 0x802123c3f10ff9 0x81a115ce770456 0x8ac3e7420785e2 0x7343db422b8d22)) (q (w 0x93e07c84a4839b 0x14943df8b9f0f0d 0x3e408f813d0082 0x3e444e4041849e) (w 0x353a020c3f10082 0x16442c9836f02fe 0x1034498424f81ce 0x20fa12bce0704ab))) (q (q (w 0x169c42a425f8012 0x143c49642858b3a 0x3cc134428d89fa 0x27604e87c2859f) (w 0x1f12168c1410f39 0x12e404e42ff98de 0x1e1a04ec4c509a2 0x1d6006814500ea)) (q (w 0x46c5e1812101e6 0x5243e2809d027a 0xdc400f409d85a2 0x5166ec87c6803f) (w 0x1f3465c80cd0f81 0xc562cd814485a3 0x137c0bf83050dbd 0x1e0c3e78a450fde)))) (q (q (q (w 0x25c561431b8862 0x37643e3831b0f6e 0x25e04e8279062a 0x17345f38e990f7d) (w 0xc5600487c70f9e 0x1efc25889b90f81 0x345f38a451776 0xc543db80ff0f06)) (q (w 0x25c3e580090d0a 0xb443e2809d04f2 0x244c3df40978f9a 0x1a6c3e787c51aee) (w 0x341432087cb0d0a 0x1f3404e80970f86 0x3fe3728a44812f 0x1f0c196827904d2))) (q (q (w 0x1f2434c87cb0c82 0x1efa04bc7cd012e 0x6c3f542d1806a 0x38743d043159002) (w 0xcae46985428637 0x1e720fac1f518e5 0x246f44343803a 0xd1e2a284a2868b)) (q (w 0x359a1a4cdc10fed 0x167c2e8436984f2 0xe6e2f285968717 0x25121f9c01d1329) (w 0x2459e43fd8b3e 0xf461e887f6880b 0x1122218c5a5149d 0x244a04449841e)))))))) (q (q (q (q (q (q (q (w 0x11c631a84d488ab 0x38c2207c37d081d 0x1684050447d8b36 0x96612c87b68143) (w 0x1eda12ec25d0f6d 0x9443db416b82d6 0x98e13187b684a3 0x1eda132c2650f6d)) (q (w 0x94c3db426784ce 0x1fe03f87b684a7 0x1eda041c0830f6d 0x1e43db4085810a) (w 0x5be0b787b680f3 0x1eda0cbc1970f6d 0x66c3db41998332 0x6860d087b68337))) (q (q (w 0x1eda0cfc19f0f6d 0x5cc3db416d82da 0x6760ce87b682e7 0x1eda0e4c1c90f6d) (w 0x73c3db41c7838e 0x6b60d881ac839f 0x6aa0d4c1b10351 0x9cc36c41ab8362)) (q (w 0x124631685728363 0xf2625e80850791 0x126640683f1101d 0xa4210fc21f0351) (w 0x2bcc034449d84f2 0x100c4698ad680d3 0x10240c744a38abe 0x325c4b08c6b1c96)))) (q (q (q (w 0x14b460e8def09ce 0x8f464e418f8c6a 0x319c55b81611762 0x31e43be861506ee) (w 0x124c0758c5f092e 0x1c443b6873d0dee 0x882075c0e71dc2 0x58631e89910032)) (q (w 0x169c1d98ebb087d 0x366400081b506b2 0x122c60d843b02c2 0xf4c30e846508ba) (w 0x3b8439e87270dee 0x586075852d01ce 0x205211ec07919b9 0xece00487ad0456))) (q (q (w 0x97612e825303c1 0xe3a204c5050bcd 0x1dd21c7c17306ca 0x11a44e5443f8b86) (w 0x122e28d83670f86 0x2c721e3c5cf078d 0x88439e872b084e 0x12c602c80531836)) (q (w 0xb7c2ea8cf501d5 0x251c23a85b30b6a 0x1f343e487bf11f6 0x1f3a16fc7bb05da) (w 0x9cc33544bf8d2e 0x3ac0b0872d0e72 0x174c3df82df0a2a 0x1f243e684750baa))))) (q (q (q (q (w 0x12fc3dd82ed1dc2 0x26c3e186a30d56 0x4ba04dc6a90f96 0x1f3c075c7cd0186) (w 0x1a8c3ce801d0f86 0x351204dc6970136 0x26c3dd412f8a02 0x23ec28085aa8137)) (q (w 0xb7e03c8cd682c3 0x32267c0f30235 0x13142678dc31786 0xd7c3e444d182b2) (w 0x6c3d3435f9546 0x18a452f44d58f66 0x37415982b1060a 0x3226fc19f1d36))) (q (q (w 0xb7c2678eb700de 0x133e262889b05bf 0x17ec238830902c1 0x1f1426787bd05ca) (w 0x337c32087cd0f82 0x1044244866909be 0x7041bc8c5a82c3 0x9142d983510802)) (q (w 0x2e642388cd30612 0x1ef431a82e50bf6 0xd462d386410f9a 0x13d42688b930f89) (w 0x1f0417887cd11f6 0x5841a886410f9a 0x3ac3dd41618532 0x367c4ac81610c82)))) (q (q (q (w 0x3ae3e387bf0bee 0x162c1af80dd1519 0x1f343df8377146e 0x17342bc85f70c82) (w 0x1eea0b0c0eb0b36 0x173432087cd08ea 0x3ae0b080eb0b36 0x1bac37f81671b0d)) (q (w 0x106037804082c3 0x11a45eb8c0901c9 0x105439081b281cb 0xe34595856915da) (w 0xabc19381aa8367 0x3427282811966 0x47403d808500e2 0x3ec072407181f6))) (q (q (w 0x28c40d582ac81cb 0x9e424e8bb50d02 0x2c5434141ab803a 0x294c56c85cb0c36) (w 0xdac16643278312 0xfc1fc80a486a3 0xf5413381cf079a 0x313201fc15b0896)) (q (w 0x27f2052c0f7033a 0x1ca1afc56902e6 0xd442540738642 0x13940d943cd9046) (w 0xfe667d848087ab 0x972020c4690081 0x105669f81cf04fe 0x112e5de8b3f18a1)))))) (q (q (q (q (q (w 0x2d6a109c2131b71 0x105c6b944cf9ada 0x54601b815089a3 0x73226fc19f0479) (w 0x73a271c1d11c36 0x13ae15982b10cea 0x9fc159819703c1 0x332213fc77b11aa)) (q (w 0xf1c39e42b387c2 0x2843778aa287c3 0x18b433c40a186ee 0x150e0cf81ce8a37) (w 0x124a2a2c2811c5d 0xf4a2adc495080e 0x35142d98d8702c6 0x46618e2882c7))) (q (q (w 0x62d981630e7a 0xd8a0b1c0f30a89 0x4b46c4429b8536 0x28ea1b1c2391696) (w 0x2746924545833e 0x13ae27581cc8ac3 0xf32187c30f089d 0xf36424859b0b42)) (q (w 0xbec4d5819706d1 0x7840b581d086d3 0x345a227c1990072 0x8f40068a4309a2) (w 0x4560378079022a 0x310a11ec0351059 0x1a8c40744d18336 0x16f46ec83ba8b2f)))) (q (q (q (w 0x14fc5838c368b33 0x16ae06587ac8b3f 0xb7a227c44f0391 0x13fa16fc4c502b2) (w 0x17045e9436986d2 0xdbc2c445b782da 0x34fc33e817f0956 0x18a431385650fa2)) (q (w 0x5b42b845c181f6 0x1e4006416d8b8a 0x5b413f45c380de 0x1adc1d385c101f6) (w 0x17063e387bb0c5e 0x3412140c2810b85 0x170631786b70b82 0xa4a0b5c16b0c9d))) (q (q (w 0x1b1c70245c582de 0x2a62e080a88ba3 0x13fa0b5c30102d5 0x235415681970d66) (w 0x2a40b5c27902d6 0x2a631786b70f76 0x20020cbc7f1101d 0x2ffa27fc7ff000a)) (q (w 0x18b40e341e783ce 0x1dd41838b308b83 0x113430185b10b76 0x137427a89e7081a) (w 0x25fc4b48a1d0abe 0x52421980050c5e 0xe9c2eac669089b 0x9da2f3c7c90f9a))))) (q (q (q (q (w 0x1efc2f387c90a0a 0x1f143de80a90f82 0x9de56585d08153 0x180c6d883eb0b75) (w 0xc1c18586830b96 0x128a1f5c525060a 0x14142e8c55905d6 0x2a434387cd0bcf)) (q (w 0x2743d040a98292 0x3445c145eb829e 0x10f22f7cd911ad6 0x9ac05181f5075a) (w 0xcec11a820b0546 0x100c70f87090616 0x15645f28bed0abe 0x1f020fac5051616))) (q (q (w 0x184c5c440a98152 0x1f1405487bc8417 0x8d609e88b28153 0x2a21d6c0910f85) (w 0x1e4471443d8dc2 0x92471f81210236 0x10f43e484b90122 0x2e24442443d8152)) (q (w 0x35c30b8613170e 0xeb421e89dc8be3 0x1a4c3e087bd0152 0x1a2c3e640a98152) (w 0xf822fdc0a9087b 0x37c406388a50e0a 0x82c3a143e184da 0x2a2105c26d07c2)))) (q (q (q (w 0x1d2c1b44127824e 0xf8609380a90f76 0x22d457582171155 0x31c06d841f1c8a) (w 0x1ebc464820b05ba 0x34c1368505190a 0x34c3d2420b8d86 0x8c4148420b8416)) (q (w 0xdec1b987e906a6 0x43455983b706de 0xe844a785250182 0x1e743e485050866) (w 0x19a410587bf0f8a 0x18bc26c8489065a 0x49c2fd83e10f8e 0x2a434a80a9074e))) (q (q (w 0x4363e080a90d2e 0x4600c80111565 0x1a5408683a719e5 0x261c26641278152) (w 0x10cc05886fb076e 0x10343b7420b86ee 0x29e424b87cd0416 0x28dc34589b50682)) (q (w 0x1ffc0738a05031a 0x1e9c1bb85a106d2 0x207c419882f1062 0x740868669024e) (w 0x2a434b80a91d66 0x4365f4800c8153 0x49e2fb86691651 0x39bc18382411b01))))))) (q (q (q (q (q (q (w 0x33c50e826d1d9e 0x1a1c3e6420b829e 0x73410c86b28463 0x21431681d1052e) (w 0x3acc0b587ba8433 0x6455542418f9a 0x2a9c6398df10cb6 0x14742ac855f0806)) (q (w 0x1c409e86511006 0x1c61d184bd1bc6 0xe3c147827d0019 0x344558862d004e) (w 0x1e2c16980830182 0x32bc71e84030946 0x14740a78ae716ca 0x17dc1d187a11006))) (q (q (w 0x2742f340278ca2 0x9040388027058a 0x201a013ceb30152 0x3acc118885d02d6) (w 0x5bc0064071804e 0x90607c80f509c6 0xa4604284bd023a 0x151c5f685ef13cd)) (q (w 0x53c1a9cb650806 0x147414887a10636 0x194400283a31006 0x2a433480710a36) (w 0x9e3de80271d66 0x3acc05482190f99 0x4f42e8407193ba 0x364210cc5051bc6)))) (q (q (q (w 0x100c39388bd1c8e 0x156465e855f0e9e 0x14145858a1d195e 0x1f1410c83a305fe) (w 0x1c601380a900e2 0x74409e82d312d5 0x8660428de3052e 0xa463ce82990521)) (q (w 0xa440a7835312f9 0x141400283a30cd2 0x12f4120811e8523 0xa44205431b810a) (w 0x3acc05480710f8a 0xfc5b74027804e 0xfe18d8241187a 0x1c63d18085097a))) (q (q (w 0x9e67980270f79 0x9066f182491c7d 0x92628985f10711 0x2a43e682410f39) (w 0x1822120c0270d12 0xa466b58e030556 0xaae2d887610ae1 0x31643de80cd0481)) (q (w 0x2a2013ccf3004e 0x9c31682c10432 0x86601382f71d66 0x21425e851b007d) (w 0x1eac17f85e6807f 0x86434387cd007e 0x1c201fceb30152 0x2a410c803f0a36))))) (q (q (q (q (w 0x2e8201fc0cd1d66 0xfe01f80270d26 0x7fc75e859b1081 0x866175817480e3) (w 0x18b403887cd0a26 0x1c601f80271d66 0xf445b2840307bd 0x14140a7897d08ba)) (q (w 0x7d2120c8031002 0x94c0e842c1829e 0x9ec10d828e84a7 0x1f140e8858104ba) (w 0x86e31687cd010a 0x7d63d581f50f41 0x7d412082c10589 0xe8c316821b05fe))) (q (q (w 0x1a1c28d87cd0bee 0x9c75980a900e2 0xfc1d687bd007e 0x52453e40278f82) (w 0x73402384e2807f 0x98c04181d0808f 0x3346e9837e80e3 0xb4c15540838b02)) (q (w 0x1c404182c483eb 0x2a43e4862d0d16 0x1a5c01380d9003a 0x3c2a038c7c1004e) (w 0x1a5403840838286 0x140c73a4027804e 0x3ec26f84ea80e3 0x2a62b489ff033e)))) (q (q (q (w 0x2354365862b0771 0x28ec74e856902da 0x114275421b833e 0x15a451d858f14e6) (w 0xbc4df4045833e 0xd9411242419366 0x31fc0d0838d0792 0x31c06d8da88557)) (q (w 0x170c12e85428583 0x33fc15680f3064a 0xc6e2f0819f1102 0xc9600884331b05) (w 0xd4e3d785a70f49 0x18b42b88663052d 0x23cc14b437f8ad2 0x18b42b8857307ee))) (q (q (w 0x18b44b9438f8ad2 0x9ec14943a18ad2 0x18b426881e1075b 0x1f321dcc5691256) (w 0xdfe06c802706fe 0x141c0538e8d0bbd 0x14141d043c9995e 0xdfc32886b68743)) (q (w 0xe84118437f8c5e 0x1f14013837f01b2 0xe8668287cc86ff 0x15a46ec824f1005) (w 0xfdc17e8296849f 0x15a431685710ae6 0x9c06c837f05fb 0xe3a1bfc37f0d2a)))))) (q (q (q (q (q (w 0x9c06c837f0d12 0x1f0406c80270772 0x1bdc56886c086ff 0xf861fb88f287bf) (w 0xc9a205c37b1d2d 0x1294254862306de 0x102c00888b4883f 0x107a266c5a914de)) (q (w 0x137e53784d981ba 0x109c02a8375076d 0x79e0f38aea86eb 0xb7616e86390e85) (w 0x140e3608aef0e05 0x24f2283c2ff12d1 0x2243e145438ad2 0x3ec46582ae8113))) (q (q (w 0x1efa157c279013a 0x742d48669089a 0xdfc12282af0f76 0x340a226c0d90f9a) (w 0x37401682a704ea 0xb60c4841f064e 0xb4053c525014d 0x1f1c1018d470026)) (q (w 0xe8c12286430b52 0x1eec083844d097a 0x16a46498245055e 0x3643e6864306fe) (w 0xabc3dd402d8f8a 0x80e06c837f048a 0x1f342d4801d0ba9 0x1dc053860a855f)))) (q (q (q (w 0x12f41a3846f07b6 0x1e1c15787bf071a 0x1f342d486431926 0x364016820306fe) (w 0xc14548402d8f8a 0x1de0c482a91a26 0x36400e802d0f79 0x29e32581e0805b)) (q (w 0x14842f982090b75 0x172c30285b10cce 0xb4c16b83050d06 0x3c2c5618f030676) (w 0xdfc2d482450292 0x80e01682c50c86 0xabe2ac84f5087d 0x2b0c169832d0c5e))) (q (q (w 0x149444482ff0f8a 0x1f341bf802d0406 0x3b02101c7cd0dce 0x279c26d83db0a86) (w 0x16c433384f50ab2 0x10a42e585e90c0a 0xc1445c84550866 0x2b0c657833b05a6)) (q (w 0x80c01684890cd2 0xdfc2d48245065a 0x1b9c01682ff0c86 0x2b0c16982ae8407) (w 0x1a2c3de862f05fe 0xdfc10185251112 0xb63e687c5005a 0x1ada0f6c1ed0521))))) (q (q (q (q (w 0xb4328862f065a 0xa4600e87bc8407 0x5f2101c20301b2 0x2ac46b5818b00a2) (w 0x1e7406880c113ce 0x10a421984890cd2 0x16a42ac855f085e 0x80c77d87c70a0a)) (q (w 0x2f62028c37f005a 0x36446b580c1869a 0x157c201842f13ce 0x141424486690ab2) (w 0x3bea016c02d00a2 0x7b2016c02d0406 0x2b0c50e82e905b2 0x1f12028c2450b52))) (q (q (w 0xfcc3dd402d805a 0x9243e340d181b2 0x1420bec7bd0b52 0x47c02581c300ea) (w 0x1f342d484b91516 0x146122800f000e 0x2e341c880c50125 0x14406e87bf0a26)) (q (w 0x91400787cd0b52 0x1a243e6817d0c16 0x14fc1bf801d01a2 0x1ef406c802d0972) (w 0x1466f180d9003a 0x55c3de86891549 0x36400e8051027a 0xb64ee837f005a)))) (q (q (q (w 0x1f22028c27b1301 0x136403b402d805a 0xb404440758b46 0x3794395407786fe) (w 0x24341ab852b0ab6 0xd34494801907ba 0x376440383d108f6 0x16b428288530ad2)) (q (w 0x11740ff884b0b46 0x210404880050fee 0xdfc06c802d00ee 0x1424571402d8f82) (w 0x9b452082da80ef 0x42c3748e108113 0x124a049cb3b0942 0x39ec701865b0566))) (q (q (w 0x259c2da86150c6e 0x702068c24505d2 0x376c24f417d8396 0xcc40318ac08387) (w 0x3846ed81c30706 0x6240c3824d1aaa 0x1d4439a8307048a 0x70e07380d1025a)) (q (w 0x33340e0802b0d8d 0x39c068812d0386 0x16bc2d482451c76 0x16a412280d11c76) (w 0x2f44fd402b81ce 0x70e118802c81a3 0x1aea093c1270059 0x7643b1821108b6))))))))) (q (q (q (q (q (q (q (q (w 0x10240af832f1706 0x26bc23d86cd08f2 0xb9428280db018e 0xdfc01685f70cd2) (w 0x20120afc7c50386 0x2e0a0e5c7fd165a 0x117c6b58013075e 0x8444f381bd0382)) (q (w 0x2f942ac81d90806 0x1eec04e855f17da 0xb42fb86691616 0x70c244850506fe) (w 0x16b40a281ca8027 0xdfc01680130b46 0x2e141bf401382be 0x4c3dd8cf31bb2))) (q (q (w 0xb2009c7c502be 0x57e3de81458d2a 0xcbc32d40138026 0x157a0e5c50518e6) (w 0xcc45f285590786 0xa0c38487630396 0x7b6282830b060e 0x14140f6814917d9)) (q (w 0x4c01685f70386 0x22d2093c12703db 0x31c06d802901a6 0x16b41448e7e81a7) (w 0x258c06981c10376 0xb74063878f049a 0x2902063c0db04da 0x1da436286f31912)))) (q (q (q (w 0x72c30b86390ec6 0x2ee2069c5050cae 0x1aec4a98be5009a 0x1bc43a480c50262) (w 0x6f40e081690dd2 0x34c15c85051c72 0x9d405682a6809b 0x38ec063804c81a7)) (q (w 0x1c5c06286bc809b 0x7c40de8187062e 0x7542828e3b0cb6 0x151c29c40c583a6) (w 0x3120f8c357079e 0x2e0a026c04d05e6 0x1414639865b0032 0x4c404f8ea0818b))) (q (q (w 0x5a43788749026a 0x27e2d685050372 0xa6014810b1169 0xa9c23d8b830145) (w 0x6ec069802908c2 0x38e45748215013e 0x31415c80c70a0a 0xa606b804d0b5a)) (q (w 0xd5c3918715062d 0x19a4639865b07ce 0x27e1bf85ad0a0a 0x1c74392875103e1) (w 0x35ac43a83170e2e 0x1414334809f03e6 0x7541bf85ad0912 0x64639409f83a6))))) (q (q (q (q (w 0x7cc00c8874818f 0x134014809f018e 0xb42fb86690912 0x14140f6801306fe) (w 0x1a542024029824e 0x151c2aa85250f8e 0x28c31983ef0d72 0x38e45c18ccd0ca6)) (q (w 0xb42fb8669018a 0x168c3288505060a 0x45c00c80050b5a 0x185c1f7404d86fe) (w 0x156c24a83490706 0x1c9439989ed06ae 0xc5c38b871b0e32 0x6402681d503a6))) (q (q (w 0x117408b85a30b5a 0x49c01487c3000a 0x4c1bf866903da 0x4e01686930f8a) (w 0x4c3e281490675 0x1eea009c1450f7a 0x1e3410f402991aa 0x9b43c7404d9c4e)) (q (w 0x195c0f98652813f 0xb434980128147 0x31634a880c8027 0x157c5dc84251c3d) (w 0x1d8c0e5833517ca 0x1c1c36287090e92 0x1f14063c5051616 0xb42fb822f0472)))) (q (q (q (w 0x70c009837f0486 0x8bc063401382be 0x31e2828b090486 0x1f0401686930025) (w 0xc2c18381708027 0x231433280ba824f 0x27d42af40bb8966 0x1fec3fe81490866)) (q (w 0x12cc23488071006 0x30ac60a808c8263 0x2dc2046c4b308d2 0x2224252808d01ba) (w 0x4c25984691816 0x4c405d81358c86 0xfc4009862f0d6e 0x32c3d041318026))) (q (q (w 0x277c1f58276828b 0x4421989691416 0x194463787c90f3a 0x57e3e283a70c86) (w 0xb8416a80cf1b01 0x20943d2820b170e 0x57c13688271046 0x57e09881450f7a)) (q (w 0x16c43ba87890b81 0x172c6838603045a 0x13d421983a70c5e 0xa418089c282d3) (w 0x146402581690d06 0x282c4b484f50a4a 0x1ff43d084330bd6 0x11a440388030ff6)))))) (q (q (q (q (q (w 0x4c32183a70262 0xf1c530402982be 0xce416987750b62 0x157c27a84dd07d6) (w 0x190c328862f12d2 0x1eb417f815f8866 0x2ae472941698f5e 0x4b438186c70dee)) (q (w 0xc2c34185cb1b62 0x1c1a0b8c305060e 0x110c363823717f6 0x5c45658ecf1ac6) (w 0x57c28c805300b2 0x190c00984690866 0x25bc5a84059829e 0x1f220afc36f0756))) (q (q (w 0x1adc014816900b2 0x1efc1d381310c5e 0xbfc504855c8053 0x1f1409880290a4a) (w 0x269c4e940298f7a 0x4c62578ada80b3 0x4c31780290d6e 0x5a668d879c8053)) (q (w 0x12cc07241718026 0x1ebc28387a481cb 0x6ee0b880288373 0x26540a88235023d) (w 0x226425980fb01ca 0x14940dc80e58026 0x3943d580290376 0x32c0b540e58052)))) (q (q (q (w 0x18bc35b80e50052 0x18bc35b40298f7a 0x4c014813101cb 0x343428684a28053) (w 0xdac229411f85d6 0x35cc02184aa8263 0x2a2c6da800c82a3 0x12b42348b070f42)) (q (w 0x1a0c319857682d7 0xb940b5888b060a 0x25b406e84ad08d2 0x1f3400980ed0832) (w 0x6e600981690d12 0x222c18281310d05 0x2264545800d0ff6 0x37458381b90f46))) (q (q (w 0x11a42cf841912da 0x4c600980ed095a 0x24943d782d300f9 0x18b41b5800d1516) (w 0x2c1c24084f51466 0x1e9203ec469095a 0x1f400683b11516 0x2c1c519834d06d6)) (q (w 0x1f1c0098469095a 0x171203ec7cd074e 0x320dcca4504f2 0x4c403e41bb86a2) (w 0xa4076836f0d12 0x1041cf407d8026 0x1ecc020c4b31856 0x2fcc4c241318d16))))) (q (q (q (q (w 0x12cc615836f134a 0x213c42e882b0f66 0x1f400981310d16 0x1043ce4131874e) (w 0x2d12020c07d0026 0xf6400984690966 0x4c432880410f3a 0x3862020c07d0d2e)) (q (w 0x1f612c8251063a 0xe7c6b9803b0b81 0x54401b85c08077 0x1082098c03b0956) (w 0x8b41318d0708ae 0x10c01e80370b82 0x4c23483950956 0x32c0204037874e))) (q (q (w 0x21ec0c685fc807b 0x54640d880910ae 0x12c4147863712e9 0x404055827d0c5a) (w 0xed4216805302a2 0x37408384770762 0x120427a8a33069a 0xe9c0dc8469095a)) (q (w 0x1a2401e87c90f7e 0x12b458380ed06de 0x4c234802912da 0x42c1db40298082) (w 0x11a406e84ab06de 0x237a055c4330026 0x11a403e803b0262 0xc74341403b8026)))) (q (q (q (w 0xa5c130841905f6 0x34080816f0956 0x11a43cf803b006e 0xf434b8041020e) (w 0x1a5c3e280130052 0xf41b487c90052 0x4c64887bf0052 0xde0b981d08053)) (q (w 0x11a4259887913f1 0x12cc1af860a8077 0x47a01ec0130052 0xbc19240418292) (w 0x252a03ecacb127e 0x27dc5f780b909e6 0x1bf435b85690c86 0xa4234862f0ad2))) (q (q (w 0x78c6dc40b98026 0xc1418e893f005e 0x180c2e582170d06 0x23ac59741019b4e) (w 0x19241ed8d3b07f6 0x5fc5a9411f8c42 0x3744458963060a 0x11a42f483930956)) (q (w 0x17c12541318026 0x584524870d01c6 0x172c303820d03ce 0x19a408086830b6a) (w 0xc14219826d065a 0x4c4009811f00fa 0x1efc21e80290af2 0x1f24014801315fe))))))) (q (q (q (q (q (q (w 0xf405c87bb0f3a 0x12cc305403d8f8a 0x17c065835280bf 0xa457f803d06be) (w 0x2d4006403d8026 0x28fc245835f07b6 0x122401e84ad160e 0xf6009802908d2)) (q (w 0x12ac15a839911a1 0xf203ec19f148a 0xf205cc01302d2 0x4063e680290436) (w 0xc1403ec35f00f9 0x2e4014846912a2 0x1f143de803d0026 0xc8403e40b98202))) (q (q (w 0xf401484690172 0xd7c522407d8026 0xf4014807d12da 0xec3ce403d8026) (w 0x1f60d083188077 0x19245f7827d001a 0x15a437e857311d6 0xa401e835f0c5a)) (q (w 0x1ef2014c01308d2 0x1a543e6803d8082 0x2e63e280290d0e 0x15a4495819b014d) (w 0x1a543d140a79c4e 0xa434980b88203 0x201c6ce87fa8053 0x190c09a808d18aa)))) (q (q (q (w 0x23601480130f9a 0x1a2c3aa8a6f10ad 0xa425280dd011a 0x23600984690966) (w 0x11a425985371689 0xfc404686510026 0x2dac193408d8026 0x3a6440a40b994de)) (q (w 0x172c05c8853104a 0x11a432181450d06 0x2340148a6d0026 0x205419187ac823f) (w 0x47c05c830510a6 0x11a40728643028a 0xa4536808d0026 0x212432180b8823f))) (q (q (w 0x257205cc84f1006 0x21744158a6f16d6 0x1a2c3d9880910ae 0x4c23480b9023e) (w 0x2e60148a6d011a 0x2e408fc65101c9 0x2fc27a8502826b 0x2c941fe80cf115e)) (q (w 0x201420584331826 0x11a440387fd0f42 0x13340c480d282a3 0x5863d787ad0f4a) (w 0x29b453780ab0f7d 0x13d457740ab8052 0x3744458ae9115e 0xdbc59289c50956))))) (q (q (q (q (w 0x2ac412895d0866 0xcb400984690cd2 0x2ae0148a6d013e 0x2e2c3b2899915dd) (w 0x70406f8ab9134e 0x209c0c48a6f00c6 0x58406780ab10a6 0x12240a8826d013e)) (q (w 0x1f140148a6d0026 0x2ae04680b9026a 0x32040a284df0b55 0x2ac2578c15035a) (w 0xa40098469011a 0x12cc1df860a811b 0x2c92055c08d0026 0x1d5421987fb029e))) (q (q (w 0x11a440387fd0f42 0x4d6055879c8173 0x10cc09a88af1649 0x2ab409889f708d2) (w 0x234014801315fe 0x2ac05c80e50f7e 0xa40098aff155a 0x1f143e4843d011a)) (q (w 0x1b1a08fc11f01cb 0x1fcc061870706ea 0xbc4286820715e2 0x1c8c32683588263) (w 0x2ba40c386bb0c72 0x3744458963017e 0x257476c836f0956 0x444e2879d00c6)))) (q (q (q (w 0x11a423b86690866 0x4c57f8aad013e 0x47c3df832d0052 0x2bfc05587bb01ca) (w 0x17b2046c08d0026 0x2343e440ab824e 0x2704592408d8f8a 0x32c3d740bf8866)) (q (w 0x47e065817081cb 0x49e118808d811a 0x4d607a83bf0019 0x516009846911f1) (w 0x2340a280410201 0x249c4c84101824e 0x57c56a832b084a 0xb940a780cf164a))) (q (q (w 0x16b4009846908ee 0x2032067c7bd0052 0xa406787fd0156 0x23409381010d2a) (w 0x47c009808d006a 0x1d4429408d8f8a 0xdbc1a689a5100e 0x4c2598c2b059a)) (q (w 0x190c3ce80290b5a 0x10cc75f40758f9a 0x11a45728b250126 0x50c01485ad0026) (w 0x4c03a81070172 0x1d601485ad011a 0xee009803b0f99 0xa40a78b391749)))))) (q (q (q (q (q (w 0x10cc0a18b248157 0x41c05c80ab102e 0x4c23480750076 0x1efc11880290b5a) (w 0xa5446a825a8077 0x2c94087815f01ba 0x214c460809d0aca 0x376405f885d102e)) (q (w 0x346c234879d00c6 0xa42d682790026 0x3c0c0ec40758462 0x9146b1838b0572) (w 0x209c2b288251586 0x1a1c4608dd9013a 0x1d4415880d0f4a 0x19a401d82991a36))) (q (q (w 0x234014801308d2 0xee0098c91087a 0x363a03ac9e1100d 0x57c06f89910192) (w 0x2c9457287451672 0x18c009846908ee 0xf401d40ab8052 0x2aa05cc08d0686)) (q (w 0x16b405c87bb0286 0x3d40dd40ab8052 0x2ae05587be8173 0x9e401e86e500e5) (w 0x4c01d8c910156 0x147a01dc7c5011a 0x2c8c078407393be 0x4c0b5803a811b)))) (q (q (q (w 0x28fc5ce84808157 0x12b423481450f5a 0x2ac26f80130076 0x16b4009803b095a) (w 0xd344d440ab8052 0xdbc01480ab1322 0x2ae009803b01da 0x5143d68773064d)) (q (w 0xd344c88a3f02d6 0x302c1ed836f1466 0x12b407684810a2e 0xec2d680ab08d2) (w 0xec34b80130052 0xa43498aac8157 0x2fe009803b12e2 0x2e7451f8dbf1049))) (q (q (w 0xa405587fd0902 0x374256846912e2 0xec076836f12da 0x2ae0b880bf0026) (w 0x2ac4c8834d0905 0xdbc256802908d2 0x1efc01d801301da 0xa6009803b12e2)) (q (w 0x338401dc07f0241 0x302a03fc4b3027a 0xada055c4690966 0x10f401485250cc2) (w 0x143451387c8817f 0x2fe0148525017e 0x14945b440cf8462 0x2fa067c0cf0052))))) (q (q (q (q (w 0x1f1406786610d2a 0x1efa05fc0290a7e 0x33e05f801302f2 0x239a05fc0bf0f7d) (w 0x4c01480bf0a4a 0x14fc3e280cf0286 0x2fe3e780298052 0x67c20a8cb30b85)) (q (w 0x19bc0338606819f 0x3c143fc4067860a 0x62c0df40df9862 0x83c498405580aa) (w 0x1f2c566831e81db 0x18c207ac7c509ea 0x1f2c07a8101896e 0x204c282881a81eb))) (q (q (w 0x20ca093c80f023f 0x1e9a0a2c8570a0a 0x14f4276415191ae 0x144c3e0415f8a76) (w 0x5a628987a682c3 0x48408d807911c1 0x5be3f687ca82d7 0x2b120b8c5c30239)) (q (w 0x5ce13680c301aa 0x2e3df800b0f39 0x5e60c284490381 0x3d4011800b0f91) (w 0x18c43e5400b8f96 0x32d40af400b8016 0x5bc00540238a7a 0x3407c8c088017)))) (q (q (q (w 0x5be0118d1a82bf 0x2a0c3c2e31d71 0xe02005c7cb17ce 0x267c00540e381c6) (w 0x6bc0e8418b8f96 0x24243e741ad8392 0x1f2c07a86990f9a 0x2c346818b0016)) (q (w 0x15fc3ab400b8f96 0x2f4a07ac53110e2 0xa04275418b8b62 0x16ba0d7c19f0562) (w 0x3cc2e141b993da 0x15c412c85c881e7 0x8a43e441bb83a2 0x1f0c3e287cf0402))) (q (q (w 0x20320e1c7cb0016 0x72e40b88150e26 0x1f220e9c59d09f5 0x1f2a0eac2010e26) (w 0x1eca0f3c1c30d0a 0x7b621980cb1932 0x50c0a486910f45 0x1f2c0e180e503da)) (q (w 0x79c3e640e583ce 0x8ac33084331932 0x1efc3e487cb01ca 0x8ac3da40e58f8a) (w 0x91c3d041c3903a 0x7b61f887b283cf 0x3643e583a30aa1 0x1e72072c0e50196)))))))) (q (q (q (q (q (q (w 0x130c31841f18456 0x7c60f887bc83e7 0x1e3c06180d50b8d 0xea0ffc2e304da) (w 0x7cc759403b82ae 0x39607281578f96 0x217a0f6c1ed1055 0x8ac40641f38d22)) (q (w 0x314c62f42038f4a 0x1f2a09cc52d0272 0x1f32105c0e5133e 0x1a3411e420d8d32) (w 0x85650d879c841f 0x85e3e087cb0196 0x1f2c34689d10385 0x2c06587c301ca))) (q (q (w 0x1f2c1d98377042e 0x86e00580cb0f86 0x85c10d800b00e1 0x1c607287cb0346) (w 0x1f2c47d8e891059 0x1fdc28282e500e2 0x85c00580cb0f86 0x1f143e5820b0d1a)) (q (w 0x35d2005c15701ca 0x14bc33840718316 0x2c9c4b440cb8ba6 0x13da072c4330b5a) (w 0x1cda0abc2331b2e 0x215a0c5c3850516 0x14ac3b7420b9d7a 0x86e2318cc8842f)))) (q (q (q (w 0x87e1b884271665 0x304c00889c50261 0x2892008c00b0866 0x54493413189f2) (w 0x20e2114c3b7002b 0xdec0da422b8b2e 0x42c1d481b4845f 0x55c67a8ec88217)) (q (w 0x18d44db84010c9a 0x86c24b41578016 0x116c1d58e5b092a 0x109c21682110382) (w 0x1fe466980df03b2 0x37e00582451c76 0x28dc69080ad0001 0x21ac2e68c251276))) (q (q (w 0xddc00581050822 0x70605f800a820b 0x202a10dc0bf0f85 0x20fa118c8010052) (w 0x1f3211ac8590052 0xa442242438d3e 0x67c439424790ca 0x6fc73289908493)) (q (w 0x382c5ea815d069a 0x92e03185ad0b7a 0x204212cc6ab0f79 0x214212dc81d0052) (w 0x8ba130c83d0052 0x1c0c39486c71836 0x2022117c5a10e0e 0x14c0da4277862a))))) (q (q (q (q (w 0x1ba437886bb0e52 0xa0e233861e8503 0x2b3c5af8e170e71 0xa2e0a482899dea) (w 0xa5617083a5184d 0x28600585a10141 0x9bc660840d10cd 0x59444886130c2a)) (q (w 0x24d40748c850306 0x16841bb826d1ba2 0x1442074c2ef0016 0x21ac47d87391b7a) (w 0x16841bb840f091a 0xec20b2c2e50016 0x9be21585091cbe 0x9b40748a790305))) (q (q (w 0x28645d640e986ee 0x2c0028989163a 0x60e384872b06ee 0x16b40c182f104dd) (w 0x24d20c1c3770016 0x8ac418416782ce 0xac64b887be855f 0xace420802910bd)) (q (w 0xad641389711069 0x1b3a15bc0130b05 0x168c2ec818503d2 0x19dc3098e5683d3) (w 0xae61868e07088e 0xb1641080291059 0x1f8216ac0131075 0xe5c2ae42db8a12)))) (q (q (q (w 0xb443e442dd8a56 0xb8e2288c7a85c3 0xbbe40686971059 0xbce3e28eb50f79) (w 0x37b217dc0130f9d 0x15ea180c53317be 0x1fdc26a430788ba 0x263c1c381b2862f)) (q (w 0x2d0452941b3896a 0xe7218cc9c914de 0x6bc47280f70ed6 0x2a420c87c51082) (w 0x2a64ac856b0a8a 0x4240068bf5011d 0xd7c2db846903c2 0x15a426881910972))) (q (q (w 0x1aac16387bc811f 0x17c29d802281ef 0x36441c405f86be 0x23e4ac808f0d3e) (w 0x21c2c985cb118d 0xa544a4802f02fe 0x1a8c40b8087861a 0x23c159880710ba)) (q (w 0x23e00580290ad2 0x256406782c70f75 0x25640838172819f 0x5c2017c30d005e) (w 0x12e40cf80fb1966 0x33c3e4417192b2 0x205c07b87fa819f 0x2a404780cf1d6a)))))) (q (q (q (q (q (w 0xa43e387cf0f86 0x902047c00b0f86 0x2f4c2e481e30006 0x2fd449a815d002e) (w 0x2564262865105ca 0x5c43dd400384da 0x15a40058029010e 0x2a60a587c0810f)) (q (w 0x17dc3e180870f79 0x17c0548e2b011e 0x7043e389590f86 0x6ba02fc7c50f86) (w 0x1ef2043c95911ca 0x1eec047c95905be 0x256418d87ce8153 0x21e1af8086819f))) (q (q (w 0x21c3dd82c70f99 0x21e005805f0036 0x106469a8b17039d 0x67c2b5854513c6) (w 0x9643e240f78ad2 0x1f22043c0870297 0xfc4005808701d6 0x3da043c95900be)) (q (w 0x2d543dd8045808a 0x12241f887c5010e 0xa075c95900be 0x1f1404380eb16aa) (w 0x17c005801b0f9a 0x1a4c355881c8007 0x5c608d895881ef 0x25620b9c1a11a31)))) (q (q (q (w 0x5fc2c7419f9146 0x5c406e817312c6 0xfc42628569103a 0x3ac0cf809b12b2) (w 0x21c00180f7008a 0x25643e2848907e2 0x1f1404887c100be 0xe3e3800b00be)) (q (w 0x42400680b509e1 0x1f0c25984691636 0x17e4ac835f0ad2 0x12243dd80cf0089) (w 0x9243dd404580be 0x17c2bc8003008a 0x1f32022c95907e2 0xc022805f8796))) (q (q (w 0x21e005801b0af2 0x2672067c00b0436 0x61c00140eb8966 0x1ef406780450af2) (w 0x15e44748002808b 0x1f0a067c0cf0c6a 0x1a840224087810e 0x182022c0cf0f9a)) (q (w 0x1863df848109ea 0x21c259846900fe 0x25642bc8003008a 0x116759895907e2) (w 0x24d419e81e502cd 0x348c1e986ed1abe 0x9b45c385530856 0x153a043c5270a56))))) (q (q (q (q (w 0x1941d88c6907ca 0xddc4ac8107010e 0x10cc2158c9e810f 0xb242318065072e) (w 0x2e1c04388671afa 0x3254105881b1056 0x1144ac81070796 0x2c00d826d08ee)) (q (w 0x26f414d8510810f 0x16840748dd118c2 0x5c172826d170e 0x1ef43df800b175e) (w 0x2c00d87cd0006 0x6c02f4017810e 0x26c3e2405f8016 0x1f0c14c801700be))) (q (q (w 0x5c200bc95907e2 0x17e4ac812101e6 0xd344df804f0769 0x1f1a027c75d0186) (w 0xafc0274087808a 0xce45f8878703b2 0xec02f813d0c1a 0x131417283770f76)) (q (w 0xd6a027c7bf12b2 0x1f1402783a70d26 0x1143de8087007a 0x6c3e680170016) (w 0xf64ac83f10016 0xf200bc0170f75 0x312c668404f9576 0x28dc29286190b96)))) (q (q (w 0x1efc1bb887d14fe 0x26e043832101ba 0x9fc3e8836b0049 0xc842e1800d0136) (w 0x964ac80a502c6 0x269411485b3040d 0xddc09884330162 0x9442c882d10be)) (w 0x1f1423b8045009e 0x256401e801705be 0x4b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11419241682131789795780449785863671153231011323922),(1,56081535901736),(2,66527433515093),(4,2040039),(5,983093),(8,309519165813108838630274015273),(9,17114497145),(10,3320792278522472734729),(11,7896165830332332285992),(13,139102516093015),(14,12953264180),(15,544757997271497801815258947657),(17,1013432526336352469),(18,4340963078089133165966986209304616),(19,1148544363044741160),(20,17114521721),(21,20937876534428526660670805463234060313),(22,140203840405625),(23,572004436038574133),(26,16174981321),(27,96766151139368),(29,1013428673683005480),(30,64685390527118464642359336),(31,53332421566529),(32,8389402689),(34,15502581800),(35,8486398590298805567528),(36,544992185599828009),(38,9408924972108479905833),(40,1017933926738911284),(42,3837386678228132069383),(44,122105345167751378073215025),(46,4169432557562009690129),(47,972878135563821096),(48,72543519129699775782068256),(50,2109625640724954896890133483814928),(51,3914970567321262461349009656774719),(52,314473646348316744244521140240),(53,4612194978517433679918),(54,130300651741281),(55,84121834545192),(56,1040421682399911996),(57,1823997984950714393),(58,72542264354723865393807385),(59,563012082338471968),(60,84121834528808),(62,1040455773166034984),(63,7933059302534886522913),(64,8485894127209840713753),(65,62128917159961),(66,110511187370024),(67,6845538344),(68,3837170494450902007814),(69,1207024624592855044),(70,1744467981481716876943775601147908),(71,8301994200499537485864),(72,123703179010133),(73,31434100686038189755015191),(74,1013428127148482695),(75,824226905892225049),(76,3800421132488487018521),(78,12281454625),(79,562980193548214313),(80,314474552710770679473701822508),(81,68727664771117),(82,9408708772935536533544),(83,9408924972109753909288),(84,8301994135077924544552),(85,118211795853465),(87,391858251249393671),(88,4169432591650964299855),(90,8523382169133892935827),(91,855784544783089796),(92,968391028141908102),(93,1139528917520162868),(95,14429438073),(96,15503040581),(98,1148550409552986176),(99,37783064370525570110726185),(101,572024230469443663),(104,1787976883573620761),(105,3691298835),(111,11510719344380680404336499014516404155129478324248),(112,47833453633555),(113,807162900397206027469699883031),(114,4361238036175784445256606333272089),(116,37782732284089649324269613),(117,999917329071677590),(118,33854018585804027250221100),(120,3173083187703512612868),(122,314474552268048816757071593516),(126,1121506265894813760),(127,968374537145212980),(128,16711950551),(130,2576175538829575279709226740916265),(132,8523368657784918974599),(133,257517825407317521004155297796),(134,7969961822624330858628),(136,11007057972),(137,136354542051413),(138,569517405213601089508321861672),(139,53332153114692),(140,534838459649020275948580544521),(143,9298167925025503092800),(146,76775940166527386445865045),(147,9298167936027263213632),(148,8486403099393105141824),(149,69827377766487),(150,1819489987813892140),(151,37783101318061311977275438),(152,4612194978517702336585),(154,7969961830870668206214),(155,15100510272),(156,38387195238940656766492694),(162,9298194957618987671645),(165,16174022720),(166,4686035998007196393489),(168,9298113859840010592280),(169,2576175541549215593437579004493896),(171,172884213875440681787548629079085302587433),(175,65289927305011402011459716),(176,14228103261),(177,1148524020133732499),(178,314474552710770679474372911148),(180,954846692275626008),(181,972895727750684712),(182,139103388934184),(183,8302016736099860668569),(184,118757994446901),(186,738659064540209212),(187,11611185204),(188,4685941425711475925000),(189,11074052148),(190,468400752277372933),(193,170159794741738596394481436945490020499497),(197,257522358952959581757058351122),(199,314474553042879639991171342361),(200,132506655056079),(201,14295834677),(202,8522967767039607234585),(203,7896161332229927927872),(204,96218475716648),(205,127005338427432),(206,100616522227752),(209,16712081504),(210,14295441480),(211,1842040971433844782),(212,819750800901324841),(213,76170813110873679494283305),(214,8486322025807276703784),(216,11602018593863498179444122817215472223836354977816),(217,9372026980363715403977),(218,97926828689894800309157892),(219,972878135564640401),(220,119989097609474187471429636),(221,623994323687855698054220939304),(225,1144051203006005272),(226,106115154231348),(227,792724804889280552),(228,96768164659240),(229,594280739471172763566899650624),(230,91270472073256),(232,96768030212136),(233,38387564200843729929953305),(234,9187559482443424260169),(239,69827377504311),(243,959366781020323864),(244,38387970110286942469218345),(245,2292184663456304618860934349520912),(246,1135024212407812120),(247,572025875844210733),(248,16710631448),(249,1121528261563629680),(250,90167268843572),(251,16711950462),(252,4868332968815122207110636991185031),(255,4612077867332788461609),(256,2039910),(257,1121506263210393624),(258,124256760733748),(259,68726725287989),(261,1035945570361876582),(262,16712081532),(263,1121528812661620808),(265,33551454891329966674599942),(266,16711852056),(267,11510574386814631040220793107667329253878427492370),(268,738659064540209217),(269,8456708182),(271,36574175399359794083340313),(272,224851335888900),(273,1135024214354395208),(274,8523364146484884848772),(275,90168947146804),(277,1013426472713093184),(279,20106662732432020335905103843214639108),(280,819724409534857270),(282,1035897191648772182),(285,139104395755684),(286,1144046810798473288),(289,16175079548),(291,1134976383652405334),(293,76473450461666862579392537),(294,17531453724441157293981700),(295,71939609671691588635885593),(296,106114751782952),(297,1085463728470687784),(298,33854018585813373099032620),(299,21103969164386584899639153138088656940),(300,16175079488),(301,864760405808562240),(302,132503634845736),(303,136903559790678),(304,1008875593884500054),(305,106114751537192),(306,132504104607784),(307,132503030603816),(308,105565398417460),(311,37782769222615993248432188),(312,549493036447866899),(315,963870384137904182),(316,12282388532),(317,12550823988),(318,12013690932),(320,725464298191924627090016714756),(321,990388907281792193805437779986),(322,1117019159009239113),(323,139646366220380),(324,1824027674583572512),(325,1824027674583572545),(326,38388006891179600975142974),(327,103366039732276),(328,10268180532),(329,11946721332),(331,12617809972),(334,279803768539697356875224891396),(338,139102583955577),(341,1040449724912705576),(343,954831297166606400),(344,123709488275528),(345,1080933187922559062),(346,8855450583501760004168),(347,1139528367697019001),(348,21103725755664602350473020748891275308),(349,33539064520726),(350,9408970011955728621740),(352,4021773053624058290182),(353,8855337975369738035254),(354,900789202827526216),(357,1017930623573082164),(358,118211795779737),(359,864791744037937204),(360,16174981192),(362,116556689252436),(365,1837537373954220110),(366,3837386691425358962720),(368,14295105608),(369,68725651185709),(374,131954818097257),(375,1013419875777445952),(377,7516979264),(378,106115557187636),(379,8855473066865884733464),(380,3800421132488084480022),(381,14228111481),(382,1080990917114363944),(383,123155503390753),(384,572025879736803407),(387,38388006931717495716503637),(391,572025879065534511),(394,1139528365683712054),(395,684615321202122776),(396,35893516918728439869186769591046938665),(404,83568722632727),(405,563003285842657312),(409,106113677393944),(411,4169459613796336648237),(415,14905478154053365456928),(416,53332421566486),(417,12952436760),(418,136897654210624),(424,118211795427461),(426,38388006963242141405921340),(429,9371981927318366920809),(430,68010121106633659432599604),(431,127007888285736),(433,14905261975772955222054),(452,68727664713793),(453,508963389318750249),(455,1135039062995271720),(461,8892371079507343696007),(464,14363033724),(467,1080990367828877417),(470,12550701108),(476,132506653720616),(477,72846562344937013403631668),(478,9408911450314413629510),(479,118761685950597),(480,563012080190693401),(482,65289669010055928600780935),(484,34155733477834273908514848),(485,4612122915423690072104),(486,8486511197329034125408),(488,504453191883726920),(489,224306412503116),(490,76775645023134608787054745),(491,2576175530365655480172649411510297),(495,119989651124386389173518340),(496,1135039063399112893),(500,77077913330979720786182196),(502,508960090381541455),(503,391843407506776071),(504,14295834777),(506,9335137995815655211208),(508,76775054691295452928295118),(525,9187455935386055524416),(536,3800452665382795665449),(538,4685981958661636489263),(539,508963937396793361),(540,62128917282833),(541,38387859348748909282779161),(544,123709354025161),(546,123709689569425),(549,534855082268683806469490794558),(551,6862981519123384008744),(556,4685909891720541642807),(557,4464440855001540378631),(565,16980295801),(568,572025876515356719),(569,562985691509088288),(570,38388006967750141697253431),(574,55313042265361691200700503),(575,9187469457737461080260),(578,117112082825309),(579,16175079544),(582,4686036001855420047430),(584,124257967702056),(588,864775246732394560),(589,2398351479399168286743),(590,12617965620),(605,572017630178107414),(607,15101075582),(612,38387859348748908074704921),(615,35893516918730857462395918892006711334),(616,1085494518957334568),(617,1139528367697559616),(619,436896997912944672),(625,8486322019207656554536),(626,1040449724912705683),(627,572025878663061551),(629,824250001341349928),(631,76775054659769705311027350),(639,7896161326732369788982),(645,1139543207076954136),(653,12281348136),(654,9298113876332685008950),(655,27179294726),(657,4685909891720541708343),(666,3542202753600629358668),(676,572019281593229374),(677,8486403077402872586264),(683,727940178971566247381821734952),(685,47834259382294),(688,824227458869370921),(691,562985691710447648),(704,138552692973661),(710,252568181091784311385539313736),(714,8523368657784314855557),(716,9335137999664616996916),(731,132506654711848),(737,84122438541352),(751,34155475169369098644021280),(753,7896161326732369723446),(757,684600474036781089),(762,314470925970241356379577516064),(790,11073388584),(799,139104394936384),(800,16979533911),(806,37783433377475084505653256),(807,103366375276596),(812,311992325771687482215172071449),(814,16711753881),(816,12885696545),(821,122106193763040056035655730),(828,12282265652),(831,563012082338439233),(857,139100905914420),(862,216055242866692),(863,4685909891720541552693),(864,218254266122244),(866,213858904293420),(867,222652312633348),(868,1017903684128817244),(872,3350797),(876,11602018593863498179444122817326170702677121769496),(877,4685981960860726730799),(878,3350807),(879,4685981958661636341798),(881,3350811),(882,11946467380),(887,33249297426088228964261943),(892,567522276753776686),(893,4169428079254102941764),(895,216057927548972),(897,217707194990636),(899,222105241501740),(904,216060075294796),(915,3252549),(920,3252551),(924,222657145061452),(925,26643054691),(926,217709342736460),(927,17593863946245),(928,26374619235),(929,563017030140862524),(931,562985690569449504),(934,4612122903328390979609),(939,2361467000100808409132),(941,3285359),(944,124807187562548),(947,106115153920052),(951,171520924371698959144977193805692927156242),(952,1085494518890553545),(957,1148518522240204950),(959,15235055668),(960,824242854582960260),(964,1139542110049198132),(966,140203907670151),(975,9865429032),(988,106114818875444),(1002,968380035038740532),(1003,2535603291679103700820683603165228),(1005,14295277620),(1007,12282011700),(1010,292764215503224854),(1011,19647332212725034982252566),(1012,999917878962077875),(1014,16711868569),(1018,4612240023311276949550),(1019,8322211925),(1020,4612194960923569856553),(1077,572013783632502857),(1078,139650258878516),(1079,8265010607926125445172),(1080,69827377741886),(1086,463922444504735766),(1087,68725986951193),(1089,572024230469492798),(1094,212949263467218826628199448582),(1095,972894631594893445),(1098,977347095474798616),(1099,103366643712052),(1100,69521167687169556727668870),(1101,106113677860960),(1103,12617670708),(1104,977365238222078024),(1107,3320778767723322187780),(1109,4058752127207096115207),(1112,1148524020133584948),(1118,3320765255823988736044),(1121,968384434159108228),(1122,120960709206169),(1123,69826370822199),(1127,106115691372596),(1133,68725651185700),(1134,16711950537),(1136,118207768879236),(1138,100615582834820),(1140,68727664812085),(1141,119861063303365),(1143,508942496181854240),(1144,132506319167540),(1145,1135039063399170237),(1146,572010484829167648),(1149,69827377725500),(1150,1135039062661013700),(1152,571992890495336480),(1153,7969952820925855989812),(1154,571992890495352870),(1161,16711852233),(1162,14161313844),(1163,38387859321719613729087513),(1164,33854018585810625662386222),(1165,4685909891719199383577),(1166,572008834085085222),(1170,103365100068916),(1171,3320792278522472734724),(1172,1135039062660972740),(1173,132506654711860),(1174,38388006891177951707627582),(1175,4686036001855554265096),(1176,33854018585804027250196524),(1179,572025873830690824),(1181,4686036006805437251688),(1187,69827377856604),(1190,13154680884),(1191,508960090381426720),(1196,1245237),(1198,4169401049959085973529),(1201,30240126844950),(1202,594266229667752448791673356313),(1204,508960090515644448),(1208,123709488275657),(1209,1017903684128571477),(1211,8522967780235223162905),(1212,222656809082886),(1217,16711950489),(1219,68727664648261),(1220,4132561606655657492524),(1221,4132561614353581309996),(1222,544757996422807953489852440646),(1225,9150598488138068787264),(1231,16712081472),(1232,11006279731),(1233,68725986893841),(1237,106115557081140),(1238,9371594577066536345673),(1239,68725651431484),(1242,463918595274121235),(1245,1139528367697231896),(1255,53332622934041),(1257,222105711386670),(1263,328793011515498503),(1264,563012082338439193),(1265,9372026980363782176934),(1266,16980582526),(1273,117112149426308),(1280,16711868629),(1281,391851654649405462),(1282,391851654179504153),(1286,123709756711113),(1293,16711852185),(1300,76471974546469242857127960),(1304,138551351550127),(1308,572024230469492830),(1314,118209782145156),(1322,972869339471618183),(1326,69827377872990),(1330,140203907670214),(1331,1148524020133937318),(1332,1013431976379195542),(1334,1035937873579024425),(1336,1035945576267300947),(1338,572025879736934494),(1340,67625804152854),(1343,463918595878494230),(1344,4058752127208035786790),(1347,4686036006805034360880),(1358,8855337958878606925848),(1359,563001085946994734),(1361,69827377872958),(1364,1135033556780195901),(1369,4169432588350818648072),(1374,69825498669118),(1375,1837530776884428881),(1377,508942496047636512),(1380,572025876515315760),(1381,34088551653395),(1383,69825498669088),(1386,563003284903239712),(1387,309514329667076999896604573728),(1390,69822679752751),(1394,328785314934104086),(1399,68725651234869),(1400,8389361723),(1405,436896997912944662),(1406,1013416029232005144),(1409,3837386676580274069545),(1414,468430992672219143),(1423,3800358072196287201305),(1425,328784215422476295),(1426,4503227309700006360497964783501337),(1429,130857387614409),(1434,572024229395554336),(1435,572025876515348512),(1436,247720521641435143),(1447,59927746158624),(1450,16175079550),(1451,1139540462862303419),(1453,4503229787092090940668270696914985),(1457,77078245336349749439611014),(1466,8892303531561723240583),(1467,118761551593619),(1468,3837386668332997222436),(1469,8523395679932774531204),(1471,8523332621290379026567),(1472,1139537157682937943),(1473,4132561604457372418052),(1478,68727060791341),(1480,5172633476378964512527236532404272),(1481,69827377766453),(1482,5172564151737207253092909745405990),(1489,4685909879624235933721),(1502,572019281996005438),(1504,980486292923918516938743005188),(1507,1013430327178879126),(1508,55313042188794999574552649),(1509,453124442385452955703035224137),(1511,53332622835737),(1513,15839584420),(1514,15839584452),(1520,69827377619015),(1521,572025876515315744),(1523,16711868617),(1525,563003285842878496),(1527,137454457340082),(1529,138553499295951),(1530,123709555384525),(1531,123709756711065),(1538,127007888842916),(1539,129756667912356),(1540,972895731106570390),(1543,572025878461554743),(1545,4612194969170645196841),(1548,139104396001444),(1550,4686035998007800373303),(1552,35738289143833),(1554,572025879736934462),(1555,571992890830938160),(1556,571992890495352854),(1559,999919528296767623),(1561,9408924972110023606472),(1570,68726725124156),(1572,4685981958108659130390),(1575,4685968447310448222249),(1576,4685981958661636407358),(1582,8486403093895547002934),(1587,38386715538020300621275180),(1588,436899746289295377),(1589,563017030140936269),(1590,37783433377475084505653318),(1594,123709689569481),(1595,1080990362527146057),(1605,571992889958408224),(1608,14430150857),(1611,572025879535558743),(1617,563017027993190445),(1620,120960574963913),(1628,139103322169557),(1635,572010483352526873),(1636,4649011904371877331020),(1637,8523849761),(1638,47832447107091),(1651,508963937866604583),(1656,8522967767039405907993),(1662,7896165820435117293640),(1668,1819489987276906528),(1669,3837359664329499680836),(1670,68725987065921),(1677,999917329071923353),(1679,4686022496006420889679),(1680,468430990793498671),(1681,1783478785128718412),(1686,29319956398883713002291204),(1687,16979329088),(1692,130857387704455),(1698,37783101318059662709833774),(1699,4464575966839121977352),(1701,116556353568855),(1704,69827377856565),(1707,8522967772538641825847),(1708,391851654649405465),(1709,38387232159450402621153321),(1713,436884902143983641),(1714,38387232159441056772317225),(1717,68726725238869),(1722,69827377856572),(1724,4686036006804967137335),(1730,17531453733450004876681220),(1733,2576143337577404545406726624821264),(1734,572024229798355023),(1738,3837283095438514528281),(1741,508942496182009897),(1744,68726725271643),(1745,4686022496006420889647),(1752,508967238012370989),(1753,68725987065881),(1755,391843405828792327),(1758,1819524072808636460),(1759,3837386676579804192790),(1771,38387195238940656766623769),(1772,15503646772),(1774,12483657775),(1775,468412297619251205),(1776,4362584112),(1785,28715419661567706930397188),(1786,4612194978517299568672),(1789,14942425702990713929806),(1790,68725986951233),(1791,68726725025851),(1795,572024230267854903),(1797,139104396042404),(1800,88255421988844984502124548),(1809,4685936918815998386249),(1811,140203907670182),(1812,3837314620635906121735),(1816,55313042229327946379411543),(1821,57177826205701),(1823,123705863905296),(1825,16712081534),(1830,2576175538829759720132764454305838),(1832,1639378441399410732),(1834,16711688288),(1836,69823350923296),(1838,139101174472756),(1840,117106310848599),(1845,21103786568223535939442643953273323524),(1848,2576175541549842782730036271595564),(1850,14362312789),(1853,4169450606598088564777),(1854,807160482324201356930176049158),(1856,16980123760),(1857,14905541230836763295776),(1861,16711753752),(1864,391835709717291015),(1876,123709286195287),(1877,9371959417022582866041),(1878,1080990367828746281),(1879,314470926228392185669124931588),(1880,123709421158521),(1881,1736757),(1882,15101075568),(1884,572010483352567863),(1890,1040455768535539844),(1895,436884902144081945),(1904,69825095983126),(1907,3800421130838347161625),(1908,3800421132487614603289),(1911,8486511133005321936967),(1912,1035911484024823841),(1914,53331481927712),(1919,4685981958111276752969),(1921,35737148137504),(1926,720660063086321799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613720 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58c2e180370019 0xe9c1ad8265014a 0x1140058017004a 0x6c3e68959007a) (w 0x1f0c4ac83f10016 0x282012cb93002f 0x1fec406803781d2 0x13e00181df007b)) (q (w 0x35d40b28ccb169d 0xf4172804f0ffa 0x1f3400b80250006 0x1c42012c00b0036) (w 0x12342ab86f510d6 0x1ff452e83770bae 0x14b41e5880518ba 0x1efa01ec0450016))) (q (q (w 0xc3e280a9006e 0x941968017007a 0xfc4005801b0f9a 0x2f2c3df402592b2) (w 0x8fc0b240378016 0x23c19e87bf0f0e 0x17c178813d0076 0xdc3e28959098a)) (q (w 0xfc40128017010e 0x2c00d87cd12b2 0x960a38288802f 0x20ea00bc0170f85) (w 0x19043e64037824a 0x28440f403b8016 0x1f142f1809103de 0xdc01d803d0006)))) (q (q (q (w 0x11400b80270c5e 0x9c3e740038016 0x9e0058045002e 0x3aa43e240379726) (w 0x2c00b80370077 0x11ec1608946806f 0x20cc5388145015e 0xe8c00b8045100a)) (q (w 0xe32880270006 0xf2c3ff830709fd 0x5c005852d0006 0x5c005803b004e) (w 0x20ca001c0170742 0xc1c0cb403d8d7e 0x13e296800b101e 0x13c17287430f81))) (q (q (w 0xa6400b8045007a 0xec01386350006 0x2f2201dc0170016 0xec1d0403d8b42) (w 0x11f4740403b802e 0x82c3fb82af0a5a 0xec19680370f9a 0x11400b8003004e)) (q (w 0x2fc001c7c30016 0xfc441640178016 0xde0ef87ba804f 0x122400b802f0f79) (w 0xba00bc7bb0006 0x64c759402f8912 0x1fc35080608077 0x3acc25984690f9a))))) (q (q (q (q (w 0x256400b80030076 0x2c00180bf1726 0x17e25c87c4809f 0x256444d816b0005) (w 0x13c001895900be 0x21408e4017802e 0x256400b80fb097a 0x674275404f8006)) (q (w 0x12cc0b88899022a 0x5c07d80451d66 0xe027800312b2 0x256400bc4b31d65) (w 0x1ef401787ba808b 0xbe00584890436 0x11a4005802907f1 0x346c07d84691812))) (q (q (w 0x114759802f12b2 0xde01b87cc805f 0x1f0407d8bc702dd 0xbc25c803701b2) (w 0x32e4759403792b2 0x122410d802f006e 0x892017c7bd0016 0xc64001403780f6)) (q (w 0x107459540458b9a 0x1c07c8b7b09de 0x32003c38d097a 0x1c01b84e50b2a) (w 0x1a840174007897a 0x1aac3e240378f9a 0x86c01b802f1726 0x1f2201bc00b0912)))) (q (q (q (w 0x5c01b87c7008a 0x2c244821b12b2 0xfe407540178f76 0xde25984691812) (w 0xda022c0b912b1 0x1144ac800b0052 0x12cc00b84690212 0x8a01bc54d12b2)) (q (w 0x3ac3e28023978e 0x4d401b89590966 0x12cc00b84690212 0xfe200bceb312b2) (w 0x12cc2348d1b1812 0x25642a68eb301f6 0x1f1400b800b0052 0x56425c811a806f))) (q (q (w 0x5c07d802f006e 0xec3df401792b2 0x2c00180170b5a 0xbe73087c2802f) (w 0x204201bc0170016 0x2c10d801703be 0x1ef40ff80028077 0xee3dd80370076)) (q (w 0x2562022c0170f85 0x123c2aa404f834a 0x258c2dc83e304de 0x2bbc110824d0ed2) (w 0xbc410380c301aa 0xfbc04f804f0a1a 0x17e022800304da 0xc02f80110349)))))) (q (q (q (q (q (w 0xbc4035401192b2 0x4475a87c480bf 0x2f02030c0370076 0x16cc622406b8d82) (w 0x1cac0da837100d6 0x30c06a81190442 0x11dc0d282f10112 0x9b402283ef02b2)) (q (w 0x1f14262800300c2 0xdc4ac803b0022 0x5c1d040118f76 0x446a58044802f) (w 0x5540db40118016 0x41c02081ec8077 0x2c022801b12b2 0x6c111895880c3))) (q (q (w 0x126203dc00b008a 0x1ec5c980270d2a 0x11400289590f92 0x4ea03dc0610016) (w 0x1b442a981230116 0xc845c8858d0dc6 0x18dc119838b07a6 0x16cc01386330c26)) (q (w 0x10e44d780d50186 0x17c24c83ed15de 0x14341038b9311d2 0x18403d803705e2) (w 0x1f1400180050022 0x186005804512b2 0x30c11083591c51 0xf4c39e872701aa)))) (q (q (q (w 0xfc0a48ef509ae 0x1143e28003000a 0x162201fc0610016 0x1ee1bb8183030a) (w 0xb8c0308bd3102a 0x184c10385b115de 0x143446d815d11d2 0x6c40d80030f8a)) (q (w 0x1fe01f800b008a 0x339c119845b00d5 0x10cc02f83ed0b66 0x354061807f00bf) (w 0x206c178850d040e 0x1143e2801b0006 0xfe01f80610016 0x1ae001807b0089))) (q (q (w 0xfc34a8bd310b1 0x57410385b11726 0x23a4309806b11b6 0xdc28682e315de) (w 0x2da03dc7c500c2 0x15d41b588e51e1a 0x217c2b481550642 0x1ac03d88530f2e)) (q (w 0x268c5c98011007e 0x16c457782e300c2 0x5744748613040e 0x25643e2850d11b6) (w 0x354061805f006e 0xdc178850d040e 0x11400187c500c2 0x2cdc4c4403f8016))))) (q (q (q (q (w 0x11c428a81331e06 0xbc40018d5111f6 0x2a1c184812e80bf 0xbc46a888fb08e2) (w 0x18600182450ff2 0x1a4c01b805f0f9d 0x96401f405f807e 0x37a02fc7c900be)) (q (w 0xa644ac810715de 0xc01f854d0022 0xdc030804f008a 0x17c561813300be) (w 0x186001803705e2 0x131440e803b0f35 0x75c13880008077 0x140439e81570e76))) (q (q (w 0x23ec18081050b66 0x4414c86351aa2 0xbc402f804f000a 0x2c0228003006e) (w 0x1a5c3de400180c2 0xc21b80010076 0x17c4ac8061009e 0x143e0803f0022)) (q (w 0x692000c00b008a 0x2c4ac80058b5a 0x5c008c0010006 0xde00887c0802f) (w 0xb8c06d8b83050d 0x11401b8505022e 0xc00085a90b5a 0x5c00580110026)))) (q (q (q (w 0x1f1475480448003 0x600580110002 0xe1868189099d 0x11a4259879f02bd) (w 0x432005c00106a2 0x21b2008c1090726 0x2ec3e6401781f6 0x5f435e40378002)) (q (w 0x3bc36c86d70472 0xaa41bd82730166 0x6246b285d9120a 0xc342d68c4f0bae) (w 0xde01b802e8077 0xde01b8a1b0f95 0x78401fc00100a1 0x134424888eb008b))) (q (q (w 0x42b4892b0322 0x26d41a0876e809f 0xddc6ac830b0dde 0x1460738afb0b42) (w 0x1e341af89f3014d 0x126c3f3405f8002 0xce4173890115ba 0x3aba030c30d0282)) (q (w 0x174c15d80331cd6 0x3b846ac8acb0552 0x39c18684bb184e 0xce2d482451c76) (w 0xddc08780190215 0x89a00cc0630132 0x1f6c0e481d10072 0x3b1201cc62d04ca))))))) (q (q (q (q (q (q (w 0xfdc47981bb113e 0x15a45e9835f0922 0x712035c0010c5a 0x16419d407b81fe) (w 0xc3417f828b1d72 0x1eac2a587ad0a16 0xa43da869f009e 0x6c3d48c910f4a)) (q (w 0x12ec06e844a80b3 0x177a03fc5cd061a 0x152455e82ff1dea 0x1e8c18687af0f56) (w 0x6c3d480290f6a 0x21e00d87a91972 0x36c4383802503d5 0x10cc2e68435118e))) (q (q (w 0x22672e8296804b 0x1e943168059010e 0x1f3400d87a91922 0x1e8202cc001006e) (w 0x401b80590a36 0x249432f8bee80b3 0x32443df408784fa 0x23e000828e8117)) (q (w 0x1ef418682ff0671 0x23c72e82d30d3e 0x43168c190c52 0x21a04cc01b0436) (w 0x1f416540878002 0x31dc2b48bd3010e 0x1f600084690c5a 0x1f3400d80610435)))) (q (q (q (w 0x249c0c5408780b2 0x25a406480bd0a5e 0x50c0418025159e 0x6c23b88170866) (w 0x403e862d0112 0x1f3401b80991a5e 0x9604380590116 0x21c012808904b5)) (q (w 0x431687cd0036 0x166000851a804b 0x8dc14589d31d05 0x10cc2f5855d0bea) (w 0x136c29a407d900e 0x32e44014087885a 0x1f600d823100fa 0xa9401280590f75))) (q (q (w 0xdc3ce40258f9a 0x26648b87ce8113 0x25e00080970111 0x3c0c4e98dbd1d9d) (w 0x2240a78c8b0516 0x1a843de80250116 0x25c12d409b8f9a 0x264350809b1016)) (q (w 0x22401487cd0036 0x39204bc0250116 0x23470840998286 0xa2457286f1015a) (w 0x6c48b81430192 0x23600085ad00c6 0x253c01884071be5 0x32477a8ae512d2))))) (q (q (q (q (w 0x234159895d0286 0x2243e6801b012e 0x18fa018c0250116 0x3964117408d80c2) (w 0x43c05680c91e06 0x21440318477013a 0x1a7c12588490052 0x7a404688030c7e)) (q (w 0x1a7c12588511092 0x9404580890062 0x34ba046c7cd0052 0xc404487cd00c2) (w 0x8bc16b8ac2812f 0x324424884b015a 0x376465c810f1916 0x11dc03e809d1e06))) (q (q (w 0x1f600085ad00c6 0x1f603e8cb91025 0x1f4351800110dd 0x2240188037012e) (w 0x2343e680250116 0x9465c8260804b 0xbc3e6801b0062 0x6c50087ca8037)) (q (w 0x6e00d87ca804b 0xedc0bf804b0399 0x1a74406402f940a 0xc641187fd1236) (w 0x14b477f837712c9 0xdc4b48852806f 0x200a01bc52d0286 0xdc425884903a6)))) (q (q (q (w 0x1a6448980590062 0x943e180890012 0xc63e6801b0d36 0x1f6411891b0ff9) (w 0xd844818423179d 0x22e00087fd098e 0x244c7568e31104d 0x375c29680090116)) (q (w 0x22c48988248117 0x244c411408b8012 0x1f12045c69b0116 0xc434c808b03aa) (w 0x1a6c01287c30112 0xba012c7cd0036 0x2792017c59d0866 0x6e00d87cd004a))) (q (q (w 0xf6c00684e9185d 0x2314012c3510222 0x92018c00b0966 0x2c25988c50156) (w 0x2e000862d0f3a 0x2ac000862d0061 0x2e00587c2804b 0xc600088f10605)) (q (w 0xc460e80710395 0xa5c14982d304f6 0x6c32883f10efe 0x1e8a038c0010c5a) (w 0x2c00d8071183a 0x71c021811c8017 0xdac0fd800d00de 0x444241827b0606)))))) (q (q (q (q (q (w 0x131414b89150526 0x4316801b0ca2 0x2c3e2879d0087 0x1c600083428017) (w 0xd8450684c106b9 0x1c400540898002 0x14945ad8aa88017 0xc34328887111f6)) (q (w 0x2d400888ea8117 0x12cc2348109001a 0x1f2a008c351059a 0x231427a80110116) (w 0x2c3e1801b0966 0x4ac00d40118f7a 0x9ac0ae828e8117 0x24c40c08905037a))) (q (q (w 0x328c16982d901da 0x18d45518d5b06aa 0x17dc0028001061a 0x2fd45fb83db07fe) (w 0x1944357801b098a 0x6c04587c50cd2 0x2c00887bd0f96 0x7c48c40058f3a)) (q (w 0x1603880048017 0x19445e983e10ae5 0x46000862d0036 0x1f2200fc0010071) (w 0x1944149827b0062 0x74316877f052e 0x249a01cc0010036 0x19413783b700ae)))) (q (q (q (w 0x10cc1bb80b10df6 0x69401c81310f8e 0x1f0c1f88477074e 0x9402187c505a6) (w 0xa4c13d80310022 0xa5c00d8651003a 0x1f2c000862d0efe 0x196c18587f48073)) (q (w 0x1c440d3826e80af 0xc2c2ee876d0eee 0x2a0429585271606 0x16b40c4843106ee) (w 0x194c0d382da80cb 0x82430885b10caa 0x2d8c0d48633057a 0x1342f083ff0826))) (q (q (w 0x30cc5328e270f1a 0x1f1c3e780011256 0x12241f8829900ca 0x1962fb801b0436) (w 0x1db438886f904dd 0x149c5818d210bba 0x10c41bb8a810a56 0xa3a038c5ad0312)) (q (w 0x194c16984850ada 0xaf430885b10caa 0x2d8c1de83e90c66 0x17841b784170826) (w 0x30cc532878d009a 0x207403888151256 0x7414c85f700ca 0x6c10d848907e2))))) (q (q (q (q (w 0x4b40dc404d8002 0x2acc39e873900b6 0x13d44c640659a16 0x249c29583ed06e2) (w 0x39ec2d980651bbe 0x91421981311826 0x16b402684770f92 0x1401c821b034a)) (q (w 0x4148404d8036 0x2072026c04d00cb 0x15c32b40718d26 0x158c27a82eb1b36) (w 0x10dc71f8787088a 0xffc3e785410f92 0x2fdc2628bf507b6 0x6945aa801b0b5a))) (q (q (w 0x1401c804d0f8a 0x1f2c000801d0f7a 0x159c03440058f3a 0x358c0a78ca3029a) (w 0x209a01cc635061a 0xb44026c8411922 0x24ec0658e4c80af 0x24ea034c6351046)) (q (w 0xc4c0348c070b62 0x30942e68a750622 0x1a6000862d0036 0x2094663806b1019) (w 0x6c3288c911046 0x17dc316806919fa 0xbb2034c00100ae 0x1a42cd8cfd1922)))) (q (q (q (w 0x402b85f70c5a 0xe43de40578436 0x89a01cc0050036 0x1f6c0e481ad0332) (w 0x18b414c803904ca 0x36343e480398002 0x1f142bc801b0c6a 0xe47788b3480d3)) (q (w 0x18d40028107009e 0x205a01cc0690036 0xe44298cc700d6 0x1a4002801b0ca2) (w 0x2124027884a8073 0x2f4a01cc0690072 0xe441e883f00da 0x400d862d00d2))) (q (q (w 0x278400d40398436 0x1401c80570f8a 0x39c09c818e8073 0x1cf2027c01b0f8a) (w 0x43c39f805307be 0x1440a78ad509ae 0x85a028c0e70682 0xbe443e86ef1a42)) (q (w 0x4a440a8377136a 0xd0440e881700be 0x13c02883a301ce 0x268415340518036) (w 0x18b413281c902fe 0x1f24029c00101ce 0x1401c82e100a2 0xf3432c884880a3)))))))) (q (q (q (q (q (q (q (w 0x212c01a882300be 0x14027805110a2 0x36dc14e404f8072 0x20c064810f017a) (w 0xe4028c0e70286 0xe63e2804f000a 0x86a027c2b51081 0x6c1758c21061a)) (q (w 0xe475a80050f7a 0xb44044882680af 0x9cc1bc821280bf 0x30a45018ca30552) (w 0x18d421d830d1c0e 0x6c02f8b5501ce 0x9741cd81e080d3 0xb4c492800d112e))) (q (q (w 0x33c42d883051aea 0x20545e9835f0b6e 0x4316801b0876 0x17c029806900e2) (w 0xe400280570f92 0x15e04487be80a7 0x1c1a02fc073067d 0xc4449d85b50a3e)) (q (w 0x1a645585a70626 0x169c00d8c250b9a 0x347c54f406b80ae 0x16c44a38d751b46) (w 0x18d403587c717a6 0x18b402b85a70036 0x1ae10d80578002 0x1efc175814100bd)))) (q (q (q (w 0x11d202fc01b0112 0x113a036c7c712ee 0x172416581dd03fa 0x4424883f7124a) (w 0x6c328856917a6 0x1c600085f70c5a 0x31b423185cf1991 0xbe453f86ef14f2)) (q (w 0x169c073837710fa 0x216434b881480e7 0x15c177807100e6 0x14c044806b00be) (w 0x1400d80390a9a 0x408840398f96 0x2cdc5f0888c80a7 0xb144128d651916))) (q (q (w 0x24bc498405794da 0xa8411a8aa30ace 0x43c04981890302 0x2ce43a3805700c6) (w 0x303a02bc00114da 0x18d46458b3704ae 0x5fc71387ce80bf 0x16b4031810f0126)) (q (w 0x15e43a3805f058a 0x400d803500ae 0x15c5f182b280af 0x6c1e081410036) (w 0x39f202bc0050072 0x119466680e10ab6 0x1c0c07387310d82 0x1cfc748874700c6))))) (q (q (q (q (w 0x39c08787e508e6 0xcc015405f8036 0x6c16887c90057 0x93a019c05f029e) (w 0x2d5400088510bc2 0x53c040819500d7 0xac3e4803300be 0x6c02b805f029e)) (q (w 0xa0a015c039000a 0x176c3b6875b0e82 0x18d44978aa310e2 0x6240c082350067) (w 0x2b404982a1053e 0x403185ad021e 0x5e40f28d8a80af 0x16b40c48b1f1a8e))) (q (q (w 0x1aac424405f80c6 0x1aac1304071902a 0x4fc038805f04b6 0x6c23b80570286) (w 0xcc10d405785c2 0x24c0c082a1053e 0x6c23b810f015a 0x15e417080630b5a)) (q (w 0x52a019c00100ae 0xce3e480330286 0x28c5788c671ce1 0x1dc2868acf128e) (w 0xcc00d8635166a 0x17e15887c480af 0x1cbc071405780ae 0x2f8430d86ff054e)))) (q (q (q (w 0x24ec2c585870b6a 0x30942e683110626 0x1c62d4883f0312 0x15e02b814300bd) (w 0x86c00d803300e2 0xac02b87c280bf 0x32a202bc0050072 0x1e445bf82cb08da)) (q (w 0x23f402e802907f6 0x5743e789290ade 0x15c1628361180a 0x17dc328805f0ad2) (w 0x1401580330b52 0x15e00080390036 0x14d459285f91b41 0xa8455188710a4a))) (q (q (w 0x1934497810f0126 0x42d480630c6a 0x12b40118a6880bb 0x264665805c8047) (w 0xce00d803308d2 0x24b4270851f0cd5 0xa8414f8aa310e2 0x19344ef810f0126)) (q (w 0x42d480630c6a 0x15c01987c280bb 0x86c00280390056 0x15e07389368067) (w 0x262c1f189871b29 0x16b431a89470146 0xb84031805680bf 0x16a403640578036)))))) (q (q (q (q (q (w 0x15e00d84c900ae 0x1b62d98515128d 0x1401980570071 0xd4062823c80af) (w 0x50c08740718f92 0xac02b807100c6 0x1401980e70072 0x1f1c03587c880e7)) (q (w 0xe403980711dd2 0x15c00280330056 0xe402887c48073 0x1ef2002c0050066) (w 0x15c0028033897e 0x1e82002c7cb0056 0x79a012c059004a 0x52015c0010a36))) (q (q (w 0xddc1db86fb04de 0x201421980b10262 0xc400888070586 0x1dfc3e2827b05a6) (w 0x10c33c8293052e 0x6c3288477003a 0x1e7400083a30c5a 0x4601287c30056)) (q (w 0x1eec3ce8001002d 0x5600287c30052 0x2b5a00bc0050f75 0xce40138dbd1bf6) (w 0xb4c3a382dd0656 0x29b40bb809d0ef6 0x1f7c472849d104a 0x741f886790932)))) (q (q (q (w 0x6c13c8dd908ee 0x96008879d0002 0x13d427c85610015 0xf447d8c6b102a) (w 0x18d464b84e70a5a 0x1274169801d0b5a 0xb3c3c0400b8002 0x5dc00587cf0ef6)) (q (w 0x6c00e86790fbe 0x1e7400082791bb2 0x5c00887c5004a 0x6aa005c015000a) (w 0x1e740008651098a 0x6c00b8dd90016 0x2e00080050022 0x24bc4e7852900bd))) (q (q (w 0x34b2008c5ad00c6 0x36cc04180c91d22 0x2bc43ab40158286 0x24ec29a85b50a02) (w 0x18d461285cd1472 0x332c068402580da 0x9e036821f0e7a 0x25c41df87d51019)) (q (w 0x6c1e087c30002 0x132014c477009e 0x193a015c01b0782 0x1d5c10881bd02ba) (w 0xb4c2fc86011546 0x2e3457888fb128e 0xc6000801b0a1a 0x5fc44f82d31729))))) (q (q (q (q (w 0x1dec4588a670206 0x324446787b9108e 0x41c018823504b6 0x143402c82791bb2) (w 0x6c6d9852510fe 0xac3e487bf0002 0xa2015c2d100b2 0xc6648883d0982)) (q (w 0x208441184ad0051 0x164168802b0062 0xdec1408e108053 0x3243e380f11646) (w 0x18c04e810f015a 0x71412d402b8002 0x50c572801101ba 0x2912008c0010a1a))) (q (q (w 0x8e2568023077e 0x9e4011807b1025 0x443e180238002 0x42018c01b0bee) (w 0x5e4012401193c2 0x204434b8847125e 0x8c41f8841107a 0x18c01580310022)) (q (w 0x376400d84770052 0x14005801700b2 0xf0417040118002 0x2032011c01b00b2) (w 0x42fb80350ece 0x6c00a8058804b 0x1f1401180250f92 0x5600580170022)))) (q (q (q (w 0x233c37283c50019 0x41b08b7704f2 0x13045068c750f7a 0x5400580170046) (w 0x643e340158f7e 0x3bd46914019813a 0x546d9814301a2 0x2c00b80590022)) (q (w 0x963e280238036 0x14045788b8d01e9 0x6401182f3004e 0x4400a84771bb2) (w 0x2c00b800500b2 0x9401980010036 0x11dc00880150032 0x2c00b80591bb2))) (q (q (w 0xd442940058002 0x142d485a314da 0x400b8dd900b2 0x2e0f880058f96) (w 0x12008ca010009 0x443e140158c62 0xd9c47985708023 0x6c328894d0efe)) (q (w 0x94422740178002 0x1ef200cc2f51356 0xb4c75c40238d52 0x130c3e2862d052e) (w 0x1eba012c001000a 0x943da868d0cfe 0x6c3d087a50f8a 0x5426189131436))))))) (q (q (q (q (q (q (w 0x3bbc5014025800a 0x39c1868ba300fa 0x99c4d68dfc804f 0x83c4288a31035a) (w 0x2400d86510d1a 0xcb400a84c3052e 0xa600080050c5a 0x440048027002e)) (q (w 0x130c01282d31226 0x1400a862d052e 0x14b468640178002 0x9c0148074804f) (w 0x9400b87fd1006 0x6c48980150986 0x240a00bc0050022 0x9600083610882))) (q (q (w 0x169419483771b7d 0x5426588950f5a 0x24008862f08ee 0x1efa014c017000a) (w 0x5c01480351dd2 0x1400487c70022 0xb6c0d3833c8057 0x157c0d38abe8063)) (q (w 0xc2c6a280310cb6 0x2fcc1b781f88063 0x223c23f8ee7001a 0x945bb88fd0c4e) (w 0x6c32883611206 0xac3df8001000a 0x5c00880291dd2 0x23bc5f58030804b)))) (q (q (q (w 0x9140a7837d08e6 0x131c41388231dce 0x6c77480250986 0x440148017000a) (w 0x1400487c70056 0x1d346de40178f76 0x1ce41e981a70672 0x36345f58ad50bb2)) (q (w 0x9631a814f192e 0x2072014c0170015 0x7c34688150272 0xa407380170012) (w 0x3f200fc0050022 0x17dc01a801f0102 0xa400b80050012 0x4e4416401f8022))) (q (q (w 0x39c00b880d0d22 0x1448980110052 0xbc0f988168057 0x240158377006e) (w 0x7c0088029002e 0xae00080050c5a 0xac1a280371049 0x5c00280091226)) (q (w 0x7e00f80110052 0x1efc015c9130009 0xa4018cee9005f 0x14100801f0022) (w 0xa60d18004803f 0x130c00680191025 0x5402982970fb6 0x5600080050c5a))))) (q (q (q (q (w 0x5400880310015 0x243e38017003e 0x12005c7bb000a 0x943e74011842a) (w 0x16400887c305a2 0x14005868d1402 0x1400487c70036 0x5600286a70f7a)) (q (w 0x6c017867f0f91 0x5740df4017802a 0x233c156867902fe 0xbc00880630f7a) (w 0x540158ead002e 0x16400282790012 0xa4008c0010016 0x1f241e0879c802b))) (q (q (w 0x6c0028a1b002a 0x39543de800b00b2 0x251a002c0050022 0x460ba800b83ea) (w 0x4316877f1831 0x2dd40ad8a54802b 0x21402381cd09c6 0x12f4000862d0556)) (q (w 0x7441d6825c802f 0x66000862d00de 0x6e006807909c5 0x6a00fc2191075) (w 0x4441dc80198032 0x42012c0010c5a 0x943d387b502a2 0x543e6862d000a)))) (q (q (q (w 0x31a43cc40258002 0x6c03781d104ce 0x44400b88290772 0x4c41b87b10a0a) (w 0x1400a87cd004a 0x1f0c316832d0a9a 0x5241e440158002 0x5435a4017904e)) (q (w 0x42012c54d065a 0xb43e540118002 0x5600a8025000a 0x2de2012c0110435) (w 0x1043e640298b46 0xb600187c68057 0xe0407786dd0e6d 0x175c2be8275161a))) (q (q (w 0xec6b289050552 0xbe1868189189e 0xc60a4828b1a11 0x1f2a019cb5703c1) (w 0xa43e340358026 0x1414063802502ba 0x1c3e085f70f9a 0x9600280130a9a)) (q (w 0x3446180f9094d 0x306411d862706ca 0xde00084bd0222 0x6fc470804b0239) (w 0x1f1c25e85a30312 0x9401b815d02f6 0x15340028013000e 0x86a003c7bb0002)))))) (q (q (q (q (q (w 0x16f45e98a6d005e 0xc441240258bee 0x16f45e98025046a 0x16c06986c6804b) (w 0xd8c01782c500aa 0x29b40c48029037e 0x1acc01940298f8e 0xa41fa85990bca)) (q (w 0x16f4012815d02ee 0x1c00285f70056 0x543e587bb0002 0xb2003c79d0f86) (w 0x1400984bd07aa 0x1c00a879d0436 0x143e040258f86 0xa401880168053))) (q (q (w 0x54012830d157a 0x1f2c3dd821b000e 0x49c0058742800f 0x18d42a68005101e) (w 0x1c032400b8002 0x560cc81cc800f 0x2062003c0070f39 0x1aca00bc7b1003a)) (q (w 0x6c3b0806f04a6 0x18b40888e0b1832 0x9c00f40258002 0x18b401287cd0b02) (w 0x400380050026 0x9e6ab8b80803f 0x9a016c30d1ab6 0x1f34186802d0b46)))) (q (q (q (w 0xf440a94027983a 0x147422e86350b5a 0x1ffc13b831509fe 0x17dc2448005004e) (w 0x9c15b802a804f 0x1c0028489003e 0x4c196854d0d6a 0x307418b401f800a)) (q (w 0x4c00f87a10f6a 0x229a00fc007000a 0x141422e847b01ae 0x2fac282855f0fee) (w 0x343429581490fee 0x7c3e540278fee 0x134c316800a803f 0x1fdc009881d0912))) (q (q (w 0x4002801d101e 0x251c06088148017 0x65c00585a308f6 0x1fdc22e8013103a) (w 0x134c2a6880f023e 0x40028489003a 0x5c00f80070f3a 0xf6a003c001003e)) (q (w 0x1417d400b808a 0x7e0668028802f 0x1d843644007800e 0x23ec17483d68057) (w 0x4015402d829e 0xbe34388608057 0x70a018c45903e1 0x1eec1d18031004e))))) (q (q (q (q (w 0xa45f3868d0f86 0x19743d74027800e 0x80a013c007004e 0x1a343e7852308b2) (w 0x1fb43e180270052 0x388c4054031800e 0xa401888050ffa 0x243f687c30d1a)) (q (w 0x1f243ce8007004e 0xc61068006804f 0xb63e785050059 0x18d447d82d30055) (w 0x1414316868d0f9e 0xb2015c0010052 0xae014802b0d1a 0xc4015899f000d))) (q (q (w 0x1f243dd8007004e 0xae0008296804f 0xac331877f0ae1 0x23bc00087cd0c5a) (w 0x1f344f28027061a 0x3a2c003402d800e 0xc46fa87be8063 0x9e0148027005a)) (q (w 0x9e013832d0cc1 0x1eec01381f1000d 0x1a7c3d54007803e 0x9e200fc007004a) (w 0x413d40258002 0xb6000817a804f 0x1b92018c0010d65 0x43b040338002)))) (q (q (q (w 0xe60008788806f 0x9a201ec0011451 0x410240418002 0x1160008dd88087) (w 0x24aa023c0010775 0x4248404b8002 0x13e000862c809b 0xe3a00ec0010039)) (q (w 0x417e40518002 0x15e00083b880ab 0x6a000c0010125 0x16e0278053012a) (w 0x6c018806f0029 0x5602780530056 0x1f342bc801f0f5e 0x1a7c001884c8037))) (q (q (w 0x208a00fc699097a 0x1f2a018c84d0076 0x7c01884b90006 0xa43fb87c30d32) (w 0x1ef400d87cd000e 0xec3d2401f803a 0x1e8c3d88003096a 0x1eac4dd8afd0d4a)) (q (w 0x1f340038005003e 0x7e00d80290fee 0x205c001869b10b5 0x1ebc42086a30972) (w 0x1c00d801f1096 0x6e01487f70f9a 0x1a64343821b10c5 0x6c01487cd0fee))))))))) (q (q (q (q (q (q (w 0x217c347885a803f 0x6c00f884b0566 0x6e01480070fee 0x13c2bc80530031) (w 0x1c3e240198f3a 0x12e400180be803f 0xe35287cb00ca 0x175c4828ca30361)) (q (w 0x18d41868c4f0bb2 0x4c0488eab1326 0x7424381890c5e 0x6400f8003000a) (w 0x1f5a001c0290036 0x2f84651861d04e6 0x35941868905061e 0x662d186350312))) (q (q (w 0xe3e480030f39 0x2b2200dc03f1bb9 0x28c442c81ad045a 0x1944027802b00ae) (w 0xba412a4031803a 0xd544388aa305b2 0x194455483548077 0x8240d4403f861a)) (q (w 0x172c2c98d390076 0xc3401f85691546 0x90c00280130062 0x24410d8003003e) (w 0x743de801f0052 0xc4243801e8063 0x143c00d88bc8063 0x251c6b58dff07b6)))) (q (q (q (w 0x303c2d885bf081a 0x2a8c2e580471946 0x12c2b48005061a 0x262200dc1910c6a) (w 0x172c1ee8aa30626 0xb45ea804706da 0x251c4b980a30b62 0x18d43b8816915e2)) (q (w 0x1a4c04887b50f52 0x1eb400485690f62 0xa400282430062 0xaa001c01f0006) (w 0xae0278bd30cc6 0x7a001c0030f91 0xa34008402d8486 0xc3400380050f82))) (q (q (w 0x1224027802d0023 0xb405f87ca805b 0x91a016c01f0d4a 0xbc43140318d3e) (w 0x1a9424480610062 0x6c00c87c6805f 0xb401780050f82 0x7c2438003003e)) (q (w 0x7c35287cb017e 0x13c0a083d68033 0x328c3e080910022 0xc3423587cd0c6a) (w 0x7c00280131d56 0x7c24380190006 0x7a001c01f04b2 0x147584013826e))))) (q (q (q (q (w 0x1eec00187c88033 0x6240008c488007 0x16c1d3807e8003 0x7c25c85f71066) (w 0x143f688370006 0x1e9c115802b0037 0xb63e6801f000a 0x12d43d682f700fd)) (q (w 0xc2fb803d00b6 0x1fa017c01f0d46 0x12243d2880d1142 0x180c728847a8063) (w 0x1b14216834f0ec6 0x18ec1b9818d117a 0x220c62886df0c2a 0x1734463830d066e))) (q (q (w 0x1a8c01881370077 0x1f3401783a7003e 0x1c01680030bee 0xb63e6802b0f8e) (w 0x1fa407c80330019 0x184c2c2836f0952 0x17345de86730a4a 0x1a6c00a87b0801b)) (q (w 0x7c3e6802d0056 0xb4c01b8570802b 0xae32986570b62 0xb600f805b0f39) (w 0x1ef431a83890035 0x98c54e401b803a 0x23ec169834b00ce 0x3094182833302d2)))) (q (q (q (w 0x17346bc8a5d0f46 0x141d3801b0f5a 0xc00a85f7000e 0xa14006401b805a) (w 0x206442a8829061a 0x7425c87ed00a6 0xb400d87b1009e 0x14400f81010006)) (q (w 0xc2fb80150ca2 0x1f1c2cd807e801b 0xc00f8137096a 0x140b0802a802b) (w 0x5602780150c6a 0x6e00f81010f95 0xec15c4015802a 0x1b7c19b87c1031a))) (q (q (w 0x1734002830d1af2 0x17dc1d380130006 0xae24480150006 0x30942e68069103d) (w 0x25e2016c003000a 0x16d43df87071156 0xc4c2e688c71276 0xe9c015802d184a)) (q (w 0x3400a80030bee 0x23a00ac01b0f8e 0x247200dc1e1004e 0x5fc1d883db010e) (w 0x16442c9836f0726 0x9e24485cb0ba6 0xcdc25d88c71b09 0x4dc18686db004e)))))) (q (q (q (q (q (w 0x3400387bf0b4e 0xdb4007834d0b62 0x14027857107ee 0x17dc00f86690366) (w 0x542b4804d0006 0xe4c0cd800a801b 0x6a005c5910b26 0x71a007c0390336)) (q (w 0x2c00789e3043a 0x404006886102da 0x15c41fb836d0042 0x19a40d98005009e) (w 0x13400185f7003e 0xa8a005c0150ad2 0x13f42d38d1f18ce 0x251c407880d0a1e))) (q (q (w 0xc31a80050022 0x344828818801b 0x10c4f1826b02fe 0x19442e481db03c6) (w 0x1342d883f70016 0x15a40d980550ae2 0x17dc0278101002a 0x122400f86690006)) (q (w 0x360d987be8017 0xc122830d1bc1 0x46009800f8016 0x1e743e385a90001) (w 0xc005800f00ca 0x17dc00f8669001a 0x332c02e40018006 0x14407801d0f4e)))) (q (q (q (w 0x440078489000e 0x600080030016 0x406680650f39 0x3c01187cb001e) (w 0x6400f4001803e 0x237441b400b8002 0x1f2a006c005103e 0x35e4406400f8016)) (q (w 0x2446e88250d52 0x2c0068e75001e 0x2e000801f0006 0x1e8a006c25f1085) (w 0x106a008c7ad1af2 0x36317800d1af2 0x4400681d30f8d 0x260c34d86a90f9a))) (q (q (w 0x1c00780090c62 0x2c000801f0006 0xe16a88368003 0x1e3e58001002d) (w 0x400381f7003d 0x1e02c80018f76 0x940198a450081 0x218a004c32d0002)) (q (w 0x402288590092 0xe0028003000e 0x1f12004c0090f85 0x404e88f50226) (w 0x2c01a80028017 0xe00480050052 0x27435288f50f89 0x2401480010006))))) (q (w 0x390c00140058f92 0x1fda001c7c9000a 0x1c00180290ac2 0x1e7403280090002) (w 0x29019a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s2613720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4055,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1108 85),(R u37 Z1959 37),Z2875⟩,⟨Z185,(R u121 Z1277 121),(R (R Z2166 u74 74) u122 122),Z3252⟩,⟨(R Z559 u79 79),Z1544,(R u14 Z2339 14),Z3519⟩,⟨Z941,(R Z1787 u33 33),Z2610,Z3871⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),Z2009,(R u121 Z2939 121)⟩,⟨(R Z376 u136 136),Z1358,Z2211,(R u128 Z3305 128)⟩,⟨(R (R Z617 u74 74) u92 92),Z1586,(R Z2377 u78 78),Z3613⟩,⟨Z972,(R Z1817 u97 97),Z2655,Z3924⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4129,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1197,Z2042,(R Z3129 u53 53)⟩,⟨(R u10 Z463 10),(R u21 Z1461 21),Z2260,Z3321⟩,⟨(R u14 Z789 14),(R u128 Z1641 128),Z2416,Z3668⟩,⟨(R (R Z1014 u28 28) u148 148),Z1859,(R u114 Z2792 114),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨Z160,Z4165,Z160,Z160⟩,Z1223,(R u57 Z2074 57),(R u128 Z3198 128)⟩,⟨Z516,Z1511,(R u37 Z2287 37),Z3446⟩,⟨Z895,(R u114 Z1752 114),(R u128 Z2475 128),Z3794⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1907 37),Z2837,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4063,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,(R u37 Z1970 37),(R (R Z2885 u64 64) u184 184)⟩,⟨Z190,(R u10 Z1305 10),Z2170,(R u128 Z3293 128)⟩,⟨(R u10 Z566 10),Z1557,Z2343,Z3525⟩,⟨Z945,Z1797,(R (R Z2618 u59 59) u179 179),Z3900⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4111,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),Z2019,(R u121 Z2943 121)⟩,⟨Z404,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2221 u123 123),(R u128 Z3309 128)⟩,⟨(R u14 (R u10 Z672 10) 14),(R Z1603 u79 79),Z2385,Z3639⟩,⟨(R Z983 u81 81),Z1824,Z2665,Z3930⟩⟩,⟨⟨⟨Z139,Z4134,Z139,Z139⟩,Z1202,Z2049,(R u121 Z3143 121)⟩,⟨(R u14 (R u10 Z470 10) 14),(R u85 Z1475 85),Z2264,Z3327⟩,⟨(R u14 Z793 14),(R u128 Z1652 128),(R Z2432 u79 79),Z3694⟩,⟨(R (R Z1037 u92 92) u116 116),(R Z1868 u116 116),(R Z2803 u117 117),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z164,Z1230,(R u121 Z2093 121),Z3211⟩,⟨Z528,Z1515,(R u101 Z2304 101),Z3488⟩,⟨(R (R Z908 u17 17) u50 50),(R u114 Z1757 114),(R u121 (R u114 Z2516 114) 121),Z3817⟩,⟨(R u21 Z1079 21),(R u37 Z1912 37),Z2849,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4069,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1140 21),(R Z1983 u167 167),(R Z2908 u116 116)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3297 128)⟩,⟨Z596,Z1566,(R u14 Z2347 14),Z3559⟩,⟨(R Z957 u17 17),Z1801,(R (R Z2641 u116 116) u123 123),Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4115,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1188,Z2026,(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨(R u10 (R u1 Z415 1) 10),(R (R Z1391 u92 92) u123 123),Z2252,(R u128 Z3313 128)⟩,⟨(R u14 (R u10 Z683 10) 14),Z1609,Z2394,Z3645⟩,⟨Z989,(R (R Z1839 u44 44) u164 164),Z2753,Z3937⟩⟩,⟨⟨⟨Z149,Z4140,Z149,Z149⟩,Z1213,Z2056,Z3158⟩,⟨(R u10 Z474 10),Z1496,Z2268,Z3380⟩,⟨Z797,Z1725,Z2439,Z3755⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1875 37),Z2813,Z4018⟩⟩,⟨⟨Z176,(R u57 Z1245 57),(R u121 Z2106 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z538 u15 15),(R u14 Z1519 14),(R u101 Z2322 101),Z3495⟩,⟨(R u114 Z924 114),Z1770,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3822⟩,⟨(R u21 Z1083 21),(R u101 Z1933 101),(R Z2853 u117 117),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4076,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨Z370,Z1341,Z2198,(R u128 Z3301 128)⟩,⟨(R Z613 u74 74),(R Z1579 u15 15),Z2361,Z3609⟩,⟨Z968,Z1811,(R Z2646 u123 123),Z3915⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1193,Z2031,(R u57 Z3112 57)⟩,⟨(R u65 Z449 65),(R u21 Z1449 21),Z2256,Z3317⟩,⟨(R u14 (R u10 Z690 10) 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2408 u15 15),Z3661⟩,⟨Z1005,(R (R Z1844 u44 44) u164 164),(R (R Z2776 u50 50) u53 53),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨Z156,Z4153,Z156,Z156⟩,Z1219,Z2063,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u14 (R u10 Z478 10) 14),Z1504,Z2275,Z3425⟩,⟨Z822,(R (R Z1737 u33 33) u50 50),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3767⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1895 101),Z2824,Z4024⟩⟩,⟨⟨Z181,(R u121 Z1265 121),(R u10 Z2135 10),(R u128 Z3239 128)⟩,⟨Z547,Z1533,Z2332,Z3503⟩,⟨(R u114 Z928 114),Z1774,Z2594,Z3854⟩,⟨(R u85 Z1103 85),(R u101 Z1938 101),Z2862,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4056,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1109 85),(R u37 Z1960 37),(R (R Z2880 u64 64) u184 184)⟩,⟨Z186,(R u121 Z1280 121),(R (R Z2167 u74 74) u122 122),(R Z3263 u123 123)⟩,⟨(R Z560 u79 79),(R Z1550 u78 78),Z2340,Z3521⟩,⟨Z942,(R Z1788 u33 33),Z2613,Z3872⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4105,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),Z2011,(R u121 Z2940 121)⟩,⟨(R Z377 u136 136),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2217 u123 123),(R u128 Z3306 128)⟩,⟨(R (R Z644 u5 5) u15 15),Z1588,(R Z2379 u78 78),Z3632⟩,⟨Z980,Z1818,Z2656,Z3925⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1199,Z2043,(R u121 Z3132 121)⟩,⟨(R u14 (R u10 Z465 10) 14),(R u21 Z1462 21),Z2261,Z3322⟩,⟨(R u14 Z790 14),(R u128 Z1642 128),Z2420,Z3670⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z1865 u116 116),(R u114 Z2796 114),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨Z161,Z4166,Z161,Z161⟩,Z1225,(R u57 Z2076 57),(R u128 Z3199 128)⟩,⟨Z520,(R u14 Z1512 14),(R u37 Z2290 37),Z3449⟩,⟨Z897,Z1753,Z2483,Z3810⟩,⟨Z1076,(R u37 Z1908 37),Z2838,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),(R u37 Z1971 37),(R u128 Z2887 128)⟩,⟨(R Z270 u5 5),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2181,(R u128 Z3294 128)⟩,⟨(R u10 Z567 10),Z1558,(R u14 Z2344 14),Z3545⟩,⟨Z946,Z1798,(R (R Z2619 u59 59) u179 179),Z3902⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4112,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,Z2022,(R u121 Z2944 121)⟩,⟨Z406,Z1381,(R Z2222 u123 123),(R u128 Z3310 128)⟩,⟨(R u14 Z674 14),(R Z1605 u79 79),Z2387,Z3641⟩,⟨(R Z985 u81 81),Z1825,Z2666,Z3931⟩⟩,⟨⟨⟨Z141,Z4137,Z141,Z141⟩,Z1203,Z2050,(R u121 Z3144 121)⟩,⟨(R u14 (R u10 Z471 10) 14),(R u85 Z1482 85),Z2265,Z3328⟩,⟨Z794,(R Z1653 u92 92),(R Z2433 u79 79),Z3703⟩,⟨(R Z1038 u116 116),(R Z1869 u116 116),Z2806,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z172,Z1235,(R u121 Z2096 121),Z3225⟩,⟨Z532,(R u14 Z1516 14),(R u101 Z2310 101),Z3489⟩,⟨Z920,(R u114 Z1758 114),(R u114 Z2574 114),Z3818⟩,⟨(R u21 Z1080 21),(R u37 Z1913 37),Z2850,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4070,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨Z336,(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3298 128)⟩,⟨Z600,Z1571,(R u14 Z2348 14),Z3560⟩,⟨(R Z959 u17 17),Z1808,(R (R Z2642 u116 116) u123 123),Z3909⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4117,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1189,Z2028,Z3105⟩,⟨(R u1 Z420 1),(R (R Z1392 u92 92) u123 123),Z2253,(R u128 Z3314 128)⟩,⟨(R u14 (R u10 Z684 10) 14),Z1614,Z2399,Z3647⟩,⟨Z990,(R (R Z1840 u44 44) u164 164),Z2767,Z3938⟩⟩,⟨⟨⟨Z150,Z4150,Z150,Z150⟩,Z1215,Z2058,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z475 10),Z1500,Z2269,Z3384⟩,⟨(R Z802 u15 15),Z1727,Z2444,Z3756⟩,⟨(R u21 Z1044 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2814,Z4019⟩⟩,⟨⟨Z177,(R u57 Z1248 57),(R u121 Z2109 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z541,(R u14 Z1520 14),Z2325,Z3496⟩,⟨(R u114 Z925 114),Z1771,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3823⟩,⟨(R u21 Z1085 21),(R u101 Z1934 101),(R Z2855 u117 117),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4077,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),(R u101 Z1997 101),(R u57 Z2927 57)⟩,⟨Z371,Z1352,Z2200,(R u128 Z3302 128)⟩,⟨(R (R Z614 u74 74) u92 92),Z1580,Z2366,Z3610⟩,⟨Z969,(R Z1812 u97 97),Z2652,Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1194,Z2033,(R u57 Z3117 57)⟩,⟨(R Z455 u74 74),(R u21 Z1452 21),Z2257,Z3318⟩,⟨(R (R u14 Z695 14) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2409,Z3663⟩,⟨(R (R Z1010 u28 28) u148 148),Z1845,(R (R Z2778 u50 50) u53 53),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨Z157,Z4162,Z157,Z157⟩,Z1220,Z2064,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z479 10),(R u14 Z1506 14),Z2276,Z3427⟩,⟨(R (R Z827 u78 78) u79 79),Z1749,(R (R Z2459 u64 64) u176 176),Z3769⟩,⟨(R u85 Z1060 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2829 u53 53),Z4025⟩⟩,⟨⟨Z182,(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 Z3246 128)⟩,⟨Z548,Z1537,(R u14 Z2333 14),Z3505⟩,⟨(R u114 Z929 114),Z1775,Z2600,Z3866⟩,⟨(R u85 Z1104 85),(R u101 Z1939 101),Z2863,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4058,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1111 85),(R u37 Z1961 37),(R (R Z2881 u64 64) u184 184)⟩,⟨Z187,(R Z1282 u81 81),(R (R Z2168 u74 74) u122 122),(R u128 Z3291 128)⟩,⟨(R Z564 u79 79),Z1553,Z2341,Z3522⟩,⟨Z943,(R Z1791 u33 33),(R (R Z2615 u59 59) u179 179),Z3895⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4107,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1169 85),Z2016,(R u121 Z2941 121)⟩,⟨Z402,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2219 u123 123),(R u128 Z3307 128)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1592,Z2382,Z3633⟩,⟨Z981,Z1819,Z2657,Z3928⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4131,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1200,Z2046,(R u121 Z3137 121)⟩,⟨(R u14 (R u10 Z466 10) 14),(R u21 Z1467 21),Z2262,Z3323⟩,⟨(R u14 Z791 14),(R u128 Z1647 128),Z2425,Z3689⟩,⟨Z1027,Z1866,(R u114 Z2797 114),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨⟨Z162,Z4167,Z162,Z162⟩,Z1226,(R u57 Z2080 57),(R u128 Z3200 128)⟩,⟨Z521,Z1513,(R u37 Z2296 37),Z3470⟩,⟨Z900,(R u114 Z1754 114),Z2488,Z3813⟩,⟨(R u21 Z1077 21),(R u37 Z1910 37),Z2839,Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4067,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R u128 Z2893 128)⟩,⟨(R (R Z297 u69 69) u78 78),Z1319,Z2183,(R u128 Z3295 128)⟩,⟨(R u10 Z576 10),Z1560,(R u14 Z2345 14),Z3546⟩,⟨Z954,Z1799,Z2636,Z3903⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4113,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,Z2023,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u10 (R u1 Z408 1) 10),(R (R Z1389 u92 92) u123 123),Z2250,(R u128 Z3311 128)⟩,⟨(R u14 (R u10 Z677 10) 14),Z1606,Z2388,Z3642⟩,⟨(R Z986 u81 81),Z1830,Z2667,Z3933⟩⟩,⟨⟨⟨Z147,Z4138,Z147,Z147⟩,Z1205,Z2052,(R u121 Z3150 121)⟩,⟨(R u14 (R u10 Z472 10) 14),(R u85 Z1490 85),Z2266,Z3351⟩,⟨Z795,Z1712,Z2435,Z3752⟩,⟨(R (R Z1039 u92 92) u116 116),(R Z1870 u116 116),Z2811,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z174,(R u57 Z1239 57),(R u121 Z2100 121),Z3227⟩,⟨(R Z533 u15 15),(R u14 Z1517 14),(R u101 Z2311 101),Z3491⟩,⟨(R u114 Z922 114),(R Z1760 u97 97),(R u114 Z2586 114),Z3820⟩,⟨(R u21 Z1081 21),(R u37 Z1915 37),Z2851,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1143 21),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1339 u74 74) u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 Z3299 128)⟩,⟨Z609,(R Z1574 u15 15),(R u14 Z2349 14),Z3606⟩,⟨(R Z962 u17 17),Z1809,(R (R Z2644 u116 116) u123 123),Z3911⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4120,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1190,Z2029,(R u57 Z3106 57)⟩,⟨(R u65 Z446 65),(R Z1393 u123 123),Z2254,(R u128 Z3315 128)⟩,⟨(R u14 (R u10 Z688 10) 14),Z1620,(R Z2404 u15 15),Z3649⟩,⟨Z992,(R (R Z1842 u44 44) u164 164),Z2768,Z3939⟩⟩,⟨⟨⟨Z151,Z4151,Z151,Z151⟩,Z1216,Z2061,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u14 (R u10 Z476 10) 14),Z1501,Z2270,Z3385⟩,⟨Z820,Z1730,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757⟩,⟨(R u21 Z1046 21),(R u101 Z1889 101),Z2815,Z4022⟩⟩,⟨⟨Z178,(R u57 Z1251 57),(R Z2112 u97 97),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z542,Z1527,Z2329,Z3500⟩,⟨Z926,Z1772,(R (R u114 Z2592 114) u122 122),Z3824⟩,⟨(R u21 Z1086 21),(R u101 Z1936 101),(R Z2856 u117 117),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4078,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1159 85),(R u101 Z1998 101),(R u57 Z2928 57)⟩,⟨Z373,Z1353,Z2203,(R u128 Z3303 128)⟩,⟨(R (R Z615 u74 74) u92 92),Z1583,Z2367,Z3611⟩,⟨Z970,(R Z1813 u97 97),Z2653,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1195,Z2034,(R u57 Z3118 57)⟩,⟨(R u14 (R u10 Z460 10) 14),(R u21 Z1456 21),Z2258,Z3319⟩,⟨Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2413,Z3665⟩,⟨(R (R Z1011 u28 28) u148 148),Z1848,(R u114 Z2790 114),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨Z158,Z4163,Z158,Z158⟩,Z1221,(R u57 Z2067 57),(R u128 Z3186 128)⟩,⟨Z512,Z1507,(R u37 Z2278 37),Z3430⟩,⟨Z883,(R u114 Z1750 114),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3773⟩,⟨(R u85 Z1062 85),Z1905,(R Z2830 u53 53),Z4027⟩⟩,⟨⟨Z183,(R u121 Z1271 121),Z2144,(R u128 Z3247 128)⟩,⟨Z554,Z1539,Z2335,Z3506⟩,⟨(R Z930 u81 81),Z1782,Z2606,Z3867⟩,⟨(R u85 Z1106 85),(R u101 Z1941 101),Z2869,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4061,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R (R Z2884 u64 64) u184 184)⟩,⟨Z189,Z1288,(R (R Z2169 u74 74) u122 122),(R u128 Z3292 128)⟩,⟨Z565,Z1554,(R u14 Z2342 14),Z3524⟩,⟨Z944,Z1796,(R (R Z2616 u59 59) u179 179),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,Z4110,Z88,Z88⟩,(R u85 Z1170 85),Z2017,(R u121 Z2942 121)⟩,⟨Z403,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2220 u123 123),(R u128 Z3308 128)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1597,Z2383,Z3635⟩,⟨Z982,Z1822,Z2664,Z3929⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1201,Z2048,(R u121 Z3138 121)⟩,⟨(R u10 Z469 10),(R Z1470 u157 157),Z2263,Z3325⟩,⟨(R u14 Z792 14),(R u128 Z1648 128),(R Z2431 u79 79),Z3690⟩,⟨(R Z1036 u92 92),(R Z1867 u116 116),(R u114 Z2798 114),(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨Z163,Z1227,(R Z2086 u33 33),(R Z3209 u122 122)⟩,⟨Z522,(R u14 Z1514 14),(R Z2299 u173 173),Z3471⟩,⟨(R (R Z906 u17 17) u50 50),(R u114 Z1755 114),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3816⟩,⟨(R u21 Z1078 21),(R u37 Z1911 37),Z2841,Z4034⟩⟩⟩,⟨⟨⟨⟨Z35,Z4068,Z35,Z35⟩,(R u21 Z1133 21),(R u37 Z1974 37),(R u128 Z2900 128)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R Z1336 u92 92) u122 122),Z2188,(R u128 Z3296 128)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1562,Z2346,Z3551⟩,⟨Z956,Z1800,Z2639,Z3906⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4114,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1187,Z2025,Z3052⟩,⟨(R u10 (R u1 Z414 1) 10),(R (R Z1390 u92 92) u123 123),Z2251,(R u128 Z3312 128)⟩,⟨(R u14 (R u10 Z678 10) 14),Z1608,Z2390,Z3644⟩,⟨(R Z988 u81 81),Z1831,(R Z2669 u50 50),Z3936⟩⟩,⟨⟨⟨Z148,Z4139,Z148,Z148⟩,Z1206,Z2054,(R Z3155 u117 117)⟩,⟨(R u10 Z473 10),(R u85 Z1493 85),Z2267,Z3352⟩,⟨Z796,Z1723,Z2437,Z3754⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1873 37),Z2812,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z175,(R u57 Z1242 57),(R u121 Z2102 121),Z3231⟩,⟨(R Z534 u15 15),Z1518,(R u101 Z2313 101),Z3493⟩,⟨Z923,Z1765,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3821⟩,⟨(R u21 Z1082 21),(R u101 Z1932 101),Z2852,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4075,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨Z353,(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3300 128)⟩,⟨(R (R Z612 u74 74) u92 92),(R Z1577 u15 15),Z2356,Z3608⟩,⟨Z967,Z1810,(R (R Z2645 u116 116) u123 123),Z3914⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4121,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1191,Z2030,(R u57 Z3111 57)⟩,⟨(R u65 Z447 65),Z1447,Z2255,(R u128 Z3316 128)⟩,⟨(R u14 (R u10 Z689 10) 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2406 u15 15),Z3651⟩,⟨Z995,(R (R Z1843 u44 44) u164 164),Z2769,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨Z154,Z4152,Z154,Z154⟩,Z1217,Z2062,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u14 (R u10 Z477 10) 14),(R u14 Z1503 14),Z2271,Z3424⟩,⟨Z821,(R (R Z1735 u33 33) u50 50),(R (R Z2457 u44 44) u176 176),Z3765⟩,⟨(R u21 Z1050 21),(R u101 Z1891 101),Z2823,Z4023⟩⟩,⟨⟨Z180,(R Z1256 u17 17),Z2117,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z546,Z1530,Z2330,Z3501⟩,⟨(R u114 Z927 114),Z1773,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3825⟩,⟨(R Z1102 u150 150),(R u101 Z1937 101),Z2859,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),(R u101 Z2000 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z374 u136 136),Z1355,Z2205,(R u128 Z3304 128)⟩,⟨(R Z616 u92 92),Z1584,Z2372,Z3612⟩,⟨Z971,(R Z1814 u97 97),Z2654,Z3922⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1196,Z2035,(R u57 Z3124 57)⟩,⟨(R u10 Z462 10),(R u21 Z1458 21),Z2259,Z3320⟩,⟨(R u14 Z788 14),(R u128 Z1636 128),Z2414,Z3666⟩,⟨(R (R Z1013 u28 28) u148 148),Z1853,(R u114 Z2791 114),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨Z159,Z4164,Z159,Z159⟩,Z1222,(R u57 Z2070 57),Z3193⟩,⟨Z515,(R u14 Z1510 14),(R u37 Z2281 37),Z3445⟩,⟨Z894,Z1751,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3774⟩,⟨(R u85 Z1066 85),(R u37 Z1906 37),(R Z2832 u53 53),Z4030⟩⟩,⟨⟨Z184,(R u121 Z1274 121),(R Z2164 u122 122),Z3251⟩,⟨Z558,Z1541,(R u14 Z2336 14),Z3517⟩,⟨Z936,Z1785,Z2607,Z3868⟩,⟨(R u85 Z1107 85),Z1958,Z2871,Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
