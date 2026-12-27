import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2598599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954818023496) (lf 57349) (lf 57349)) (lf 101716705222793) (lf 1646665) (lf 69826572574767)) (node (lf 92918464454789) (lf 62126769446957) (lf 53331750395977) (lf 2039992)) (node (lf 83417800140907063963435012) (lf 4094124083) (lf 1108007568553951382) (lf 3162411)) (node (lf 103914654638235) (lf 11732696719620923932718) (lf 6510329936) (lf 1245208))) (node (node (node (lf 13221568645) (lf 126458870415456) (lf 13221568645) (lf 13221568645)) (lf 3288703013) (lf 114362699776136) (lf 1080995317645164718)) (node (lf 112710479093893) (lf 132504104607917) (lf 123709085556937) (lf 2072701)) (node (lf 117110136348821) (lf 35738222026781) (lf 123709890977949) (lf 3178821)) (node (lf 123705863938193) (lf 7121298999747529801888) (lf 129757540286628) (lf 116558702215196))) (node (node (lf 11208302727) (lf 15906349229) (lf 14027432077) (lf 1085498367919390896)) (node (lf 6493974569610265067656) (lf 29140480991253) (lf 6107603027) (lf 69827176415294)) (node (lf 83573018345606) (lf 95509714830349899919622172) (lf 9298167940976811278492) (lf 3277139)) (node (lf 99517145063557) (lf 13490495621) (lf 1108016365720617126) (lf 139649252048936))) (node (node (lf 22541666164741) (lf 12819226791) (lf 4058707078566841466894) (lf 2056371)) (node (lf 7748434236364146507923) (lf 106115288703145) (lf 117112149942421) (lf 3326211)) (node (lf 720660063086346376) (lf 139100905971869) (lf 69825364418639) (lf 83572547584016)) (node (lf 95668787273862) (lf 12027664488512367419398) (lf 1639378441399271468) (lf 2031736)))) (node (node (node (node (lf 1204359) (lf 123159530176596) (lf 1204359) (lf 1204359)) (lf 828755251310133384) (lf 44535120437257) (lf 13503584177088541343790)) (node (lf 110512261111941) (lf 62126769446929) (lf 62128917192777) (lf 8389615675)) (node (lf 117108257235091) (lf 8254873627) (lf 1794139) (lf 3309867)) (node (lf 8117288054694580748428) (lf 139650863194298) (lf 1013431976714698912) (lf 117657945423896))) (node (node (node (lf 13221666949) (lf 131956831289446) (lf 13221666949) (lf 13221666949)) (lf 3020201997) (lf 1695949) (lf 62129856946257)) (node (lf 918828892453707908) (lf 132504104607889) (lf 123709085556881) (lf 68727664902204)) (node (lf 7822230218758660702340) (lf 68723570860061) (lf 123709890928845) (lf 3211591)) (node (lf 123708011454617) (lf 869299194036617376) (lf 61029808365639) (lf 131951865233436))) (node (node (lf 13355835527) (lf 3288719399) (lf 15906611405) (lf 1007699)) (node (lf 7674638256168252850312) (lf 29140413874196) (lf 12470404365078758055954) (lf 1148555360443678910)) (node (lf 13745371906056) (lf 139101174472891) (lf 53332690034775) (lf 3342691)) (node (lf 12148121765) (lf 14295801989) (lf 62129454243881) (lf 123157382692916))) (node (node (lf 40133852274697) (lf 16040583343) (lf 14027448463) (lf 1126035161941164210)) (node (lf 46730922074131) (lf 136901614280873) (lf 990909030104334484) (lf 3178773)) (node (lf 828750302635262088) (lf 9298023808194401697948) (lf 123710025195735) (lf 105562780467216)) (node (lf 22542605918217) (lf 127007486189767) (lf 139104396091597) (lf 116561118134336)))) (node (node (node (node (lf 2483101701) (lf 138552693194836) (lf 2483101701) (lf 2483101701)) (lf 483373) (lf 468418346611146760) (lf 140203907735759)) (node (lf 110512261243017) (lf 97318524493969) (lf 101553310987325458780586000) (lf 13946306041455445753914)) (node (lf 86321931657349) (lf 16845873339) (lf 14967087323) (lf 3244337)) (node (lf 4228079639) (lf 35738356260913) (lf 123709823778976) (lf 136349643374616))) (node (node (node (lf 1543577607) (lf 139654083887216) (lf 1543577607) (lf 1543577607)) (lf 11879686309) (lf 1679437) (lf 508967238012370992)) (node (lf 113809185431687) (lf 3557187603) (lf 132506252353681) (lf 139105000063164)) (node (lf 47830433718291) (lf 35738221912093) (lf 123709890863261) (lf 3162443)) (node (lf 1008911880453062800) (lf 46734143692805) (lf 495453140528414758) (lf 98967321215016))) (node (node (lf 7305658333200028598407) (lf 4228243495) (lf 5436465223) (lf 679987)) (node (lf 10134659219) (lf 103916265447573) (lf 14698602707) (lf 9408965512754617893054)) (node (lf 1677885448) (lf 106115557138605) (lf 69825498701911) (lf 3211631)) (node (lf 56628003282983) (lf 56630151028807) (lf 66528037642313) (lf 139650057355316))) (node (node (lf 79791760605864921497911300) (lf 26941189333009) (lf 16040845519) (lf 17114783975)) (node (lf 29139004497941) (lf 136902151184537) (lf 51682885648406) (lf 3195173)) (node (lf 102265051635858) (lf 1564735) (lf 140202833862863) (lf 123154966773776)) (node (lf 468400752277372936) (lf 127007083520135) (lf 16980484269) (lf 131954281152576)))) (node (node (node (node (lf 4630814725) (lf 131955757547606) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 936859236700815496) (lf 140203773452463)) (node (lf 86321394720901) (lf 106114751766697) (lf 132505178595529) (lf 17114816731)) (node (lf 117108257235077) (lf 16845856923) (lf 16846119067) (lf 3277117)) (node (lf 88521223381137) (lf 4362584112) (lf 15906414757) (lf 98966515908636))) (node (node (lf 4764917767) (lf 12684992677) (lf 5167947789) (lf 132507057660081)) (node (lf 360297316978098184) (lf 12550824083) (lf 8855446076609906933904) (lf 2089087)) (node (lf 5838659603) (lf 68723570810925) (lf 139103053717661) (lf 3342667)) (node (lf 1315075283132653572) (lf 13758963909) (lf 1108016365720846534) (lf 117659019165736))) (node (node (lf 22541666164743) (lf 11879702695) (lf 7449731143) (lf 2023635)) (node (lf 12013723795) (lf 846777897163571348) (lf 5704925252) (lf 3227907)) (node (lf 101715094462601) (lf 139101174472877) (lf 8523620447) (lf 3252619)) (node (lf 96218610196615) (lf 56629748359175) (lf 1941613) (lf 1753174))) (node (node (lf 92919001325703) (lf 35737416605737) (lf 53331750412361) (lf 2040054)) (node (lf 46732801155093) (lf 1116994424494424216) (lf 135804653068487) (lf 3211559)) (node (lf 33537051025429) (lf 69823350956079) (lf 1144036915530088654) (lf 139647641436176)) (node (lf 97318121824393) (lf 127008023044231) (lf 69826572574823) (lf 116561655005256))))) (node (node (node (node (node (lf 141838207991812) (lf 138551887888456) (lf 141838207991812) (lf 141838207991812)) (lf 6789194545579406164104) (lf 40136939708425) (lf 69826438291535)) (node (lf 110510650499205) (lf 35737416572945) (lf 62127843418185) (lf 2056315)) (node (lf 83418980840616371454885892) (lf 4094124059) (lf 1108003719927611542) (lf 3195179)) (node (lf 103914654638229) (lf 140200686117051) (lf 794704) (lf 105563317338136))) (node (node (node (lf 11074117765) (lf 131956428636256) (lf 11074117765) (lf 11074117765)) (lf 4094042157) (lf 647245) (lf 1144046262788145326)) (node (lf 112711552966797) (lf 106114751733905) (lf 132505178579145) (lf 8389607532)) (node (lf 117110136283269) (lf 68723839311931) (lf 139103053766869) (lf 3227973)) (node (lf 123708011454621) (lf 869299194305118384) (lf 15839297700) (lf 117658213859356))) (node (node (lf 13355786375) (lf 15906218125) (lf 14832738501) (lf 132507124760752)) (node (lf 7674566190327676371080) (lf 33538661720085) (lf 5704933395) (lf 69826371108926)) (node (lf 117657878806662) (lf 95509714816837451367415836) (lf 9298154428528259072156) (lf 3318163)) (node (lf 12148088997) (lf 14295867589) (lf 9076870067985174806694) (lf 1474612))) (node (node (lf 40133852209157) (lf 11745419407) (lf 14027448519) (lf 1859795)) (node (lf 1220629) (lf 106115288703129) (lf 120960574963908) (lf 3350935)) (node (lf 828750302635278484) (lf 139100905906333) (lf 6376054863) (lf 85771570872336)) (node (lf 126455515504774) (lf 12027736546106405347334) (lf 16980517101) (lf 2064508)))) (node (node (node (node (lf 9798992004) (lf 126458065109076) (lf 9798992004) (lf 9798992004)) (lf 828759099802173576) (lf 468418346611163204) (lf 140203907735783)) (node (lf 92919001391241) (lf 91882494582086001678942224) (lf 53331750363153) (lf 8523833435)) (node (lf 99516339626131) (lf 4501284810151336230938) (lf 6376087635) (lf 3326251)) (node (lf 8117414157133615939732) (lf 139650863194286) (lf 123709958095008) (lf 123155503644696))) (node (node (node (lf 13221798021) (lf 138553901154406) (lf 13221798021) (lf 13221798021)) (lf 7315234853) (lf 1794253) (lf 62129856946225)) (node (lf 3154255887) (lf 8855301943827497320616) (lf 132506252353737) (lf 8389492796)) (node (lf 7822230220957683957892) (lf 35738221977645) (lf 139103322218709) (lf 3227975)) (node (lf 123708011454609) (lf 869298094524989600) (lf 56631493189671) (lf 136349911810076))) (node (node (lf 11208417415) (lf 4228259887) (lf 15906480269) (lf 1007667)) (node (lf 7674638256168252833928) (lf 270245118056103956) (lf 14430150867) (lf 1148555360443547838)) (node (lf 1677901844) (lf 103916399665309) (lf 69825498701915) (lf 3178861)) (node (lf 12148056197) (lf 954875284611965060) (lf 66527500755017) (lf 126455917625396))) (node (node (lf 40134926016521) (lf 16040452239) (lf 14966972615) (lf 17114800375)) (node (lf 46731190509587) (lf 136901614280857) (lf 120960574849172) (lf 3277077)) (node (lf 3959660571) (lf 9298023808194401632412) (lf 140202833862875) (lf 109960827043856)) (node (lf 26940786647049) (lf 113812943986823) (lf 139104396091565) (lf 117660629778496)))) (node (node (node (node (lf 4630585349) (lf 139652204838996) (lf 4630585349) (lf 4630585349)) (lf 483375) (lf 114912455614661) (lf 140203907735727)) (node (lf 6198790635083801870468) (lf 132503030849705) (lf 101553901283135817486237712) (lf 17114833147)) (node (lf 99516339658901) (lf 12819325083) (lf 16846135515) (lf 3309875)) (node (lf 4228046863) (lf 35738289143856) (lf 23757373539) (lf 138548666662936))) (node (node (node (lf 2617319431) (lf 138555109113976) (lf 2617319431) (lf 2617319431)) (lf 12685025453) (lf 5436448837) (lf 508966138500743216)) (node (lf 113811198713999) (lf 1378133375302656018) (lf 8265082710607389065360) (lf 139104999932092)) (node (lf 1677910023) (lf 68723839311917) (lf 139103322218653) (lf 3195211)) (node (lf 1351717) (lf 1459208065542299652) (lf 468430992672604198) (lf 1376296))) (node (node (lf 1122313) (lf 3154436111) (lf 6376005711) (lf 67076786634802)) (node (lf 10403094675) (lf 101716973625493) (lf 14430134419) (lf 3162371)) (node (lf 88520954929301) (lf 106115557138589) (lf 6510338135) (lf 3244399)) (node (lf 56627600613383) (lf 43435608825863) (lf 66528037642281) (lf 1572928))) (node (node (lf 84122371432583) (lf 62125695688745) (lf 16040714383) (lf 17114783959)) (node (lf 46731190542357) (lf 136901614182553) (lf 47834259308566) (lf 3227941)) (node (lf 119859250954395) (lf 4362592315) (lf 140202699612375) (lf 126453501706256)) (node (lf 468400752277356552) (lf 127008023109831) (lf 15906480301) (lf 136352327729216)))) (node (node (node (node (lf 9463472261) (lf 136353804124246) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 936859236700815496) (lf 131407143362735)) (node (lf 95117487743109) (lf 97318390276241) (lf 114912858284177) (lf 17114816699)) (node (lf 117110136316053) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 3244351)) (node (lf 106113677893785) (lf 4362567728) (lf 15839543492) (lf 1277980))) (node (node (lf 4765048839) (lf 11611185293) (lf 14027432133) (lf 132507124990160)) (node (lf 360314359609671692) (lf 102266662445202) (lf 8855446076609772716176) (lf 69826438225983)) (node (lf 5838659591) (lf 68723570810909) (lf 139103053652125) (lf 3178833)) (node (lf 1315079681447600132) (lf 112713432342661) (lf 1108016365720846502) (lf 123156577386536))) (node (node (lf 40133852209159) (lf 12819243183) (lf 5302181903) (lf 2023603)) (node (lf 14161207443) (lf 828761849185206420) (lf 5704925204) (lf 3252619)) (node (lf 101715631349909) (lf 139101174472861) (lf 69825364451415) (lf 3187075)) (node (lf 127005338443943) (lf 56630687948871) (lf 68727060930637) (lf 1835104))) (node (node (lf 110511187370119) (lf 26941055115281) (lf 62127843434569) (lf 16712122552)) (node (lf 46731190509573) (lf 1116998273120665752) (lf 122609976533143) (lf 3227943)) (node (lf 32987295203348) (lf 8523358271) (lf 1843297) (lf 85772107743256)) (node (lf 101716705222821) (lf 963883583378350214) (lf 62129856897103) (lf 117661166649416))))) (node (node (node (node (node (lf 1106053) (lf 139651399532616) (lf 1106053) (lf 1106053)) (lf 828759099802173604) (lf 57729796874311) (lf 69826438291503)) (node (lf 92919001325701) (lf 62126769446953) (lf 62128917192781) (lf 8523849851)) (node (lf 86321931657363) (lf 8254890043) (lf 1108007568553853078) (lf 3244331)) (node (lf 121508719763613) (lf 140200686117039) (lf 123710025212065) (lf 109961363914776))) (node (node (node (lf 13221601413) (lf 138553498501216) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 745549) (lf 1144045712428351662)) (node (lf 918828891648401540) (lf 132504104607913) (lf 114912724066449) (lf 68727664902204)) (node (lf 6641530511650192507012) (lf 33539064504349) (lf 121510733455517) (lf 3293509)) (node (lf 106113677861009) (lf 869299194305118368) (lf 1892455) (lf 123155772080156))) (node (node (lf 10134610055) (lf 8707709976289488437388) (lf 15906480325) (lf 132506990543024)) (node (lf 7674638247921714299016) (lf 32988906012708) (lf 6107619411) (lf 140203773386943)) (node (lf 1253401) (lf 106115557187765) (lf 9298167940976408625308) (lf 3162467)) (node (lf 11342749829) (lf 117111747289221) (lf 66528037642343) (lf 105565196386356))) (node (node (lf 40134925950981) (lf 16040452263) (lf 14966989007) (lf 1859763)) (node (lf 15944596496403) (lf 136902151184565) (lf 120960574963860) (lf 3178761)) (node (lf 828746454143238280) (lf 7084401006900703232156) (lf 8523604055) (lf 92368640737296)) (node (lf 1384489) (lf 12027736550504854511622) (lf 16175177933) (lf 2080894)))) (node (node (node (node (lf 1089541) (lf 131955623329876) (lf 1089541) (lf 1089541)) (lf 828759099802157192) (lf 468414498119122952) (lf 132507192058063)) (node (lf 110511187435657) (lf 91882494649641645491191824) (lf 62127843385361) (lf 8523833403)) (node (lf 117108525670547) (lf 12819341499) (lf 8255135771) (lf 3178801)) (node (lf 8117414157133615890572) (lf 139650796044462) (lf 1013431976714698912) (lf 126454038577176))) (node (node (node (lf 7231862348606289805445) (lf 139653412798566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315365933) (lf 1794255) (lf 508967238281003088)) (node (lf 9961593105863934074886) (lf 8855234388183685070992) (lf 123709085524113) (lf 139104127525053)) (node (lf 1237015) (lf 35738221977629) (lf 123709890928797) (lf 3293511)) (node (lf 864779649611399312) (lf 1613893) (lf 61029808136231) (lf 138548935098396))) (node (node (lf 13355901063) (lf 3288719375) (lf 8707854109071898083468) (lf 811091)) (node (lf 1204243) (lf 32988905898004) (lf 14698586323) (lf 1148555359906676926)) (node (lf 13745371906056) (lf 139100906021045) (lf 6510338139) (lf 3309933)) (node (lf 810742502202318980) (lf 1630279) (lf 66527500754985) (lf 131953475846196))) (node (node (lf 40134926082057) (lf 1450033) (lf 16040714439) (lf 16712130791)) (node (lf 46732801122323) (lf 106115288604825) (lf 1761367) (lf 3244315)) (node (lf 10404369013426366930962) (lf 9298010295745849426076) (lf 123710025162959) (lf 116557896908816)) (node (lf 468400752277372964) (lf 127008023060679) (lf 132507057627309) (lf 123158187999296)))) (node (node (node (node (lf 2483200005) (lf 123159664394326) (lf 2483200005) (lf 2483200005)) (lf 163831125229612) (lf 114912455614601) (lf 132507191861423)) (node (lf 7379382255801213173892) (lf 106114751783057) (lf 101553901350691461298487312) (lf 16980599003)) (node (lf 117108525703317) (lf 16845889723) (lf 14832853147) (lf 3178813)) (node (lf 6375858199) (lf 35738289143856) (lf 1892579) (lf 139648178307096))) (node (node (node (lf 4764803079) (lf 139654620758136) (lf 4764803079) (lf 4764803079)) (lf 11879686285) (lf 7315529805) (lf 132507192107217)) (node (lf 113261375774854) (lf 12550840499) (lf 8855378520966094717072) (lf 1139548160517701820)) (node (lf 5838675991) (lf 68723839311901) (lf 139103053717709) (lf 3244363)) (node (lf 29140078370853) (lf 1459212463857246212) (lf 495453140528185382) (lf 105564391079976))) (node (node (lf 13745036271623) (lf 7449468967) (lf 7449747535) (lf 2056439)) (node (lf 12013707411) (lf 103915996881045) (lf 14698569875) (lf 3187075)) (node (lf 101715094462613) (lf 139101174472885) (lf 69825498701903) (lf 3285391)) (node (lf 1324083581899038726) (lf 56630687899719) (lf 62129453998121) (lf 1638472))) (node (node (lf 92918464454791) (lf 35737416622097) (lf 8781650092566125265038) (lf 16577781975)) (node (lf 29138736029701) (lf 864792845361676440) (lf 51682885550102) (lf 3309861)) (node (lf 119859250946194) (lf 69823350956091) (lf 140202699579599) (lf 131951059927056)) (node (lf 92919941079177) (lf 118211393151111) (lf 1135039063399170220) (lf 138551351017536)))) (node (node (node (node (lf 10000343173) (lf 138552827412566) (lf 10000343173) (lf 10000343173)) (lf 12483674284) (lf 110514207752328) (lf 140203773255855)) (node (lf 95118293082253) (lf 132503030833321) (lf 132506252353743) (lf 16846119099)) (node (lf 99516339626117) (lf 1548349) (lf 123709890978005) (lf 3277119)) (node (lf 123705863938201) (lf 106115691421881) (lf 15839543460) (lf 105563585773596))) (node (node (lf 9597689991) (lf 15906218149) (lf 14832771277) (lf 132507124990128)) (node (lf 360314359609655304) (lf 1482805) (lf 1728595) (lf 69827176546398)) (node (lf 118207768879251) (lf 68723570745373) (lf 8265136760400524181660) (lf 3244369)) (node (lf 99517413531813) (lf 14295834821) (lf 1071983720075411622) (lf 126455112319016))) (node (node (lf 40134925950983) (lf 11879702671) (lf 7449862223) (lf 2056419)) (node (lf 12013756563) (lf 846776247694688404) (lf 46734747664404) (lf 3260675)) (node (lf 101715094446217) (lf 103915996946589) (lf 6376087639) (lf 3219847)) (node (lf 127004935774343) (lf 56630151012359) (lf 68727060930605) (lf 1884262))) (node (node (lf 110512261111943) (lf 62125695672361) (lf 62128917192783) (lf 16712122552)) (node (lf 46732801187861) (lf 1531963) (lf 1108007568553951430) (lf 3309863)) (node (lf 32987295203340) (lf 8523341883) (lf 6510329936) (lf 92369177608216)) (node (lf 97318121808009) (lf 1035941177416278150) (lf 62129856897071) (lf 123158724870216))))) (node (node (node (node (node (lf 1204357) (lf 117661971955796) (lf 1204357) (lf 1204357)) (lf 792726454291169416) (lf 44535120453641) (lf 13503521126143398363182)) (node (lf 110511187370117) (lf 62125695639569) (lf 53331750395921) (lf 8389615707)) (node (lf 99516071190675) (lf 8254906427) (lf 9076798001593970114710) (lf 3260715)) (node (lf 6936696433977169445004) (lf 105565935583406) (lf 123709958095056) (lf 116558433779736))) (node (node (node (lf 11074183301) (lf 139653010145376) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 181425459019852) (lf 1974385)) (node (lf 918828892453732493) (lf 132503030800529) (lf 132506252353741) (lf 8389607484)) (node (lf 7822122132367603810436) (lf 68723570860085) (lf 139103053766813) (lf 3342661)) (node (lf 123705863905425) (lf 869299194305052832) (lf 61029942616135) (lf 126454307012636))) (node (node (lf 11208351879) (lf 1433647) (lf 13758931085) (lf 1007715)) (node (lf 7674638256168252850316) (lf 32988906012692) (lf 5839151123) (lf 1148555360443678942)) (node (lf 13745439023113) (lf 106115557187741) (lf 1826911) (lf 3228003)) (node (lf 99517413499013) (lf 13758931077) (lf 62129454243913) (lf 109963242962996))) (node (node (lf 22541666230281) (lf 12819226767) (lf 16040730831) (lf 1728691)) (node (lf 29138736029715) (lf 101716973658265) (lf 117112082825364) (lf 3244303)) (node (lf 828750302635278472) (lf 9298023808194401697964) (lf 8523604047) (lf 1179664)) (node (lf 26940786663461) (lf 118211393167559) (lf 16175177901) (lf 109964048269376)))) (node (node (node (node (lf 1409359877) (lf 136353669906516) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 468418346611163144) (lf 132507192058031)) (node (lf 110512261177481) (lf 106114751783081) (lf 62128917192721) (lf 8255135803)) (node (lf 117110136283283) (lf 12685107355) (lf 549490837693284378) (lf 3211569)) (node (lf 1812127759) (lf 1581121) (lf 123709957996704) (lf 131951596797976))) (node (node (node (lf 1105927) (lf 138554572243056) (lf 1105927) (lf 1105927)) (lf 3984766962290204639244) (lf 14631420108) (lf 508967238281003056)) (node (lf 96216999387271) (lf 3959857203) (lf 132505178546321) (lf 139105000063196)) (node (lf 1677910035) (lf 68723839311925) (lf 139103322218701) (lf 3342663)) (node (lf 1008894837687255184) (lf 46734412161093) (lf 495453140528414790) (lf 139648446742556))) (node (node (lf 13356032135) (lf 7449485359) (lf 1695823) (lf 811059)) (node (lf 1543675923) (lf 103916265447589) (lf 14295916691) (lf 1148553160883421374)) (node (lf 1677901832) (lf 139100906021021) (lf 53332690001999) (lf 3342701)) (node (lf 1368103) (lf 47834058006599) (lf 57731273269289) (lf 138550545711156))) (node (node (lf 79791760533807327459983364) (lf 35737416622121) (lf 13893165199) (lf 16712130775)) (node (lf 15944596496389) (lf 136902151184553) (lf 51682885648454) (lf 3178789)) (node (lf 120407060603027) (lf 9298023808193998979228) (lf 140202833862871) (lf 117657408552976)) (node (lf 468396903785332744) (lf 118210990497927) (lf 16980484301) (lf 126456722931776)))) (node (node (node (node (lf 4630683653) (lf 126458199326806) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 114362699792580) (lf 140203773452495)) (node (lf 7379454313395251101828) (lf 132504104607919) (lf 123709085573321) (lf 16980598971)) (node (lf 99516071190661) (lf 12550824091) (lf 16846151899) (lf 3244349)) (node (lf 51681207468046) (lf 4362584124) (lf 15906660517) (lf 92369446043676))) (node (node (node (lf 2617434119) (lf 139654889193596) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 7315497029) (lf 132507192107185)) (node (lf 26939175854089) (lf 12148170899) (lf 8855446076609906966672) (lf 139104060407996)) (node (lf 47830433718279) (lf 33538661785629) (lf 121510330736797) (lf 3293515)) (node (lf 29139809902597) (lf 117111747322053) (lf 131407143297191) (lf 109962437656616))) (node (node (lf 22541129293831) (lf 7449600047) (lf 6375989319) (lf 2023651)) (node (lf 10403111059) (lf 846777897163571364) (lf 1744981) (lf 3195139)) (node (lf 101715631349911) (lf 106115557073053) (lf 6510338127) (lf 3342703)) (node (lf 1324114368627269638) (lf 47833655336967) (lf 66527500509225) (lf 1736788))) (node (node (lf 110510650499207) (lf 62126769446959) (lf 1712209) (lf 2039929)) (node (lf 46730922074117) (lf 1116998273120764072) (lf 122609976631495) (lf 3326245)) (node (lf 1286173) (lf 4362592303) (lf 1008928926708973774) (lf 138548129792016)) (node (lf 101716705222823) (lf 127007486173319) (lf 1957999) (lf 139650862661696)))) (node (node (node (node (lf 11074084997) (lf 139652339056726) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 114362699792520) (lf 1144046262788341966)) (node (lf 112710479126669) (lf 106114751766673) (lf 123709085573265) (lf 1144052860663316666)) (node (lf 117108525670533) (lf 35738222026805) (lf 139103322218715) (lf 3350935)) (node (lf 106113677893777) (lf 106115557171377) (lf 15168209060) (lf 109961632350236))) (node (node (lf 10134560903) (lf 12684992653) (lf 15906513101) (lf 1085498367919390896)) (node (lf 114910844690577) (lf 33538661834773) (lf 5839167571) (lf 69827176546366)) (node (lf 118207768879239) (lf 95507501207548606221221916) (lf 9298167940976811344028) (lf 3293521)) (node (lf 11611218085) (lf 117111478853765) (lf 1108012517094375590) (lf 131952670539816))) (node (node (lf 13745036271621) (lf 16040468655) (lf 7449731087) (lf 2056403)) (node (lf 14161240211) (lf 846777897163456660) (lf 5704810516) (lf 3293443)) (node (lf 6789122479188201341064) (lf 139100905971885) (lf 8523604059) (lf 3342715)) (node (lf 127005338427527) (lf 56630687883271) (lf 1639371844329504812) (lf 1966192))) (node (node (lf 84122371432581) (lf 35737416605713) (lf 53331750412305) (lf 16712122552)) (node (lf 46732801122309) (lf 4228358203) (lf 999917328870719638) (lf 3326247)) (node (lf 88521223397525) (lf 8523341871) (lf 794718) (lf 98966247473176)) (node (lf 101716168319113) (lf 1035945575865442438) (lf 69826572574799) (lf 126457259802696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ba41cc3d509dd 0x1f7a41dc3db0a9e 0x1b0241ec7dd0b8a 0x12fc278483f8d0a) (w 0x1a8c32484d89083 0xe0c1c2821c9087 0x211e32486c0908b 0x212603d80870015)) (q (w 0xb1a425c4470149 0xb8c16c484d81f2 0x19cc2ba84fc909f 0x196c33285ba90a3) (w 0x21562fc86be90a7 0x199c27081c305b9 0x196432f86c689c3 0x21662f186ae90af))) (q (q (w 0x34c0b8485b8d2a 0xc3c0ba40d382fe 0x13c20bfc189031a 0x434005485d8ca2) (w 0x218634986ae90bf 0x1402431c4bf09b5 0x45c00548658ce6 0x1a143534867820e)) (q (w 0x13fc32c850490d3 0x14162b683e709ff 0x21ae09183bf09cd 0x78a436c0f1058d) (w 0x178c3e7486f84c2 0x195435747cf8f9a 0xb9c17187b490e3 0x21d634986b290e7)))) (q (q (q (w 0x218243bc11b09c9 0x12ac2c348798bc6 0x21f61aa887490f7 0x14243fc5c50c61) (w 0xbb43d9488187de 0x1e04442c7d31107 0x22261f68502910f 0x13bc445c6490d79)) (q (w 0x1df41708782911b 0xedc271488f90e6 0x224e34986b09123 0x1a0244ac3ef09fd) (w 0x196c16c489785d2 0x226e14c821c9133 0x164244ec3b709d5 0x46c3eb489f8956))) (q (q (w 0x178c35b48a18f86 0x1f1417687b09147 0x46c409487390e6 0x46c40648a58fa2) (w 0x1d0c39b48a78f9a 0x22a610a84270e12 0x19f2455c6130439 0xadc16c467d8cde)) (q (w 0x2a457c10f115b 0x117c44648b1821e 0xfbc005445b88b6 0x2236309863c88bf) (w 0x1c2a459c3550d65 0x1392385c2150dc6 0x21141d148b58996 0x22e61b086b2916f))))) (q (q (q (q (w 0x139245dc6970439 0x14dc21748bd8a72 0xb9c3d948bf8a4a 0x10ec20f48c18f86) (w 0x8c410e48c3883a 0x14ec2f486b6918b 0x14dc08684ea918f 0x6a43e243b7876e)) (q (w 0x6a43f548c98f92 0xa9410648cb902a 0x6740cd87ec919b 0x234625f84dc919f) (w 0x18ea44ac5691129 0x1a5428d48d38bc6 0x235e297858691ab 0x10ba46cc5e30c79))) (q (q (w 0x194426e48db8a4e 0x1c26384821491bb 0x10ba45cc5331171 0x164423585110886) (w 0x5bc28d48df8b1e 0x4f4005416f89aa 0xeaa471c13f11c3 0x1a9a472c19b06b6)) (q (w 0x48c45848e78676 0x23a61e1842e9163 0x2a475c3bd09cd 0x582476c1190212) (w 0x14c21048ef811a 0x2340b348f188ee 0x23d61e484e691e7 0x10ec47bc43f0b35)))) (q (q (q (w 0x1e0417587c291f3 0x444082800a91f7 0x23fe088816891fb 0x19a2480c3bd0b3d) (w 0x1944163469d8d3a 0x2416068800a9207 0x1b1a483c37b0731 0x1ac3b049098d26)) (q (w 0x24363ac86d89217 0x782487c0030e0a 0x1c841da491183ca 0x244e21387310daa) (w 0x166c2cf823d0be9 0x8dc11e820c922b 0xd7c10e49178bea 0x243439a4919869a))) (q (q (w 0x13ba486c4270006 0x17bc2cd491b8aa2 0x247e2f7859c923b 0x248615c86970cd1) (w 0xd8e1a783630439 0x2d246dc53b11b5 0x1b8c370426384c6 0x1b8e07184de8dc3)) (q (w 0xeca491c04f03c1 0x1cc4492c6d50e42 0x42c4564927884e 0x24a634286a2915b) (w 0x136a495c6950cd1 0x17bc217492d81fa 0x3e432882c8925f 0x24ce18e83a69263)))))) (q (q (q (q (q (w 0x1a9a336c66d0cf1 0x12242c14935865e 0x118c2f6842e926f 0x18ea49cc6430c7a) (w 0x87249dc643046e 0xcbc1cd493d8d36 0x25062ea840e927f 0x53a4a1c5dd0d49)) (q (w 0x12242c04945826a 0x2526096814e928f 0x1e624a5c48f0b01 0x11dc2c1494d81e6) (w 0x25462ec86a2929f 0x192426d49538b3a 0x1b6c36c800292ab 0x1b6e32884da8db3))) (q (q (w 0x17644abc1b30b45 0x256e36d82c892b3 0x25761308259074d 0x167c2ec83ad1085) (w 0x15642bf495f8b3a 0x258e18e86a692c3 0xf2a4b2c067029d 0x134434e49678876)) (q (w 0x25ae01581cc92d3 0x52a4b6c70b0ead 0xba43e1496f825a 0x25ce21b86a292e3) (w 0x1cc436a874b0bbd 0x3e43e14975884e 0x25e615b800a92ef 0x1afa4bdc1db0439)))) (q (q (q (w 0x12244a0497d86e2 0x243e48782149283 0x25e616c81cb12f1 0x160a4bfc4450795) (w 0x3e44ad49818916 0x3e432582c69307 0x137a49ac935065e 0xae43344985875a)) (q (w 0x2626244840a930f 0x1a8a382c7050429 0x10324c5c4db0c92 0x1cd4213498d80da) (w 0x263e1a2821c8e6b 0x26461ae834b0439 0x13644c9c6490d4d 0x17ce2f9859c932b))) (q (q (w 0xb224cbc2390399 0x8e416c499991ba 0x267607c82c89337 0x253233dc2ef0cf5) (w 0x37415d494d81f2 0xaee04e824481bb 0x267e244848f0ed5 0x1b024d0c5f10b39)) (q (w 0x1b4c00149a38c96 0x249436946d58daa 0x1a4c36446d38006 0x269609a814a924b) (w 0xe5a4d3c06302a1 0x154c40f49a986f6 0x26b6010800a9357 0x2a4d7c4cf0015))))) (q (q (q (q (w 0xf242cf49b18396 0x26d6015800a9367 0x16024dbc0f502a1 0x192c35349b98aa6) (w 0x21924dec2c71377 0xf2427549bf8a8e 0x270e1de84209383 0x218a4e2c3bd09c5)) (q (w 0x1fc06149c781fa 0x272e4b5859a9393 0x181a4e6c0fd058d 0x132c28049cf92da) (w 0xc6418b866893a3 0x27561bd86c093a7 0x275e2ee83390d49 0x15fa4ecc32f1351))) (q (q (w 0x2644e449db8aa6 0xd9e18783669393 0x263a4eec09102d1 0x72c16d498f86a2) (w 0xda410c836e93bf 0xdbe26584e686d3 0x27524f0c3350735 0x10fc31e49d58aca)) (q (w 0x159427a49e38c86 0x19342d749e587aa 0x263a4f4c4f313cf 0x27ae1d483a5052a) (w 0x218a4f6c0f30f35 0xa7c42249ef81e6 0x16824f8c3a50756 0x8c416b49f38cca)))) (q (q (q (w 0x27d611b86b10cc2 0x16fa4fbc5f90d79 0x15b427e49f98b2a 0x13442b484fc93f7) (w 0xeac11882de93fb 0x1b4033876a93ff 0xd1c1ab821c8ed7 0x280e0d183aa9403)) (q (w 0x632502c5430b0d 0x18144544a078476 0x19342d94a098c06 0x283614b83a89417) (w 0x1642507c6470b5d 0x284e2978a118942 0x163a50ac6850d79 0x15b42c74a17893a))) (q (q (w 0x14842c54a19893a 0xf342e14a1b8ad2 0x59c00e8162943b 0x288608982de943f) (w 0x13d2511c2590751 0x12ac3214a2587aa 0x7400f82de944f 0x175c2e687fe9453)) (q (w 0x28b62ec85a09457 0x202a517c5e30d61 0x20fa518c80d0bf2 0x96c4624a338aca) (w 0x28d602185be918b 0xb6416f82b51189 0x46c2734a378756 0x28ee2fc8a149473))))))) (q (q (q (q (q (q (w 0x16fa51ec66505ad 0x12342084a3f8ce2 0x290e33282da9483 0x1b22522c4cb1471) (w 0x10fc2c84a4784be 0x1b8637080029493 0x16fa525c56f09fd 0x1042526c5950cea)) (q (w 0xf542da4a4f80d6 0x294e2f2864094a3 0xb6a52ac3f1083d 0x15bc432499b9336) (w 0x1c002814290cb 0x29662fc862e94af 0x1dd252dc5f70da1 0x21a252ec2850506))) (q (q (w 0x8c0c64a5f866a 0x298e34186b494c3 0x1b22532c68513a9 0x12ac20f4a67927a) (w 0x24002812694d3 0x29b629584e494d7 0x29be1ac83490439 0x29c610b821b06d9)) (q (w 0x139a539c5950b71 0xa1c3f84a758042 0x1a1435f4a778ed2 0x1f8c19a879a94f3) (w 0x1b2c309893c94f7 0x176c4934a7d8d9e 0x175c2e9880094ff 0xd4415083aa9503)))) (q (q (q (w 0x2a1632e85a09507 0x28dc1d24a878d5e 0x19543674a3786aa 0x9442546cd8d9a) (w 0x11e02382628d9f 0x372131c66f0cf1 0x6644e440dd862e 0x212e09a89e4862f)) (q (w 0x116a4e4c35f13e9 0x1b7c001445b8ac2 0x1b5e36b80028dbf 0x852001c6dd0005) (w 0x1c0c10a46dd8e02 0x85638382148e03 0x109a159c7130565 0x1ccc21347038e62))) (q (q (w 0x1c4e39b84268e0f 0x1322213c739084d 0x1d1c2c944c98e82 0x1cce3a485928e63) (w 0x1a422c9c7450b25 0x1d6c36e46918ebe 0x1c0e3ad87028dbb 0x1bc22c9c75b0b25)) (q (w 0x1d7436b46f18eba 0x1c063ae87008daf 0x1bca383c75d0e0d 0x1d6437d46f38eb2) (w 0x1c8e3ac87228df7 0x1cc2395c7590e55 0x1d5400147318eb2 0x8563aa82148007))))) (q (q (q (q (w 0x1cb2392c7430e49 0x1d0c39f472d8e86 0x1b7e3a186de8e6f 0x1bda389c7430e25) (w 0x1c7c37f46f78e3e 0x1c7e51686aa8dff 0x1eb239cc571085d 0x243a39fc32d065e)) (q (w 0x6dc3a0c2b1055e 0x270a3a1c2cd058e 0xf0421047458956 0xcb41cd47478956) (w 0x1a5c14e83648e93 0x178c35b86af0c8a 0xad42f3836a8eab 0x290c16f82db0b3a))) (q (q (w 0x129c31d47598386 0x15ac39c475b8bca 0x1d7612086b28e73 0x1d7e0e182b705b5) (w 0x18f24fac32d1351 0x9a41c34a898c16 0x2a2e34989090d96 0x13d426383d70db1)) (q (w 0x15743894a8d89e2 0xdec3f24a8f8ac6 0x2a4e14483989523 0x2a5619783350f31) (w 0x15c454bc49d0b0d 0x2a6e4d788769533 0x2a762e8848d0c65 0x16ec2f381db1279)))) (q (q (q (w 0x19c43058a890d92 0xe141d44a9f8b2a 0x96c13380c09543 0x130c260890c9547) (w 0x2a9e2a38506954b 0x22ea554c8dd058d 0x22ee35b86b3046e 0x243e0e881d3121d)) (q (w 0x872555c6930d95 0x141a556c29f052a 0x12142134aaf87da 0x3bc0a84ab188fa) (w 0x2ad62a6857e9567 0x178255bc2850735 0x136a55cc7130e9a 0x152c2bf4abb8982))) (q (q (w 0x2afe3398aaa957b 0x2b06074812f0295 0x1aca561c573085d 0x85438c4ac58d2e) (w 0x1baa1a1c3430e33 0x111c05446eb8006 0x2b261f58418958f 0x2142565c4490d65)) (q (w 0x14d44484acd87ce 0x39607286de959f 0x2b4604c80830195 0x160a569c5d90c59) (w 0xdf43604ad5890a 0x164099814e95af 0x2b6e036814e95b3 0xcfa56ec5f90c59)))))) (q (q (q (q (q (w 0x1a9a19fc6dd0e2a 0x2b7e19487158d12 0x1afa570c6730da1 0x1b0a571c24b049e) (w 0x1c32572c24b049e 0x1cea386c28d0dba 0x1cee24987038e06 0x2b9e33a83ed09f9)) (q (w 0x1c52574c2230d55 0x1bac0814aeb8646 0x1bae01c85b28207 0x2bb603080f702a1) (w 0x2bbe1aa83530f59 0x1c42375c0370dd5 0x182c3214af18db2 0x2bd648c82dc95e7))) (q (q (w 0x2bde16e86610d65 0x2be61ba868d0d81 0x16e257dc60b0d99 0x2bfe3058afd87da) (w 0x1aba580c31d072d 0x1b42074b038bb2 0x40e0678102960b 0x181a574c22515d1)) (q (w 0xddc1cc4b078ea6 0x2c2e34686be9613 0x224a586c6111211 0x10d442145eb8bd6) (w 0x9e43844b0f8866 0xc744344b1184de 0x2c5632e86d09627 0x141a58bc10f11d5)))) (q (q (q (w 0x130426c4b198996 0x2c764228a7c9637 0xa8414b884514cd 0x299c30589e294cf) (w 0x132c5734b1f8c16 0x2c861f6841e95cf 0x2c8e24c84a3085d 0x1b62592c6970d61)) (q (w 0x2b6656c8ac115da 0x1c4a593c3ad0819 0x53a594c5550a96 0x121c2c14b2b832a) (w 0xa8414b821c890f 0x2cbe33082da965b 0x2cc609683cd0a0d 0x21aa599c3e7085d))) (q (q (w 0x9940f04b358996 0x105a0f0c5bf0b72 0x139a59bc41f0042 0x9a43104b39821e) (w 0x2cf655f89091677 0x1062565cacb1125 0x20e04183bb094a 0x218259fc4d30015)) (q (w 0x19e25a0c5e90a6a 0x16c0a74b438cd6 0x2d1e3418962968b 0x136a13ac2751611) (w 0xec1f04b0981e6 0xecc392874c87c3 0x5c5a5c5df1693 0x81a5a6c4db045a))))) (q (q (q (q (w 0x78c1034b4f80a6 0x115422885ae96a3 0x2d562ab858096a7 0x2bfa5abc57309f9) (w 0x17dc2d84aff8ce6 0x1a9c34186470da2 0x2d6e19786a496b3 0x14fa5aec46d07f9)) (q (w 0x160229fc5450856 0x6c05445458916 0x163a00dc0c70192 0x86c1c54b5f892e) (w 0x11ac1ff43898712 0x2d8603d800a8717 0x2d8e043811702d1 0x27fe422835113fd))) (q (q (w 0x25a5b2c52b09d5 0x58c0b3812b0012 0x182c5334a1f943e 0x10c1fe4b678ce2) (w 0x2da628085030ada 0x28d25b5c5d90b45 0x17943224a358082 0x44403f816896db)) (q (w 0x17ec1e885ae96df 0x2dce2fc86c296e3 0x2a0c5bac8450749 0x1edc2e587bc96ef) (w 0x58c01f816896f3 0x2df6521859e96f7 0x20e25bfc6570b3d 0x7242ce4a0b9416)))) (q (q (q (w 0x17443df4b818bce 0x2e162cc84e89707 0x2e1e33086670d6a 0x166a5c4c5950b39) (w 0x132c2814b8b8b2a 0x42e085800a971b 0x21d25c7c3bd09d5 0x1af25c8c35b0a72)) (q (w 0x4dc3704b938bfe 0x109c5468b958262 0x116c2304b978e6a 0x11862ff83cf08b7) (w 0x138a5ccc6f30e69 0x1a45204b9b8996 0x2e7e29586b6973b 0x42a5d0c4ab0c89))) (q (q (w 0x2ba41cd410b823a 0x12ac2c74ba38666 0x2e9e2ca8668974b 0x2ea6271802909c9) (w 0xb7c16c82b71369 0x2eb6078814a9757 0x13aa4f9c9f305b9 0x16e25d7c11f077e)) (q (w 0x2ec6338861707d2 0xb9c5d9c1c305bd 0x19c430586c6976b 0x286050817e976f) (w 0x18445dcc5710d99 0x2ef61e084189777 0x140a5dfc4ed0285 0x8f40e64bc18cea)))))))) (q (q (q (q (q (q (q (w 0x2f1615288e49787 0x22225e3c09102c9 0xd6c35948898cea 0x70c17082de9793) (w 0x1a4c1ac86b09797 0x17bc35a4bcd8be2 0x2f4624f858e979f 0x2f4e280846b0a05)) (q (w 0x1ada5eac66f0a01 0xb9416c4bd78bde 0x2f6e178867c97b3 0x2f76272844309cd) (w 0x1b2a5efc2830731 0x1a0218cc3190626 0x68c2c64be185e2 0x2f9629484ea97c7))) (q (q (w 0x2f9e27e804d0a01 0x2f9a5f4c3f509fd 0x16725f5c66f0996 0x151c2c34bed8bc6) (w 0x196433c4bef88ee 0x53a5f9ca6d17e3 0x2cec3654bf580d2 0x2fde3358b3b8d8e)) (q (w 0x22f25fcc4cb159d 0x2ff62658bfb822a 0x1aca5ffc4990841 0xd545e54c018cbe) (w 0x30161f8841c9807 0xfc42ca81dd147d 0x195432f8be6947f 0x292652486b6980f)))) (q (q (q (w 0x2e3a604c1a90b15 0x12842c44c0b8a5a 0x12841dc8418981b 0x30462fc8a78981f) (w 0x382609c11b171d 0x4f408382b709a6 0x141444a842e81c3 0x30562b78586912b)) (q (w 0xea260bc4cf09c9 0x2c9260cc20504c2 0x96c3204b258bc6 0x15b409f8be89837) (w 0x1d1e043874697d3 0x4fc1f78c0f1129 0x38c0b0489580f6 0x307612185f4981f))) (q (q (w 0x167a60fc4cf11d5 0x15a446a4c218b2a 0x15ac34c851a91ab 0x119423386cc9847) (w 0x309e1de8416984b 0x1aba5dec0871779 0x10ec21f84e30cbe 0x30ae04384189853)) (q (w 0x250a616c1a90b1d 0x123431849438666 0x9042fa4c2f8512 0x30ce2688be69863) (w 0x222261ac2850c61 0xd84451488989a6 0x1a4c1b08a2e986f 0x30ee24c86429873))))) (q (q (q (q (w 0x309e1f38499184d 0x106261ec6150c79 0x4fc27f807b08ca 0x31063088642987f) (w 0x13f247ac11911e9 0x7741044c4387fa 0x311e08d88b4988b 0x1402624c3bd1735)) (q (w 0x198c2cd4c4b89a2 0x167c5e1859a989b 0x1082627c6631787 0x42460f4c518956) (w 0x315603d816698a7 0x108262bc5d90c65 0x14ac2714c598122 0x3176295886098b7))) (q (q (w 0x1ada62fc11b05b5 0x41c16d4c61861a 0x2440b34c638386 0x2c362b88b0c98cb) (w 0x2cfa633c59515fd 0x19d427f850107f2 0x70c15a82d6967f 0x226e147889a98d3)) (q (w 0xffa635c4bf09e5 0x105c210846d0086 0x31be33885b898db 0x16742cd823912d5) (w 0x31ce1b0879c98e3 0x16bc2d9825503a9 0x31de2ed86a298eb 0x1b825b8c5c716e1)))) (q (q (q (w 0x235263cc0ed01fe 0x10ba46ac51f09a2 0x31f624b8c7b8942 0x31fe2e585d11051) (w 0x1abc120830d0439 0x741014c818d66 0x1d041634c83804e 0x19cc2688b568e83)) (q (w 0x321634288e696af 0x13c2643c3390d4d 0x322e25f8c89826a 0x22424fcc3ed13f1) (w 0x11441f148918a52 0xdec42384f0991b 0x1b44a24c8f8aca 0x324e1d685a29923))) (q (q (w 0xe6264ac335072d 0x4d46474c9786e2 0x222e44584f09933 0x311a64dc06702a1) (w 0x199c16d4c9d8a56 0x328626588ea993f 0x160a651c6711249 0x165457e4ca5891e)) (q (w 0x329e21b840a95fb 0xea233ec2eb0cf9 0x154435e4ca98352 0x133c58b4cab8d0a) (w 0xb841a28c68962f 0x263c4228a0c995b 0x57a506cb771506 0x184461d4b7780f2)))))) (q (q (q (q (q (w 0x32be1f885be9877 0x582658c61314dd 0x30045364cb38122 0x14e44514cb58a56) (w 0x32e62328590996f 0x160265dc5510afd 0xf3420e4cbd88ee 0xbb40428168997f)) (q (w 0x222609e88889983 0x1912661c02b0795 0x2712662c5e9094e 0x14bc5244cc78a56) (w 0x69c258858e9493 0x332e2658a6c9993 0x1392666c52d1169 0x12b45684ccf8a5a))) (q (q (w 0x112c60e4cd18342 0x2f562658bd4983b 0x318a614c43d1851 0x148c42d4c6385ce) (w 0x2b2e3498aca99a7 0x2cf258fc671163d 0xa3c60c4b3d8ce6 0x11862b084609833)) (q (w 0x12e266ac6710d95 0x170225cc4bb0852 0x318a25dc5bd0cae 0x11ec23045bd856e) (w 0x39607780e488c3 0x2e12077c533186d 0x1acc35b8af70cbe 0x4841b085390b83)))) (q (q (q (w 0x2de65158b7895ef 0x1dae3b5890b0f09 0x242e0e9805903dd 0x1ada5c2c5330f39) (w 0x43c3af4c37888a 0x335e2218cc298c7 0xf54263813109e5 0x2bc6578828a99b3)) (q (w 0x332266dc3d50b5d 0x193426d4cdd8ade 0x33861ea84f299bf 0x338e33984d10a0d) (w 0x1362672c6d309b1 0x1ba40804ce792e6 0x8840dd41018daa 0x4f408381628dd3))) (q (q (w 0x33ae0d4816899d3 0x26aa676ca431365 0x122c40049ab8ab2 0x32e42c54cef891e) (w 0x19cc2b785069973 0x129c298858c99e3 0x92412a863099e7 0x2e4e3248b9299eb)) (q (w 0x13fa264c50b0991 0x13fa285c04b009e 0x27f267bc03f0086 0x1af267cc67507da) (w 0x222a67dc68b0ab6 0x13c267ec1350aca 0xf8a67fc1350aba 0xabc4264d018e5e))))) (q (q (q (q (w 0x12a424f842e909b 0x34162f886ae9a07 0x65a683c6fd03a9 0x19644e24d09815a) (w 0x343663c84269a17 0x8c611e82310c7d 0x1c4687c6d50dc9 0x6e436f86f49a23)) (q (w 0x1c1437d81d49a27 0x3456244863083ab 0x345e2f484a30c75 0x10ba501ca011405) (w 0x67c1d34d198a22 0x34765e688449a37 0x347e25585e30c89 0x14f261bc443186d))) (q (q (w 0x348635886b70d2a 0x28b2658ccb11249 0x6a42c84a2d8cca 0x90c120818c9a47) (w 0x4fc67b81609a4b 0x142c67b88809a4f 0x26c0604881827e 0x2d8a694c07f155a)) (q (w 0xb1c3e84d2b85c6 0x34b6353864b0d0a 0x34be2b083cf09dd 0xf541eb8c790e65) (w 0x85c10d83649a63 0x34d609986d89a67 0x26f269bc0cf0201 0x90c0534d3981fa)))) (q (q (q (w 0x273619689cc8487 0x5a269dc3af1219 0x34f61e580210052 0x34fe1df811909d5) (w 0x322250ec1cf1439 0x13c2dc4c898aca 0x1cac1f14d418b76 0x3440b4472b8e6a)) (q (w 0x1a40a84d4382ce 0x351e07c814c9a8b 0x22a24c2c9850b45 0x193c66d4d498bba) (w 0x35361ea840a9a97 0x1b226a7c1ab0b21 0x6cc6494d518ce2 0x34063708d009927))) (q (q (w 0x5924e5c9cb0b39 0xe6a6a9c13d0212 0x23f40b04d55863a 0x132c62d4d578332) (w 0x14ac2658ba89ab3 0x35760fd859c9ab7 0x1c2a6afc0f91349 0x243a6b0c31f0656)) (q (w 0x22a26b1c2af0562 0xf545054d658666 0x343e687806e9417 0x1a8a6b3c6f30e09) (w 0x4b46074d698d0e 0x303e25f884109b6 0x7ca6b5c65b05ad 0x13c1fe4d6d80da))))))) (q (q (q (q (q (q (w 0x35c62fe88a89adf 0x1bf26b9c6850d49 0xb326bacc750dbe 0x79c2d84d778366) (w 0x20e43268cda9af3 0x35f607c8aa89af7 0x59a6bfc11502c5 0x1241fe4d8180e6)) (q (w 0x36161bd8c109b07 0xb126c3c0e71219 0x180c35e4d89855e 0x1b743a54d8b8aaa) (w 0x125638184948e97 0x1c12381c3751615 0x2b6439a4d8d95b2 0xbe615e82f89b1f))) (q (q (w 0x16226c8c06d0821 0x19d457e4d93895a 0x1a2419386a495fb 0x365e14083949b2b) (w 0x18b26ccc5f919f9 0x23426cdc631044a 0x115c2054d9d875a 0xdd43844d9f88a6)) (q (w 0x283c42a4da186f2 0x369625f8ce69b47 0x16c24e0c11f1381 0x95c2d84da78c8e) (w 0x8b43194da984a2 0x35fe0cd8d7e9b57 0x36b64e686511259 0x5326d7c0ff0db1)))) (q (q (q (w 0x7c26d8c059026e 0x114c3184db38076 0xcc46d04db588ba 0xe469b4db78736) (w 0x36e625f884109de 0x36ee58785db0c65 0x13bc6dec4591429 0x32342774dbf8ac2)) (q (w 0x13cc02c8db2991b 0x1a9a6d9cb950dc2 0xd546394dc18d0e 0x7cc12481d698e7) (w 0x14c42174dc383de 0x7ca6e3c5211b8b 0xdc453c406780ce 0x372e01d81ee9b93))) (q (q (w 0x373609b805909e6 0x373e41380ef1061 0x6ec0f8820f03ad 0x370a0ebcdc30dd2) (w 0x1ba46e6420f8dfe 0x1bfe37b8db30dc2 0x1b7c37c86f503ad 0x373c3d74db38dae)) (q (w 0x1ba40f84dcd906e 0x30ec2174dcf83de 0x1074029814e9ba3 0xeb427983cd0faa) (w 0x109a6e9c4bf09b2 0x33fc26c8dd3075e 0x3a437f84f308ae 0x4d425f82bd01ee))))) (q (q (q (q (w 0x1b4a37fcc8b10c6 0x34026e9c0130806 0xa243194dd593ee 0x1bfe37f87b29baf) (w 0x2be45888db70731 0x1c6638c83409b6f 0x162a6ecc5ad0d85 0x37760d18ddb8a66)) (q (w 0x1bfe37f897710c5 0x194a6efc4ab082d 0x15ac2174de18b52 0x16ac10787329bc7) (w 0xf3c486420f83de 0xd541d547338762 0x379e3498bc89bcb 0x37a6007801503e5))) (q (q (w 0x1bec6e1837b1bb1 0x7bc13782790e0a 0xe400780151bd2 0x1f6c45c879a9bb3) (w 0x1f4a6f4c7e50d26 0x13bc01c86df1b6e 0x303e0298c0e9bd7 0x13bc01c8deb1a6d)) (q (w 0x210406784d9002e 0x12fc37f82bd10c6 0x37b612b87049bd7 0x285441f8adf067a) (w 0x6a451b4def90d2 0x1e043ed8df185c6 0x9c613887049be7 0x37d617181a91bc9)))) (q (q (q (w 0x218c07186ff1be5 0x37bc3c94df79bd6 0x4b40d481629bf3 0x2ba46f64dfb9082) (w 0x209450a883f15be 0x21a43f14ded9bf6 0x7cc0d982df063a 0x4b40d4815f00a6)) (q (w 0x37bc4124dfb85c6 0x37e41718ded1bf6 0x12fc27780390db2 0x34dc6f58df71082) (w 0x136427780170072 0x1bfc25f8841019e 0x37ae15e886301c6 0x37b60da832b0599))) (q (q (w 0xcac0f682550e09 0xdec1ca86c30586 0x3b436c86df1622 0xe426d8def81fe) (w 0x1dfc42084bf09de 0x37ac37f878315f2 0x34dc36f8db69bef 0x2be406780391bb2)) (q (w 0x37ac37f88630f8a 0x36de42084bf09de 0x109a56bc68d15ad 0x1b0c36084590d16) (w 0x37e611281f29bb3 0x1b0c45186010fe1 0x1c14123837f06c6 0x268a6fdc533036a)))))) (q (q (q (q (q (w 0xd0438282c506fe 0x227c3f849a38e2e 0x7cc1ea827d0fce 0x2b5c6fd89a31b86) (w 0x1e744678533181e 0x210425f84ef0072 0x37ba4d1c0fd0d42 0x1b644d18af995f2)) (q (w 0xe407686d70df2 0x3fc42084bf09de 0x1a2c32949a390c6 0x12fc1d787331a62) (w 0x2be43f64c0f81da 0x37dc6db88631346 0x210425f84ef0072 0x2be600b8db29347))) (q (q (w 0x1e026d9cdeb0f85 0x228c3ef4db78dfe 0x1e7c6ef87a89bd7 0xd6c2998dea9bdf) (w 0x340456e8deb9bde 0xecc2118433086e 0x3f41e683ad181e 0x31e439380ed01fe)) (q (w 0xe416084d915bb 0x37be42084bf09de 0x37de20183d51b85 0xecc6f584231ba9) (w 0xeb456e864b1bee 0x1be439380fd079a 0x31e407680ff0dae 0x210425f84ef0072)))) (q (q (q (w 0x218c25f8def09b2 0x375605d8d0e95bb 0x1f6c6d98add1345 0x116428787349347) (w 0x20fc50a8ce70322 0x3b436c87e30d0a 0x13bc01c886301fe 0x268c6d98841097e)) (q (w 0x2b7600b84d89347 0x1b024d1c57f1345 0x1f7a6d9c68d05fe 0xd8c43a4deb90f2) (w 0x182c2ca8c6e9bdf 0x2c441bb83949bf7 0x343c0f94dfd8e0a 0x1be458882751bee))) (q (q (w 0x1b6436b86df0e0a 0x1b646fe4dff8072 0x67444f4dfd8dbe 0x1e6c1ad87d29c03) (w 0x9f413987049c07 0x9c613d827084fb 0x1ea213dc5e30b45 0x37f2702c8230a66)) (q (w 0xabc15f8b11045e 0x2e143f64dfd8dbe 0x92468781ee970b 0x381e36c870504e2) (w 0x1c126c4c3271b11 0x7c2704c37306ee 0x65c05582531a1e 0xe4c19081790e0a))))) (q (q (q (q (w 0x1f7a0bcc6d91c12 0x2be21c9c7d51bbe 0x1c1257cc3d50806 0x63c0be833d0652) (w 0x7b468781d10176 0x1aa2705c6d903e6 0xe5a194c6890652 0x6d41618e0d9c12)) (q (w 0x2c441ca4e0f8db2 0x194c3998e090d1e 0x37dc0da82c10586 0x1b6425f8d31075e) (w 0x3fc36b86f90dbe 0x383e0678e0e9c23 0xb14195831f1bfd 0x10dc21c8e0f1bfa))) (q (q (w 0x33c07f8e110da6 0x37f625f84d90072 0x37fe1288253032d 0x936126824b032d) (w 0x3422707cdff03da 0x2ea707ce0f0702 0x9340f88d0f0156 0x1bb4487870502da)) (q (w 0x7c2055c0390db2 0xc2c2d5818f1baa 0x2b26eac0390ca6 0x16c40f48197017a) (w 0x1b9c6ea86470612 0x84c01c8d010db2 0x343c2d581f0815b 0x64c18380bb0ca6)))) (q (q (q (w 0x34043198609015a 0x3422056c2130072 0xc241838609050e 0x2f610986530b62) (w 0x2e40c9818f0615 0x191c2d4862d051a 0x2b40f381eb017a 0x7b2055c0ab0426)) (q (w 0x383a056c90f1c0e 0x5b4056822f04e2 0x1b9c38d82af057e 0x7b205cc6d90dda) (w 0x1a4411186530b56 0x2dc0cb40bd8682 0x83c2d58d0f03da 0xc1417f83030ca6))) (q (q (w 0x9346ff81f082db 0x194c286868f0e0a 0x37dc39981b50582 0x12fc2018d31075e) (w 0x3fc36b86f90db2 0x2aa0c9c0cf0072 0x1d5c0da82c10586 0x340436c87110dce)) (q (w 0x2f2055c0cf0072 0x1b6438b80ad0672 0x2ac05c82c502da 0x10cc21b84391a02) (w 0x64c3698423084a 0xe407f8c7909b2 0x12fc2778dfd019e 0x268c37f80fd1082))))))))) (q (q (q (q (q (q (q (q (w 0x2be426c40ab90c6 0xc841cb40b9897e 0x5e47048b11017b 0xe6a0b6c6df0db2) (w 0x5b40bcc2790662 0x13bc01c80cf1b72 0x2e456e8841097e 0xe443180cf0dfe)) (q (w 0x2ac42084bf09de 0x2ec0c7817c82db 0x194c2d581f11a1e 0xacc3558d010d22) (w 0x8a421184250866 0x1b4c10882270456 0x1b7c37a86e10376 0x224a0c9c4bf0072))) (q (q (w 0x5f46f9831d0f9e 0x2ec705818f0fc6 0x10dc21c8d010c66 0x343c36984230866) (w 0x1f943e9803903e6 0x1bd4374418f8326 0x83c32941938dbe 0x9c45748d0f0d22)) (q (w 0x1b6437082b31c0e 0x16b431641e78dbe 0x1c44687828d1b9e 0x7ae36f86f50db2) (w 0x65c32980b7041d 0x5f417f8301060a 0x844109816b03d6 0x10dc21c8d0103ce)))) (q (q (q (w 0x1b4c21184250866 0x2e426c818f0326 0xe406780e31b72 0x2b7442084bf09de) (w 0x12fc43189a30dfe 0x1aaa05bc16d0156 0x10cc2be40b9886e 0x5c0678af90da6)) (q (w 0x210426c84ef0072 0x2ac43180b7097e 0x1f1457a87f48157 0x5ae17182de816f) (w 0x228c18e8d77150d 0x103c1d9416d8bc6 0xebc1eb873282fb 0x242418688aa831f))) (q (q (w 0x166c11c865714fa 0x1a4c51785e304f6 0x38141d685470327 0x13642a980fd1bd6) (w 0x4ec63c4197897e 0xebc0c7842709e6 0x15740f3c0ed097e 0x83e26c81eb8ac6)) (q (w 0x12fc0ce8ba51006 0x84e07e87ad0a8e 0x20bc10985531049 0x2ac43181970f26) (w 0x1a5421741978dfe 0x1634357849d0427 0x8a6299819d19e6 0x178c11489ab104d))))) (q (q (q (q (w 0x1e5441b88310f5e 0x13b443180fd032e 0x65e05585470dfe 0x372a114c5331c01) (w 0x8be09d84f3006a 0x158c2ae842718f2 0x1594055424d897e 0x10dc3194197832e)) (q (w 0x7ac49382718866 0x13642ae80ff1b6a 0x12fc14284db097e 0x13ca0cbc1970156) (w 0x14cc3ed428d8276 0x1f94701879b10ea 0x154c43180fd0fc6 0xb320cbc1970156))) (q (q (w 0x65a159c1b5066e 0x35420cbc0ab0aca 0x10dc12643018c16 0xb0415f864b0d52) (w 0x93643184bf09b2 0x19c42ca860b0b75 0xc0e16186aa8583 0x7b403782530175)) (q (w 0x1c240568e071b86 0xc0c16283270672 0x1be436a86e50dbe 0x10cc21b84390dae) (w 0x31e439381eb0766 0x218c12680ed01fe 0x3fc0f5892680df 0x9f42ef86aa815b)))) (q (q (q (w 0x164c3a686530d12 0xecc39087250e46 0xdc20781f10b6a 0x114c22e84f30062) (w 0x6d407f80ad08ae 0x2e425f822f0586 0x1bc11782c31b82 0x65c43184bf049a)) (q (w 0x12fc26c86ff0156 0x338420181d680df 0xf5c14640ad89e6 0xecc39286f48177) (w 0xc401b840f1b9e 0x422b845309e6 0x373c01b84f2832f 0x249c37a83d700ba))) (q (q (w 0x65e00081970e26 0x24320ebcdeb1b99 0x9362ae8563032e 0x209c418887b1009) (w 0x3ac12683af1bd6 0x1f8c00b84bf03ae 0x1bf405641d78a8e 0x65c49380cf0dea)) (q (w 0x158c00b824d151e 0x64c3ef40ad8aba 0x10bc236863a819f 0x147c2f184ab1bbe) (w 0x33c4138831100a 0x75c0568431075e 0xeb43f18547097e 0xa1413880ac819f)))))) (q (q (q (q (q (w 0x12fc26c87c3019e 0x1f0c6f987d2819f 0x33e07187e3019e 0x1f520c9c65d0b35) (w 0x15940674197974a 0x218c03780ab0dfe 0x2422067c0ab0aa6 0x1fda0ebc6710c32)) (q (w 0x9363ca88271be2 0xb8c0d489ff0749 0x9c62f881cc84a7 0x1f42146c2850c65) (w 0x8ac0dd424d849a 0x7942a980aa8607 0xc1e1718780860b 0x263a184c22d0bbd))) (q (q (w 0x6a412983a904be 0x65c3ef425385c6 0x8ba0cbc7db0352 0x9f437986d90376) (w 0x1bc25f8dbb15d2 0x65c3c041bb83ca 0x10dc19481bb0fa6 0x1bfc03780ad075e)) (q (w 0xc140f280ab0a8e 0x12fc26c80fb01d6 0x66c0d487a481d7 0x27fc12986cc81f7) (w 0x1f943ed878101f6 0x15943e187d3060e 0x151c03786ff01d6 0xc1407181e50156)))) (q (q (q (w 0x3ae43181e5019e 0x136435584370159 0x1bc05584bf066a 0x34da0cbc0eb03ca) (w 0xe4c3ed41bb8276 0x13cc1e6828d075a 0x10cc1d784370376 0x1bfc03780ab015a)) (q (w 0x136400b8197060a 0x136c25f81e501d6 0x1be0f280cf097e 0x147c055c52f085d) (w 0x33e07c84da815b 0xeac075c3511089 0x263c5ba41978752 0x65e0cb828f0532))) (q (q (w 0x1aaa117c09118a1 0x9f618e82db145a 0xb84182cbcb0386 0xc2e0e18b7c860f) (w 0x1e4c5e580f315dd 0x13641d683068653 0xca40718db7097e 0xc1e4318db701c6)) (q (w 0x2112194c5e71089 0xd061d283ab0532 0xc1c1c9c9770f01 0x1bc3d9430790c6) (w 0x198442286ca87af 0x2f2c16d83510cb6 0x38c17685470386 0x277410788008807))))) (q (q (q (q (w 0x1f3407e87a90336 0x83e07182ed097e 0x3ee46480fd01f5 0x814544807903c5) (w 0x21140df85e7041a 0xea41c282a505da 0x83c152855301f6 0xc1c1eb840305da)) (q (w 0x1aac18e8340841f 0x12fc26c81e714fe 0x108e2ae856301fe 0x277440181e709b1) (w 0x12fc2b1855d0846 0x154c07d87c305da 0xf5c0718403041e 0x179c2d141e7860e))) (q (q (w 0x13b44d5420f837e 0xc140f587d08807 0x209c0d489dd100a 0x20dc26c83ad0aa6) (w 0xbb425f80e303ce 0x79e431830707ae 0x1f4a0f5c27d05bd 0x70c0f541e783ce)) (q (w 0x1f246ee894c83d7 0x38c3c08c0301f2 0x151c25f855309b6 0x226a13ecdb703ce) (w 0x226c1d443058692 0xd641a48307908a 0x38c43144238682 0x143629988748873)))) (q (q (q (w 0x1ec407e879706b6 0x1b3426d80e304a6 0x12fc3dd8bcd108a 0x226c45b425380de) (w 0xbb41aa8cad179a 0xbb407d84228b27 0x154c129859309b6 0x9f40f38547097e)) (q (w 0x62c189889a81f7 0xd6c29988e5074a 0x38c12680fd0f5e 0x209c0d482ed028a) (w 0x3794656889a849b 0x100c12684da84a7 0x12fc13e80fb0f82 0x3ee3e981e700de))) (q (q (w 0x31d20f3c0f90f01 0xcbc355424d8dd6 0x100e3e187e304fb 0x53c370803509e5) (w 0x164e25f80e9172a 0xb120f5c1eb0fc5 0x10cc21345a98c96 0x136400b85830b26)) (q (w 0x1e022d5c863097e 0x1eca2c9c4270b26 0x218c071806f03d6 0x7ae25f84d9075a) (w 0x2e540a3872702f9 0x164c22b845309e6 0x1e0425f84d9002e 0x70c4f9417d90c6))))))) (q (q (q (q (q (q (w 0x35a46e085d9063a 0xeb443180e302fa 0x23046db84bf09b2 0x5f60f582bd00de) (w 0xc7416e86650b3d 0x10dc35587b30386 0x218c071806f02fa 0x1f8c25f84d9075a)) (q (w 0x192c4ab82c482fb 0xcbc0f5c5d90d4e 0x13641d687c30806 0x3ee25f80fb02fa) (w 0x5f618f832b0e11 0x1f2207dc0fb0fc5 0x1a9a201c78b01f2 0x24453445938b52))) (q (q (w 0x185c0558c808d1f 0x19c44848aab0c32 0x15242d540ab8d26 0x3cc6f445ab8a9e) (w 0x12fc3c085ab09b6 0xeb418545ab81f6 0x13641eb82e70617 0x1a4625f886301c6)) (q (w 0xe4c26d45ab8b56 0x1e3c07c87cc8d53 0x1dec07e877e8da7 0x16ac35446d7929a) (w 0x32fc27946a9897e 0x6746ed46e7825a 0x1f0c3ed80fd0f36 0x12fc2d584db0a8e)))) (q (q (q (w 0x3ee2a980fb0d52 0x30822d5c5530fb5 0xd5c18346a98386 0x53a183c341068e) (w 0xa7410e434780aa 0x4d45d646e98526 0x1e6c18387d28ddb 0x15ec3cd88cf0f66)) (q (w 0x6743ce4307910a 0x1bc18346fd8352 0x1bfe0ce879a860f 0x2eca388c1a90fa5) (w 0x322c3c0471786c2 0x15da390c0fb0e37 0x15de555892508e2 0x2462399c0fb0afd))) (q (q (w 0x345c358864504be 0x1e02455c5e90946 0xc2c26c48b793da 0x10e403788c1097e) (w 0xc2e3e1872107ae 0xc1a399c7330fb5 0x1ccc390830b01fa 0x63c26c430790c6)) (q (w 0x9fc704418f897e 0x23ba13fc39b072e 0x1e5c3db8765033a 0x6740d387629193) (w 0x233c65987d4919f 0x38c096827f1192 0x3b407f86d9031e 0x24b41978dc110c6))))) (q (q (q (q (w 0x63e01c806f097e 0x21d42df81db06c5 0x1f7433885330b2a 0x1f8c3cd87d507aa) (w 0x1bfc65980fd079a 0x63c096806f0f66 0x12fc27780fd01c6 0x1c8418380fb1082)) (q (w 0x12fc26d830b0e66 0x17f431840fb8fca 0x9fe2b280fa831f 0xc1e1528c6d144d) (w 0x832185c27f0e35 0x1bfe0e18cad1136 0x6a438dc57f0fb5 0x1bfa390c27f0616))) (q (q (w 0x41c08b800b00f2 0x210409681628e67 0x1bc439827f0e42 0x21cc1eb87330616) (w 0x1f0c3e9806f0616 0xf5e1d88d3a8617 0x1c8607480f70dc1 0x1f52399c6010d7d)) (q (w 0x32643c048c993ba 0xc2e348830b01f6 0x1f0a348c717116d 0x8ac162430b8616) (w 0x243657183948e2f 0x64e42c85e30325 0x200c4008bc50f3d 0x64428749578fce)))) (q (q (q (w 0x303c1eb8dd90c96 0x3b426c83af1a5e 0x136c277803918f2 0x6746594977897e) (w 0x25dc3ea871b1347 0x4b407180fd0f36 0x9fc07d884110c6 0x12fc18580cf0f02)) (q (w 0x6e2037c06f0f66 0xb2067c2c7044e 0x1e2a07dc5a3183a 0xcfa13fc7a501e6) (w 0x151c52d430b845a 0x25de0df89a0867f 0x10ba4d5c60f0b75 0x12c42c849f38952))) (q (q (w 0x28b603c800a93ff 0x2882507c5f9141d 0x17c410e4a2186c2 0x28f44d0821c94b7) (w 0x83412c891918d2 0x70c04889a18412 0x28b60428a2c951f 0xb7a56ec97f0b39)) (q (w 0x2682577c1131322 0x16f451689a18386 0x2bd62fc8caa945b 0x167c2ce802912fd) (w 0x195c32d82db0053 0x2be62ed8d4892ff 0x2df63cc835b0f89 0x2ece31984550c5d)))))) (q (q (q (q (q (w 0x2f163098293144d 0x300e2f283b90b45 0x28b2607c59517d9 0x144429e4a2d85ce) (w 0x2f2c51e802898d3 0x31b61f5842e9797 0xffa486c3791219 0x31d620e842108c6)) (q (w 0xfea645caf916b5 0xf042d14cab8c2e 0x645544cbf838a 0x342612c81e29a03) (w 0x1062687c5651081 0x30740c64d1788de 0x34de09a8d0e9a63 0x8ba3a5c74b0bbd))) (q (q (w 0x34ee255868f11be 0x352630885e70c81 0x15f26dac6d91c11 0xa241cd4c8d991a) (w 0x36e625385909b6f 0x1a026ddc4a30c89 0x29943e94dcd85e6 0x37666e687809bab)) (q (w 0xeaa1a0ca010681 0xd026edc19b1402 0xa3c1d443418336 0xd060cd8341070a) (w 0xb1c164832b0371 0xa6c148821c9bbb 0x37a6233842e9bcb 0x2dca6f5c5331bdd)))) (q (q (q (w 0xa3c45d4def86f6 0x10ba6f8c8e506b6 0x37de24e8df3894e 0x1d5642c87550d2a) (w 0x37726fec0110599 0x7fc5f64dff8c9e 0x2d0c3f24e0194d2 0x75c28f8c809c0b)) (q (w 0x2ae3498aab0156 0x1e040ebcbe10fa5 0x1a0417787d29c0f 0xe9412d88ba9c17) (w 0x19b43ee4e0f8756 0x384e5f087809c23 0x1b2a70ac64f0b5d 0x1ac4a04e179a3a))) (q (q (w 0x1b242388aaa9c33 0x22643e14e1b8d26 0x38761aa87c29133 0x10ba70fcd5f1c0d) (w 0x38c4d24e218a3e 0x1f0c1aa8bd91c47 0x387c33c8e070cb6 0x387e159874297b3)) (q (w 0x21145558e1b1a31 0x2f365658875179a 0x21125eccbd90fa5 0x239444983a5046e) (w 0x18ea68cc35b0336 0xd6461b4e258c1a 0x1674015896b0796 0xae2ca85e30b36))))) (q (q (q (q (w 0x167a4b5cbd90fc1 0x37c2138c59b04e2 0x350c52b812b0a66 0xf040e5859e94af) (w 0x30de61b83ca97b3 0x24bc4494df18396 0x323463c872e9c4f 0x210401c84bf09b6)) (q (w 0x12fc2a8891b1083 0x10bc24c8644991b 0x166c34a8b2d0772 0x10bc2f18e249c53) (w 0x227c255852f0a3e 0x1e0464687db0352 0x227e26b82bd0056 0x29bc712c60f11b1))) (q (q (w 0x38b65928b2c9c57 0x38965378b2d1c49 0x2a043db4e2f8692 0x1f7c2e987b29c63) (w 0x1bc4b5889f1c67 0xeb46bb859e913f 0x295e52b8c649aef 0x13b426b87db1192)) (q (w 0x23261768091057a 0x1f5446481a90fb5 0x227e3c0889f191a 0x38a2464c89b0415) (w 0x178c5178b250cba 0x227e44f87dc98cb 0x20c2714cc650055 0x2f3271ac7c10ba6)))) (q (q (q (w 0x38a471a8bcd8ce2 0x29bc30c8ca29c53 0x38bc71a8e379a3a 0x14442bb4e299c52) (w 0x19c468e88751556 0x13b42bd87e50aef 0x6a452b89dc9c5f 0x295e04882ed104e)) (q (w 0xbb421181a90aed 0x108c52b88048847 0xaf427684d71c5e 0x15de30c85ba8847) (w 0x2442ca88050ce2 0x29bc44d897b0416 0xbb421183590692 0x108e15e84d71c52))) (q (q (w 0xd245378b2d1119 0x174c41485e3145e 0x24b43d3488d8d26 0x22343de82ed0682) (w 0x1e0444f8423105a 0x108e4b5806f097e 0x16742cd8df10f8d 0x135c2ca85e318ca)) (q (w 0x174c3d8488d8846 0x2234719489f8f9a 0x227a446c96b00de 0x22341a483551c4a) (w 0x2236211896b00de 0x25dc44d897b0409 0x223c2ca8cad0386 0x223421181e50f86)))))))) (q (q (q (q (q (q (q (w 0x174c6328828911b 0x227c54787bc913f 0x1ffc3e582e306aa 0x25ac037888d0f1a) (w 0xd546f844238846 0x178c015859d0b36 0x2de43df802b8b2a 0x71461b859a911b)) (q (w 0x227e2ca8bed0bc6 0x12ca52bc7df09ae 0x6a40d2843d08ce 0x228c1d586450c7a) (w 0x1e3415282ed0bc6 0x17444468a5718fe 0x295e26b84010bae 0x1f743ef82a51c55))) (q (q (w 0x175c2e8888d14ae 0x1bc26b84230802 0x174c414442392d6 0x7146104a578f7a) (w 0x31943c74a8f8782 0x31943df4b2d8f0a 0x10f43224c378f6e 0x6a42f188a31a42)) (q (w 0x135c15288e50756 0x2cb461b87df05da 0x25ac03785cd0b8a 0x99431e4b2d8846) (w 0x29bc2f188c99192 0x1ea44ab889b0122 0xd6c1a486a10f2e 0x2cb44438781138e)))) (q (q (q (w 0x25ac03785c50b9a 0x226c46449578846 0x1f343e7809114de 0x1f1c3bf87b110e6) (w 0xd541a486a112ae 0x1bc2e285cd165a 0x1ba1a4c42312d6 0x108c1a4896b0b96)) (q (w 0xbe60f282f88693 0x108e3ea8c650fbd 0x189c3f28bcd1079 0x25ac69b806f0846) (w 0x253443144238692 0xd24211835506b6 0x1ec61238e1e8847 0x227c31e860f14dd))) (q (q (w 0x1f343e587cf054a 0x172c4468d5f0d42 0x25ac03785d70ba2 0x108c200834909ae) (w 0xb840e18bca8693 0xd5420084d7111a 0x25ac03785d10bae 0xd263e984230692)) (q (w 0x19c410e897b0aed 0x15de1dc891c8847 0x18ea3e6c2590c79 0x9943e646158c2a) (w 0x195c6388a2e8f9b 0x1f8433c85e30caa 0x10bc232863a8f9f 0x14ec2938a8b0c26))))) (q (q (q (q (w 0x1f943cd8363069e 0x1a0c4ea434f8bc6 0x21ce310892488cb 0x1aba446c69714b5) (w 0x162a44fc5ef0a76 0x272a464ccb91bc6 0x1b0a48ec6af0cba 0x1ae470885f91522)) (q (w 0x1f3c3ef85650692 0xa1448347cf9c0a 0x253621a8ab8924b 0x5424abc059029d) (w 0x223435b496b80da 0x21ca446c3630d66 0xc341b248739c36 0x1aee35d86309397))) (q (q (w 0xf5a52dc05d1281 0x9dc0be4b2d80ba 0x2f36299888c9797 0x113261bc5fb1ae1) (w 0xee429d84a5013e 0x6d4162444d8bde 0x31c61fb85be8a77 0x90a563c025158d)) (q (w 0x15cc67142438896 0x338e2628cfe8897 0x1bfa52cc5c514b1 0xb840cb46ff85c2) (w 0x94e1708252832f 0xd020ddc1350375 0x564373434185da 0x1b9e5528ce482b3)))) (q (q (q (w 0x34a2672c0351ba5 0xcec69c4cff834a 0x34e6116862e9a53 0x269447dc8fb0d01) (w 0x97c10e4d71857a 0xbae17586809ba7 0x16e26b8cd710f9d 0x26946ec4df188c6)) (q (w 0x2b443c4d719ae2 0x37ba712cb0d1bb3 0x35c43f04e298aca 0x38ae1d68dde9ae3) (w 0x1f92717c1b70591 0x38e63ed8e359976 0x9841604e3b9686 0x96c28886cc9c7b))) (q (q (w 0x178c455863d0a7a 0x24643098c3910b2 0x582455c693145e 0x38ec3f04c3980fe) (w 0x38fe32a86789c77 0x38ec6b888b71172 0x1f3e3e782eb0f9e 0x1f8271dc0fd0f35)) (q (w 0x369c42a47cf8f9e 0x39061c98d7090ab 0x39046e6cdcd0f9d 0x35c407186909c83) (w 0x37343e78e4105d2 0x9dc38542e98fc2 0x227c39c46918502 0x17142e687be8f9f)))))) (q (q (q (q (q (w 0x2a045c18e309ae3 0x259e20989669707 0x12ac48c86130c75 0x178c34988ab145e) (w 0xcb46bb88d09157 0x12fc26c4dcd81fa 0x16542cd83ad1c63 0x19544d54e418bc6)) (q (w 0x39161d684d89c87 0x1f2a723c5d70f65 0x210603785a71082 0x39043ee85cd0f65) (w 0x2a724c2e900de 0x39247194e4b87e2 0x108a724c2e900de 0x224a49cc6e91272))) (q (q (w 0x195c3f28879069e 0x271c71883ad0b36 0xd3e1a485e3071e 0x19124e3c6d710c5) (w 0xc741cd826d129e 0x1f443e488931c9b 0xd3e2f18349069e 0x26e436184051081)) (q (w 0x12fc2a8891b06f6 0x13ba202c34900de 0x159436185a78b4e 0x12fc202882106f6) (w 0xd3c720834900de 0x172c11487d4869f 0x3e43ee879b0f02 0xba4037886301fa)))) (q (q (q (w 0x271a114c34f1c82 0x1d54056846d0d1e 0x347c31d8293179a 0x1f2c2e587c70956) (w 0x178c720834f0452 0xba41a4838f00de 0x391413d42299c92 0x8a472484bf0386)) (q (w 0x2464562821c8453 0x2c26a8986869f 0x2ec42118a3f085e 0x15dc3f286930ce2) (w 0x17443ea8c8d151e 0x25dc2d282290fbe 0xba40378e490b2a 0x1bc41e87c30fb6))) (q (q (w 0x1f7a202c22905d2 0x79c431468f8452 0x4b42b284f08eab 0x1e6c3ea87e51346) (w 0x392420284bf0eaa 0x38c1a485951b9a 0x1bc34785d110c6 0x86c6f5468f85d2)) (q (w 0x3734347879b0846 0x16544bb8349080a 0x1bc41e87c31c92 0x1aa210dc2e90452) (w 0xd26724821b1b3a 0xadc005897b195d 0xb74547865b056a 0x22dc2e883610faa))))) (q (q (q (q (w 0x16544bb81c30fbe 0x8a4174806f01c6 0x28b4724821b0692 0x1bc41e821b1c92) (w 0x1ffa10dc2e90452 0xb22114c8010b8a 0x1a5435742e98562 0x10161e68b268693)) (q (w 0x2404138802716c9 0x10ba138c595077a 0x22f229ac5230a6a 0x21d2347c10d099e) (w 0x183c32147c79c6e 0x26cc01384ea8f93 0xa5445d47cb8792 0x1d744304841874e))) (q (q (w 0x1ec4537475d8d26 0x1e023d8c31d1c06 0x2f2c1cc48bb934a 0x6dc6e149a3872e) (w 0x28b62ca8900938f 0x2b162f783c30b41 0x2c9e11582210c65 0x8723d8c38f0f61)) (q (w 0x9b45a74bcb84b6 0x36825a7c39b02a2 0x7144d94c8d8502 0x14cc3d04caf8b2a) (w 0xcc43844da18a56 0x32341cd4dc38642 0x1a2c2874c8d872e 0x1c22287c55b098a)))) (q (q (q (w 0xb1a6e6c325066e 0x8841cd4e41855e 0x1f1a724c32b059a 0x11b42174e4f8a56) (w 0x25ec1e185bf0b76 0x197c34b869509d2 0x1f4a728c5950caa 0x11645834e539932)) (q (w 0x116627a888b151a 0x32da583c1a31c1d 0x197c45e4cb786b6 0x1e6c70185390d66) (w 0x38c0788e53071e 0x22f610d87d71176 0x255a72ac4330819 0x4dc5a24957826e))) (q (q (w 0x13c412b8846968b 0x1f0a22cc4591116 0xd6c5834847917a 0x22f61b8839686b7) (w 0x37ac18e86191aa2 0x1f943ed86930a1a 0x22ec07888470f36 0x393c3d2450d8fa6)) (q (w 0x2e443f24b078f5e 0x3c4423850d160e 0x15ac4f9450d9176 0x10ba423ccb90b22) (w 0x14343eb48bb82de 0x15da286c9db0436 0x14343e14b078cc6 0x393e2358dfa9aa3))))))) (q (q (q (q (q (q (w 0x30a72bc30f06c9 0x13c272cc0250042 0x2a3272dc55b098a 0x1e0209dc6d90276) (w 0x11dc1464d519aa2 0x397635785910bb2 0x1d9614282890ec9 0x1d243b28a5d0f7d)) (q (w 0x11cc0284765834e 0x1fda028c3f70b86 0x1efe2a38c090aca 0x1f9472fc9f50f35) (w 0x3544731c1151cc3 0x1e402888e89ccb 0x2d941e4800b03ba 0x133426786630cb2))) (q (q (w 0xbdc7328d5114da 0x6747304051871e 0x14473181631cc3 0x79444240519aa2) (w 0x2bc06048859aa2 0x29bc1cf8ac7096a 0x1acc6828c5b04e2 0x30a42178695099a)) (q (w 0x221417b85911972 0x14ac0ae815b0016 0x354408a81190212 0x1f4c3d88e0e82bb) (w 0xbc0b380790f66 0x14ac0ae800b0e22 0x46408480e300a2 0x26b40b0415d9aa2)))) (q (q (q (w 0x28d453684cf16ca 0x29b4331865902c2 0x3544028815d0e22 0x133c5df40518f86) (w 0x5766a88e6314da 0x16221cfc43b1bd1 0xe7c27885471cc2 0x574026804b0b86)) (q (w 0x196425e8663099a 0x14ac7318a6d16ca 0x576028812d1aa2 0xb1c18e8e0f0fa5) (w 0x54c0aa87bf10ba 0x556096852b01c6 0x29b425e87bf09e1 0x3544295815d02aa))) (q (q (w 0x1f6c3e18051025a 0xc7423286b280a3 0x32e46698df282ab 0x1c420aec52b0b22) (w 0x1f940ae819d1cbe 0x1466a8805108cb 0x1f6a388c32d072d 0x14633687c300a2)) (q (w 0xea41d5826114dd 0xef462688ea8f63 0x133427147bf8bc6 0x347470d45238a46) (w 0x1e04376879a910b 0x13ba563cb91135b 0x4dc70f4bbf8c9a 0x3136078814b01e2))))) (q (q (q (q (w 0x334e17081bd05ad 0x32c61ac88451961 0x37a63e9832d0f35 0x386e10b8219070d) (w 0x2f2270fc65d145d 0x1a544744bc98a72 0x138a0c9c8590326 0x38c0b64e618cbe)) (q (w 0x15ac5db4e6389d2 0x213e08d884e9ccb 0x872733c499083d 0x1a5c4bb86e9187a) (w 0x2ee2374c5e30cba 0x1ba40c94c3d870a 0x30220c9c52b10b2 0x31742f7852b1bc6))) (q (q (w 0x1ba456387c28dd3 0x395a563c52b10fa 0x1334611887717f6 0x31326f1c52b10ea) (w 0x29bc3d787d1048e 0x1acc5e488b3063a 0x6a465c4bc98a56 0x187630e8c3c989b)) (q (w 0x30f6295887514de 0x309442b88771395 0x32e42c3819d08ce 0xfdc2e14c258ae2) (w 0x352a0efc61b03be 0x1f7436682c70bee 0x1e6c3e3884501e2 0x2e443ae87c30faa)))) (q (q (q (w 0x31fc11443f790fa 0x1e041fb87c70453 0x24bc266856b138a 0x317443a831d0dd2) (w 0x198416b43f78a56 0xd5417088b30386 0x125e24b85868b87 0x186e6f18c25085d)) (q (w 0x161a374c4670b71 0x38fc42c4b918942 0x15c44974c258a56 0x38fc359492f98ba) (w 0x38c0a64c7f8a56 0x378e2b8858e9a97 0x160a69dc1a91a75 0x9bc1cc4e3f8902))) (q (q (w 0x8fc00d4e5786f2 0xb54274401b818e 0x276c3ed423f950e 0x13a66398b7c85ab) (w 0x2c0a543ce610d65 0x192441c4b038d06 0x10ba639c9f716fb 0x1062730c00b03be)) (q (w 0x85438e4c6d98da 0x27dc5818a58842b 0x29642ec891c8e3b 0x2a3409c813a923b) (w 0x4ee0308b948273 0x26da546c0611565 0x95c3034ab380c2 0xe43954b038d7a)))))) (q (q (q (q (q (w 0x13aa395c4ef09e2 0xeb44ac4e69822a 0x293c31981f312b3 0x39a2527c28700d6) (w 0x20143d783bd0a72 0x39b65b084189cd7 0x1f52737c5d70fa9 0xdfc3614e71971e)) (q (w 0xea41338a6e8d87 0x22c0d280c90756 0x3162739c2ed0546 0x4c1da4c59877a) (w 0x6e273ac40f0816 0x39c3704015802a 0xef420d4e7781ea 0x1f4044800a9cf3))) (q (q (w 0x39f603e86fe9cf7 0x107273fc523085d 0x24462983bd1c96 0x39345174e4b995e) (w 0x1f52726c6930bc6 0x1e3a740c7df0ba2 0x19a2741c78d0b8a 0x108c1a682b509c2)) (q (w 0x2b3a270c6930ce2 0x1074231842f160e 0xef40488c590a46 0x1e9c2e287a8959f) (w 0x8a45678e82960f 0x1fbc2e587e69d0b 0x1e342e587849d0f 0x1fc42e287ee9d13)))) (q (q (q (w 0xac409b8d129d17 0xb1c0a58e49059a 0x542689c32d01e2 0x3c46898dfd9bfa) (w 0x70c6a84d13865a 0x2632725ca2d1c96 0x11947318781075a 0x1f743ea87c307aa)) (q (w 0x27145bc8c5d0f66 0x14ac2f186af0cbe 0xf544c6446585aa 0x1f743ea8781131b) (w 0x21dc11f83ad0f66 0x197c4e28b7908ca 0xb542958b9f0d5e 0x15945be423f8bc6))) (q (q (w 0x27563fe846593aa 0x31ca0aac1551351 0x157441c4b7d8aca 0x18bc2418c37098a) (w 0xcac35a85d9051a 0xa141cd831d063e 0xeb425e8c5a851b 0x11dc2a3840b1072)) (q (w 0x14ac0d485910b16 0x30f45634c5b87aa 0x1e3c5be87e4958f 0xd225becac718b6) (w 0x30a4316842f0bb2 0x6a4626859108ee 0x201440087850bf2 0x2b1c2958b8316fa))))) (q (q (q (q (w 0x2df66cc87de8693 0xd2656383490fca 0x21d43ae85ef0c35 0x1f4a30dc52b18ba) (w 0xb5411f87dd0692 0x186c0aa87c08693 0x5561c7852b0efa 0xe3c30d84651061)) (q (w 0x31766aa88748ebb 0x30a41094d99850a 0x14ac65c85911cba 0x6743b287ae8427) (w 0x2532109c7d10426 0x30d467d87d1843e 0x17e4230891d14b2 0xa146cc8213129b))) (q (q (w 0x84e29586a10eba 0x25343ca86930519 0x84c3c7877f050a 0x55629586a102aa) (w 0x30d467d85610fa1 0x17e438e891d14b2 0x20041428d99100a 0x2e0c35081550f6e)) (q (w 0x32443d941558a56 0xb541a481550427 0x1f020aac7d5047e 0xe3c3be861b08ca) (w 0x46c6aa8cb4851b 0x31743ca4465850a 0x1196142852b08ca 0x10d455c822d0735)))) (q (q (q (w 0x118452c8c3519f6 0x1f7c14284650bf2 0x1c9a146c6a1051a 0x84c1464465972a) (w 0xa3652c88048427 0xc745cf88750bb2 0x1edc40082850736 0x8fc5c181550426)) (q (w 0x5561a482d50a56 0x20b2109c52b1b31 0x1ef44148213124a 0xb540aa823f0692) (w 0x1c745f7863082ab 0x10c20b42138bf2 0x186c3c143498842 0x10ba3aecac70e3b))) (q (q (w 0x1ef63fb8795189a 0xb1c3278d790425 0x5ea3e0c5f9059a 0x151c5b984f10322) (w 0x17e431684770b0e 0x1ef40bdc7c109d2 0xc742ec85ef0eba 0x148c6b88a870d5e)) (q (w 0x271425e865f077a 0x1f7c2958b8f01c6 0x1ef624b842e89d3 0x17bc1de8523125e) (w 0x14ac4e2865f0d5e 0x5ec5e487f68f83 0xc742ec87df0f82 0xef46b88a870d5e)))))))))) (q (q (q (q (q (q (w 0x38c4e284bd0cbe 0x5ee274852b171e 0x39a465c87650f51 0x13a63c788a7085e) (w 0x229473587650b21 0x84c3e0879518fa 0x100410d84e9050a 0xef42918b8f1ae2)) (q (w 0x17bc11f87b302f6 0x5544e2865f0d5e 0x38c4d282d50a56 0x55416a852b171e) (w 0x84e452879482f7 0x17bc56289970d69 0x31f420c83eb085e 0x34fc609800b00f6))) (q (q (w 0x198c32f83bd0a46 0x8fe29589c5099e 0x38c11f89a50f19 0x5ec410852b171e) (w 0x1f7a0aac9db02aa 0x5c206417b9c52 0xf5466c8d74847f 0x1d960d08d9289d3)) (q (w 0x1f0609b83df13d1 0xfda3e8c1930fb5 0x1c7638e83f7987a 0xbb470783050751) (w 0x1c743fb87950352 0x276c3e882d50a56 0x1fb468e8826860b 0x30642cc86ae9053)))) (q (q (q (w 0x15e453786950a46 0x6a46268c091c1e 0x1c743fb879505da 0x13b418288290a56) (w 0x1e02182c9db0fa2 0xc141c787e50c36 0x1f4a182c2d502aa 0x55456787d518b6)) (q (w 0x27522bcc2d50f02 0x5544ed878b159e 0xc1238ec579060a 0x1c740c9857902f6) (w 0x2b3c3c5417b82aa 0x3a142e581930ffa 0x5ee0aa89db02f6 0x70c4e286631201))) (q (q (w 0x13a2182c7c50fce 0x7fc21045798c9a 0x16c03185788e3b 0x79409a894519c2) (w 0x15e47118e708af3 0x5ec0aa82d50a56 0x15e663e842082f7 0x271429184cf1cf6)) (q (w 0x64c0bd8229077a 0x1f740aa82d50a56 0x19e143806682ab 0xe5205ec3750179) (w 0x269c36f417b86f2 0x2adc40047c581ca 0x370c09887c48fa3 0x1f1438448298296))))) (q (q (q (q (w 0x4c419882770faa 0x2f41cb8399026e 0x2e1c16f40bd8296 0x4c61aa82e3109e) (w 0xcc635a859905b9 0x354402881450eb9 0x1ad23aec15513b6 0x77c48c80b70b32)) (q (w 0xf0c1e4800b085e 0x197c33384cf099a 0x21dc0988b650cb2 0x14ac2ca86a10236) (w 0x32443c140b7857a 0x17041aa87b50263 0xb543ae80b70a56 0x4d40a6484f82aa))) (q (q (w 0x17c4730821c914b 0x195434b86950bde 0x16541aa88b30d6e 0x43c09187b30262) (w 0x1d7405b852b109e 0xd3a05bc15505aa 0x17c4005842f03be 0x1a5408781230bde)) (q (w 0x22cc2e086b70caa 0x1d7405b87e706aa 0xb5429581550b2a 0x354430d8050816f) (w 0x2462098c15513b6 0x23a4198800b03be 0x199c26784cd0792 0x21dc5b286590cbe)))) (q (q (q (w 0xd3e29585950236 0x21642f187cd1c85 0x32443c045c18b2a 0xe3c098834f0f66) (w 0x186e0aa82d5016e 0xc7448c85c10fa1 0x326440245c18f6e 0x1e142e088750d2f)) (q (w 0xe3c098834f0c36 0xb542958155016e 0x1441fb8130816f 0x2dc0c9815513b6) (w 0x774638405185aa 0x133c266800b11d2 0x16545368b650cb2 0x81a098c11b195e))) (q (q (w 0x28d4429834f84be 0x1f4a1fbc97b043a 0x2dc028852b0b86 0x2d1407245c185aa) (w 0x1f7c3f28b4f191a 0xd844bd87810f36 0x16544bb831d069a 0xfdc00540e58386)) (q (w 0xfde32d82b7056a 0x14ac72880e50661 0x64c27085c10262 0x70c35483f705aa) (w 0x2dc657897700a2 0x2d3a072c1550b2a 0x1f9405e83791052 0x7743c0879b0fbe)))))) (q (w 0x43c090800b005e 0x64c27080e501c6 0x70c3548977195e 0x2dc02881310b2a) (w 0x2f62e0815505aa 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(10,1315075283132653589),(13,515044718533180521813973803150),(20,1017930077441392789),(21,76473450461716898882527400),(35,13825794191),(40,9335011877980906397783),(51,4169432557562009690129),(55,6980034645),(65,923348437818286213),(80,544759511306622050728527675525),(85,9408979023553030267102),(86,139103322218702),(91,9335011877980101091415),(92,68724644683836),(93,47834259333127),(94,9335011877976946696265),(103,88253540411941717050294276),(105,102265387180181),(110,12081062043),(112,968373436022988947),(117,1148524020670898357),(119,1139543211976859805),(125,76171181955672715442585733),(128,15717068780756244143063044),(129,25389360799404313821626372),(133,99516339626118),(152,76473081499814375407820953),(156,1787980734951661572),(157,15089828488003660734473),(170,1139537163857109079),(172,60755754392562064010436690),(174,1139543211977121952),(181,7121289988698641997972),(182,9335137989766662234132),(183,9224371956933029240979),(188,35737148137501),(189,571992890830880815),(190,1819489987679658030),(191,66498963579883003948712076),(199,4169432591649823129647),(203,1148524019999645856),(221,3209967671400791711748),(234,2140029502325107515398),(235,16711360576),(239,9076838540037728886919),(240,9076838540037124849798),(243,83568588398613),(245,882774253756710965),(263,132504305901737),(265,9371617095063800545304),(266,175375997321260),(269,16979255381),(276,1080990367828877417),(279,8892344063958235553945),(280,1085498366040055973),(287,3837251568588701106181),(289,130302598054029),(294,88859885128367218314510359),(297,1139516820744904864),(305,2040023),(312,76473081499814376750088360),(314,4362461201),(317,139104395755684),(318,68726725025845),(319,8264843990133075779605),(326,628933990712574943083635474480),(345,238715522013962260),(349,71333560125763489279221905),(352,140203907670182),(362,1835095),(372,29139474219027),(373,16711590041),(380,1116994422614433833),(384,1148555360108077246),(385,1315111018065862660),(386,66498779256564046897872948),(387,4888630234908097343743416488960169),(388,1639371844329504829),(389,32945590042491546430193692),(395,7674552683927042113669),(396,1148553159809392795),(404,1148550412037005503),(415,9408965512751395758175),(416,1148524019194241177),(417,37478951172067865758367772),(419,13745371881479),(420,114362699776135),(423,8818331890087829471368),(429,9335065932172424052893),(433,139100905914525),(435,9298023808193998979227),(436,1135012671898681500),(439,118211795779732),(452,17047224511),(453,1035950524204638342),(457,98966247743509),(463,131406270963909),(475,959379434061930643),(491,27203967239142594794635270),(496,12027664488512367419431),(513,8264952076524132671509),(514,896324634721984520),(529,9408879933363091505321),(531,224306412503116),(540,9999933525),(549,1148538315932745878),(550,1139523419156750481),(556,314470623664994976676645617668),(557,38387453479846891496267846),(559,968384434159108228),(560,572019280922140745),(562,1463717709329129476),(579,6510190609),(586,33853465129440271045066768),(587,1013431976714690761),(604,1080987069898621072),(605,130857387475110),(612,14757823148216879308818),(624,5172640916414859330966834264768681),(628,2109625644049759155239148303990788),(639,122060220711062),(642,1013428127551529110),(645,122060220457095),(646,76473081297118850762317849),(647,69825095983130),(657,139102919499972),(666,139103053717710),(669,270245118056177705),(671,1135030266232471708),(674,53332622778385),(699,139103389196489),(700,1013429776416276616),(713,68723503702052),(723,4095650118955552137298),(724,67623992074276),(725,15033163863),(734,99517144965267),(737,1139531664957284521),(757,1148557009375166637),(761,124258572673188),(778,1085497266528706735),(782,1148541613930717359),(822,2040039),(829,136905708019881),(830,136903627546777),(839,139102516387987),(840,1842034374364053553),(843,9371846757203514499097),(846,9076816018191502762162),(852,127006747828393),(861,38387564205351728073662512),(865,69826371108911),(870,140203706269886),(871,108313439240333),(873,8855247886883912065045),(874,213856219611140),(875,810733705034899477),(876,218254266122244),(877,5704671252),(878,213858904293420),(879,222652312633348),(880,224851335888900),(881,9999917124),(883,25692551701199523959324676),(884,9076838540037863366854),(885,468430992672219143),(886,47832312815641),(888,3219749),(889,3252517),(891,3350821),(893,3252519),(894,1013398437112578076),(895,106115020169352),(896,216057927548972),(897,69826370871355),(898,217707194990636),(899,216060075294796),(900,222105241501740),(901,224854020571180),(902,33852284393686771224117264),(904,35738289086493),(905,222657145061452),(906,8389099579),(907,490925348289396781),(908,37479061866046405432672284),(909,1835102),(910,7674750865952830988453),(911,1017921278932131900),(912,1842018978516606982),(913,3252549),(914,3318085),(917,252568181091784311385539313736),(918,3318087),(920,26643054691),(921,572024230469156911),(922,217709342736460),(923,3318097),(924,140202833862860),(925,33853243727977340482420752),(927,1134992872366907445),(928,18135842856281024290144260),(929,18135842856281025699545094),(930,1085491219550249096),(931,1085491218744549509),(932,35737685065757),(933,4132561606655657492524),(938,83568722878517),(940,623994624664841926109983637652),(941,132507124900045),(943,828761848581095571),(946,8302034753246343700625),(949,900803498021822473),(984,9334921797191997907104),(990,8302034753247484936393),(991,1139543211171717268),(992,4058752127208035393543),(994,14942191478422131326982),(995,1148557008704340161),(996,1085494517749383343),(997,124259579633797),(999,9408979025751650853021),(1052,463922444504809545),(1053,463924093772251215),(1054,131956831363177),(1055,69827377741886),(1056,76472675527316921807798417),(1057,68726725189700),(1058,140200686117036),(1059,9408852910118341443729),(1060,110511187443849),(1061,572013783363952665),(1062,382838957635182617),(1064,1148536116574019782),(1065,130857387319462),(1066,38387564232378275183706150),(1067,140203706269907),(1068,139105000104156),(1069,139104395952347),(1070,51682885394454),(1071,959353042293014660),(1072,140204713017564),(1073,5839167508),(1074,1148541614467727510),(1075,99516071190662),(1076,8523849788),(1077,959382182841196677),(1078,270245118056046617),(1079,126456656355462),(1080,139104798736604),(1081,77078356160951372085706926),(1082,140204712886460),(1083,990909030104211609),(1084,140204713058524),(1085,1085491220154384585),(1086,1148557007965921461),(1087,4464621033075656753200),(1088,8191322753158112985223),(1089,106115288473640),(1090,1148557009710866625),(1091,101709120864280),(1092,1040449724912705683),(1093,572017632124526614),(1094,139102986289309),(1095,833265441161150488),(1096,1013427028241260745),(1097,140204713017532),(1098,1013428127148482695),(1099,16711590057),(1100,1112492474402766900),(1101,106115355779241),(1102,990909029768831124),(1103,139104999809181),(1104,84122639433780),(1105,139104395952316),(1106,47830433693704),(1108,3320765255823988736044),(1109,9408979020802975932597),(1110,846777897163399315),(1111,959370087072440467),(1112,117110136283270),(1113,1139548159443738805),(1114,120960709206164),(1115,85772108210197),(1116,1139548159779184797),(1117,75566055071188231870718099),(1118,12818325564),(1119,121510330744989),(1120,101715093651496),(1121,112713432350856),(1122,105015844151461),(1123,1139543210634739869),(1124,1148541614803222688),(1125,7895931627206777421888),(1126,8892199939422498881672),(1127,1013398437112283152),(1128,47834460618772),(1129,139104396099792),(1130,1139534415481462938),(1131,1139534415682732237),(1132,139104396099760),(1133,139103053660317),(1134,46733808001044),(1135,1013424278723928224),(1136,968358042658717828),(1137,118207768879236),(1138,9334921797191997825177),(1139,68727664451613),(1140,119861063303365),(1141,117112082866324),(1142,117108257235078),(1143,7416311777694326096017),(1144,110514072592393),(1145,7416419867933875028113),(1146,117112082473093),(1147,124258841370820),(1148,15168315597),(1149,16710533144),(1150,86321931657350),(1151,6789122481387425824901),(1152,124259109773476),(1153,45633759518740),(1154,83023128215684),(1155,8523358256),(1156,1148557009711120606),(1157,3837386660635610390535),(1158,572024227247915055),(1159,31131979875570177766735876),(1160,95668719894569),(1161,3320792278522472734724),(1162,1135039062660972740),(1163,76171182140342292813521032),(1164,139100905971886),(1165,572010484829143110),(1167,139103389196452),(1168,9335160511064274591891),(1169,109413085282471),(1170,69826572197929),(1171,3320765255824928448516),(1172,8523849836),(1173,9335160511064878760114),(1174,46734747541533),(1176,382851601616109593),(1177,869299193499615293),(1178,562996687028002841),(1179,7584096329),(1180,5172611207969721192164916073021609),(1181,132507124760749),(1182,140204578291884),(1183,68723839246384),(1184,4169401049959085973512),(1185,563017031214440493),(1186,5838675976),(1187,62128917299273),(1188,10133643272),(1189,62128917299217),(1191,1712225),(1192,15905824890),(1193,124255820816506),(1194,8255086612),(1195,47831507476487),(1196,7315431461),(1197,46732801245204),(1198,869298093920936096),(1199,124255820816469),(1200,1040481),(1201,12684599418),(1202,22541666271249),(1203,954878033323925636),(1204,9076816018191838306482),(1205,40134926082068),(1206,201764276387884),(1207,10133643284),(1208,136901614182452),(1209,68727664648261),(1210,4132561614353581309996),(1211,139103388934313),(1212,6936804533563104067718),(1213,1040433780048076967),(1214,105011884277870),(1215,9113646445497033334948),(1216,6510157841),(1217,46732801245209),(1218,129753378627604),(1219,9224480046622017282195),(1220,4169432588350818664516),(1221,68726725189652),(1222,31435871731112847029379097),(1223,106115557138606),(1224,103915996954781),(1225,8389287996),(1226,68725181546556),(1228,382843355278901268),(1229,828761849185280148),(1230,382835108740366361),(1231,900799097895395409),(1232,1139511872942579848),(1233,1819516376227233845),(1234,5838675988),(1236,8523358268),(1237,9076883578784056729766),(1238,85772108226613),(1239,117112149426308),(1240,99516876472454),(1241,124259109470341),(1242,108312969494662),(1243,29138735923205),(1244,6510272592),(1245,8389099571),(1246,68723503702036),(1247,1148536116573552735),(1248,120960574529669),(1249,117111948648584),(1250,120960574963913),(1251,727940178934488086356751859717),(1252,1139511872942645421),(1253,7084410015749225414812),(1254,382841706011574301),(1255,33854018585804027250196524),(1256,1108007568553975958),(1257,1108009767241474203),(1259,563017031214342189),(1260,69827377504309),(1261,794711),(1262,7416419872882147139732),(1263,828761849185075333),(1264,68723839205405),(1265,132507124736176),(1266,572013783363952662),(1267,495453140528291910),(1268,4058752127208035762198),(1269,7121298997548305088657),(1270,85767611424789),(1271,47834460299289),(1272,9408708775686396182673),(1273,1013429776953229457),(1274,69823350874141),(1275,572024230469492830),(1276,1108012516356202662),(1277,9076811512392852299974),(1278,1108009218089869510),(1279,1085491220019675281),(1280,106115557081245),(1281,8301904129064263073949),(1282,623989790068521251448236376220),(1283,66497856833789775383339156),(1284,38387490413869084560539692),(1285,3837386689776091471910),(1286,9408924951217289207968),(1287,4686026999605779816518),(1288,1013430876196380832),(1289,1139534414541824160),(1290,69827377872990),(1291,1085491220154278048),(1292,1085491219684516000),(1293,1013430327111319709),(1294,9076870067985173766183),(1295,35228598825837343283764946502390300816),(1296,9334881263145278742681),(1297,7121298997547902492832),(1298,463922444504735766),(1299,1085498367181136048),(1300,846777897163235461),(1301,1035937873579024425),(1302,127007888842916),(1303,139105000104124),(1304,8855473099851636269140),(1305,69827377684542),(1306,1108012517093875847),(1307,9334921797192333394068),(1308,959382182505652377),(1309,572025879736934494),(1310,1022420481855627428),(1311,1148544912062750855),(1312,4169432575156343152648),(1313,1022418282630906004),(1314,968391031027835033),(1315,9408965512751396298927),(1316,1139534414541717664),(1317,1148541614467629206),(1318,127008023036070),(1319,4169432579004969590801),(1320,4058752127208035786790),(1321,1085498366040318128),(1322,1040445876621869191),(1323,8855473075661977755750),(1324,4686017992406793510960),(1325,4169401049959085973511),(1326,1080943079768596521),(1327,69827377504285),(1328,66497856797758229383905413),(1329,1139540462862303355),(1330,69827377684545),(1331,9408947495607329104049),(1332,1085491218744918152),(1333,954848893111279751),(1334,1139534415078768788),(1335,139101174472878),(1336,1135011022027219100),(1337,135255904018630),(1338,959382179284066437),(1339,8855301925678172479529),(1340,69827377872958),(1341,138548934615101),(1342,9408947495606255337644),(1343,309519165997544756919897989124),(1344,1080973869852729385),(1345,8892199939423304261792),(1346,138004548583588),(1348,1148550411970207920),(1349,9408979023552426016954),(1350,22541934731269),(1351,127007083274373),(1352,17046183999),(1353,62126769553425),(1354,810733703222796349),(1355,1085491220154384591),(1356,1148550411231920335),(1357,8117526758668903694468),(1358,4464621031974131597329),(1359,9408924972108412747945),(1360,9408708773486836179104),(1361,7047444454062500708488),(1362,3136320334185749331972),(1363,9076766473646993752159),(1364,382843355748802580),(1365,1148557009710989502),(1366,106115355779217),(1367,74357461301979076928020630),(1368,1837530776884428881),(1369,29139809804293),(1370,794715),(1371,62126769537065),(1372,4575283472122610548780),(1373,6107602964),(1374,8523620443),(1375,1148557008100319422),(1376,5704458259),(1377,1148540514956067020),(1380,7674777890300112208007),(1381,140204712763580),(1382,1148536116574019785),(1383,1139527817203359897),(1384,62871559003799854209179781),(1385,1067415241476603984),(1386,7584096333),(1387,8523595835),(1388,218258762702873),(1389,40134926082070),(1390,8338883194402104443012),(1391,8389091357),(1392,9408965508355497582782),(1393,69827176046639),(1394,69825296998447),(1395,1040453574143418569),(1396,8389009453),(1397,8389140539),(1398,46731995848709),(1399,6789217066326187810969),(1400,2271751207637107473949635981131780),(1401,1148550411634475184),(1402,4686036006804967399511),(1403,139102516584605),(1404,37783101318059662709833774),(1405,1148550411634589886),(1406,130857387614409),(1407,9408924972110828986569),(1408,12684107838),(1409,906210496653181138927253831743),(1410,3837283095438648746009),(1411,8855473069064907989020),(1412,46734747344921),(1413,69826370846779),(1414,9408979023553701355727),(1415,68725181653069),(1416,1819489987478298665),(1417,12684615805),(1418,9408947493957323702462),(1419,117111478722707),(1420,9076798001594171441302),(1421,6107603012),(1422,9408947495606255362220),(1423,1148550411634450625),(1424,1040449725382860936),(1425,132505782591689),(1426,139104395690171),(1427,508963937866588197),(1428,1824027674583752780),(1429,52231030382600),(1430,222854899623056136559195734025),(1431,1130504673687797908),(1432,9076798001593969074199),(1433,981902929958609095),(1434,968391031363379333),(1435,114362699792517),(1436,959382182505652371),(1437,77078245480486929828659406),(1438,77078356133924276226678990),(1439,1040453574142902404),(1440,1148557009375371469),(1441,2089209),(1443,16845873277),(1444,1643855650264489988),(1445,33853944681730844303654916),(1446,277331515164825509708756983869),(1448,69519728665474378209755270),(1449,468430992672694351),(1450,6510215247),(1451,140202431144134),(1452,5172623582532897679568863211520038),(1453,563017030878896181),(1454,1076486768202145926),(1455,1013431975842226336),(1456,905307647540011140),(1457,7416419879479216906373),(1459,1148550411634352305),(1460,609136020865038158979241525385),(1461,13154680941),(1462,132505111470256),(1463,6789122481387425898629),(1464,508963389319012425),(1465,572019281996005438),(1466,9408708775686396280992),(1467,55616823422429918951276679),(1468,1035937876733272169),(1469,828750302635262087),(1470,1080933736470208537),(1471,16577495204),(1472,132506319233197),(1474,9335047902374241239068),(1476,15839584420),(1477,15839584452),(1478,1108003720128938134),(1479,120960574890132),(1480,1013431976714674377),(1481,572019281391935567),(1483,232759931426677612220204130308),(1484,161084493905996),(1485,120960709206212),(1486,4169432575156343218193),(1487,1139540463198052540),(1488,1085497267669508272),(1489,8389140525),(1490,1085491220154228896),(1491,1126035162276708530),(1492,120960574963845),(1493,7268863942938726662278),(1494,29139004497942),(1495,990909029500035205),(1496,1148544913740783817),(1497,508966138500735024),(1498,846776247090618516),(1499,1148555360108077278),(1500,1148548761964372158),(1501,1148550411231813822),(1502,936859236700463237),(1503,54432134520902),(1504,1040449725517054102),(1505,1017921280006226052),(1506,9408924968810616053929),(1507,7416419872881677353108),(1509,105015844151468),(1510,139103321833629),(1511,1139548159443837116),(1512,1013431975841890449),(1513,1108003719927685270),(1514,1121518367436087446),(1515,139102986543292),(1516,124258304303237),(1517,136903627645081),(1518,117112082899092),(1519,35738288988177),(1520,16711688345),(1521,8302034753246813757597),(1522,1013427027905642644),(1523,1108007568553951367),(1524,1013428127551135879),(1525,1121518367436087431),(1526,139104396001444),(1528,2040019),(1529,1139547610023633044),(1530,40133852315665),(1531,77078245493997728710770894),(1532,1139528917520589001),(1533,1139527817807241369),(1534,1139528917520195737),(1535,1085481323140251784),(1536,139102986592444),(1537,132504910110884),(1538,1040442027995627655),(1539,138003609215111),(1540,1013431976714576025),(1541,1013427027636887700),(1542,8302034753246612496544),(1543,139104396042404),(1544,572025879736934462),(1546,1148541614803312848),(1547,120960574455955),(1549,8892402629995650343087),(1550,138554573168781),(1551,117111478452371),(1552,15503753380),(1553,9408852908469007302810),(1554,1139547611097473237),(1555,1085485721992159433),(1556,139102516814029),(1557,7674750867053080682629),(1558,1013431975909269657),(1559,4169459613796873543697),(1560,1135039063399170237),(1561,1108007568822427783),(1563,34156250045217882449068076),(1564,5903647236803349586053),(1565,1148550410023805104),(1567,64987400661665223802036359),(1568,1148550410090963120),(1569,609136020754357694537387278470),(1570,8523224517304988532871),(1571,990910129817165977),(1572,120960709206217),(1573,1108007568822427798),(1575,950367285595668612),(1576,1085491218744901768),(1577,117111478493331),(1578,7416419867933875028103),(1579,1067415241073754160),(1580,959381083329470617),(1583,7859141737249454194841),(1584,1139540462862327995),(1585,959367887847760019),(1586,1139543210366345404),(1587,1148550411634532553),(1588,8265145769249046364316),(1589,47834460635158),(1590,65894131933376791251583111),(1591,1148548762367180998),(1593,4685981958111276752969),(1594,8486466154740724072582),(1595,68727664943181),(1596,1842018980395655174),(1597,1013429776953229513),(1598,123709689569481),(1599,1139547610023633084),(1600,1139548159443722414),(1601,6789194545579406041221),(1602,69827377405981),(1603,68727664451629),(1604,69824827506713),(1605,2535603291981519605143532657352750),(1606,1819524076029878332),(1607,69824827367446),(1608,47833655091225),(1609,15838257189),(1610,68723839320093),(1611,12818325552),(1612,69824827367449),(1613,22541666254865),(1614,9335065929424987136153),(1615,950360688592978068),(1616,118211795820692),(1617,1148557009174192318),(1618,7584096273),(1619,4021858626415561875526),(1620,8301904132363334844569),(1621,77077839584549018143350918),(1622,106115422920873),(1623,127007888580741),(1624,9408979023553701093565),(1625,7416352313939464470676),(1627,1139543211171651741),(1628,123709823770784),(1629,8523620439),(1630,14026547294),(1631,129755862343813),(1632,7121204408760111628421),(1633,954875284611965093),(1634,1139543211977056432),(1635,1139534415078768841),(1636,1085491220153835665),(1637,1139534415213011092),(1638,1013428127953821844),(1639,1013427028240867476),(1640,8301940153461960220805),(1641,7121289988699581685929),(1642,1148555359436914878),(1643,995412079304810661),(1644,463918595274121235),(1645,4058752127208774099017),(1646,9408924968811555397777),(1647,6644473876),(1648,463918595878494230),(1649,6107619353),(1650,342312608973602825),(1651,563017029335531597),(1652,7932928713543084351635),(1653,8301904129062719357064),(1654,7859141737248514539653),(1655,1080973868241920017),(1656,9408852905719624155286),(1657,8892344075503711551645),(1658,508963937866604583),(1659,122060220211335),(1660,1040455223679312073),(1661,69826371084375),(1662,69826371051545),(1663,58337533764408135539343493),(1664,3136216737647807332357),(1665,123709689569425),(1666,139104999932077),(1667,1819479540909793286),(1668,126455716831366),(1669,135804451725513),(1670,27203967239144242988359686),(1671,69824827531286),(1672,21762140573662811898560516),(1673,3210026231940983791641),(1674,4169459613798484222000),(1675,7674777890300112265352),(1676,9408978994412817457305),(1677,7121298999746992775313),(1678,140204712665279),(1679,1139543211977023664),(1680,76473265962750964663812252),(1681,1013430876397641881),(1682,8744747577974843482260),(1683,8191322730618124664967),(1684,68725181423645),(1685,7416460411875863240837),(1686,1144013269787705364),(1687,572004986935435337),(1688,623994324093756122520821670036),(1689,864795044384989340),(1690,1787942797505085444),(1691,69824827531289),(1692,4169459613796068098093),(1693,8892344063958034227353),(1694,64080595611985659475263641),(1696,1108016365720846471),(1697,828750302635253896),(1698,40133852299281),(1699,382835107062530056),(1700,9408924959465169879213),(1701,81915294171144),(1702,3837386685927331012676),(1703,1013430876397641873),(1704,1139537711398584407),(1705,7933059319581075726472),(1706,12684107824),(1707,5792966772360890876038),(1708,1139534415213011140),(1709,1139534415213011077),(1710,1062973769289965737),(1711,47834460495897),(1712,1842007985816510510),(1713,31131795439656287464644612),(1714,309512213530320782689804173358),(1715,161082346160172),(1716,8389492827),(1717,1112492474403037348),(1718,3837251556495415607321),(1719,1035941177416278183),(1720,1080956277666685031),(1721,69827377856572),(1723,1017851452963856404),(1725,4058752127208505663561),(1726,382843355748802585),(1727,7859182271293958594710),(1728,6789122479188201316487),(1729,1035941177416278159),(1730,572025879736934465),(1731,222852783928994738480156295172),(1732,68723436593188),(1733,572024229798355023),(1734,3136207726600731828249),(1735,3320796782122099875865),(1736,3837283095438514528281),(1738,68726724976693),(1739,508942496182009901),(1741,508967238012370989),(1742,108307734503444),(1743,468426593351049284),(1744,1139534415614607388),(1745,38387564232378275183771710),(1746,563017029469773901),(1747,554003234286264358),(1748,468430992672546863),(1749,4169432579004164341805),(1750,46733606690845),(1751,14647097629632178044934),(1752,391835709247488007),(1753,69825297096763),(1754,2398360480549229871108),(1755,62126769537041),(1756,1085491220020043936),(1757,1085497266327330992),(1758,572025878461669447),(1759,572025877991931983),(1760,8389353532),(1761,1819489987679600669),(1762,1013431426824650909),(1763,123709890871453),(1764,105011884302446),(1765,3837242545447534395399),(1766,1819487788119474205),(1767,88255421988844984502124548),(1768,9408924964962526896304),(1769,131404123218092),(1770,105561640116311),(1771,4169450606598088564753),(1772,1148557009375469774),(1773,7121271971552024567961),(1774,88253983147315782721110020),(1775,1085491218744918212),(1776,4501505510174121058354),(1777,1148541613997940896),(1778,102266461036689),(1779,1148557007965921437),(1780,105563585749045),(1781,1148557008301310109),(1782,292763115857453076),(1783,572019281996005441),(1784,9076870067985174896847),(1785,1085491219885859022),(1786,9335065917328211706009),(1787,132506252427473),(1788,4021858607171692167176),(1789,140203907670214),(1790,270245116378251269),(1791,88255237579957639766507524),(1792,626470505997975942253816258729),(1793,139100905013276),(1794,2039934),(1795,16710631448),(1796,217707664891948),(1797,16711491648),(1798,217707664867372),(1799,9335043399330544681120),(1800,2039910),(1801,16711688216),(1802,495453140528185395),(1803,9408979025753060131009),(1804,4169401049959085973521),(1805,12886466733),(1806,139101174472756),(1807,139104396009660),(1808,1139534415615606988),(1810,1148557009711145185),(1811,1148557007831810236),(1813,1085491218744918085),(1814,1139543209829433521),(1815,238718270792957957),(1816,5839167556),(1817,131952670613609),(1818,17046446167),(1819,1148557008704118973),(1820,17047486551),(1821,85767611654165),(1822,1148550411634335919),(1823,6510190665),(1824,32989308690452),(1826,13221142610),(1827,92367097765961),(1828,35737685041172),(1829,9335092949922434326615),(1830,1148557009374421057),(1831,1148550411634598095),(1833,105561639804953),(1834,3837287601237500936200),(1835,69823350825001),(1836,7674732831760427630725),(1837,69825095983126),(1839,85770430324789),(1842,9408965510005369086171),(1843,1085481323140268168),(1846,62871559102898836952203396),(1847,109959283810345),(1849,9334989356133740912785),(1850,97926828689898649003040838),(1851,1842001386330562566),(1852,959381083329708168),(1854,905329640121639047),(1855,1139527817539190980),(1856,131954818097257),(1857,8855473066865884733464),(1859,8486403099393105141824),(1860,8486403077402872586264),(1861,8855473088856117289024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598599,get4 s2598599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1418284e10d2d 0x1aa42e18131017a 0x2dc4bb8051057a 0x5542ca82d50a56) (w 0x392c13882d480a3 0x105a05bc05102aa 0x43c0058c7d07e2 0xb542958b8f0a46)) (q (w 0x28b41de80b70396 0x22a2028c15500a2 0x15bc27e40b786ea 0x3960d0858c817b) (w 0x29ca098c4cb09f9 0x2cdc00541558c1a 0x9c648184da8327 0x8c2182c0f90295))) (q (q (w 0x85c21484a30c4a 0xdd62ec8b5a8663 0x2efa1fbc2850e91 0x16e2270cb5308a6) (w 0x288a2c6c5bb1246 0x195c48a45c184c2 0xc3c0c081708b87 0x186e359860d81ae)) (q (w 0x1a5e33c866f0fb1 0x60446a8db71031 0x86c34a86b3063a 0x161c25681ad0956) (w 0x1d2628f858b071e 0x34c1b282cf02c9 0x1acc682830f0b3e 0x13fc32b8413082a)))) (q (q (q (w 0x134446a861b0a02 0x162c0ce85870d2a 0x86c3ec42cf8a3e 0xe3c3a482cf06cb) (w 0x302416788ca8e93 0x1d7628f858b0af6 0x1f0a3dbcdcd0e81 0x167c18e81b3059a)) (q (w 0x1b5c32b84130d66 0x186c459850109fe 0x161c256858b035a 0x6b40c086b2835b) (w 0x1d741b284d111aa 0x86c2c586950e92 0x2b4c35b44138a3e 0x11dc2c581ad0302))) (q (q (w 0x17e42e2821b0ede 0x12b43ba87730ef2 0xb3a0c0c5870956 0x33e459e81811812) (w 0x104c3b784d111aa 0x1a5421684ab095a 0x60610d851f0b0e 0x5c427f800907f9)) (q (w 0x5c6359830f0c1a 0x312a0d6c51f10b5 0x23540b886750c36 0x6b425a81a106ca) (w 0x1a54215842d0302 0x5c628f858b0b0e 0x86c0c0c6970fc1 0xc3c069417182e2))))) (q (q (q (q (w 0x1a542668a6d0a36 0x1a5435987d70a3e 0x34e0b8851f0b16 0x5c60a78b31081d) (w 0x109c09781330dc1 0xb3e1f384fc835b 0x1afa187c56d092d 0x15b416743659b4e)) (q (w 0x104e1bf8732859f 0xb1c37983370371 0xebc32884c10e6a 0x256c26f84db0762) (w 0x15b45af4337889e 0x4ac04b81688763 0x2dfc33184fc892f 0x19cc484451b8b3e))) (q (q (w 0x186e013851a8c1b 0x186c0b4801f0a35 0x10bc2b6858f08c6 0x287c09f813d092e) (w 0x14cc29781a91a7a 0x118c21744978a3e 0x17e4143887e8a37 0x1f743d987670fbe)) (q (w 0x2b450c87e10fca 0x6a42c7847705e2 0x119c2f5862085e3 0x18344228385073a) (w 0x6a42c782f1157e 0x15b405642f1892e 0x782178c2f1073b 0x13f427f8663027e)))) (q (q (q (w 0x19d4056856d07e6 0x293c3ef41e185e2 0x1ecc3b384a70bae 0x2f6c21787e10faa) (w 0x15a469184771972 0x7860f081a90b16 0x32e4691842f0952 0x135c0d4858b0ad2)) (q (w 0x125e24f80ac85e3 0x7821cec39d0b1d 0xe7417884d7092e 0x782178c1a905e2) (w 0x14ac056856d17a2 0x30a425a41e18352 0x15a44f987d702ba 0x784691858b1972))) (q (q (w 0x2f420aec1a905e2 0xab405681e18ada 0x38b41d28e0f04b6 0x37d417183551392) (w 0x2a20aec1a902ba 0x1ec455184a91906 0x5a41ac8a6f1ce6 0x22c1d583a911ca)) (q (w 0x96e17681a90546 0xa3c1d4826911b1 0xab60d4815d05da 0xab425a8e211a45) (w 0x16ea156c15d04b6 0xea413485c10cba 0x1abc0d482ed051e 0x350c269887116d2)))))) (q (q (q (q (q (w 0x30a421f812b027a 0x94c156852f1a46 0x574176828f11ca 0x2dec470412b8352) (w 0x574176812b02c6 0x320c660412b8352 0x6a414785c10256 0x34a095c15d05da)) (q (w 0x29bc52442538ad2 0x94c095842f0352 0x2a742ec86b08257 0x1f843ea87670fbe) (w 0xeac136825b17b6 0x6a450c815d05da 0xe9444d83150256 0x5741768a6f0756))) (q (q (w 0x1704101425b8352 0x2146608027051e 0x4fc09e800b04b6 0x15b42c7846309fe) (w 0x6a40ae82ed0256 0x2f633980bc8257 0xec41298a13085d 0x1412095c1a90256)) (q (w 0x140a0415d92de 0xab62e38d4c84b7 0xbc630b83f318dd 0xd660a7800f0295) (w 0xe76339856f1555 0xea66fd804f0581 0x33b224bc3390a75 0x4c552453b8396)))) (q (q (q (w 0x54426f84db0062 0x48445a45c18296 0x196c33384fc8bd7 0x1f6410d87d68c37) (w 0x1a5e03787ea8d2b 0x178235bc48d149d 0x31ca399c70b0e9e 0x1a1c57c47498aa2)) (q (w 0xcbc1ca475d8d12 0x68c50083a48ee7 0x13142ad88388f63 0x192c1ba85a28f9b) (w 0xcbc16682c70366 0x86c028880886eb 0x20a619782c48fa3 0x2f2427c5751585))) (q (q (w 0x21a242dc56f10ae 0x15bc30648a7952a 0x232e3498a2e916b 0x36ba46cc5311819) (w 0x130c26d48e181da 0xff2076c0ed11cb 0x14a4508490388c6 0x248e4c984da923b)) (q (w 0x210a497c56f0b1d 0x141a4a6c3af0bb6 0xf842d7495b8282 0xbbc34043e18b62) (w 0x265e29684ea92df 0x17aa4d3c56f13a1 0xcc0a645eb8a5a 0x3a407b86de93ab))))) (q (q (q (q (w 0x16e4132862293e7 0x1b46a34a118b7e 0xe9446283aa943f 0x288e2ac8946918b) (w 0x281a527c52d09c5 0x34942d082398472 0x29b62a4857c940f 0x15b45f34a738912)) (q (w 0x2a562b48be6950f 0x1a6434d893918dd 0x24e65db860b0cba 0x245254ec64909e5) (w 0x12c46a748f791ee 0x2b1608c84e69557 0x2f9c09e88f50015 0x198c32b88f58a02))) (q (q (w 0x2b4e039800a958f 0x3f64e680fd11b9 0x32e42c8856b18f5 0x1b6c16548dd8b16) (w 0x2736141839a8597 0x13a2598cbf109c9 0x552274c06300b6 0xef4627415587e6)) (q (w 0x32c23480c0968b 0x2d165a288ea969f 0x23a23b9c2850ee5 0x2cfc281851108d6) (w 0x13fa5a9c6750996 0x5c2238c46d08e2 0xfcc4fd4b6580da 0x147427249fb8cea)))) (q (q (q (w 0x36e25c1c4cb16d3 0x8941cd4b878a52 0x35c0c34b95845a 0xcec16640d781a2) (w 0x14540ba4bbf81e2 0x2ce25e4c18d02eb 0x17743554b39899e 0xd1c1454bd1867a)) (q (w 0x1c0436f870f026e 0xe6c1cb824b0e12 0xd1e2eb8d6c826f 0x160c2bf84530925) (w 0x6241b3818c8927 0xd9e21983b48313 0xdd21dac5691895 0x23464688bdb875a))) (q (q (w 0x2fbe17082a50409 0x2b125f8c3ed1bbd 0x149427243bf877e 0x265e08a8996958b) (w 0x32fc21084a1122d 0xd5461849178782 0x88c11082cc981b 0x139401089ae9827)) (q (w 0x14b44cb8b7b02d2 0x38241cc49af833a 0x30a658785829833 0x140a61ac5ed1b75) (w 0x10b42a04c3d827a 0x3446504c4d8852 0x2f961e18be498b7 0x245262ec51d085d))))))) (q (q (q (q (q (q (w 0x196432b8891077a 0x10ac29880a098df 0x31c608881608143 0xe32135c26b0169) (w 0x11bc18b4c73861a 0x126c68b831698f7 0x9a410e4c83810e 0x33060028124996b)) (q (w 0x162c2c885691bed 0x190c1208cb499db 0x1a8a65ac30d0c8a 0xdfc1be8d0595f2) (w 0x345e2b3855f0d0a 0x33b450c8b8718b9 0x18ec14b862498bb 0x18ee50083a68c4b))) (q (q (w 0x2a860cd8aa11bb5 0x2852312c6250c89 0x146434f4ced8bee 0x2db228cc9d30cd2) (w 0x29bc716469f8946 0x145c33449d3852e 0x35606880d50a02 0x144c5a980d90cd1)) (q (w 0x132c06a84e509ce 0x55206ac5950cea 0x17945c540d98cea 0x35600380d482ab) (w 0x145e5ab8c3307f9 0x1b62135c47304d5 0x2d4e0318a6f80b6 0xfee6fd83a907f5)))) (q (q (q (w 0x119c231885710a1 0x2dae5b586aa96db 0x368a69ec7231ce9 0x5c4934d3f8bf2) (w 0x221633988849a8f 0x136a6a6c6731c2d 0x14d26a3c4d91a8e 0x353e2658c49159a)) (q (w 0x193427e83cd0b5d 0x9942df4d75897a 0x188c33a83ed0b2a 0x15bc59e461f8c3e) (w 0xaa61548d1a8c47 0x183630885750c19 0xf92581cb030d81 0xf962058411006a))) (q (q (w 0x155468dc4790af9 0x35e63398b1c8aab 0x39e25e0c3f91781 0x29d26c9c07d07d6) (w 0x15344544a758232 0x47e08f885e9b33 0x24165f5890517a9 0x33025eac529085d)) (q (w 0x29bc39a40098012 0x103c1b3840c94df 0x2fae34c8b3a86cf 0x3592660cb53029d) (w 0x2bac1cc839b06ee 0x320413489089acb 0x2d52640c6930d96 0x99c05a4da388f2))))) (q (q (q (q (w 0x1c08880a09b5f 0x16544bb4db9833a 0x9422383ca9b77 0x114622884e0804b) (w 0x138618682331795 0x13f452584d30281 0x125a5e5c6730ade 0x1e8a4a1c9430c96)) (q (w 0x25b26e6c78901e2 0x20fc5818db304ae 0x25b6342855b19f6 0x13d4277864d0499) (w 0x4bc0998db4849b 0xe6c0a7827919f7 0x4bc69a4db5872e 0xddc1b986dc9a6b))) (q (q (w 0x135626a869c9bb7 0x1a764d889b30015 0x26c603685d70819 0x1682495c4d11255) (w 0xb726fac1cb078e 0x29da1afc1c906be 0x14940044a5d94ba 0x29de26684e709c6)) (q (w 0x278270bc51d17a9 0x128c2104e218506 0x92c21a88a89c47 0x2bac1cd83970d56) (w 0xbfc1854e299746 0x38b60d581e08617 0x303a721c0f102a1 0x335e2f18b8b19ae)))) (q (q (q (w 0x1d642dd81db1321 0x70c014897f176a 0xb7a3acc2e70b2a 0x24e43da497992f2) (w 0x12c407249398fe2 0x269e33989a692ff 0x1a925dac5331901 0x8961998395044a)) (q (w 0xe564948435194d 0x329e41f82571429 0x34a52bcd7114ad 0x86467f4d718ad6) (w 0x334e1a88cd299ff 0x14ea5c8c5291721 0x6a4497453b8246 0x2a562688a94925f))) (q (q (w 0x2db261ec4d31879 0x14cc1ad4b6d8aea 0x28600380a086b7 0x32d24c6c5cf1319) (w 0x4fc0054cb589c2 0x245e04489169c97 0x36d2274c06d09d1 0x97405a4db580da)) (q (w 0x20aa12ec0cb0186 0x2bca728c8030b96 0x172c3ee4e5d8956 0x367420e4e618faa) (w 0x245c071800b009a 0xbb40b38d4302d2 0x245e0d4821b0122 0x38ca6a1ce3300dd)))))) (q (q (q (q (q (w 0x1bfa48bc06f122e 0x39f40054d9d8122 0x8140ed883c9cc7 0x32b4669889b043a) (w 0x1bc73182b70386 0x22437f4cd385c2 0x86c3f146ff99a6 0x245c1c9886299a7)) (q (w 0x9f237fcd430dfe 0x7ae19783ad03d6 0x245e60e8d250311 0x56260ec83d00dd) (w 0x38c4ee8cb31c8a 0x5666a184bf10c6 0x16f45ec8c450015 0x2443cc82e70386))) (q (q (w 0x23045e345bd8b2a 0x10741e684f3025a 0x218c07184d9075a 0x2440f284bf1a52) (w 0x1cfc6db44f39a86 0x2c1c3d485bd119e 0x1f8a2dec19d0f3a 0x1bc0ac85bd09e6)) (q (w 0x1d546a1821b0dfe 0x13ce35487c282b3 0x5646a18e31075a 0x25ec5f74159983a) (w 0x16545c081c3195a 0x1bfe2f38ba08b7b 0x55239fc1a91749 0x159439541558772)))) (q (q (q (w 0x36942d284010e57 0x1d5625f8dbf0d0a 0x37046b4822d12d9 0x12fc6698dbf0eaa) (w 0x1d562d281590c4e 0x37046b48b4d1635 0x1f923ccc4bf084a 0x1d542ca842f1762)) (q (w 0x16ec12c858c919f 0x554467496d8c7e 0x1a6473248cf82b2 0x1d5446787e513bb) (w 0x34ec6ea475582b2 0x1f8c3ee85cd0f66 0x56410d806f0f02 0x233e3f28d370eaa))) (q (q (w 0x1dfa583c52117c5 0x179c496821d195a 0x1df45e282a50c8a 0x2c1c3c6877b0b9a) (w 0x1df62b584ab0e7e 0x53c0298e450835 0xf340ac84ab097e 0x265220dc13518d6)) (q (w 0x8bc0ce83ad14f6 0x1df43c087d3174a 0x1f742e687b30836 0x1bc467856b0fc6) (w 0x1d540ac84bf0436 0x1fbc2e687b48837 0x169e2d38a148efb 0xe4c3e188d10fa5))))) (q (q (q (q (w 0xe4e60181c3054a 0x1a7c20d8dd10fc9 0x325c366469f82b2 0x1f4c21786110ae2) (w 0xe4c0ac841b0fca 0x56434f826d054a 0x289a1c9c7b319a6 0x394c152856519da)) (q (w 0x1e0466981590f66 0x17343ee43938726 0x1d5403783930837 0x13641e68e2a8727) (w 0x12fc39f854709de 0x1aac19a81ba8d3f 0xffc2278d47086e 0xf3403d81eb18d6))) (q (q (w 0x8bc6ef8c510efa 0x136c26c83ad002e 0x12fc27687990d3e 0x1d540ac86270802) (w 0x566037839319a6 0x197449e82590b75 0x37dc49d41bb8ce2 0x2d42117c60b13ba)) (q (w 0x129c1e580050042 0x179c10781bf0c8a 0x85c1178b79053a 0x8be730806e841f) (w 0x13b42b883fb02b2 0x38f449e425982b2 0xe4e3058bb70d9a 0x1a7e3cf85cb0f4d)))) (q (q (q (w 0x83c12c83931cc1 0x3a040ac806f09ae 0x1ba107c15900de 0x70c56e42599d02) (w 0x1f521c9c5950d52 0x321c2ef473f9c8e 0x1a1463c874f1252 0x109c2ad8b028eab)) (q (w 0x12fc05d455b8eae 0x36fc6d2872a8177 0x1cae40287990d0a 0x96431384bf0176) (w 0x2ee2d28159041e 0x169443187210ab5 0x1a146d284bf1b7e 0x56405d82590c4e))) (q (q (w 0x8322adc20f0fca 0x1d642ce80210c6e 0x165435481c30726 0x18de10787e48727) (w 0x1e043e188c10725 0x135c43187550e7e 0x1bc2eb86270436 0x1f0a354c6851b4a)) (q (w 0x218c3aa873f0b7a 0x1a146d2806f0c4e 0x156c05d86370d52 0x12fc395815904b2) (w 0x56410782590c4e 0x16f41c940bb8b4a 0x2ec3f1420f85ce 0x5640378e610436)))))))) (q (q (q (q (q (q (q (w 0x33e41dc842e8177 0x1faa0accbf101b2 0x9663f987e90176 0x167a173c33b10d9) (w 0x19d44fc43938782 0x16f608b816a8ab7 0x18de339856f17cd 0x25b2354c10d182d)) (q (w 0x16e40e581c312ce 0x2e2c5c485950cea 0x86c028880a8e57 0x13f425083fc8e7f) (w 0x19542148587180e 0x115c6de44a18cbe 0x11542298a1488af 0x94412b85b488ab))) (q (q (w 0x1d565b6858e84af 0x1d662c5843d0b1d 0x31c23bec6191279 0x198c2ce477f810e) (w 0x1ed646f8c508f3f 0x2cca436c3c906dd 0x14744e248cf91b2 0xca454f48d1899a)) (q (w 0x21da194c2a51512 0x2f7a4b3c4cd0a3a 0x7c64f496d86f6 0x1c4a4fcc11b14ea) (w 0x130c1eb4a758aae 0x2a2626f84db0982 0x1cd254fc13f18a9 0x33a40054add8aae)))) (q (q (q (w 0xb8c6958a9f953e 0x4f42698864969b 0x2de61f5841e96a3 0x4ee0a5813b02a1) (w 0x15245e2cab10b05 0x154465345498afe 0x15f419f863097df 0x2d4c72a840e867f)) (q (w 0x18243a887530e0e 0x1d460d288f28c13 0x16c2479cad91831 0x13aa5f8c5fd03a2) (w 0x12f428043c5878a 0x395c6c64c17825a 0xfbc0468d569833 0x7c4804c1d89fe))) (q (q (w 0x1b42622c663189e 0x35a262ac621127a 0x31ae3a784270bbe 0x1a14494830b0d4d) (w 0x2c162eb8b048617 0x10ba638cc970739 0x1d6e30589dd0eb6 0x16de28385b70da1)) (q (w 0x5440a781330e41 0x2b04213873516a6 0x93c6d386a298f3 0xddc1cc85df0492) (w 0x1d345758ba31152 0x368c63c45df8e26 0x30e23a6cab51c7e 0x11442134c398222))))) (q (q (q (q (w 0x325e714858298f3 0x32ce640860d0a69 0x16d6124824f0b69 0x13d2676c2570732) (w 0x10d43514d25826a 0x159c6c74d378afa 0x640f94d3b8abe 0x152c57c41f38026)) (q (w 0x350e02081e28a97 0x2e9a6a3c5f71b91 0x14b40724d578ce2 0x2fae2168bea9b1b) (w 0x360a552caa509b9 0x1104054446f88de 0x85c14a8aa30192 0x107421f851a852b))) (q (q (w 0x15c450b4d838b36 0x36961718a0c942f 0x19026dec9d31a3d 0x184424e86cd09c2) (w 0x147c297842f0ae2 0x1a4c42c85e3145e 0x28be6d287c289c3 0x19c430585950b19)) (q (w 0x36962b58c088b1b 0x1f0a4c7c98f0f85 0x12ac1834cad995a 0x36fe24e842e860f) (w 0x1443f14dc98a3a 0x2a54543842e9ba3 0x37562ca8b80950f 0x37de1a8829f074d)))) (q (q (q (w 0x38a633886990d95 0x5840b1808b05ed 0x38f6188821c9c57 0xf12507ca0f13ed) (w 0x4fc5e043c58a52 0xd544e983aa9783 0x1f0c172868086ab 0x1ce45af842e85cb)) (q (w 0x3916298852116bf 0x1f8a723c57317d5 0x357c3eb4e558d2a 0x9c5e14e638fb2) (w 0x19641de88eb1202 0xaf473186790cae 0x1f5413182e512de 0x3142480cbe10f02))) (q (q (w 0x12ac46f838b0086 0x14410d880c91bf 0x398e2b78d4c9787 0x1a642b9816f08bd) (w 0x1c5619387149ccb 0x39a60d1852d0b15 0x39b25a5c4371695 0x582735c88907da)) (q (w 0x312a736c77f16c2 0x2272738c6730ae6 0x2d8c54f489d8a52 0x2d8e1f58416953f) (w 0xdba739c5470afd 0xcec4dd4e799756 0x155c2e042e785ce 0x26ee07c857f1852)))))) (q (q (q (q (q (w 0x15b418781310a85 0xc3e214842d07ce 0x377a61ac2a11869 0x14442c843e987d2) (w 0x2ec3d04ddf8b1e 0x15a443d4e7b8f46 0x205c05d880a9cfb 0x2f265e481869d0b)) (q (w 0x35cc746c22b0599 0xdfc4544e8f8672 0x71c2de4e9186fa 0x16f600e800a838f) (w 0x205239fc73f102d 0x36dc3b347d18fa2 0x3a56227842e9d27 0x21326c3c0f51b0d))) (q (q (w 0x13542174e97863e 0x7ae0f5899489ab 0x2d6a1e3c3c7085d 0x280c3cd4e998c96) (w 0x3a6e25485909407 0xb1a74ec3330e15 0x3c43d64e9f9d32 0x1ed625587b49d43)) (q (w 0x3a8e6ef8dc50b21 0x2ea2752c9910319 0x2c3c4544ba9917e 0xadc08782dc9d4f) (w 0x58461c8ad29d53 0x12ec1cf841e95a7 0xcbc0f5439f883a 0x8741a785ba83d7)))) (q (q (q (w 0x4f4280434f92f6 0x2ee630b8bb892f7 0x162a755ce4b167d 0x371c2c54847908e) (w 0x1f0a756c79d0dfa 0x4f459f4e799cf2 0x3ac4f54b3f9d56 0x133456240eb93e2)) (q (w 0x295651a8a5493e3 0xe7a562cc7d166d 0x2a21cfc03f0096 0x30e06480c3046a) (w 0x39211ac1a11d35 0x86c3f540e58952 0x15d44844b378fd2 0x33bc3ba4e9b8c2e))) (q (q (w 0x33be2ff8af88eeb 0x340c755c0ad0b21 0x10ba716c1ab1c5a 0xae426a4eaf96ae) (w 0x8d611a88c88573 0x135619c87170d49 0x281238bce4511b9 0x2cec363842908ce)) (q (w 0x28ec3f248c997d6 0x2d0c33687dd0fbe 0x1f0a46ec7e30a8e 0x331c3eb4a05912e) (w 0x196433787d90436 0x237646e87d50cf2 0x380446f858510b1 0x98c33c86550cae))))) (q (q (q (q (w 0x1f4a2c2c6810cda 0x1664103826d127e 0x225c3e185850fc6 0x1f4534804f18a2) (w 0x191246fc8dd1202 0x12ac34088df1aba 0x237e46e86790cae 0x1f8c2a38a151c09)) (q (w 0x289c2fb88dd0b0a 0x237c1c58a690402 0x237413186810cda 0x6742a142018faa) (w 0x10b421485870b1e 0x34c5c887bc8b0b 0x1aa2069c7e30a56 0x276470247bd8a5a))) (q (q (w 0x1a5246fc7e311bb 0x382c46f86790cde 0x31bc33c48df940a 0x281646f87d50d42) (w 0x15e2534ce930fbd 0x1f4a2bcc3bd11a2 0x21ec44b852d114e 0x237c702896f140a)) (q (w 0x237c06982010faa 0x2de2069c7d50402 0x300a100c42f18fa 0x1c7625183b90e3a) (w 0x27f244bc4c11151 0x14e45d748a78cde 0x25be2b4842e91bf 0x1f0a4fec67317d5)))) (q (q (q (w 0x15ac5f5435386a6 0x1f0a502c66d0cd6 0x23a45cd42eb85d6 0x2144236890896f3) (w 0x15f2428c6730aea 0x35e25c8c47d0a9e 0x1a0c4a84cc78bce 0x2a226aec6c70c82)) (q (w 0x9ac0604d0d9a1a 0x382e08a88ea9c03 0x532722c65f09cd 0x3692758c06301ea) (w 0x2fd26d2c42f1c2e 0x223c3e14e17826a 0x3ace129842e911f 0x18c261fc3e7187d))) (q (q (w 0x1f0a572c60115ca 0x4843e145eb8bd6 0x3ade2b68a969d6b 0x1b2246bc4a711ad) (w 0x29f260dc6131836 0x44c3e14eb9843e 0x10b42b985168227 0xade15b87c28a2f)) (q (w 0x3a9275dc65109a9 0x4641e241218242 0x18045718630878b 0x1aee35d83989d4b) (w 0x2962171c2e30f85 0x3c4724422b8456 0x2d6c11085a894b3 0x8861958b950736))))))) (q (q (q (q (q (q (w 0x82a2d4cb6d125d 0x1f0a169c20705a6 0x6f43e1435d86ba 0xb5e16b87c2837b) (w 0x1f0a16dc2db0f85 0xd143e142d985b2 0xd461a887c2868b 0x1f0a08dc11b0f85)) (q (w 0xb7c3e142dd85ba 0x49615e812485bf 0x1f0a094c2bd0251 0x41c3e1411d823a) (w 0x43e08787c2820f 0x1f0a08bc1170f85 0x48c3e142d185a2 0xb8617087c28247))) (q (q (w 0xdb20e0c1c10f85 0xad43e1436d857a 0xd2e1a587c2856b 0x1f0a1a6c34d0f85) (w 0x7243e141c38386 0x72e0e587c28393 0xbda17ac2bd05e9 0xaf40e642f7857a)) (q (w 0xda615e8368839b 0x1f0a1b0c3610f85 0x26443e1487790ee 0x37615e80dc9323) (w 0x1f0a541ca830f85 0x28e43e14a299452 0x291652287c29473 0x1f0a4e4c9c90f85)))) (q (q (q (w 0x24643e1499b9336 0x277e4ef87c29233 0x1f0a4f5c9eb0f85 0x290c3e14a3d947a) (w 0x29c615e8a709487 0x1f0a51bca370f85 0x1d7c3e14a9b9536 0x2c5e58b87c28ebf)) (q (w 0x1f0a435c86b0f85 0x22c43e1487d90fa 0x22e645c87c29163 0x1f0a506ca0d0f85) (w 0x2eac3e1410b8216 0x22ce45987c296b7 0x1f0a070c0e10f85 0x32743e1467d8cfa))) (q (q (w 0x219e43387c2972b 0x313a5d5cc5f0f85 0x2cd43e14c4f857a 0x311e62387c2966b) (w 0x1f0a077c0ef0f85 0x2bdc3e14c5f99d2 0x318e63187c295ef 0x34b264ecd2b0f85)) (q (w 0x35ac3e14ce9857a 0x34b615e8d329a57 0x1b5a201c2bd0805 0xaf436946d7857a) (w 0x65e0cb87c28da7 0x1f0a577caef0f85 0x22b43e14a219442 0x2f665ec87c2915b))))) (q (q (q (q (w 0x1f0a286c2bd0a19 0xaf44e548ab9156 0x26864d087c29397 0x354229dc53b0f85) (w 0x5ac3e14d33857a 0x62615e818882d7 0x1f0a606cc0d0f85 0x22bc3e14b399672)) (q (w 0x35466fa87c2915f 0x1f0a34ec69d0f85 0x2e043e1420f841e 0xd7e1af87c29703) (w 0x2253bc2bd14ed 0x25e43e14009857a 0x245e15e891692f3 0x1f0a4b3c9670f85))) (q (q (w 0x2cbc3e1472b8e56 0x311615e8c44965f 0x1f0a64fcc9f0f85 0x2d343e149f993f2) (w 0xd561aa87c2969b 0x1f0a54fca9f0f85 0xaf47154d6b9bee 0x37de75487c29beb)) (q (w 0x2d120e3c1c70f85 0x36743e142bd857a 0x36766ea87c2968b 0x1f0a075c0eb0f85) (w 0xb4c3e141218242 0x4449884dc85a7 0x19b440544dd8026 0x16541c947c3901e)))) (q (q (q (w 0x159c2af8e908727 0x226e656889a9263 0x375622a8457081d 0x340607f8d010599) (w 0x103a715c5d10d6d 0x52a50ec1f1143a 0x1a47214e9181e6 0x191421d85a29d53)) (q (w 0x3d4717443b8bca 0x3af64f1842e9c5f 0x1f0e3e1821b102d 0x15bc5e58cf70401) (w 0x188c236842904a6 0xad43344201916a 0xd2c16e46698d36 0x14540b9434b856a))) (q (q (w 0x31f467c89fc9797 0x27f62b7858f174a 0x22c434e866311d5 0x2ce420b84210086) (w 0x2c663398b18974b 0x39aa74ec3231d39 0x2ec2615c3ed1856 0xfb433a84fd0cc6)) (q (w 0x17746b383029cd7 0x359e0d48c9c8607 0x15ae2b5852112fd 0x3a7a75fc4cb1599) (w 0x502760c32d01e2 0x2ccc28140d181a2 0x3b0e5438141076a 0x14742178c5b0a09)))))) (q (q (q (q (q (w 0x16f2282cc490a52 0xef4475841919ee 0x31f4599856d0996 0x3124294851d085e) (w 0x14bc59945058a0a 0x387463245bd8a3e 0x90c6a880a69893 0x290c0cd81a506a2)) (q (w 0x21c1e0816b005a 0xb617181cb193a 0x1b1a053c1a5145d 0x72e33986990ae6) (w 0x196c33382b71d85 0x2e7e2f18b9e8487 0xb6a62dc61f15f9 0x319630d84ff02ae))) (q (q (w 0x1d5264ec65b05b5 0x399c21747558ade 0x39ec3d54d519666 0x37e60da8df89ccf) (w 0x15bc497843d1811 0x3aae50c8eaa9813 0x3b0e1dc85e50b35 0x139c013823d0399)) (q (w 0x195c32c8b7f0b36 0x3b160e185a296ff 0x108214bc2970745 0x3a942a54ec79646) (w 0xc9c49485550afa 0x1a1424485d110d2 0xb2e0d982ca8a97 0xe5c72b8179016d)))) (q (q (q (w 0xd8408982d8816f 0x155615b82d886c3 0x1f62764c699085d 0x192c3524ecb80a2) (w 0x1e6c19d87e28d4b 0x314c42489c29d9b 0x3b3e21e85409387 0xb1c3a1864f17e1)) (q (w 0x208c3d2833b0566 0x1d02768c7bb1042 0x6d40db864f17e2 0x63a5f8c2cd058e) (w 0x29b457c418f84e6 0x29b619d89bc84e7 0x133433183bd1b05 0x21264e18c531092))) (q (q (w 0x20643b782870c65 0x207a4e1c0510f72 0xc7431888930bf2 0x1dbc2ec8bf1050e) (w 0x1cfc4e187b91032 0x10f425b8c4d00a2 0x29b440e476f88ee 0x9cc31947b98f46)) (q (w 0x2e442478287031e 0x1e9c3cb87a90ec6 0x63e4de8a6d064e 0x63c4178ca50eed) (w 0x9ce7688824831f 0xfac29a87b9031e 0x63e017876f0832 0x23442948c7d18d9))))) (q (q (q (q (w 0x2c03d89c5077a 0xa1e42483bf18a6 0x9ca3b7c49b1591 0x1dbc29a87b913b6) (w 0x1ec01780e3031e 0x14d42888ece831f 0xfbc61f84ff0832 0x63a139c07b027e)) (q (w 0x1d420c7c27314ae 0x2fc105427385da 0x6fc05440bf82ce 0xc6c6f282070182) (w 0x2fac05f815b0712 0x144c332827306d2 0x170c48a85110a2a 0x1340278049096e))) (q (q (w 0x1074626843d1d9e 0x28e40c78acf18b2 0xa1c03d8c0511d6 0x27141df8c530016) (w 0x1261de88491c16 0x1eac4198c851069 0x144433c8beb0153 0x118c29a842f0b86)) (q (w 0x2c03d8c051472 0xef470583bf18a6 0x21244e2843d0092 0x314c005807b083a) (w 0x10841de8849077e 0xef4629800b00f6 0x1082024c849077e 0x160c3ed40bf96c2)))) (q (q (q (w 0xefc05f84ab08ee 0xef4024884918a6 0x1e94721878a8093 0x14c23b84ab0b06) (w 0x1241de841d082e 0x1f8c536879a817f 0x150426688eb01c6 0x14462683ff02aa)) (q (w 0x56e2bd80bf09da 0x63e2c188f102a1 0x38c02483bd0ef6 0x38c53642739942) (w 0xef45fc8e7e8637 0x63c3c94369984e 0x38c139831b06d2 0x9ce02483bd1942))) (q (q (w 0x9cc6e6818f0f11 0x56e02483bd02b6 0x2efa0c7c52b0fa1 0xffc51682738366) (w 0x20943d2878b189a 0x56c0c780bf0092 0x23ac00e80928637 0xc1c2c78c450356)) (q (w 0x12ac02483bd0716 0x14c0a840938e8a 0x1d140058c1f01c6 0x311447543078636) (w 0xe261de8089003a 0xfa404983750f05 0x307c217879301c6 0x14a41c4800b060e))))))))) (q (q (q (q (q (q (q (q (w 0x63c18d874511a2 0x56c05f8049077a 0xc6e28287da860f 0xc1a0fec1fd0399) (w 0x2a20adc15b0636 0x168c31a82630396 0x740138ec70842 0x1f82054cca1077a)) (q (w 0x2a665080a9120a 0x14442a082731805 0x732139c50506d2 0x2d0c33f83310e3a) (w 0x9cc3d543079806 0x7c18387911066 0x15047678c030842 0xda4054851109f2))) (q (q (w 0x1241de850507da 0x1e42054c15b017e 0x6cc3d58049177e 0x18fa139c15b1066) (w 0x11b463a823103fa 0x14d42868b23004e 0x9cc29187bf0bc6 0x1243c880bf077a)) (q (w 0x9e054815b1036 0x31340498ec10fe5 0x168c1ff88330bb2 0x1eac0138a2d04f6) (w 0x2fc02483bd0f22 0x19e2013c0a902b6 0xef420080d316fe 0x24c4698c4c8127)))) (q (q (q (w 0x31d41ff841508da 0x2fc05480270cda 0x1d142a04027877a 0xaf4331807d1d86) (w 0x2453b88eb0f7e 0x1241de8027000a 0x133c3e581248013 0x2427184eb0cc6)) (q (w 0x10ba004c049077a 0x2c761807d17fe 0x1aa433184cd189e 0x241de84e31382) (w 0x2c24c8d92804f 0xef4267842f189e 0x10bc24c8b628127 0x24c42f88ea8153))) (q (q (w 0x9c29b85250152 0x3b1a049c3bd0012 0x9c29280930712 0x2a004c3bd0012) (w 0x9e1de80091672 0x24e05484a30691 0x2a65ec866310d5 0x2a41de8093004d)) (q (w 0x25943b340278012 0x2fe2c1878a8127 0x160c3b88c9b0f75 0x1f62069c477017e) (w 0x1240694125826a 0x12bc47580e311a2 0x2ce4054800b0692 0x9c26683bd0012))))) (q (q (q (q (w 0x3b1431c82d281a7 0xd24021804f01a6 0x23ac59c80a90016 0xef40048027099a) (w 0x11dc0a880be809f 0x124027841d00a6 0x133447580e311a2 0x2a4013800b0692)) (q (w 0x261de80091672 0x197434c8ec3085d 0x13e32b8b14804f 0x307a054c6151231) (w 0x1dc3b740bf821a 0x34e1978ab680ef 0x328459a810f0015 0x4ec4ab8e76821b))) (q (q (w 0x13ba0adc5490277 0x153c2fd83db13ce 0x15442fc888a83fb 0x9ce5cc81b88463) (w 0x7a60f48d630591 0xb7213dcd171475 0x34d40a742bd8392 0xc1e2ac8ad685a7)) (q (w 0x752198cc7d0b0d 0xc7c720403b8076 0x2864253896e8693 0x2f6c6be43698b16) (w 0x26408e818c86eb 0xe2e06c875a8713 0x57e039813f02bd 0x19bc4538a9507f9)))) (q (q (q (w 0x3a9467a8da6877f 0x128428d43e98bf2 0xffe32f84fd0b0e 0x25d43a5845d0e05) (w 0x157c2b38426882b 0x191c39483e0882f 0xf8658586bf0e02 0x106657182491b4d)) (q (w 0xcc39d85c50b65 0x53c326803500aa 0x1c844938d3509b2 0x109c39a85c101ee) (w 0x15652f8cd28067 0x12863ac8755085d 0xefe336842d077d 0x6e426083af1731))) (q (q (w 0x260c26d84df0032 0x155c2ef44b781f2 0x3dc49344cd8a9a 0x13be26c84db0866) (w 0x13e626f84330b81 0x2a286c6e305b9 0x306c1b14513977a 0xd8e25185e9118e)) (q (w 0xcc62b78d710661 0x14bc28f8e951511 0x1e003825a8947 0x24aa12dc6931cc5) (w 0x37c206ec8d501ba 0x70416f451588ce 0x17dc23a451b85c2 0x147e134838c88eb)))))) (q (q (q (q (q (w 0x1a4c4398d2d0d65 0x14f42cb892a8a5f 0x12d229fc53f0892 0x34f2215c42d0856) (w 0x116a24ac735092a 0x115622a86030ac2 0xdba22dc5f910a9 0x38541624549803a)) (q (w 0x3fc47081b907ba 0x368c6cc43dd8de6 0xd4080454f8afe 0x406208840b001e) (w 0x31a219fc93d067d 0x2332208cd4d1a32 0x2fb43f142ed85da 0x83a2b0c1c50b2a))) (q (q (w 0x16545f68caf17b2 0x7ac3eb420f838a 0xbb465787d30b2f 0x83c2b081c5010a) (w 0x4de1108136841f 0x25dc32d82b5069d 0x71461080210b2a 0xd3c33a86948ac3)) (q (w 0x25dc2b082dd069a 0x32bc2ca8a8f0052 0xd3e0e28c210042 0x1586409821b103d) (w 0x16fa2e0c9290fc9 0x1f522e1c5bb1956 0x18d63ef8615926e 0x7142ca8bed151e)))) (q (q (q (w 0x1f942a587de8c73 0x152e31c87e30faa 0x17642e0c5c10fc5 0x152e31c854b197e) (w 0x24a431fc5d91309 0x1f8c3eb87e503ce 0x714657854b041e 0x18fc4c5420f8c72)) (q (w 0x1e022a5c1c501f2 0x34a43cd854b0682 0x1f8c65787d7041e 0x1f5c0f587d30c72) (w 0x1f8431c87e3195e 0x32bc3eb420f8cda 0xd3c42187e28a97 0x7145c485d9075a))) (q (q (w 0x83e2a5820f09e6 0x1f5c1a7c0bb0fb1 0x2f22a5c7db09e7 0x70c3d940bd87da) (w 0x10a4216853c8c73 0x18fe2468dd6885b 0xd4c1a28bcb01c1 0x29146238b5b0016)) (q (w 0x150232dc11b05c6 0x2e3428888991c3a 0x35fc0d4804319ee 0xb8c09f8b7b02ca) (w 0x311c52284430236 0x1aa41e4865a8d53 0x1eca32dc7d9148a 0x290c38f420d841a))))) (q (q (q (q (w 0x28a418e80210d67 0x28dc0b487e3003e 0xb8c08b87db0352 0x6a462f800a803f) (w 0xd4c16f46e385c6 0x1c7e70e82d88e3b 0x2faa2aac1070aa9 0x1c863398d791c52)) (q (w 0x7c3ec86e30fb5 0x1b8e03d89a0803f 0x387443e84491125 0x38c49187d68e53) (w 0x20fc3f2473b863a 0x15bc39d83a506e2 0x4fc0b38cf70a8e 0x6a409587e316f6))) (q (q (w 0x196c00f87db05c6 0x134c553401f8fb2 0x2c2be83cd027a 0x2a1d2c4891282) (w 0xadc16d465b9112 0xc7416c473b820e 0x41c15b87e510d2 0xb8c04b800b014e)) (q (w 0x1d164c08766814f 0x19cc1d2475180fe 0x25e418e88690fca 0x2c05381070fbe) (w 0x14c17187d50ea2 0x1d143ea40a78f66 0x29e0538073074b 0x25842bf89bf0fc9)))) (q (q (q (w 0x21c005813d09a6 0x7c3ec80a700f6 0x29e1a881c680f7 0x4f400581170059) (w 0x13fa016c7d9027e 0x45c083845f1ce6 0x1f64171802d02ca 0x2a22016c07b003e)) (q (w 0x202c3ff802f08f2 0x368c544407b8016 0x1f5400f80e3005e 0x258410941c790ce) (w 0x1db40d28145145e 0x84e08d87f91302 0x84c3fc89371019 0xb400f81c70236))) (q (q (w 0x84e4b087e4838f 0xb7a3a2c99f0ee9 0x151c6bc83510392 0x1d4631a82e30afe) (w 0x84a3acc9611009 0x1f6401681c70ea2 0x66c51b402d803e 0x160a0e3c2e30226)) (q (w 0x1d4600f87458e8a 0xe8c21e851f14a5 0x178c59288a31a42 0xb8c0e3875113a6) (w 0x1f8c70e801f0af6 0x1ea0e3c4d7005a 0x1f7c3198489051a 0x1ac42ec853f0cea))))))) (q (q (q (q (q (q (w 0x41c15a831505ae 0x9b455680e3022e 0x383c4f583ab146e 0xd5426b8e1d0af6) (w 0x1f8c0e382e3034a 0x1ee3ec801f005a 0xb8c08382b70e3d 0xe340578294851b)) (q (w 0x2be0d2800500e6 0x8c1d08aa30439 0x2c5568a29014e 0xd84510815f056a) (w 0x71c0d2807b0226 0xa3470e87d905c6 0x39e203dc02d0fc6 0x29e171811b0d52))) (q (q (w 0x1f8c3ec8e1d0fae 0x32943bc415f805a 0x69462487df12c2 0xac51541c7969a) (w 0x57c0e3807b1502 0x387405387b3003e 0xae3ec802d0fc6 0x21f434987290821)) (q (w 0x1f8c70e80a70056 0x15ec3ec82e3005a 0x2d143a2402b803e 0xbb2016c197034a) (w 0x7c015802d0386 0xe0c34d830080f7 0x39c45e9817307fa 0x134c0708341187a)))) (q (q (q (w 0x1ec03c800b027a 0x7c0168b450ce6 0xbb203dc7d90056 0xb403d81c1010a) (w 0xaa016c01f0056 0x1ee01581c305da 0xb8c00581070ebd 0xac03d808500f2)) (q (w 0x2c09f8b7680f7 0xa3470e82e30a36 0x146c7258bc6814f 0x1b8c00540e185c6) (w 0x387417180e1022e 0x6943a240e1851a 0x2ba0b9c0e102bf 0x1d1415183a1195a))) (q (q (w 0x2c0898e1d05c6 0x5cc053828d022e 0x57c1d540a781c2 0x153c3ac40af85c6) (w 0x20c434485db0bba 0x91c43486a70d56 0x226c057831d131e 0x1ec5a280a70fc6)) (q (w 0x7c3ec802b005a 0x117c281401f8fc2 0x1f6433e801e8057 0xb60d28d80803f) (w 0xb6203dc66105b1 0x291c1d140a785c6 0xad40e48845043a 0xb8c03d8899014e))))) (q (q (q (q (w 0x32943b340a782d6 0x1f5a070c7db015f 0x38443f0415f80a2 0x15ec276854a82e7) (w 0x7c0e1c7e1032f 0x7c0538e38838f 0x231415a82d8814f 0xb8c0b580a70352)) (q (w 0x2c58b81c6814f 0xb8c0d48b7b1ace 0x6a0b5c2e30d02 0x139c5ee88e9093e) (w 0x2ec3f0401b92ce 0x99c00d81c2838f 0x36c4c78aad13d6 0xd4c00f84ed0286))) (q (q (w 0x2dec5f080a7068a 0x6e0d482e302c6 0x7c5f08197101d 0x27e45bd8096814f) (w 0x25e0d482e319d6 0x7c5f081c7014d 0x6e0b5801b012e 0xb8c0a18c630385)) (q (w 0x2dec0b1801f09da 0x6c5f081a905c6 0x6c16a801e8037 0x25e2e9806e8037) (w 0x264c3ae856309e1 0x6a053c6a70d56 0x6c00f84391142 0x7e03c87b28037)))) (q (q (q (w 0x1e63d9866b0cf5 0x33fc06584690169 0x1fc0d28217053e 0x14c42538d22816b) (w 0x50e02487d481b7 0x1f6a0b5c115135d 0x19cc5c6845f074a 0x1f520cbc00b027e)) (q (w 0x1d9c2ac80490a8a 0x6a40cb87e50fb6 0x2c09f8167005a 0x8243d9402d9aa6) (w 0x2d9c2318642832f 0x70e6fd860b07f6 0x2eda0e3c0d91d79 0x7262ba82f10cba))) (q (q (w 0x71e30581cb038d 0xca42c6420996ce 0x2ec40134267870a 0x1b2432e82090386) (w 0x826305867104ce 0x10ba133c2ff1615 0xa84122428d9186 0xa7e22e89ce852b)) (q (w 0xe5c52c824b0e81 0x5440a5839b0062 0x248a171c0f1065a 0x35c5e442ed81e6) (w 0x35e10c835d013a 0x234a18ac10b0319 0xae400543298956 0x15dc5d884230683)))))) (q (q (q (q (q (w 0x19c42ca8dbb147e 0x3a04107883d1c66 0x1a52107c83d1c66 0x224a1a2c7d900a2) (w 0x213c3684355863a 0x1a4c2f7862f0bee 0xe4410783450ce6 0x17641b88a910fbe)) (q (w 0x22a45588b54841f 0xd521b0c32b1ac2 0xd141ce87db041e 0x22a2107ca9106e2) (w 0x11f42428373156a 0xa0413b8583072e 0xe0e3a687d686ab 0x154c6718359172d))) (q (q (w 0x19ec3d94359826a 0xe460228dae871b 0x1f0a1d2c01b0f01 0x66461c44118e7e) (w 0x10e63398e468847 0x145a231c6711d35 0x14c407244698ce6 0x12162ba8e6a81cb)) (q (w 0x2fda14bc385052d 0x2445544e78cda 0x145e0048c6e8a07 0x2d228dc6931a99) (w 0x1e6466940b5800a 0x14fe1298e2c8a3f 0x106211ac1a10469 0x18046774419849e)))) (q (q (q (w 0x16361978e9e8a8b 0x1c822e1c6710b85 0x19c42db45dd908a 0x17be342890c8b6f) (w 0x2a2300c19915a5 0xf6c22a40a98d5a 0x115607b84dc87b7 0x1ea1ffc65507fd)) (q (w 0x1ee330899b1c7a 0x1a04179c2f30f65 0xa6614c87b289bb 0x1eca14dc29b0f65) (w 0x6f43d9429d853a 0xa3e14787b2837b 0x1eca151c2a30f65 0xbbc3d942a5854a))) (q (q (w 0xb8617087b285df 0x1eca153c2a70f65 0xa443d942938526 0x7de0fb87b28523) (w 0x1eca0fcc1f90f65 0x23c3d9408b8116 0x24604887b2811f 0x1eca042c0850f65)) (q (w 0x1d43d940818102 0x1f603e87b280eb 0x1eca0e0c1c10f65 0x76c3d941d983b2) (w 0x7760ee87b283b7 0x1eca0dfc1bf0f65 0x2243d941c5838a 0x7ee0fd87b28113))))) (q (q (q (q (w 0x1eca0fac1f50f65 0x25c43d941ff83fe 0x81610287b28cf7 0x1eca101c2030f65) (w 0x81c3d9420b8416 0x7360f281cc840f 0xaaa17dc1e505f5 0x79417a42ab83ca)) (q (w 0x7960f282f685eb 0xbde19c8df91ae5 0x73233ec6390b3d 0x1a262cf859b047a) (w 0x19fa354c12f16a5 0x24420e46ad85e6 0x1b8e74c88288d93 0xdb238fc8831541))) (q (q (w 0x984488436d861a 0xd666d183588e43 0x160c2298dc1192d 0x53400882c88e7f) (w 0x37f4171401181ea 0x1b7a171c0f1065a 0xe8a196c9f311ca 0x2f843f7474585c2)) (q (w 0x8723a8c66d0f1a 0x2423acc29d0526 0x1d760b1816103ca 0x1d7e0e283c101f5) (w 0x168a3b7c091083d 0x1f623b8c5e50786 0x1dd629483c31736 0x1cd4393847b1ce9)))) (q (q (q (w 0x18c02d8b530dc2 0x32c01e80c68f1b 0x1b343be86ca807b 0x1c7675a871c818f) (w 0x13b469980510821 0x1944e3477d8fc6 0x19637d81390002 0x341472d81910a1d)) (q (w 0x1f8c5198ca70d0a 0x11842b28ad7068a 0x1fe209cc7d509da 0x54163419180a2) (w 0x1c0419382af1b12 0x2da421740158de2 0xf162658119078a 0x15a40848be5085d))) (q (q (w 0x27ec1e28b3f0016 0x9ee13d8c10878b 0xdba016c01f0059 0xcac6cb450f81c6) (w 0x1ba637485888de3 0x187c2338a550325 0xfb433a8afd0b2a 0xba607382e88327)) (q (w 0xe601a80390299 0x3992233c8bf175d 0x3afc2338b570a4a 0x187e10487ec8a4b) (w 0xa362428b570519 0x38c07c8ca11011 0x139448b879e8df7 0x19ae33586ac8f23)))))))) (q (q (q (q (q (q (q (w 0xfc61f881dd0975 0x31225dc3c91489 0x82c2108047088e 0x3162528429054e) (w 0x199c01544478362 0xb7c16b811702a6 0x7144d9402b8aaa 0x13dc59d45558b2a)) (q (w 0x13de32f867307ce 0x1e5e3fe80091045 0xb23ccc8890325 0x388a016c0051106) (w 0x45c4ef479f8772 0x45c0e082de8f4f 0x1eae31c82da8f53 0x1522344c6630d11))) (q (q (w 0xadc3d545498042 0x23f23d9c8c10f57 0x1ee60b18167003e 0x1eee1068d09032d) (w 0x390204dc09b0169 0x6541cb40b5864e 0x29e20cacce11072 0x138a1bcc3790c0a)) (q (w 0x1e5a344c3bd0d12 0x1e5e41085c50b96 0x118c28d8acb1585 0x10ba3dfc7d11c6e) (w 0x1ca63e88729110a 0x306a3e1c6731961 0x2b2c3578919087a 0x2c9221ec6930bd2)))) (q (q (q (w 0x15cc5458abf061a 0x3202186c43d085e 0x149e33985730a4e 0x17a646587c30fa5) (w 0x331a357c1bd1089 0xfc23e1c42f0ae6 0x6f410643f18c16 0x1f2e0ec8041043a)) (q (w 0x190a3f9c1cb085d 0x3942405c61116da 0x1abc16f480f8012 0x1eba40dc2e10e8a) (w 0x2fb2414c0f1196e 0x76c4d5482f8cba 0x134c44085129067 0x20d63068dd88a27))) (q (q (w 0x166c5f68cc51985 0x2164188865d0eb2 0x1baa188c5e31146 0x10fc63048438c9a) (w 0x94c2c3842f1516 0x118c056839d0256 0x380221fc56f0ce6 0x144a424c0050102)) (q (w 0x2b4239885116da 0xcc42de856f116a 0xc741d68d7c8663 0x1e0407c88a302da) (w 0x11ce70f8bec82db 0x144e26d88431511 0x16f62e5806d029a 0x37ca421c5e30e55))))) (q (q (q (q (w 0x21562348c151532 0xa762f3829d0c89 0x168a2c2c49d0b09 0x18dc62146458c72) (w 0x12da42fc6730ade 0x1e746e3844f0b7a 0x3e4138833b0672 0x1d1c44a800a8b7b)) (q (w 0x312c0ab87ba8e8f 0x31444da83bb0a86 0x1dbc04883ef08be 0x2d4425586730ade) (w 0x184442d43bb833a 0x14c4290842f1666 0x24ec0dd485b90f6 0x219e3058af30377))) (q (q (w 0x10ba435c01d0129 0x3aa439c4391812 0x6fc2f940eb8356 0x1a6c2178619043a) (w 0x16543658e290d9a 0x12d404d85dc8be7 0x24bc6048b3f085e 0x35aa2eec56f0b52)) (q (w 0x16a4439487d8356 0x187403d86c690e7 0x217c31b846d1162 0x15bc33984cb0262) (w 0x220c0d483aa80f7 0x22060ee82048c3b 0x33ca444c8831951 0x11a4217488b8346)))) (q (q (q (w 0xc7414a45a98b52 0x168c1d680251552 0x1f5c0f381bf0bce 0x226660485a89127) (w 0x226e5dd8ec90d95 0x2c1c268847702e1 0x3522450c6730ade 0x215c67848a7893a)) (q (w 0x18ee0d1863a9157 0x812461c1d90129 0x2e1c6d247cb8f96 0x278c6df48c58352) (w 0x182c4ee82a515e6 0x19062f68640918f 0x1dec36b833b04e1 0x162a36bc7930f0e))) (q (q (w 0x6a46168b871b92 0x286c06d842e8f0f 0x2e2206dc1a91432 0x31f2466c1bf0bce) (w 0x30b22c5c58b0a3a 0x162c2c748d38ae2 0x10ba2c5c91d0e72 0xec46ef85910892)) (q (w 0x35e461a87c291ab 0xa9461d8ba10ade 0x239664d87668f87 0x1e043eb88f1916e) (w 0x243600487de920b 0x6fc04e829b0489 0x24ae31a87da923b 0x24be2f881bf0b39)))))) (q (q (q (q (q (w 0x7c49dc0850015 0x8dc11e820c9283 0x2d3c02380c0847b 0xa6c106820b0476) (w 0xe0c3c0420b8116 0x268a11dc7db0faa 0x1e0a14dccfb0dbe 0x1f8a1c1c7e9060a)) (q (w 0x1bcc6ff495783d6 0x22a43828b7107ba 0x1a5c3f443dd986e 0x1f5c03787d88d2f) (w 0x1a46348842692df 0x88c6d549719aca 0x261631c820292ef 0x197c6038b5d09f9))) (q (q (w 0x266e33986cb0d9a 0xc36339860d0619 0x18e4153808b0419 0x236c43c42a78ece) (w 0xd14306879b133f 0xd124d0c9571b5a 0x2304153430d861a 0x13343ff42a79302)) (q (w 0x1f8c614857f054e 0x24ac31389a1061a 0xeb432242a79cc2 0x3934495430d8bb2) (w 0x7ac3a68792899b 0x133415381eb1006 0x2c6c1868d68854f 0x30a431387dd0bbe)))) (q (q (q (w 0x1f8c2c1857f08a6 0x35a407b8b4a861b 0xa9c18646459636 0xa9e730892b099a) (w 0xa4c3e5893b0419 0x1cec0898aef0696 0x1f5a186c6391182 0x137a153c7d3054e)) (q (w 0x13364c1898b12b2 0xe5a153c2a70fb5 0xe745da83711bd2 0x1d363f186730ade) (w 0x1f3e34987cf1769 0xa9c2bd874d0a95 0x2e1425e892c8e9b 0x19cc3118c8110a2))) (q (q (w 0x1d3412c87f50ade 0x1d36153857b0cee 0x88413b8aeb07b9 0xcbc6e08d01127e) (w 0x1f7411487df129a 0x1e6a1eec7d30e9a 0xe741b887110f9e 0x1eb23a6c6730fc6)) (q (w 0x9ca3e7c79305c6 0x192c32789d716e2 0x34046e082c7059a 0x8541c04273929a) (w 0xe0666f8b70842b 0x31921eec3dd0fa9 0x11b4238863902a6 0x1f8c31188b50eaa))))) (q (q (q (q (w 0x22f41ce41538ade 0x13e431647558fc6 0x17dc35888b70bb2 0x188c45a88b9089e) (w 0xc743c087e30d26 0x1f7c11481530eaa 0xf74153822912de 0x349c49d816882a7)) (q (w 0x188e4608113033a 0x38c31c83ad0d65 0x1a8453d8923132a 0xf745a888c10c46) (w 0xf76153856f02a6 0x32404f80b1085d 0x27e681803d807a 0x52c140806319f5))) (q (q (w 0x2c61cb839b02a2 0x32667d8cc10e09 0x2bac07b83770502 0x2b0405883970736) (w 0x27ca311c7810fbe 0x2d4c0a8814f0266 0x3824384862d9582 0x18b438246b186ee)) (q (w 0x1ac41cc82770e12 0x188c3ef83230666 0xd3c0a983dd0f02 0xe045444153854e) (w 0x1f540a987d287bb 0x39c07a80c882a7 0x2c41b983770442 0x3260a987d68163)))) (q (q (q (w 0x2c3423488d7085d 0x324339856f0fc6 0x2ec3ec8153854e 0x16146e24623854e) (w 0x18b62b7846910aa 0x18b43c081e706e9 0x1a8406482a70f36 0x152c3118d29065e)) (q (w 0x1f8a1bac2a70af6 0x1ac22bdc6731c4a 0x29ec491462386e6 0x3054221867c8c5b) (w 0x217c2178663094e 0xdd406484690b0a 0x54c35082a70ade 0xdc475c8622894f))) (q (q (w 0x1ac6339856f072e 0x10bc2f680a30489 0x29f436581bd0d32 0x28e339856f1776) (w 0x308c3098319070d 0x15bc26885210396 0x127462042458ce6 0xc6631c843b085e)) (q (w 0xe6413680a3048a 0x1a8453d831d0c46 0x3243c086b10666 0x129c153815306ea) (w 0x18446ae40a38faa 0xa9c05184f28193 0x9540ea40a38fae 0x33b42b1860882a7))))))) (q (q (q (q (q (q (w 0x4d46928ce313d2 0x91666c83d50b96 0x1da2051c0a30fa5 0x16f43ce897f1a8a) (w 0x2dd2153cd2901f2 0xa3c19f43758532 0xcfe1d0826d0532 0x1e02019cab50065)) (q (w 0xa74422443b9376 0x160c2a384771336 0x1f6c051892b0afe 0x16f612d87e2894f) (w 0x9cc19c8381096d 0x1e043ee80f90fbe 0xeaa139c8730b7a 0xb840d1835306ea))) (q (q (w 0x5241c085128757 0x1f7c3b388b700d2 0x3ac1d587dd0f02 0x21cc114827305c2) (w 0x5263ea80a3094e 0x5242b788931af1 0x9ce05184a71132 0x29ac437886b0405)) (q (w 0x6f407583a31036 0x6c17083ab06a2 0x35e413980a3054a 0x28c253856f0292) (w 0x66c47f40a38fae 0x28c11787d88293 0x21143d840a38fae 0x220c5508299051e)))) (q (q (q (w 0x1f7c0cc80e0845f 0x1d9c23b803c84e7 0x13fc2a3894b0b02 0x1dfc082800b08be) (w 0x1f7c33b875d1ce2 0x2a4c107839a807b 0x151c57043818512 0x30442485810722)) (q (w 0x2b4404c84770936 0xf409f813d0016 0x83c1cc403d8122 0xf4136839b0723) (w 0x36b43cd83810ece 0x255c34987df0fa6 0x1f4c6d6879b04e6 0xd8c217403d8fb6))) (q (q (w 0x1f8c349860d0a4e 0x36b43cd803d03d6 0xf633980a30fa6 0x2d52139c5e90fe9) (w 0x1a441cd436388fa 0x268c1bb837306c2 0x2ad456a83630e26 0x344413a870886c3)) (q (w 0x392409984550dbe 0x3a5c1828ac102a2 0xd843c786d30703 0x115469a449b8802) (w 0xd8c56a81510e6a 0x1e0c07c8383156a 0x28c24d87f10707 0x2a4c688449b807a))))) (q (q (q (q (w 0x2b0422a803119f6 0x1e2c0a8814b1c92 0x126c3f688230806 0x100e01e80a30802) (w 0x1e041c0c0f90701 0x26ec139449b8802 0x100c3ed849b0f06 0x1d7a01ec03d0146)) (q (w 0x1e6c44a800b0222 0xcc43f18d290122 0x3f43cd427396a2 0x31442c783ad033a) (w 0x2442b782730956 0x2b201ec0a3007a 0xf424d42738c1a 0x163a01ec7d30146))) (q (q (w 0x21ec13984ab0776 0xf43eb42738ade 0x2d43a5858c807b 0x1bcc0dc86e28777) (w 0x8845758e090e96 0xa2c24383bb01ea 0xe5c12580150e1e 0x5619782210736)) (q (w 0x1bc40a83611031 0x20640f58cd28777 0x10440f5882a8807 0xeee1dd84030b8a) (w 0xc7419788cb0fc5 0x121e39f857e8823 0x1f6c20887d919a6 0x399a1ddc03d0776)))) (q (q (q (w 0x1ed41d6819d01fa 0x19dc048876f18a2 0x24d43c444118956 0x206427087e30822) (w 0x3a1405d896f0b8a 0xeee01e80a30776 0x5c4938b0f1371 0x147c71888631076)) (q (w 0x17143f184bf0802 0x1a5c59b87eb0fda 0x19dc1dd87ef04b2 0x247201ec03d0146) (w 0xf43eb42598be2 0xd561aa839a807b 0x984132884f15c1 0x81c2268259043a))) (q (q (w 0x1e6c04786930c72 0x9dc3488dc305fa 0xc74107839904da 0xd8c3b3871306aa) (w 0x1f6c6528ad5156a 0x1f8c01e80a30c4e 0x1aac00b8a7e841f 0x29ec4ca8dc11246)) (q (w 0x114c24787670332 0x1a843ed857f0b06 0x5e20088c1153e 0x1d7c16e82b70015) (w 0x3dc3738639005e 0xc7404780e301d2 0x114c39f876709f2 0x160c2bf8ad5194a)))))) (q (q (q (q (q (w 0x189c20087810fb6 0x28c10780170d42 0x140c3f14017807a 0x5c01e80a30fbe) (w 0x1eec0e0800a841f 0x966460813f027a 0x59407181130c59 0x1a8404888c104b2)) (q (w 0x13e432285de84c3 0x15fc2298b0f1746 0x1f6c13087810b06 0xf4051820f0802) (w 0x5e3e987dd002e 0x244460825902cd 0x44c2238d50841f 0x83c12c81651ce2))) (q (q (w 0xbf63c1888f0122 0x80200bc01712dd 0x1e02198c0a30662 0x233a130c7e304c2) (w 0x1d940d0841f0a42 0x28a1aac4ad011e 0x5c313833104c2 0x3a9c3194261807a)) (q (w 0x14321ddcd691766 0x168c2ce83ad0cca 0x18bc2fe83ba8823 0xc8c14484110bb2) (w 0x29a43b3831d0666 0xd5631c862706aa 0xd54223c8b70c59 0x1f8c0a2856f0fba)))) (q (q (q (w 0x11362ec841086ab 0xcc4051835504c1 0x98601e80170c4e 0x2b7c5e88973186d) (w 0x137c32484c11aea 0x1f4a1aac0f31612 0x140c198426184c2 0x1e02247c03d0146)) (q (w 0x126e05187df04e6 0x15ea253c56f10b5 0x129c223c7d3088e 0x123c24d81450fbe) (w 0x5e00b80a304c2 0x25ba130c6931171 0x9b46aa4017802e 0x230454f820d0056))) (q (q (w 0x3a2c33980a30122 0x3a0c01e80170c72 0x9640b2402b802e 0x1e0404888c10226) (w 0x1dba24dc03d0146 0x6c425780c51666 0x230410782591ce2 0xcd424340c58122)) (q (w 0x3143c5877b0363 0xac28187e30936 0xac17e803d0146 0x13e2015c03d0146) (w 0x114c01940c588a6 0x1f7461485830afe 0x1f8c05184010fb6 0xf400b883d0a06))))) (q (q (q (q (w 0xb72015c02b0146 0x32d454a8e7101a2 0x300c53e82430a86 0x12ac3398639053a) (w 0x9cc2b7887b094e 0x28c00b803d107a 0x2daa015c02b091e 0x5a019c995075a)) (q (w 0x114c2774017907a 0x160c25f851f0afe 0x832068c7db0fb2 0xc74019420f8526) (w 0x8343ac82b505ae 0x18e43f180911182 0xcc06887808067 0x5c28186270802))) (q (q (w 0x13cc015803d0146 0x1ee200bc7d70056 0x2440cd814911c6 0x151c28d402b9106) (w 0x1f6c69487e30afe 0x25ec22f40338f36 0x108420f83c109ee 0x160c2bf84770a8e)) (q (w 0x1f6c05180910ce6 0x1f743ef85c512de 0x2b342a38b3c807b 0x24b43f184bd0afe) (w 0x3463cd87db1a52 0xf405d88730fb1 0x13343f1403d802e 0x221446d8de68487)))) (q (q (w 0x90e0f387810486 0x389a12cc017007a 0x5a139c8850872 0x6b2019c2590066) (w 0x9661828363156a 0xcc17ec83d12dd 0xc16221859a8067 0x23242a184490cba)) (q (w 0x27f463e81a30b0e 0x19cc100856f0872 0xf401980bb0fb2 0x9ca019c0170146) (w 0x2b34757403d9c3a 0x2f6433383b908be 0x28f445682d70cfa 0x80631c82e106a6)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289377796),(3,10201784453),(4,16174981321),(8,238718269719232517),(10,37783064370514574189068313),(11,9408875422067284975656),(13,12953264180),(15,84121834545192),(18,116561655931021),(19,1148555909863686345),(20,1017930077441392789),(21,7933005281333618090024),(22,7933059324528877953064),(25,631421964071177921502590181416),(28,39034340671495),(29,2619698892536864374823),(30,77078356133924275756736564),(35,13825794191),(36,14295834777),(39,1148548762098712766),(40,139102516093015),(42,572004987136647197),(50,982955827027461095863823540265),(51,4169432557562009690129),(55,6980034645),(58,79723788034088),(59,932355636938809479),(60,140204444229672),(61,5172583969359257645684273605705780),(62,110510113611816),(64,79723788017704),(65,923348437818286213),(66,84121834528808),(68,110510113595432),(69,84122371432488),(71,110510650499112),(72,110511187370024),(73,79167588868118),(75,544997683157966889),(77,869289846107152517),(79,557138910629564697202163515527),(80,8301958159064376705157),(81,9408875422067821846568),(83,4612194973018063486998),(84,76473450416678704055296052),(85,9408979023553030267102),(86,139103322218702),(87,9664602209),(88,309519164669266585374983364633),(90,68723436593172),(91,314463973687462303789333422109),(92,68724644683836),(93,123703179010133),(94,9408879932815282159817),(95,117111478526099),(97,515044717463179285298995593348),(98,427888699280400404),(99,9408947490108697198764),(100,631423777865780796901180178557),(103,88253540411941717050294276),(104,5172608729671532678209131355217973),(105,563012080190791721),(106,1040451924875976851),(107,52291945363584463420923956),(108,132506655056079),(109,8892344071654615523481),(110,76473634906646785942020149),(112,15033565297),(114,1013431975707648145),(117,9408852893623250985012),(118,5704687635),(119,1139543211976663092),(125,76171181955672715442585733),(126,382843356084346909),(128,2109568691251464584298080327868434),(129,25389360799404313821626372),(131,84122639949876),(133,86321663098932),(134,968391031362994228),(135,117107988783156),(137,86321931657268),(139,84122639835188),(141,117108257234996),(142,86321663090740),(143,117108525670534),(144,66498779175494311507755060),(145,117107988668468),(146,14361501719),(148,7822104116319625445429),(149,1139534415212847257),(152,1108007568553976006),(155,170159794417140806412737738578635868225540),(156,900789752583561303),(157,1842020079907446809),(161,14295441480),(164,7121271961105254645893),(169,4095438417333848432646),(170,132506654974153),(172,1085494518890553545),(173,4169401057654526517273),(174,8302003220902125445140),(175,139096341798996),(181,1013427026496037017),(182,9335137989763709706293),(183,9224371956933029240979),(184,4990022472863264538348701790445576),(185,983142),(186,121508518387858),(188,35737148137501),(189,571992890830880815),(190,1819489987679658030),(191,66498963579883003948712076),(192,983126),(196,5111711971772292256281481385705525),(199,9335047914476721348704),(200,9334953287748799856712),(201,9372026980363044200594),(202,3800421137436625084476),(203,828753601908244520),(214,3320765255821773955076),(216,68725986828317),(221,77078282351455979666276529),(222,95118829191208),(223,11611185192),(224,90718635196456),(225,9408924972110023557313),(226,11074052136),(227,1148550411634532528),(228,1148550411634532559),(229,140203706245335),(230,774709854475821097),(234,2140029502325107515398),(235,16711360576),(236,96218475716648),(237,127005338427432),(238,127004801294376),(239,9076838540037728886919),(240,1013428127551193233),(242,1116998273119723561),(243,83568588398613),(244,255031667983396377978766172164),(245,68725181521973),(249,468412297619251205),(250,91820295004200),(251,101716705206312),(252,97317987360808),(253,101716705189928),(254,4169432591650964299855),(255,101715899654184),(256,77076954005713943504781352),(257,6789194543930004275240),(258,828759099600830504),(259,792724804889280552),(260,140203907670209),(261,6789181029831849156648),(262,828759099466383400),(263,8892159402077714448424),(265,2080865),(266,4648867771589467684908),(269,16979255381),(272,68723839246381),(274,563017027993190445),(276,1080990367828877417),(277,38387859393793699971702821),(279,9408852893621439111208),(280,4685981958111478079510),(282,1148541614802837649),(284,8117346605888185802900),(285,123159531028632),(286,1067454278367510568),(287,3837251568588701106181),(289,77076953969665354941243445),(290,311997464038493762913328177177),(294,88859885128365020432351272),(297,139103322202327),(299,468430990793498671),(300,34155733455311327163785220),(301,1148557008301646017),(302,62871743399174749788635270),(304,1148557008301170740),(305,2040023),(307,69826370838587),(309,16040190086),(312,46733271146516),(314,4362461201),(317,69827377897575),(318,68726725025845),(319,8264843990133075779605),(323,123709353959577),(326,9408879927316784398472),(327,106114751782952),(328,97318524297256),(329,132503030849576),(330,72846488364282292471103628),(331,9408924951217557668015),(332,106114751766568),(333,2292073233437636393316735562858500),(334,132505111207976),(335,33854018585813373099032620),(337,106114751537192),(338,132504104607784),(339,2687546087443140348369071310603396494167285785),(340,8892199942722308776081),(341,8855301943827497320489),(342,4169428079254102941764),(345,238715522013962260),(346,12550823988),(347,12013690932),(348,9076816011044274528403),(349,71333560125763489279221905),(350,846774598091571252),(352,140203907670182),(357,743140671787278356),(359,9076811512392852299977),(360,103916265185332),(361,218254735900676),(362,1835095),(363,846777896962129972),(364,846777896961998900),(365,828760198978109492),(366,846774597487591476),(367,846777896022474804),(368,106115287646248),(369,35737684910105),(370,16711688244),(371,68723033743385),(372,29139474259987),(373,16711360564),(374,562996686692261913),(375,136902151184424),(376,1148544913740849359),(377,136901614051368),(378,864792843481686057),(379,38388006927186405009727496),(380,1116994422614433833),(381,1116998273120534569),(382,1080990368769147001),(384,1148555360108077246),(385,309519165997400627436425879556),(386,129757540491469),(387,8523620411),(388,1639371844329504829),(389,38388006747047917942849564),(390,1085453832127152168),(391,76171403447234030657413276),(392,76473450434699699970179112),(394,66497856775238580838645812),(395,7674552683927042113669),(396,77077913344505912628772904),(397,118211795820640),(404,1139543212849635529),(406,1824004580007002116),(408,5172640919135090053105432797323304),(411,62565047440341502955593748),(415,2843679882733184175650712554033598089111666728),(416,74357276762474696936571012),(417,37478951172067865758367772),(418,16980295801),(419,4464440855001540362265),(420,35738087759892),(421,842263300809064500),(422,139100906020916),(423,123709420413013),(424,106115557072948),(425,106115556941876),(426,40878264097670173756635250411897593881),(428,436896997711618073),(429,1139534413736378525),(430,103915459944500),(431,1139508573870653492),(432,62128917061685),(433,7584096335),(434,4685968447862754230310),(435,97926828689894800309157892),(436,8892344074404871413920),(438,9298019304593834606645),(439,118211795779732),(442,77076142290422958669430824),(444,572025879065534511),(448,3136270787441479450649),(449,524944610704661897255229849653),(452,66497856775238581174181940),(453,1148550411634614487),(454,136905708019752),(456,9335133431732418093104),(457,127007083233413),(458,4686036001855420047430),(462,1148557008301646014),(463,8523377657286786998407),(466,12952436760),(468,140203907670151),(469,9408852893621438283816),(472,1013428127551529120),(474,1108009218089869462),(475,959379434061930643),(477,2535581007550171734135710301929516),(479,1121520016971981000),(482,69823768085969036104638598),(483,119860593467525),(491,27203967239142594794635270),(493,572025879065714767),(494,4169428078154121117702),(496,21103725755664602350500046195415957548),(498,807168341448901064183173947460),(500,4685981958661636489263),(504,9408924972109150609448),(507,508942495577874461),(509,9408924972110023606472),(511,75868581696523863821336791),(513,8855400987279198003253),(514,896324634721984520),(520,1062952877158998068),(521,69827176570927),(522,2576143351179295940261280410353708),(523,224308895670348),(524,572014334193311791),(525,126451958226985),(529,707149264204210309),(531,224306412503116),(533,1080984321119551632),(534,1008927826794635420),(540,1148549861811642583),(541,684615869347307573),(542,9408979023553701191732),(543,9408979015306290323609),(547,5172638443557058424759158781968469),(549,1148538315932745878),(550,846766897214693428),(552,468430991934496847),(554,382835107062423557),(555,69827377619015),(556,314470623664994976676645617668),(557,4685981958661636341798),(559,968384434159108228),(560,572019280922140745),(561,1148557008704299215),(562,1463717709329129476),(563,959379983817744517),(564,1148544363515273416),(567,126457260597391),(568,131406069620886),(569,139104395690148),(570,8191291231262276173935),(578,1148544913002586313),(585,12396716474022498992144),(586,18611301549299293467516058235602255888),(587,562979093835259945),(592,9408852909568451862688),(593,76472860120800716390563846),(595,9408924968811555791005),(604,1080987069898621072),(605,968391028141760564),(612,14757823148216879308818),(618,563017027187785773),(622,16711360552),(627,9408965514404019552462),(628,31435871780660139847262217),(633,123709421158521),(639,122060220711062),(642,123709488275657),(645,122060220457095),(647,118211795779605),(650,1108012517094465743),(651,1135042910884634825),(652,76776087812551869449257115),(653,1148557008100319425),(657,139102919499972),(658,9408825884122061283485),(663,42374274424412960685503253092146315317),(666,139103053717710),(669,117110337478708),(671,1139534415212847249),(674,38388006967750691788636218),(676,118211795296389),(677,117661972242528),(679,3579010664007400276012),(682,127007888285736),(685,127008023060646),(688,1144053407936053374),(693,9408924968811823866001),(699,139103389196489),(700,123709353959560),(701,1148550411231879292),(706,76171218979797142188187801),(709,1148541614333436064),(710,563009331411722260),(713,68723503702052),(715,116556621684789),(723,38388006931717495716503634),(724,631418941572175000628891230361),(725,15033163863),(730,468430990793383983),(731,5172633488774476053746941877870742),(734,1148541614467588220),(736,17047715948),(737,77077544414125840653402246),(750,631421964108130008129930272921),(751,309518863581680965918137090113),(756,1148557009375387712),(757,1013428127953821748),(759,572025876515356719),(761,77078097838970448526164008),(768,5792966772361092284561),(772,171520924371698959144977193805692927156242),(774,1148557009375387855),(778,13422698593),(781,122060220711091),(782,8301904131263286157352),(783,9408924972110693793856),(786,76775681939148450454683841),(794,16107765857),(795,1148541614467727495),(796,11073388584),(797,8301904132362797957277),(799,4169450606597618802705),(800,8892402614602286104749),(813,8523364146484884848772),(820,9408947487359112798260),(821,140204443901992),(822,2040039),(829,136901613223976),(830,124257967702056),(836,8117526769662610022441),(839,139102516387987),(842,16980295892),(846,1017930623573082164),(847,8486403079601895841820),(850,68726724984883),(852,1787969185918410761),(854,136905707692072),(855,9408708777334387671080),(859,508963937396793361),(861,38387564205351728073678896),(865,69826371108911),(868,905332389907210280),(870,140203706269886),(871,108313439240333),(874,213856219611140),(875,9298113862042724507672),(876,218254266122244),(877,5704671252),(878,213858904293420),(879,222652312633348),(880,224851335888900),(883,25692551701199523959324676),(884,4990044759109071612957822329340064),(885,468430992672219143),(886,47832312815641),(888,508942496181952557),(889,3252517),(891,3350821),(893,67707778903647234107318293),(894,1013398437112578076),(895,1085491218744737965),(896,216057927548972),(897,69826370871355),(898,217707194990636),(899,216060075294796),(900,222105241501740),(901,224854020571180),(902,33852284393686771224117264),(904,35738289086493),(905,222657145061452),(906,8389091381),(907,1148541613527793821),(908,37479061866046405432672284),(909,1835102),(910,7859182271294428389428),(911,9408708769087514419240),(912,105014568730665),(913,3252549),(914,3318085),(916,631425892858757801345492451380),(917,72846562344937013605204020),(918,3318087),(920,26643054691),(921,4575283464424686731308),(922,217709342736460),(923,3318097),(924,140202833862860),(925,828752501658509364),(928,18135842856281024290144260),(929,18135842856281025699545094),(930,7121298999746991915048),(931,8892344071655152361618),(932,4685981958111478079561),(933,4132561606655657492524),(934,9408852905713851703349),(936,136896043286552),(940,132503634845736),(941,1148550411634614478),(946,8302034753246343700625),(949,900803498021822473),(951,936859236700463144),(952,132505447014564),(953,4612194960923569856553),(954,123709353992278),(958,5608368711288796930101),(963,8892344075504248692889),(966,18777455033915313796304622396339535881),(968,41875550190287726067121872313131368501),(971,8486511197329034125408),(972,9372026980363044200601),(975,132504910110856),(979,828760198239789108),(980,6936804518167793008680),(981,828743705162055720),(985,689132116713570344),(987,1000271571706995785064201109508),(988,6789122481387425939496),(989,8486331026406911295528),(990,123709353599123),(991,77078356093388579098533984),(992,4058752127208035393543),(993,77077913344504265040207912),(994,14942191478422131326982),(995,1148557008704340161),(996,1085494517749383343),(997,56221839806623085169639464),(998,572013783632502857),(999,9297861658262689554485),(1000,1139533865389334624),(1017,1148548761293275340),(1029,1148550410560725168),(1031,76171219002310186616430697),(1037,77076142290418558675877928),(1044,5152358509833042504122509700571157),(1047,139105067212964),(1049,9076883578784056729640),(1050,1148557009375469783),(1052,463922444504809545),(1054,131956831363177),(1055,69827377741886),(1056,76472675527316921807798417),(1057,76473450493252542641373236),(1058,140200686117036),(1059,1148541614802862225),(1061,572013783363952665),(1062,382838957635182617),(1063,140202699579596),(1064,1148557007630516431),(1065,130857387319462),(1067,140203706269907),(1068,139105000104156),(1070,51682885394454),(1071,77077507516134644034158792),(1072,140204713017564),(1074,1148541614467727510),(1075,1148555909863891152),(1076,8523849788),(1078,118211795386501),(1080,139104798736604),(1081,77077876473539614255620249),(1082,140204712886460),(1083,990909030103982132),(1084,140204713058524),(1086,8301904132362596393012),(1087,4464621033075656753200),(1088,8523224521153279221800),(1089,106115288473640),(1091,101709120864280),(1092,8301904132362797785128),(1093,8892344075503711821981),(1094,139102986289309),(1096,1013427028241260745),(1098,1013428127148482695),(1099,25692736177649662017519660),(1100,77077507516134643362963609),(1101,77078097884008095141167294),(1102,1013427027905683604),(1103,139104999809181),(1104,42373706450087739165605419674820091912),(1105,139104395952316),(1106,47830433693704),(1107,9408924968811018715309),(1108,3320765255823988736044),(1109,77077802664043672013160598),(1111,959370087072161844),(1112,117107988676660),(1113,1139548159443738676),(1115,85772108210197),(1116,1139548159778988084),(1117,75566055071188231870718099),(1119,121510330744989),(1120,101715093651496),(1121,495228912380657396922425835560),(1122,77077913344503165864124569),(1123,9408924972110761697320),(1124,42374254151908691105825228902404620444),(1125,140204713058492),(1126,132506654711848),(1128,123709756711113),(1129,9408852901871132090521),(1130,8744770119065946103968),(1131,1139543211977195725),(1132,8302034745000006516893),(1133,139103053660317),(1134,136897586798645),(1135,1139527817203261573),(1136,1787975784867209222),(1137,118207768879236),(1138,79167588868116),(1139,68727664451613),(1140,119861063303365),(1141,117112082866324),(1142,117108257235078),(1143,7416311777694326096017),(1144,5756068777311282208793),(1145,3136239252897635049497),(1146,9076798001594171539609),(1147,1135039062661013700),(1148,15168315597),(1149,16710533144),(1150,86321931657350),(1152,16711688264),(1153,1035942826683719814),(1154,954848893111238697),(1155,8523358256),(1156,1148557009711120606),(1157,3837386660635610390535),(1158,14295834736),(1159,31131979875570177766735876),(1160,95668719894569),(1161,3320792278522472734724),(1162,1135039062660972740),(1163,5111761502976050173704969630416949),(1164,139100905914420),(1165,572010484829143110),(1167,139103389196452),(1168,9335160511064274591891),(1170,69826572197929),(1171,3320765255824928448516),(1172,8523849836),(1173,16107962568),(1175,139103388934184),(1176,572009384579162156),(1177,869299193499615293),(1178,562996687028002841),(1179,7584096329),(1180,77077544396099341609599016),(1182,140204578291884),(1183,68723839246384),(1184,84122438541352),(1185,4612194960922965811241),(1186,5838675976),(1187,62128917299273),(1188,10133643272),(1190,563012081533165641),(1191,1712225),(1192,15905824890),(1193,124255820816506),(1194,8255086612),(1195,138544169885749),(1197,609133602644441523648273203334),(1198,869298093920936096),(1199,124255820816469),(1200,1040481),(1201,12684599418),(1202,22541666271249),(1203,1013430326977044532),(1204,9076816018191838306482),(1205,40134926082068),(1206,69823350775825),(1207,14363033704),(1208,37783101232484672585867322),(1209,68727664648261),(1210,4132561614353581309996),(1211,508963937866719277),(1212,846777894948618292),(1214,105011884277870),(1215,8892344075504718160017),(1216,6510157841),(1217,46732801245209),(1218,6789194543928124538920),(1219,9224480046622017282195),(1220,4169432588350818664516),(1221,68726725189652),(1222,3800421132488487018521),(1223,106115557081140),(1224,103915527053364),(1225,8389287996),(1226,68725181546556),(1227,1013427027301343385),(1228,382843355278901268),(1230,382835108740366361),(1231,1148557009375314077),(1234,5838675988),(1235,1148541614467752086),(1236,8523358268),(1237,9076883578784056729766),(1238,85772108226613),(1240,4464440867097980248089),(1243,29138735923205),(1244,6510272592),(1245,563003285439946777),(1248,120960574529669),(1252,1139511872674177076),(1253,7084410015748688412725),(1254,35738154770449),(1256,1108007568553975958),(1258,175654130839355399),(1259,563017031214342189),(1260,69827377504309),(1261,794711),(1262,1148550411634614491),(1264,68723839205405),(1266,572013783363952662),(1268,4058752127208035762198),(1270,85767611424789),(1271,47834460299289),(1272,120410818715796),(1274,69823350874141),(1275,572024230469492830),(1277,1040455223410835663),(1278,1148541614467653792),(1279,1085491220019675281),(1280,106115557081245),(1281,8301904129064263073820),(1282,1148554810285105371),(1283,68312426258419626032734356),(1284,38387490413869084560539692),(1285,3837386689776091471910),(1286,9408924951217289035828),(1287,4685981958661636603974),(1288,76775866424604137023455430),(1289,1139534414541824160),(1290,69827377872990),(1291,1148550411231813792),(1294,40878588655868438485289975538365308936),(1295,3136275284443231625238),(1297,69826572460105),(1298,463922444504735766),(1299,1085498367181136048),(1301,1035937873579024425),(1304,8855473099851636269140),(1305,69827377684542),(1306,1108012517093875847),(1308,959382182505422900),(1309,572025879736934494),(1310,1022420481855488052),(1312,4169432575156343152648),(1313,1022418281489924148),(1314,968391031027605556),(1316,1139534414541717664),(1317,1148541614467629206),(1318,127008023036070),(1319,1013427028241186973),(1320,4058752127208035786790),(1325,4169401049959085973511),(1326,1080969473349263401),(1328,66497856797758229383905413),(1329,1139540462862303355),(1330,69827377684545),(1331,9408947495607329104049),(1335,222852783929084810472502403076),(1336,1135011021691519029),(1337,508960090314432585),(1338,1824011181775077452),(1340,69827377872958),(1341,138548934615101),(1342,9408947495606255337644),(1344,1080973869852729385),(1345,8892199939422767284276),(1346,138004548583588),(1347,9076811512392852275335),(1350,22541934731269),(1352,17046183999),(1355,1085491220154384591),(1357,8117526743274465820724),(1358,67625804152854),(1361,7047444454062500708488),(1362,25692551701197325070286852),(1365,1085491220019945617),(1367,74357461301979076928020630),(1369,29139809804293),(1370,794715),(1371,62126769537065),(1372,4575283472122610548780),(1373,6107602964),(1374,8523620443),(1375,1148557008100319422),(1376,5704458259),(1377,1148540514956067020),(1378,1013429776416292997),(1379,1022439175633936537),(1381,140204712763580),(1386,7584096333),(1387,8523595835),(1388,218258762702873),(1389,40134926082070),(1390,1783478785128742988),(1392,9408965508355497582782),(1394,4685981958661032509487),(1395,1040453574143418569),(1396,8389009453),(1397,8389140539),(1398,46731995848709),(1400,2271751207637107473949635981131780),(1402,4686036006804967399511),(1403,139102516387892),(1404,37783101318059662709833774),(1405,1148550411634589886),(1407,9408924972110828986569),(1408,12684107838),(1409,110621398517234025747955790),(1410,4464472393944773500953),(1412,46734747344921),(1413,69826370846779),(1415,68725181653069),(1416,1819489987478298665),(1417,12684615805),(1420,9408839394920943370390),(1421,6107603012),(1422,9408947495606255362220),(1423,1148550411634450625),(1424,1040449725382860936),(1426,139104395690171),(1427,508963937866588197),(1428,1824027674583752780),(1429,52231030382600),(1430,222854899623056136559195734025),(1431,1130504672546816052),(1432,136903963353236),(1433,981902929958609095),(1436,117111142899764),(1439,1040453574142926980),(1440,1148557009375371469),(1441,2089209),(1443,16845873277),(1444,1643855650264489988),(1445,4132561604457372418052),(1448,1148541614467260563),(1449,1787969185918369801),(1451,140202431144134),(1452,5172623582532897679568863211520038),(1455,9408852907368488968352),(1458,4990022472863264538348701790576665),(1459,1148550411634352305),(1462,140202162659535),(1463,6789122481387425898629),(1465,572019281996005438),(1468,990911779219087566),(1469,828750302635262087),(1470,1080933736470208537),(1472,132506319167540),(1473,1013430327111753876),(1475,1085491219550281888),(1476,15839584420),(1477,15839584452),(1478,1108003720128938134),(1479,120960574890132),(1481,572019281391935567),(1482,9335065929424986906676),(1483,232759931426677612220204130308),(1486,4169432575156343218193),(1487,1139543211977121980),(1490,959381083329691700),(1491,1126035162276708530),(1492,959382183176544389),(1493,7859141735599247138868),(1494,29139004497942),(1495,990909029500035205),(1496,1148544913740783817),(1497,508966138500735024),(1499,1148555360108077278),(1500,1148544913673674942),(1501,1148550411231813822),(1504,1040449725516685447),(1505,1139542655241158743),(1506,224307956162650),(1510,139103321833629),(1511,1139548159443837116),(1513,1108003719927685270),(1514,1013431426824708302),(1515,139102986543292),(1516,124258303909940),(1518,117112082899092),(1519,35738288988177),(1521,8302034753246813757597),(1522,123709353992340),(1523,1108007568553951367),(1524,1013428127551135879),(1526,139104396001444),(1527,572025878663061551),(1529,1139547610023633044),(1530,40133852315665),(1532,1139528917520589001),(1533,1139527817807241369),(1534,1139528917520195737),(1536,139102986592444),(1540,9408852905719288570009),(1541,1013427027636887700),(1542,8855504620655411175476),(1543,139104396042404),(1544,572025879736934462),(1545,29140346839060),(1547,1108007568552910871),(1548,38386531012022871490109465),(1550,67103315993873461336522897),(1552,15503753380),(1554,1139547611097473237),(1556,68725986992205),(1557,8523364150336397279385),(1559,4169459613796873543697),(1560,1135039063399170237),(1561,1108007568822427783),(1565,1148550410023805104),(1571,990910129816936500),(1578,5172623587974540044265836049186988),(1579,1067415241073754160),(1581,9372026980363044241609),(1582,1085491219684565152),(1587,1148550411634532553),(1589,15053106175678301700140),(1592,9408979012007083122736),(1593,139650796069038),(1594,8486466154740724072582),(1595,68727664943181),(1596,123314270987379752888311884),(1597,62871780468309880617443461),(1598,123709689569481),(1599,1139547610023633084),(1601,62569327638966539927036037),(1602,69827377405981),(1603,68727664451629),(1604,69824827506713),(1605,2535603291981519605143532657352750),(1606,1819524076029878332),(1607,69824827367446),(1608,47833655091225),(1609,15838257189),(1610,68723839320093),(1612,69824827367449),(1613,22541666254865),(1614,1112490274037334068),(1615,950360687451996212),(1616,118211795820692),(1617,1148557009174192318),(1619,69827377741871),(1625,77078356160951921304854741),(1628,123709823770784),(1629,8523620439),(1630,14026547294),(1636,1085491220153835665),(1637,1139534415213011092),(1638,1013428127953821844),(1639,1013427028240867476),(1640,8301940153461960220805),(1641,8322211925),(1642,1148555359436914878),(1643,9335137995815655211208),(1644,463918595274121235),(1645,4058752127208774099017),(1646,9408924968811555397777),(1647,6644473876),(1648,463918595878494230),(1649,6107619353),(1650,342312608973602825),(1651,563017029335531597),(1652,1143983028855808020),(1653,8301904129062719357064),(1659,122060220211335),(1660,1040455223679312073),(1662,69826371051545),(1663,7121222419309793493125),(1664,46733271146501),(1665,123709689569425),(1667,1819479540909793286),(1669,135804451725513),(1670,27203967239144244330799110),(1671,69824827531286),(1673,3210026231940983791641),(1674,4169459613798484222000),(1677,53332622827593),(1678,140204712665279),(1679,1139543211977023664),(1681,1013430876397641881),(1682,51682885550105),(1683,8191322730618124664967),(1684,68725181423645),(1685,1112492474402897972),(1687,572004986935435337),(1688,623994324093756122520821670036),(1690,218254736023556),(1691,563017030140936269),(1692,4169459613796068098093),(1693,4685900883421171097625),(1695,4685981958661636407358),(1696,1108016365720846471),(1697,126455515504777),(1698,40133852299281),(1699,131404458352765),(1701,81915294171144),(1703,1148557007630541001),(1707,1148555359436816562),(1708,1139534415213011140),(1709,1139534415213011077),(1710,631423777865852862191866609789),(1711,47834460495897),(1716,8389492827),(1718,3837251556495415607321),(1719,1035941177416278183),(1720,140204712927451),(1721,69827377856572),(1722,74357129229002821289697363),(1723,1017851452963856404),(1724,9408924967162288283820),(1725,4058752127208505663561),(1730,572025879736934465),(1731,27203708975707365537128454),(1733,572024229798355023),(1734,8302034749398522765457),(1735,3320796782122099875865),(1736,3837283095438514528281),(1738,68726724976693),(1741,508967238012370989),(1742,132506654711860),(1743,468426593351049284),(1744,1139534415614607388),(1745,6510207049),(1747,554003234286264358),(1748,468430992672546863),(1750,46733606690845),(1752,391835709247488007),(1753,69825297096763),(1754,2693517401725474119684),(1755,62126769537041),(1756,1013422626637553797),(1758,1139543211977023681),(1760,8389353532),(1761,1819489987679600669),(1763,123709890871453),(1765,3837242545447534395399),(1767,88255421988844984502124548),(1768,117106310848599),(1769,131404123218092),(1770,4686036001855554265096),(1773,213859374194732),(1774,88253983147315782721110020),(1776,4501505510174121058354),(1777,1148541613997940896),(1779,1148557007965921437),(1780,105563585749045),(1781,1148557008301310109),(1782,292763115857453076),(1783,572019281996005441),(1785,1085491219885859022),(1786,614076293828537355353701097525),(1787,959370085729984564),(1788,4021858611570007154696),(1789,140203907670214),(1793,139100905013276),(1794,2039934),(1795,16710631448),(1796,217707664891948),(1798,217707664867372),(1800,2039910),(1801,16711688216),(1803,47833654960145),(1804,4169401049959085973521),(1805,12886466733),(1806,139101174472756),(1808,562985690300915729),(1813,544997682218082321),(1815,238718270792998917),(1818,17046446167),(1819,1148557008704118973),(1821,85767611654165),(1823,6510190665),(1826,138003005079700),(1828,35737685041172),(1831,1148550411634598095),(1833,105561639804953),(1834,14363033724),(1835,69823350825001),(1836,7674732831760427630725),(1838,9408924972110761762992),(1839,85770430324789),(1840,126457259958377),(1844,1013431976244813981),(1846,60754426100887967289737362),(1847,109959283810345),(1848,140202431144086),(1849,1826913),(1850,97926828689898649003040838),(1851,1842001386330562566),(1852,64987621964039613358063668),(1853,8301998720048258031644),(1854,8892344074405139898569),(1856,131954818097257),(1858,8486515701484524347494),(1859,8486403099393105141824),(1860,8486403077402872586264),(1862,490925348289355796),(1863,572025875709927444),(1864,46731190542358),(1865,79172421034044),(1867,382841706414252057),(1870,1842040971433844782),(1872,9297861642864761708565),(1873,1013424279193387165),(1876,328791911802544145),(1877,9335137992516717641888),(1878,68010268635538704740909084),(1879,1148536116305559750),(1880,328791911534084101),(1881,1139534415212953804),(1882,117108525670452),(1883,1085491220020125903),(1885,563017029201076269),(1887,1148536116775346377),(1889,132506319429833),(1892,140204578554060),(1893,139102583955577),(1894,138548934582325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e151808f0419 0xbb44c5831d0899 0x1e943c5827f104a 0xf4100808f015e) (w 0x6c05187df0c72 0xf600b803305c2 0x10bc2c384490609 0x23241878c7d0cba)) (q (w 0xeac2b783310872 0xcc0518673007a 0xce3eb82fd002e 0x6fc21785731639) (w 0x19cc1528c3b0f3e 0x1e044438091041a 0xcc15280a3071e 0x3b34165403d802e))) (q (q (w 0x24438f820d1c76 0x86c1c78781110e 0xa94051803d0fb2 0x15fa01ec0170066) (w 0x3e43ed8583018a 0x81403e81e2811f 0x2be1528297041a 0xd3a01ec08f0079)) (q (w 0xcc051803d0f86 0x2ba01ec7d7002e 0xb8415287450d5e 0x289c25781ae811f) (w 0x28344c786130c86 0xb8404783530036 0x5c019803d054a 0xd843ed40178146)))) (q (q (q (w 0xf63e980338fbe 0x16ec2df83f904d5 0x3a044b74047808e 0x39c41e3859e811f) (w 0x176472c85a28147 0x18c4317876708ee 0x17dc0ab826d185e 0x16542dd8197040e)) (q (w 0x9406040af838a 0x3ec217842b03ee 0x4446dc858902d2 0x34a43cd819d1b8e) (w 0x2d444a080af0fc6 0x2cfc0e280a3008e 0x19c42ca82f10ade 0x1e043ea8017087e))) (q (q (w 0x28e3ef8e81007a 0xf405189350e99 0x3aba047c08f0fa6 0xf0432d40a38aee) (w 0x156c0ee83ed0d92 0x7ac0518792815f 0x2c0e283928147 0x10bc10e84d11242)) (q (w 0x7742ca8577125e 0x1f8a062c55b03b6 0x2bc05180c5126a 0xfb433885951762) (w 0xfb4048828c8147 0x2ec406287f481f7 0x1e0c33885951376 0x23c05187ed01f6))))) (q (q (q (q (w 0xd8420140a3802e 0x28e3e980a30fb6 0x2b14269839f0015 0x33e41f680bd1496) (w 0x23c05184f3017b 0x335c43c408f802e 0x5c04789570147 0x5c0478c670fa6)) (q (w 0x28e05187e2811f 0x7ac0abccd30fb1 0x18c2047c7d3011e 0x328c1d185f704da) (w 0x12244418d1d1c6e 0x1f54740823b0fc6 0x71604780170fbe 0x5c0e287bf1049))) (q (q (w 0x13ec0b341c5811e 0xa640fc893d0da2 0x3820f1c8830742 0x66c44188450416) (w 0x76c50081e283d7 0x66c33885bb0b72 0x1864500833e83c7 0x66c2ca81eb03c6)) (q (w 0x122469488830f36 0x1f7c3ea8e810476 0x71404780170ce2 0x236c29e41c58fb6) (w 0x146c3e38acb0ae6 0x1f8c0f1c4631c6e 0x1e6a0f5c017011e 0x3ec0478d290486)))) (q (q (q (w 0x7160e281eb002e 0x1f6c0f5c9db0fb1 0x10ba0e2c1c503f3 0x72630581cb0392) (w 0x23c00b82090389 0x231c07d85dc838b 0x1a640b7812881f7 0x304217818d0102)) (q (w 0x2766e384a9013a 0x274060cd450ecd 0x211414c8357008e 0xbc46e385f317c6) (w 0x68c4fe87d50b2a 0x96c3f18d290f36 0x15bc33881e70f02 0x23c0e2834f01f6))) (q (q (w 0x2ec40624047802e 0x5c49586710b2a 0x30c416f408f8fc6 0x16742cf8029088a) (w 0x257a04ec5950c72 0x23c062c5950c72 0x1fca047c047002e 0xb6a07dc60d087a)) (q (w 0x20cc014821d056a 0x4a62ca8d9d0c72 0x182c07d80c50fc5 0x11c00b8671011e) (w 0x3ee15a82d6811f 0x22603e80890015 0x23c0b7c3450fc5 0x23e0238017018a)))))) (q (q (q (q (q (w 0x20cc5d883410439 0x367431c81550726 0x3161f886710b2a 0xa42228c0d05bd) (w 0x165431c859d0b3e 0xa940e3415585c2 0x15bc33880aa838b 0xe1c00385b68157)) (q (w 0x1a6426882071182 0x85c10c8237047a 0x17d41e58021078e 0x16742cf82f1088a) (w 0x2f42b785950c72 0x5c023808f0156 0x1c279808e800f 0x3140fb8128800f))) (q (q (w 0x277433882c10632 0x23c0238017000e 0x231c05e8154800f 0x11c0478007069e) (w 0xe5a003c7d7002e 0x30c2010c32f0162 0x324c26f4047888a 0xf6452d408f8592)) (q (w 0xcc28d87d28163 0x2bb412c40339ce6 0x86c01987d8818b 0x368c2a68d0c8067) (w 0x1f8c4a3894d0162 0x2c601987d5000e 0x10e421784a504b9 0x2c1e08c830132)))) (q (q (q (w 0x23460e813d027e 0xf406880e1033e 0x1f8a01ece730162 0x2b54062408d8876) (w 0xf404640b18f26 0x1f7c3ee82fd0066 0x287c09983dc8067 0xce01987da807b)) (q (w 0x37ac6ba8e3b09b5 0x24241ce85f704d2 0x17343f1856f0ce6 0x11a2062c033000e) (w 0x113c2178dc70eca 0x1d9c1dd80e515f2 0x27346e0837306ee 0xa1419789430ee6))) (q (q (w 0x34a42b787d30f36 0x1c06280330b9a 0x3460198873018b 0xca072cded11e5) (w 0x27f43ea41298b7a 0x1e043cd803d0346 0x3140948d2903ce 0x1f7c019800701a2)) (q (w 0x1f6a019c2fd0fba 0x20c070403d8c2a 0x2d5c2428b3f085e 0xf6019803d07da) (w 0x1f5423b83b91855 0x15cc4a3857d085e 0x1f6c01e85470aea 0xf4c207403d8066))))) (q (q (q (q (w 0x2a02ec47b00ba 0x10bc45d844b07f2 0x1c12041c42f0d32 0x31607686d90e2a) (w 0xd8405881e30705 0x10ec01e80070066 0xf63ef87db007a 0x2c60d489fd0bb9)) (q (w 0x7943cd8b6f0ecd 0x38606987e281a3 0x1a05ec0bd0fa9 0x10fc05887d301c2) (w 0x392058c03d0066 0x25ac05e40e1850a 0xcc003878103ce 0x1f643ef80b1007a))) (q (q (w 0xce3ef8007012e 0x1f8c1428391156d 0x6c3e9403d800e 0xf6019803d0163) (w 0xd0a072c6690439 0x17dc317822d06ee 0xe641b882ff15c2 0x1c2e98285156e)) (q (w 0x1cca094c6930066 0x1ad42168621048e 0x2b842fb862f0bb2 0xe6418e832106e2) (w 0x5dc56a8ab702f2 0x1c2e982850252 0x5e4479419f8d26 0xf40cf878b0252)))) (q (q (q (w 0x1242094c007050a 0x1cf403383471766 0x2b644bb8227045a 0x2adc142878b11e6) (w 0x10c42bf81798ba6 0xf40948547109e 0x2d2458d4129800e 0x11f41168ab90bc2)) (q (w 0x67e43f8d150c5e 0x17ec0e3cab51b1d 0xe6c5768ad5033e 0x4a441287931056) (w 0xf400385d3050a 0x2b541b181c68253 0xf43c08007033f 0x1fb421c8728838f))) (q (q (w 0x4a60198129038e 0x1e04094819f1049 0x2aba094c007007a 0x136c09687fd097a) (w 0x236c13f814b12d6 0x185c31785d90d6a 0x1a4c33986cd0bee 0xe641b88ab7063a)) (q (w 0x72e2e9878b050a 0x72c427843102f1 0x71c094803d000e 0x5e40f187ec82f3) (w 0x1e4a094c129038e 0xf40948825033e 0xddc57c403d800e 0x1b2c34186a3156a))))))) (q (q (q (q (q (q (w 0x160c1b8854708a6 0xa1433983990afe 0xf601e800715d6 0xf601e80330161) (w 0x1c01e819f0f01 0x47453082dc807b 0xf601e87da823b 0x1f4c094cc710fc5)) (q (w 0x2cc15541798036 0x26406580d70167 0x127c03f8423062e 0x1f542178e2b0ece) (w 0x2c6dc801b08d2 0x2d442b781131a4e 0x1364261890e8197 0x176c18183b303da))) (q (q (w 0xccc74e83bb0e4e 0xa1413a89cd15d6 0x35c059825c833f 0x12b418b809919a2) (w 0x39b4043819f0ece 0x2c00680cb0802 0x15bc2e981131a4e 0x1f7400d87d316a2)) (q (w 0x21e53d8ab6801b 0xa140bc86a1001a 0x1c01e801b0fa6 0x1a84043819d0066) (w 0x6c3e9828502f2 0x36019803d000e 0x185c34d831315c1 0xc540c38dc702ea)))) (q (q (q (w 0x1604c80050ade 0x197c34c89fb085d 0x18645518ae08167 0x1fc04c80051322) (w 0x2cc08b8b510ade 0x1adc05e40059b72 0xf400680070ba6 0x2cfc01980050ece)) (q (w 0x1601e856f001a 0x12006c6a1010d 0xa140bc800d033a 0xf4003801b0fa6) (w 0xccc70440058066 0xa1456c8ab70732 0x1f8c043c781001b 0x2ce1ae82bc8133))) (q (q (w 0x128204cc0990fa5 0x27f401e856f08d2 0x38c4b540bd807a 0x20c220818c8197) (w 0x20e2b78dc717c6 0x15bc30b83f31155 0x2841c484b48227 0x44c6e3808317c6)) (q (w 0xd4c2b787d50196 0x28642280c68107 0x1d9c0368d4b01ad 0x2594050812d0faa) (w 0x1f4c3c08083025a 0x1c33987e3010e 0x2f405580050ade 0x10ba041c033007a))))) (q (q (q (q (w 0x20c46c8cf9090a 0x20e01e856f017a 0x25aa043c2850251 0x2863ce87e701e6) (w 0xf40038781010e 0x3405040ab800a 0x1c00280ab0f02 0x2ae45b896a8143)) (q (w 0x1c3c080bd8faa 0x1fba041c083000a 0x31e006879d06aa 0x20e01e89fd0105) (w 0x25a2065c10b12f1 0x98404c40d7856a 0xcc01e80050142 0x27b40a84099800e))) (q (q (w 0x68c0d5876b074a 0x1c01e80330132 0x1e0204cc083000a 0x89c70440a1800a) (w 0x2adc1cc8ad900ce 0x1f4a033c7f50eee 0x98452e8067001a 0x1f8a006c5d30342)) (q (w 0x1f4a033c371073a 0x31c003803d010e 0x15bc3398033001a 0xf42e980a10106) (w 0xbec16c400d800e 0xc74096814b01c6 0xfb455b84ff0c36 0xcc33b800d0fa6)))) (q (q (q (w 0x28404c80050ade 0x1a006c007007a 0x340d181ab120a 0x1f7c01e80050106) (w 0x361a980ca800b 0x1c04b80050fb1 0x35c45098b5e800b 0x1600287de8067)) (q (w 0x2f1201ece3f0a9d 0x52c02c80e70dc2 0x6b455a8ab3029e 0x2b545598363156a) (w 0x1600287d68107 0x6dc07f81f31331 0x25e2a3871a810f 0x334c3ec8e73157d))) (q (q (w 0x1204cc7db0fc6 0x1f64050c7e30bd2 0xdc404c40c799a6 0x15fc55a8a748133) (w 0xe6c19987091852 0x1f5463387dc8197 0x3fe2e685d701e7 0x2641b983770195)) (q (w 0x36a410a40cb8fb6 0x1a9c2c98647036a 0x11fc02b86e68217 0x243c3b381f10916) (w 0x42c18e83390552 0x21c38a8583161e 0x1e6c3e983710fba 0xe9a02bc0ed1a52)))))) (q (q (q (q (q (w 0x15c5b38301168e 0xdc435c808d0336 0x1c694879b0d42 0x1c07f80050fa6) (w 0x368c4ba4057800a 0x164c21b81b51696 0x34044ca8dc10d56 0x30a455a8adc81ff)) (q (w 0x1f4a085cad90afe 0x42e0858113874a 0x32c02b8117800e 0x15e3ed81eb0132) (w 0x2afc306843d1585 0x10dc3a540998ce6 0x262c5a584de8197 0x1f6403380568253))) (q (q (w 0x1a8a033c0570176 0x189c1b983770e96 0x10bc34180670862 0x15bc33986cb0d32) (w 0x1402b83711776 0xc040dd8e5c80cf 0x1f620bac4ab0c16 0x19e02b80bb00ce)) (q (w 0x3b0c54280250529 0x962f6865d0fa6 0x1e0c1d2888b0dad 0x6cc0124179800a) (w 0xbfc10a825103da 0x1a0c35c86a7063a 0x2eec3658699085e 0x19cc2b78a7d0fc6)))) (q (q (q (w 0x143ec8371073a 0x1c02b80670176 0x1b2c0138a2a804b 0x1c339856f0716) (w 0x1fea013c0051776 0x175c0138e8502ea 0x9e00280070b9a 0x19e339856f14f9)) (q (w 0x9c012821f0fb2 0x141b880570176 0x16ca013c399004b 0x1924326897319ca) (w 0x2d6416184db09be 0x1c5448781ed03e2 0x1c3ee80ed010e 0x1f6c08b800515f6))) (q (q (w 0x15e01380a10ce6 0xb0c26f84090251 0x243c0f681f101fe 0x21e07680870e2a) (w 0x15a094c0270fa5 0x9c0504057812e 0x1f74043858282eb 0x2cb450e40878c4e)) (q (w 0x1f542ab854d0816 0x13f457f857d079a 0x357442b865d08ee 0xa84043860b176e) (w 0x1c07687d31af2 0x1c0858673000a 0x21145338640810f 0x142be84770fa6))))) (q (q (q (q (w 0x10bc36285470ce6 0x1f6c04385730aea 0x15c01281750732 0xb041d48720804b) (w 0x1bc01287d880af 0x31c19c8592804b 0x31c08b8007036a 0x9601280270fb6)) (q (w 0x21e353822d0d45 0x226a063c57b0009 0x3ab2085c56f0ce6 0x1f9a0bac56f1812) (w 0x61e3ce84a7054e 0x15bc366860b0fde 0x634445879a831b 0x20d4694817502f2))) (q (q (w 0x15bc0858bbb018e 0x21f44824179800a 0x5e405881291116 0x15bc0858067000e) (w 0x9403780270fb2 0x27f42d44067800a 0x16140ba86fd1d5a 0x61c3c1410b8ade)) (q (w 0x280a0bac56f0fde 0x21141c282a105f2 0x20d433b810b02ea 0xe2c0638007000a) (w 0x42e06380051a52 0x229c03688a1085d 0x15bc253888b0faa 0x305c74841758542)))) (q (q (q (w 0xe940ba879b1612 0x15bc3398129108a 0x1f6403380070216 0x94013806f000a) (w 0x17340798004804b 0x1a033c0070bae 0x11ac76440f38836 0x2bec58f8dfb0602)) (q (w 0x1400380570fa6 0x96012802701e6 0x267a013c5e50391 0x32c4ca41298c1a) (w 0x1f8c197871504fa 0x189c6d6879b0252 0x9413c826f000a 0x2643f140cb800e))) (q (q (w 0x232a04cc0050196 0x2641b887e31602 0x11e46354099800a 0x1cdc61485830926) (w 0x32e57587090e16 0x9bc13c80990fb6 0x1431380070506 0x66c4994099804a)) (q (w 0x1e6c3e9808d01fe 0x9413680050c4e 0x7ba046c0070d42 0x339c26c82c319ca) (w 0x369c2da864d09b6 0x93c12480ed0b62 0x2ad423f87128253 0x1c243868c290b06)))))))) (q (q (q (q (q (q (q (w 0x189c3ee80ff0252 0x1c540128ae9000a 0x2640508117000e 0x266079896f0fb6) (w 0x2640028c670145 0x9e406540a192de 0x232051c28304de 0x2840518d2900ae)) (q (w 0x2643138007004a 0x9c395408d800a 0x1f6404c860b011a 0x19c3ed806f000a) (w 0x1f64063802783f2 0x10ba033c0270176 0x25fc2b585310192 0x1d9c66e84b1088e))) (q (q (w 0xa0c2b786730d42 0x9c033838f000e 0x13cc002802504da 0x42c0bc4067804e) (w 0x35e40ba80bc811b 0x100408980b10fa6 0x1f642b78007011a 0x1403380270176)) (q (w 0x27f40d589048133 0x1c3e987d5094e 0x2ec00280670fb2 0x2340588099004e) (w 0x9c05d80670fb2 0x26637f8d78811b 0x2ec002838b0fb1 0x2643f740a1804e)))) (q (q (q (w 0x28404685cd1456 0x2ec03387d90ade 0x1c012826d004e 0x153a003c7d7000a) (w 0x38fc0d6402586e6 0x9e55a8adb1b46 0x2c62033c06d136e 0x2361e684071292)) (q (w 0x26603a80810015 0xd8c5758ab512e1 0x10c46a787df0fc6 0x1c75f8439085e) (w 0x28649587d30fb6 0x18c36f817d0e81 0x52c0a88133025e 0x4bc14d40a39c92))) (q (q (w 0x4cc0318e490296 0x32ca058c14b02a2 0x38fc01240c78ce6 0x8841cb87d50496) (w 0x31c3f1832f127e 0x5a2012c0070142 0x39e400581850a92 0x2f9c3d984430a82)) (q (w 0x311c08d88c108d2 0x3262658673148a 0x28406380250f02 0x963e987db000e) (w 0x1f6c31380150fc5 0x940508007018e 0x1f8c0638006804b 0x12c28340cb8142))))) (q (q (q (q (w 0x2ad42ef40f39ade 0x39843ea8e3f1b46 0x8fa07fc6270fba 0x5440b88103011a) (w 0x132c33984d7029e 0x3fc0654103800e 0x2a065c7db0142 0x1e045a888ed10da)) (q (w 0x28400384cb0c6e 0x4c401683fc8217 0x132c42887e2822f 0x1c08b87808253) (w 0x1b1a0bac10b0ce6 0x23b44c483ad1c8a 0x4c401683cd08da 0x1f7c3ed87d50f02))) (q (q (w 0x42c00381750ce6 0x22643c041758452 0x3152085c10b02ea 0x5d614c828f108a) (w 0xff46b780431309 0x3cc01f89848087 0x11d20bcc0430a0e 0x9b41518d150972)) (q (w 0x12c022803f130a 0x132c33983f50a0e 0xfe1708229000e 0x24243f180210fa5) (w 0x217c339813108da 0x1c08580a10996 0x258a010c7d50fbe 0x18e43c682dd0d0e)))) (q (q (q (w 0x1f8c0a080cd056e 0x135c205840d0906 0x8a41b783ad028a 0x8445887df0faa) (w 0x4c41e6846d1212 0x2844d3885f0c6e 0x42c00384cb0ce6 0x116173879a8043)) (q (w 0x53c56a80e714dd 0x3ac40a58ab506c6 0x39a45d6879a819b 0x1c49589a7025a) (w 0x1eaa0bec10b0042 0x5e44ad4185821e 0x132c33981750086 0x2b82021c2e1000e))) (q (q (w 0x2cbc2368351108a 0x48c0e0850705be 0x10c01f800b0282 0x5142658673030a) (w 0x5f4170807b0216 0x1ec3ed80070042 0x1c010817d05c2 0x1f8a010c7d50fbe)) (q (w 0xfe00380211a9e 0x10e00380490f01 0x14940a083b7085d 0xae0038ebf0056) (w 0xac01f80450085 0x141405084cb17ce 0x84003867313a2 0x1eb45d687928057)))))) (q (q (q (q (q (w 0x2f9c015810c807f 0x1c26586730042 0x1c57386148043 0x1f4a015c0210fbe) (w 0x1f6a021c79b05c6 0x354005402b8056 0x27ec3ba8555085e 0x132c276802b0c6e)) (q (w 0xf2010c0070042 0x32c3e9402b8442 0x117c1db8b32807b 0x1ee75f84670a4a) (w 0x1c01080090079 0x39d423b829c807b 0x52a050c00709ae 0x4b45a980cb81ce))) (q (q (w 0xf34046850702e2 0x38fc39a87230142 0x1f543c08da3156a 0x8400384cb0ce6) (w 0x2c74152871f011b 0x30a050c0210ce6 0x10a404581a50136 0x45c3b3846f1206)) (q (w 0x2344c08131005a 0x2843398b1d0faa 0x1e02016c0070042 0x240164045808a) (w 0x1c010803d0fb6 0xdcc1bb802a805b 0x1f4c197802b872e 0x31c3f1808d8faa)))) (q (q (q (w 0x1c5738021038a 0x80a016c02d0fb6 0x1b1c03a861101e6 0x6bc09186610016) (w 0x22bc40d871d05ae 0xb841a881bd1506 0x19cc01e82a5163a 0x31c00480c90996)) (q (w 0xf6003802d0042 0x335402788331279 0xad45d3404f8c16 0x3a74123893d043a) (w 0x19cc0278371072e 0x198466a404f8996 0x6f470d835d05ba 0x38fc75a8427009e))) (q (q (w 0x6c43cd8da3156a 0x7143f187d50fa6 0x2b9c010802d018e 0xb63ed8007007a) (w 0x2401680251d0d 0xaea012c0070042 0x3a24173869f1402 0x1dc43088ac70966)) (q (w 0x6fc14e863d0b3a 0x1c063880f0bce 0x19cc58e8217054a 0x1c01280090042) (w 0x2e02012c02d0042 0x2c741708351147a 0x2431c80ff1d0e 0x31c4078673004a))))) (q (q (q (q (w 0x1c01687970042 0xb606387e2804b 0x2a01ec0070042 0x2f04280813d0aaa) (w 0x13e00384cb0ce6 0x1e0401086270029 0x1f4c012803d009e 0x1f6c0128021038a)) (q (w 0x36740ed80e4802b 0x9400a82c10b2a 0x1c01084cb0ce6 0x8444ba8d94802b) (w 0x1a6c3ac880a804b 0x132c42f86110d8e 0x541c586730a0a 0xff200ac0070042))) (q (q (w 0x19cc5f381310252 0x8604680070996 0x2f9c1fe846d0d99 0xf633981310996) (w 0x1f7c3ea8e190ecd 0x8401e884519fe 0x140409e800b079a 0x11bc00a84cb17ce)) (q (w 0x1f6c33980070262 0x2d92010c0070092 0x1f7c3ea87810912 0x19cc00384cb007b) (w 0x843ed80151456 0x1ec022803e809f 0x353c4e884fd025a 0x132c3398021009e)))) (q (q (q (w 0x4644364021800e 0x840038b3f007f 0x132c339803c808b 0x845738a81007b) (w 0x1f6c0228015000e 0x132c33988f48043 0x52022c781000e 0x2402287d500ce)) (q (w 0x863ed80070042 0xf341d689890fbd 0x19cc0038131148a 0x1c01e80150bae) (w 0xb400a85d70042 0x432016c7d5000e 0x19cc016803d97ce 0xb601080070996))) (q (q (w 0x1d9c5d4847718f5 0x1e6c09e800b0816 0x2f9c1e683ad1302 0x4c452281b10a02) (w 0x19cc26587810226 0x175c0168021000e 0x2a34081402d802a 0x175c03680270002)) (q (w 0x1f54010802d002a 0x132c339803c804f 0xe641bb8e9c805b 0x109c3898b110736) (w 0x38fc55a8aeb1b46 0x1c0168026807b 0x532010c7db0042 0x26c403683ad0a1e))))))) (q (q (q (q (q (q (w 0x269c0968015008a 0x19cc0108131079a 0x8428287d5000e 0x15bc04b4015800e) (w 0x46c5ee4015802a 0x258441840218996 0xb600a87e4804f 0xb2013c937004d)) (q (w 0x6e417440458ab2 0x1d62048aa4809f 0x2132022c0450afd 0x99c38c407b9b66) (w 0x282436188a8811b 0x26e3568780812f 0x23ba050c2630fc1 0x39f41df40c38332))) (q (q (w 0xffc27340c79be6 0x28142b7858716da 0x3561c782f48193 0x322072cd850f1d) (w 0x2a5c06340c98cda 0x31e2b780c90b0e 0x332c5cf818318b9 0x3ce1b48eaa8193)) (q (w 0x235c1298eb7085d 0x40e177868081ff 0x1e6a085c9470fcd 0x361a08bc7e51bce) (w 0x2de208cc3d107b2 0x1c12094c5690ada 0x25d2098c3270672 0x137c35184c1075e)))) (q (q (q (w 0x38bc5a5414189b6 0x136c26f86a30ca2 0x5c607c895501f2 0x3fe295812901fd) (w 0x522084c1091281 0x1ee409e88e31282 0x12641f3876e8293 0xfcc2b686e882eb)) (q (w 0x10640f841798cea 0x1c0c01d417d83a2 0x61e07c87d6830b 0x6362b68bd50251) (w 0x666005813f17a5 0x67e1028d430419 0x28ea0d2c9d90fc5 0x1646e541af8aca))) (q (q (w 0x8c0c441b187c6 0x245c1e485a1140e 0x2512011c11f0016 0x52c073873516a6) (w 0x38320c4c55d0ac6 0x103c5a9839b0502 0x6f63e4863a8377 0x348a0dfc5cf1415)) (q (w 0x33220e0c5290952 0x7160d38b870e72 0x8342ce82990be9 0x72609a8a24838f) (w 0x1e020e5cd0b0cf1 0x2d0c71a41e38286 0xbcc3c041e78fc2 0x79e0f3818083d7))))) (q (q (q (q (w 0x1f6a0f6cb430fc1 0x27bc3eb41e783ce 0x40e08187d283e7 0x1f5403681250299) (w 0x1f8408180f10142 0x53470387e0829b 0x2840928bac829b 0xfdc0f5868083ef)) (q (w 0x19ac3f241eb8fc2 0x7ac0a641f98f02 0x72a0a6c7df03ee 0x1f6410d87d70a56) (w 0x79c3f087e30142 0x145c33c41eb829a 0x60470381f30d42 0x7ac0f3814d0fc2))) (q (q (w 0xb9c143878083e7 0x5360f5814d03ce 0x2d0c3f280550fad 0x7cc3f0814d0302) (w 0x1dc21740558f36 0x19645fd40778a46 0x40e08187e0829b 0x19b43ff8c910ea1)) (q (w 0x1f8408180a10fb2 0x1f6c3a4811683d7 0x1f8c0bb85390faa 0x7ac05087d900aa) (w 0x237c34441178fa6 0x45c3f180550a72 0x1a5440841178206 0x2843ec8cd3022e)))) (q (q (q (w 0x1d243ea41178fbe 0xa4410341eb8fb6 0x4d411841f3911a 0x1f643ed8b430fca) (w 0x23da0fbc7e10142 0xef421084e30cc6 0x1f840fb8e108403 0x1e040a6809a83ef)) (q (w 0x26e0fb87e100aa 0x7dc04d84dd0f25 0x2ebc344409b8fc2 0x1e1408a8b30829b) (w 0x15429c814d0a72 0x7de3f0809b03ee 0x12243f28c5710c1 0x5cc2e481f70e92))) (q (q (w 0xa143ec80550a72 0x45c05087db0136 0x28472a409b8fc6 0x31fa04dc7df0136) (w 0x1540bb87e31c06 0x7ca08bc7e10136 0x293c25a85990132 0x21c465c8591113e)) (q (w 0x60c0ec86550cb2 0x72c63f8bcd0cf2 0x2fcc08f868f0a66 0x51406a8116823f) (w 0x26c3f1811f0d02 0x334c3eb87e100aa 0xbd206ac0a10fb2 0x2fcc08f8e13022a)))))) (q (q (q (q (q (w 0x3543eb87e30d02 0x2843ec8cd30136 0x1ffa04dc0550fc2 0x1f8433688211446) (w 0x245206ac18103d6 0x1a841de84e30a6e 0x1fb41c686570cb2 0x15406a8e1115ea)) (q (w 0x3560c087e10136 0x251c08bc5530301 0x47c03c8804823f 0x45c08587e101aa) (w 0x31d41f588be8217 0x2fc0448201083a 0x42c05fc66d077a 0x15404d86a10142))) (q (q (w 0x1e4413410b8fc2 0x1f8406a810b0fda 0x28449b87fa80f3 0x28405f857f0aa6) (w 0x26c35080550fc2 0x205409a818881ab 0x6ea085c0d50142 0x42c24181350196)) (q (w 0xf5404d8079065e 0x20842e380a1102a 0x1ff43f0866d01aa 0x724410407981aa) (w 0x28440a87e10cda 0x2fc06a87fd00f2 0x26c35080550142 0x60203cc7df0fc2)))) (q (q (q (w 0x1f7c3ed807902b6 0x2842d587d880f3 0x1f6c4a387d48197 0x1543f080bf0196) (w 0x2fe050809b0d42 0x1f840eb80790f01 0x1e4069809a80f3 0x40a03cc7df017e)) (q (w 0x2fe04d87e111ba 0x1f64065cc910fa9 0x73206ac0bf0142 0x198c4e0859d0472) (w 0x67448b852d09ca 0x27343b0410b822a 0x14b40728795046a 0x42a072ce07065e))) (q (q (w 0xe3c70880e50a5a 0x1a8405f80d51c0e 0x15403c87e10136 0x3940a680be81cb) (w 0x1f5c02a80790a5a 0x1f8406a8e0680f3 0x1c5c0d787e4817f 0x15470887d30346)) (q (w 0x79c3f080bf0136 0x357c03c40bf8302 0x29940c040798302 0x7e206ac09b017e) (w 0x1e606a87e100f2 0x8d46818de31b8d 0x1f9450287670342 0x1f8406a832f139a))))) (q (q (q (q (w 0x26c03c81e700aa 0x216202ac7df017e 0x32ec3ed4079905e 0x15461287e08137) (w 0x15453287e280ab 0x79c3eb8b430fca 0x357c08187e10302 0x60464880558302)) (q (w 0x240417a8680817f 0x1540a287e1017e 0x2fe2f7874280ab 0x1e0206ac2550b65) (w 0x1f840eb805580aa 0x14e46008bfa81cb 0x27d44d4879b063a 0x3943eb8055034a))) (q (q (w 0x1563f08b430fca 0x1546698a6501c9 0x2d0c3f280a10fb2 0x88c69c40558fc2) (w 0x1c145a982d281cb 0xc7c13b80f501ce 0x26a448380b10de2 0x9c3ed410386f6)) (q (w 0x5409280cc804f 0xd62066c055004e 0x5440c810b9c7e 0x9e0668055004e) (w 0x33602a80150fb1 0x9e3c080270fb5 0x1f72009c0131225 0x332c3f141178cea)))) (q (q (q (w 0x4b40a5811f81c6 0x35643f1414d971a 0x5341e6840b075a 0x53602a85d1022e) (w 0x1f8c0adc53f0ecd 0x20da0a6c14d091a 0x38c05841738206 0x5343e981731996)) (q (w 0x56c1d68b9c8163 0x2c4013414d9ab2 0x25dc59382cc8163 0x1ec572870482b7) (w 0xf9203dc0f902b6 0x1ec2b3855f07ae 0x2b0469a86e10e5e 0x16c2e8814b0fca))) (q (q (w 0x15407c815100c6 0x11ec241807480f7 0x54402d806300f6 0x1d605887d701f2) (w 0x37447c8515085d 0x1d43ec407b8b2a 0x3c419d8ce880eb 0x52c35487048163)) (q (w 0x1e6a0adc0b502a2 0x275c0ad80e3199e 0x2c426586850826 0x56a058c7d90fca) (w 0x9c0588413030e 0x1f9403a868513ae 0x18c3e287b680eb 0x2eb40a8812f0266))))))))) (q (q (q (q (q (q (q (q (w 0x18c3a040b181e2 0x47c097c15100b6 0x40c2fc80b1011a 0x304c11582cc823f) (w 0x4a46c6415b80aa 0x332c3d687770a5a 0x12340ad80e301e2 0x17446cd80e508ee)) (q (w 0x5420b9c5f900aa 0x1a2c2d784070232 0xfa420984830c8e 0x4662fc80550ba2) (w 0x1f5c04680f9025d 0x40c2fc811f0162 0x61c0ad408d8232 0x174404680e502e6))) (q (q (w 0x9c3ec85f900aa 0xf641b3408d80ea 0x1f92072c6df0163 0x9ec3f2408d811a) (w 0x4a203ac075011a 0x1d2046c9d10a5a 0x4e43f24075819a 0x13a2066c0550802)) (q (w 0x33403a41038c9a 0x4662328366819b 0x4d44a2810319c1 0x1e6c75487668207) (w 0x4be4d68074823f 0x8d43b380691149 0x14013812f0a5a 0x4be02a8075019a)))) (q (q (q (w 0x6cc0adcb890fb9 0xcbc2c682cd0bb2 0x1a9416341738fa6 0x61e70b87668303) (w 0x61c3cd852d0469 0x4bc0788055000a 0x9e03a80cd004e 0x1f7a03ac1470231)) (q (w 0x10640514027804e 0x17fc55d88a88147 0x2d43858417142a 0x17444b8652819b) (w 0x4c415f88e10e62 0x104c0668869064e 0x1764a6868513ae 0x10a013c0270f01))) (q (q (w 0x324295811f1556 0xb601687d88087 0x3264168015102d 0x1f62066c9610fb5) (w 0xc4208cc7e301fe 0x1f8c200812f99ae 0x9c3ee80cd0232 0x2edc72783fa8233)) (q (w 0x4c63f280150d26 0x51e41b80151039 0x32402a84010262 0x1df4013811900aa) (w 0xf3452640c980aa 0xeb40f789b1039e 0x178c6078b8b0366 0x1f6402a806d0bae))))) (q (q (q (q (w 0x46606480270fba 0x2094098c04500a9 0x25aa0c4c119103a 0x1fd462e81a31d42) (w 0x1f3c4a4808c834b 0x20740368027034a 0x204407c8150811b 0x207433a806d011a)) (q (w 0x32408c882b0312 0x3267588458811b 0x23602a877d0119 0x4660d181ab023d) (w 0x47e3218d470379 0x1e6c08f84b10181 0x31743eb80f91a52 0x1f4a060c2a50232))) (q (q (w 0x1f74060811f93b2 0x33404680270fb2 0x3e462e87d68183 0x5443e981198232) (w 0x1b406680270fb2 0x30604689d90182 0x30409a85650191 0x1faa060c0270c4e)) (q (w 0x152064c7f7002a 0x6960608189805a 0x6ee30f89db1041 0x10bc1e78431172d) (w 0x24e42a3857109ea 0x6ec3ee89dd118e 0x4d475887e50216 0x304013862719c6)))) (q (q (q (w 0xddc57840c1834a 0xe5c1cd822101ce 0x26947588bf500b6 0x3041978135128a) (w 0x69404680270c4e 0x1e6a046c1a51922 0x5b429980ad066e 0x9c02187d701f2)) (q (w 0xb406687d90fc6 0x38fc04b404380aa 0x1a146c58559156a 0x25c3428c86812f) (w 0x23402180978e2a 0x1b7c379804e8183 0x3a3c05a87090e0a 0x13e0a8806300b6))) (q (q (w 0x42e302837f14f1 0x3043ed404f809e 0x1f6408c804e8183 0x10c04680270182) (w 0x1e7466687ec8183 0x3e407880970fd2 0x3043f5804f01c6 0x3172021c043011a)) (q (w 0x10c0c4404f8346 0x172c05189068087 0x25e046804300aa 0x1c9436f8b530161) (w 0x1c9407240a38e0a 0x172c05187088163 0x10641bf83988147 0x1542e580a30183)))))) (q (q (q (q (q (w 0x3d407c89a9063e 0xcac4d440e581ce 0x234021809701ca 0x37443eb40438312) (w 0x16c1b3409780aa 0x1bbc37a86d50e4a 0x338401b815280b7 0x193c3288cdb0b66)) (q (w 0xf542e581b90592 0x1bc04b403780aa 0x16ca04bc0550b96 0xce43278cdb02a6) (w 0x103400c82cd0592 0xf542e5800100c6 0x60200cc055016a 0xdc072c3391d1a))) (q (q (w 0xf5405a801900b6 0x15466c85cb00de 0x3543044019812e 0x27a432684c508ba) (w 0xf542e58a2519c2 0x1d401bc05519b2 0x189c425801901ea 0x1542e5806f07aa)) (q (w 0x6604680270086 0x13246f0404392d6 0xc1be8ad71616 0xe34682af07b2) (w 0x4cc56b8e77082d 0xc58289b10866 0x3d407c814f0146 0x172c036817d01ce)))) (q (q (q (w 0x2c4384400380aa 0x3e403680550b96 0x1af202dc0e701ea 0xd9c2d686bf1656) (w 0x39dc16287270c96 0x35b448581ef0446 0x3d407c8003036a 0xe02a85cb00da)) (q (w 0x204c0648829028d 0x3e402a87d9002a 0x13c033882680eb 0x32400a87af1026) (w 0xc07880f90fb2 0x9bc0f8404f80aa 0x1542e5805b121e 0x16e07380f500da))) (q (q (w 0x13c02d831f1b69 0x1a94162404f81ea 0x35b413c822300ea 0xc02781b51bf2) (w 0x2342e580270086 0xe00c806d00aa 0x10cc3e6813b084d 0x172c5828451131a)) (q (w 0xda021c05507aa 0xc3138043026a 0xe013808d0032 0x2af45948d1b0e25) (w 0xc3c040199c7e 0x9e4c98ce08007 0xde24080b90815 0x10e3428ebb1235))))) (q (q (q (q (w 0x13e1fd80571771 0x15e5f787150e11 0x94035817d1151 0x1542eb8395092a) (w 0xf6c1ca871300ae 0x1542eb806f0f9a 0x35a463c402587aa 0xf54037874b1cea)) (q (w 0x26e202bc70b0e4e 0x1542eb80570902 0x10c035849480af 0xf6c1ca802505ee) (w 0x1542eb806f0f9a 0x68c1d8402587aa 0x1f6c3ec879b1d66 0xb1a021c7d50fc6))) (q (q (w 0x54202dc2af064a 0x2032018c14b0062 0x2b9a033c8010a0a 0x13b40b7406b9ce6) (w 0x1d600187d480df 0x2361d681b31841 0x1ae282806b0fb5 0x3e44c1808d09bd)) (q (w 0x1f7403a806b0fae 0x27fc142880c80d7 0x1db46d081a1120e 0x2f7c38887a11012) (w 0x384418407586f6 0x3a5c6f68c18811b 0x154035816e812f 0x23e07c808e80d7)))) (q (q (q (w 0x28e02a89610059 0x1fe2037c05500de 0x1582058c7fb19a6 0xc6c3ea40b9800e) (w 0x1b6c067899c8193 0x2b0436f86f501f2 0x3e40a8803108aa 0x35606487d7019f)) (q (w 0x1f443ec80bb02bd 0x35602a80d501c3 0x193438486050b61 0x7a407684db0dbe) (w 0xacc0a880311566 0x1542e680f900b6 0x35407080c90fae 0x1c64138403180aa))) (q (q (w 0xdfc1b2405b81f2 0x3b62e6860503a2 0x17e43ef85e3011d 0xabc346837d0d7e) (w 0x3b44c181b500b6 0x38406487d70062 0x13b401680d500aa 0xa2a018c05501c2)) (q (w 0x17c1bd890708b6 0x1c3c00081d502a2 0x16ca000c3490e02 0x1b7c01c86eb13aa) (w 0x46ee864f0562 0xd2438486dd0dde 0x460989068003 0x1ff202dc0310003))))))) (q (q (q (q (q (q (w 0xcac1f0405f8df6 0x20345188def0ace 0xdec4d4831d1146 0x38c02f8da11996) (w 0x13b44fa85a500b6 0xc035806f0062 0x16c07c800080b7 0xc03780310182)) (q (w 0x2242bc405b80d6 0x27d440387a30d1e 0xc402a87d10ff6 0x202fc0311932) (w 0x16c02f80f90182 0xc035806f0062 0x1bc17180308003 0x202202dc06b0006))) (q (q (w 0xa4c5e6405f8f2e 0x1fe43d080899a3e 0x17c033805b01fe 0x1714001806f0b4a) (w 0xe0403580550002 0x1ac001806f0062 0x2c40448e7a80b7 0x1f640288d131786)) (q (w 0x42e2805b0fa2 0x1ac037803100aa 0x141403a40018006 0x16e01887db0faa) (w 0xc402d80f9012d 0x17e0c887fa80b7 0x402a805b02dd 0x6001806b00de)))) (q (q (q (w 0x201441385051025 0x272c297405b802a 0x227444881830cb2 0x31f42c387391682) (w 0x21d46b880330482 0x1440c7881f10c2 0x16c05c87d100be 0xe3c1c0803380aa)) (q (w 0x23202dc5a50062 0x14cc3bc81a113fe 0x1c3d78c9b104e 0x135c07c82e300b6) (w 0xc41c780010066 0x1ac2d2800300de 0x204a000c7e300aa 0x276c0514031800e))) (q (q (w 0x4642e80108067 0x16e3ec85050fad 0xcc3ed87d5019e 0xa94321405f8006) (w 0x275c49889f680cf 0x1ae3428c1118ee 0x38c09c88eb0a95 0x1b7c1ef80391606)) (q (w 0x1c2c38484570eae 0xdfc692801109aa 0x194425e84c706fa 0x1a146448a330aca) (w 0xe602a813509da 0x1f943cd81a30b15 0x2ec3e980550062 0x1bb402a87db0faa))))) (q (q (q (q (w 0x4001805f0072 0x158c64540398066 0x1c401a84f5153a 0xe5c13b8ddb0dca) (w 0x338c007893f0442 0x251457589a5026a 0x4da007c32f1b6e 0x39c07a832f15d6)) (q (w 0xe4001800f134a 0x16a007c05f0002 0x42c06240359a52 0x18402c8b210fde) (w 0x3e4072815100a6 0x68c75140398956 0x12ac01c879b02ba 0xcb201cc0f90fbe))) (q (q (w 0x544384806100b2 0x39405a80390826 0xd43ec805b01f2 0x4342800f13b2) (w 0x243201ac0030faa 0x285201cc7db0106 0x159c5c940599a76 0x176c0db84c1124e)) (q (w 0x260c26d84df02e2 0x202407c80e51252 0x3c00189610072 0x1ff201cc001006a) (w 0xc01a803912c2 0xe619780be806b 0x15140d882c31ae5 0xf7c6d88b030ba6)))) (q (q (q (w 0x115c39686df0eae 0x349424b87090e16 0x2174263837d06fe 0x15946718cfd0022) (w 0x1a1409a8c891466 0x3c000800300aa 0xd60c48011806a 0x15405d890d0061)) (q (w 0x4401a80030faa 0x1d8c0d5858a80bf 0x52a030c79d0f5e 0x1842968b8f01c6) (w 0x4d406986ed12ca 0x402a80bb0062 0x17c0088035001e 0xd416a80030faa))) (q (q (w 0x134c16740018f02 0xe33a8c5b0326 0x5ac444836d0c39 0x3e0008883054a) (w 0xae2008c867176d 0x2f04476800b17ca 0x155446684cb043a 0x19d42ca883301b2)) (q (w 0x2224639861c8063 0x15a40c64035854a 0x1f8a02fc555167e 0x1f7c0008031025e) (w 0x1860d48c5c8063 0xa9401a8a710c39 0x402a801501b6 0x1f8c09587d2806b)))))) (q (q (q (q (q (w 0x1c6441814880df 0x4624e85710021 0x27643e980350fbd 0x405780310d42) (w 0x1543ee802d0fb2 0x38ec6bb80fc8063 0xd61c7879b1bd2 0x247c0b081ff02c5)) (q (w 0x10bc1fc84fb11fa 0x14cc2c481791422 0x1ec06e8035033a 0x543eb89d90fc6) (w 0x17c2ca867500aa 0x5243cd40358002 0x1bc3eb81a91a52 0x40a288870fa6))) (q (q (w 0x1c6038800080eb 0x189c02f803500e9 0x1f7400087d90062 0xc63ed8055005a) (w 0x220c0d483750c39 0x13b44ec816e806b 0x1f7a02fc03100aa 0x3c3e940758272)) (q (w 0x1f6c02a8051119a 0x15202fc05f0062 0xc4024805f00ea 0x443ad405f8002) (w 0x3a4a03ac7e50023 0x1d9a03dc001034e 0x37d402980839482 0x402a867702c2)))) (q (q (q (w 0x14c04580828113 0x22e144893e8107 0xcbc64a8377014d 0x8c0fd809e811b) (w 0x14b43de89f10f22 0x22c3b3808d0f36 0x224096808302d2 0x2f9448a83ad00f6)) (q (w 0x1f7c197817301c6 0x16540b781431d02 0x1d402a838f00a2 0x13b402487db00be) (w 0x1fda011c0010062 0x3e4668011001e 0x40b1810902cd 0x77402685be80eb))) (q (q (w 0x7d4618815a809b 0x23b42e18be519d6 0xd43388075009a 0x221c3e987e50352) (w 0x8c0078595028a 0x1f6c02a805100be 0x401884ed0092 0x3c2a58054801f)) (q (w 0x3e3ee803109da 0x261a011c5a50c6a 0x2c10e893d099e 0x8c1d48833119a) (w 0x16542aa87e50ce2 0x1242d2800f12c2 0x66c03840238002 0x8c00387e4806b))))) (q (q (q (q (w 0x2584007402380aa 0x1ffa011c0230b4a 0xcbc011800f0056 0xcbc4c981948057) (w 0x1f4c01587d5009b 0x4024805502de 0x3b3409680268057 0x1f6c0d4822f00ea)) (q (w 0x1f743f287d513b6 0x220c02a80510046 0x1540b780010056 0x9e3ec80010092) (w 0x93437c87cd0e0d 0x28541ea8603072a 0x15443ee8e610faa 0x1f5202fc02300aa))) (q (q (w 0x6a403a812d13ca 0x9c02f800f0fb6 0x1f8c000802b1106 0x4024805500a2) (w 0x5c3f2400f8fb2 0x5e02a8023001e 0x169a013c0230fb9 0x9c3eb896f097e)) (q (w 0x152c00b800f0aa2 0x1540b7800f00aa 0x124402400f8fb2 0x154022800e802f) (w 0x1f6c07987de804f 0x162423b83e88057 0x1bc438185470076 0x17e46f78d3f08b6)))) (q (q (q (w 0x1e6c299819d0056 0x13b401889f506f6 0x1f8c000800f0fb6 0x13b401687d3004e) (w 0xb408f8055001e 0xae02a800f09da 0x10bc4b082530fb5 0x20f4048879f02ea)) (q (w 0x402a87e31cc2 0xc6015800f0046 0x473080490b2d 0xc401580550046) (w 0x3c276802d0fa6 0xd4000402380aa 0x239c3cd402b801e 0x1bc01586850063))) (q (q (w 0xe3c3f280270fb6 0x3c00a80010046 0x4c43ed400f80aa 0x3c137817a8047) (w 0x9e0078ded0e86 0x19dc000896d01a1 0x2c0168055001e 0x7940b18b7b027a)) (q (w 0x154276800f0cee 0x4011819d02ee 0x10bc52487e28057 0x7940b38cf70ad2) (w 0x4fc5f4819d0cee 0xbc01c8027063a 0x1540078ded0016 0x38c00081050222)))))))) (q (q (q (q (q (q (w 0x13b401680230056 0x27643d6402780aa 0x9c72f402b93ea 0x1f4c02a80150fca) (w 0x8c06d8030804f 0x1f72017c001004e 0x1a1401787df00d6 0x4011812b0fc6)) (q (w 0x154276802d004e 0x1a1401787988063 0x4013838f00de 0x8c0188055002a) (w 0xbe02a84ed005a 0xe3c000806f0045 0x1d2c2e04023804e 0xc1c03586a105ee))) (q (q (w 0x156469b87dd0216 0x1f940118685001e 0x238a018c055002a 0xc40298161007e) (w 0x32143cd819b022a 0x1f9401180270002 0x1f6a018c055002a 0x9c000803100c2)) (q (w 0x1f94011806b0fbe 0xc63ee8055002a 0x34a43ed80db0f35 0x9c00087d70262) (w 0x1ac3ef8031006b 0x15400a87e50046 0xed40c640318fba 0x8c62e80348073)))) (q (q (q (w 0x9e00080270352 0xc42658bc10789 0x1743eb40358002 0x1f6c01387df006a) (w 0xc42d2800f0262 0x1f5402a80150fca 0xbc7378023005e 0x5bc011c055001e)) (q (w 0x13c3ef402780aa 0x1343f287dd156e 0x1f64350800f0056 0x1240b5832f0046) (w 0xcc3ed87d30286 0x3c33b800103ca 0x2312015c02700aa 0x26c3ec402f942e))) (q (q (w 0x194469740318046 0x1d4c3828607092e 0x2854653802500ca 0x50c007883f06fa) (w 0x401887870a8e 0x8c3ec802b004e 0x125c02b40258fbe 0x6fc12a87150ca2)) (q (w 0x9c0078d7b1072 0x1f740a187db0fb2 0x943f280230386 0x1f7c01580010092) (w 0x8c3ed87d90aa6 0x9c0d4802e804f 0x43ef80250fca 0x251c0a140258056))))) (q (q (q (q (w 0x1f643ed8553004a 0x234a013c0010046 0x70428e842f1a06 0x15409c87e5108e) (w 0x40d480230fb2 0x50c02486b70ece 0x40158025004e 0x96011896f001e)) (q (w 0x3c01285d70285 0x84a000c00100aa 0xcc2a5400f800e 0x602a80010046) (w 0x18e44608a4317d9 0x370c05b40238002 0x120472b8abd0032 0x2ff43cd81430b06))) (q (q (w 0x1f8c6238535089e 0x543f280258002 0x9c4b087f6804f 0x1f8c00d811b0046) (w 0x662011c001002a 0x18e446087b3193a 0x425d84cb0236 0x2e5401187da804f)) (q (w 0x20c2011c0010fc6 0x540128017126e 0x1f9c49b87f0802b 0x1f6c000801b002a) (w 0x9c5ca80490046 0x43f18c470a6a 0x3b2c3f140158142 0x41754015802a)))) (q (q (q (w 0x5600a87e1002f 0x23a410e800101ad 0x367406c88330cfa 0x8e00086750b2a) (w 0x16541de88f71749 0x28d400540258002 0x111461881c7115e 0x16545c485550cfa)) (q (w 0x417086390cea 0xfbc03e841c8057 0xbe00083bd021a 0x87200ac0150f01) (w 0x3340164031851e 0xd602880ff0067 0x9dc00c8dc31919 0x160457b86bb0f36))) (q (q (w 0x6600087df0912 0x367c24185090359 0xfd4507840b11d2 0x13fc08b8063079a) (w 0x2c0968a8702a2 0x4a41d683c30296 0x14ac6ac80e3021e 0x643ed8ccb1ab6)) (q (w 0x1f7c028802d0996 0x288c3ed40198002 0x3a0400c87d3029a 0xd43ea87df005a) (w 0x543f18051005e 0x1dc472403b82de 0x2fe41de810d01c6 0x78c3ea80011942)))))) (q (q (w 0x1f8a01fc03b0fc6 0x175c00c4035806a 0x5343ef40198fa6 0x5402280190fb6) (w 0x1f8c01d803f0bae 0x19fa00cc16f006a 0x21b201ac0010cf6 0x643f0403b8246)) (q (w 0x1e201fc2630033 0x1a02022c0010c72 0x13600080498cf6 0x2fcc34082d118fd) (w 0x4f8002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,9372026980363715403977),(2,140203840405625),(3,17114497145),(4,16174981321),(6,869295893689450548),(7,14228070497),(8,140203907670241),(9,3320792278522472734729),(10,14295203864),(11,2039961),(12,16644743292),(13,12953264180),(15,84121834545192),(16,968391031631585332),(17,1085494518219448360),(18,1135039062996590793),(19,968391031765803048),(20,1017930077441392789),(21,76171182113326744309604392),(22,8456708182),(23,118211795820584),(24,869296994543566888),(25,15033376854),(26,16712122408),(27,37782769222615993248432188),(28,9076811516791234404502),(29,118211795263540),(30,563003284634738729),(31,14430150780),(33,61662337802057675920965660),(34,139104395952168),(35,1135039063399112893),(36,16710533160),(38,2039848),(39,139104932864213),(44,38388006954225597040369689),(45,123708547711060),(51,1085498366040219688),(62,110510113611816),(64,79723788017704),(66,84121834528808),(67,8389607469),(73,79167588868118),(76,80274080735272),(78,623994323872359171437967605800),(80,1761400),(84,76473450416678704055296052),(85,5756068744874883883033),(86,139103322218702),(89,801735851965055028),(94,7379400274594278744089),(97,7416298266895443984529),(99,1148554809278431447),(101,109957001584665),(108,132506655056079),(117,9408852893623250985012),(119,1139543211976663092),(125,846779546632224820),(128,2109568691251464584298080327868434),(129,468430991934431257),(131,84122639949876),(135,117107988783156),(137,4295393304),(139,16577650790),(141,117108257234996),(142,66497856856305024539598900),(144,66498779175494311507755060),(146,14361501719),(160,309521886191296836279728439316),(170,72544072527512889412976680),(171,14362312789),(172,1085494518890553545),(173,15839035494),(174,8302003220902125445140),(181,1013427026496037017),(191,66498963579883003948712076),(194,314470018058256409860937941031),(195,79170676269081),(198,1013432526336352469),(203,828753601908244520),(207,8486331033006531444776),(215,572025879736934487),(226,9408924968811421180049),(236,96218475716648),(237,127005338427432),(238,127004801294376),(239,9076838540037728886919),(240,1013428127551193233),(241,14294777880),(246,2089080),(254,4169432591650964299855),(257,6789194543930004275240),(258,828759099600830504),(259,792724804889280552),(262,828759099466383400),(263,8892159402077714448424),(265,2080865),(274,563017027993190445),(286,1067454278367510568),(290,311997464038493762913328177177),(299,468430990793498671),(305,2040023),(317,69827377897575),(327,106114751782952),(335,33854018585813373099032620),(338,132504104607784),(342,4169428079254102941764),(346,12550823988),(347,12013690932),(363,846777896962129972),(365,828760198978109492),(366,846774597487591476),(367,846777896022474804),(368,106115287646248),(370,16711688244),(374,562996686692261913),(381,1116998273120534569),(388,1639371844329504829),(389,38388006747047917942849564),(390,1085453832127152168),(404,1139543212849635529),(421,842263300809064500),(422,139100906020916),(425,106115556941876),(429,1139534413736378525),(431,1139508573870653492),(439,118211795779732),(444,572025879065534511),(472,1013428127551529120),(496,21103725755664602350500046195415957548),(514,896324634721984520),(520,1062952877158998068),(521,69827176570927),(522,2576143351179295940261280410353708),(557,4685981958661636341798),(560,572019280922140745),(568,131406069620886),(569,139104395690148),(593,76472860120800716390563846),(605,968391028141760564),(639,122060220711062),(645,122060220457095),(652,76776087812551869449257115),(669,117110337478708),(677,117661972242528),(682,127007888285736),(709,1148541614333436064),(736,17047715948),(757,1013428127953821748),(768,5792966772361092284561),(781,122060220711091),(786,76775681939148450454683841),(796,11073388584),(799,4169450606597618802705),(822,2040039),(830,124257967702056),(846,1017930623573082164),(859,508963937396793361),(871,108313439240333),(880,224851335888900),(891,3350821),(905,222657145061452),(910,7859182271294428389428),(925,828752501658509364),(931,8892344071655152361618),(979,828760198239789108),(980,6936804518167793008680),(989,8486331026406911295528),(990,123709353599123),(992,4058752127208035393543),(997,56221839806623085169639464),(998,572013783632502857),(1054,131956831363177),(1055,69827377741886),(1056,76472675527316921807798417),(1057,76473450493252542641373236),(1065,130857387319462),(1067,140203706269907),(1074,1148541614467727510),(1076,8523849788),(1083,990909030103982132),(1088,8523224521153279221800),(1098,1013428127148482695),(1113,1139548159443738676),(1115,85772108210197),(1116,1139548159778988084),(1120,101715093651496),(1121,495228912380657396922425835560),(1126,132506654711848),(1128,123709756711113),(1130,8744770119065946103968),(1144,5756068777311282208793),(1149,16710533144),(1155,8523358256),(1160,95668719894569),(1164,139100905914420),(1170,69826572197929),(1172,8523849836),(1175,139103388934184),(1176,572009384579162156),(1188,10133643272),(1190,563012081533165641),(1191,1712225),(1192,15905824890),(1193,124255820816506),(1198,869298093920936096),(1203,1013430326977044532),(1205,40134926082068),(1206,69823350775825),(1209,68727664648261),(1210,4132561614353581309996),(1214,105011884277870),(1222,3800421132488487018521),(1223,106115557081140),(1224,103915527053364),(1227,1013427027301343385),(1236,8523358268),(1237,9076883578784056729766),(1252,1139511872674177076),(1256,1108007568553975958),(1261,794711),(1264,68723839205405),(1275,572024230469492830),(1289,1139534414541824160),(1294,40878588655868438485289975538365308936),(1308,959382182505422900),(1309,572025879736934494),(1310,1022420481855488052),(1313,1022418281489924148),(1318,127008023036070),(1320,4058752127208035786790),(1329,1139540462862303355),(1337,508960090314432585),(1340,69827377872958),(1341,138548934615101),(1352,17046183999),(1357,8117526743274465820724),(1371,62126769537065),(1397,8389140539),(1415,68725181653069),(1417,12684615805),(1426,139104395690171),(1436,117111142899764),(1441,2089209),(1465,572019281996005438),(1470,1080933736470208537),(1472,132506319167540),(1473,1013430327111753876),(1476,15839584420),(1486,4169432575156343218193),(1490,959381083329691700),(1493,7859141735599247138868),(1510,139103321833629),(1511,1139548159443837116),(1515,139102986543292),(1516,124258303909940),(1519,35738288988177),(1522,123709353992340),(1523,1108007568553951367),(1526,139104396001444),(1530,40133852315665),(1541,1013427027636887700),(1543,139104396042404),(1544,572025879736934462),(1548,38386531012022871490109465),(1561,1108007568822427783),(1571,990910129816936500),(1582,1085491219684565152),(1589,15053106175678301700140),(1595,68727664943181),(1598,123709689569481),(1607,69824827367446),(1608,47833655091225),(1614,1112490274037334068),(1615,950360687451996212),(1630,14026547294),(1636,1085491220153835665),(1643,9335137995815655211208),(1647,6644473876),(1651,563017029335531597),(1659,122060220211335),(1665,123709689569425),(1667,1819479540909793286),(1671,69824827531286),(1679,1139543211977023664),(1685,1112492474402897972),(1688,623994324093756122520821670036),(1693,4685900883421171097625),(1695,4685981958661636407358),(1696,1108016365720846471),(1707,1148555359436816562),(1721,69827377856572),(1736,3837283095438514528281),(1742,132506654711860),(1758,1139543211977023681),(1760,8389353532),(1763,123709890871453),(1767,88255421988844984502124548),(1769,131404123218092),(1770,4686036001855554265096),(1783,572019281996005441),(1787,959370085729984564),(1794,2039934),(1806,139101174472756),(1808,562985690300915729),(1813,544997682218082321),(1833,105561639804953),(1840,126457259958377),(1856,131954818097257),(1870,1842040971433844782),(1881,1139534415212953804),(1882,117108525670452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598599 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2c92026c04d0031 0x2e92028c001069a 0x43ea83bd197a 0x324402787db0aa2) (w 0xfc3ec8015009a 0x6470287e30032 0x2c2888c32802b 0x12ec64e873b085e)) (q (w 0x46c4608027188e 0x401080010c72 0x8340d588c28033 0x317429d8205033e) (w 0xbc31c8023054a 0x8600082e10032 0x41868b8106d5 0x80c02581648047))) (q (q (w 0xf24119800b003e 0x1cec51c82b506d6 0xb7c64f82db02d6 0x54350811b1182) (w 0x1672013c0010c72 0x31f45d2402f947a 0xfe00083bd11a2 0x1a845c480470b3d)) (q (w 0x11e0008639002a 0x34ac101828f131d 0x45f38cf70a16 0xadc08782da8097) (w 0x4170871c809b 0x13fc202836e809f 0x2fd40a8812d01c6 0x401d405580d2)))) (q (q (q (w 0x2e240238d308077 0x18e400a86a10b2a 0x1da202bc0011d6a 0x81c3e5809905c2) (w 0x2e7410c823703ba 0x37dc1d685f50d3a 0x2e24023867d088a 0x18e400a86a10b2a)) (q (w 0x13202ec0010c4e 0xe44e8404d8002 0x10d44b98d908073 0x1a14494808712ea) (w 0x176c494405f8bae 0x18e00080ea80c3 0x4a00cc0190f01 0xf5420782ad006e))) (q (q (w 0x1f7424481fd14e6 0x8c02387df1d02 0x290c3ed82b5063a 0x23040138bab05be) (w 0x1a8426b811b0036 0x42008639002a 0x643ec81e30f02 0x6653d88688027)) (q (w 0x43508113005a 0x1f6400a80330bd6 0xf43ed401b8002 0x540f180130226) (w 0x77c3ee40238002 0x1b3c206812107aa 0x46c0b0860100a6 0x43318659075a))))) (q (q (q (q (w 0x2946818588804f 0x4b4278817f0a8e 0x199c25e80b3004e 0x1ef41e488771536) (w 0x10bc0ce89970a5a 0x44b3811b17ca 0xf546ab87dc804f 0xeb43f28683081a)) (q (w 0xadc59c88690d4e 0x1cc03f800b099e 0xde000801500a6 0x1f9455b81c50fbd) (w 0x4b47108767191e 0x1d9c0d3803702c2 0x9c3cd8a7b1c42 0x44c08d85d70046))) (q (q (w 0x54350878103c6 0x4e000801b0026 0x6e0008eb51815 0x8e3ed89db0065) (w 0x1f7c01080190fa5 0x543ec85eb0d42 0x26a2010c001005a 0x1a843e9802794f6)) (q (w 0x27dc2a3804a8067 0xac02687dd0016 0x84313803305c2 0x132c34286390d42) (w 0x8c3ec803b0bd6 0x86000802d002a 0x183c18e885305b9 0x176410e8d7303b6)))) (q (q (q (w 0x543ee815b119a 0x431c8eb50696 0x18e40278e528057 0x9143ee40338002) (w 0x6c3ea87df0022 0x1f9431c804f0fa6 0x18fc3b340378002 0x56c02b85d90342)) (q (w 0xdc31381030fba 0x13c3ea87d30066 0x431c852d0036 0x6635080188067) (w 0x81429d80410015 0xb84152804d041a 0x18e400a80190fa6 0x341c52840378002))) (q (q (w 0x17e438982570f82 0x1f743e683d51822 0x1184030801900ba 0xde00a80370fbe) (w 0x40c0ad85d90d55 0x61a01dc6a114f6 0xec3e982e100c6 0x18e401980370fca)) (q (w 0x401f87d5002a 0xb8415288808067 0x29ec6fb87d30016 0x1f946b9802b063a) (w 0x56c2aa80110bb2 0xcc2e58e811cc2 0x18e4010803f0faa 0x8c00980150d42)))))) (q (q (q (q (q (w 0x2e0c0c640118002 0x25ac3b380e300aa 0x643e98c5d0356 0x1f642f5802d002a) (w 0x135c02d87d50bae 0x252401c40198002 0x643ef827b022e 0x1f6402d87d500da)) (q (w 0x4c00a84d7005a 0x4200cc0110046 0x1f5400c80131922 0x1f7200dc0230036) (w 0x1f54004802516fa 0x2782010c0150d42 0x6ac0494025850a 0x943e9858b026a))) (q (q (w 0x243ef80210fca 0x1e6c64880150faa 0x4c00880230036 0x44a008c7e10032) (w 0x98c00840138002 0x402480108033 0x6600c87d88037 0x8600088fb0021)) (q (w 0x6c00c80090195 0x253c5d240098042 0x8e00087d5077a 0x1b41ea8489081d) (w 0x6c00c80230b92 0x84008866d0fba 0x2632011c0090fbe 0x3ad429684eb075a)))) (q (q (q (w 0xfc3ea80250f36 0x243ef80230fb6 0x5400d87dd0042 0x400c80110cda) (w 0x2417287d28013 0x1eea004c0010022 0x872008c00b010a 0x27240ec891901f6)) (q (w 0x400f820d032e 0x65c0ed8918802b 0x2c00880850f52 0x56000873b002a) (w 0x28f400f820f1231 0x1cec6078bed0022 0xba00cc0010c72 0x18e41068233047a))) (q (q (w 0x24007401b8002 0x83400d8030801f 0x3416b807d056a 0x4170863906a6) (w 0x44a88410801b 0x451e89528037 0x1a8c18486a6803f 0x3e00787e08043)) (q (w 0x84a00fc31d003d 0x62007c00f1686 0xb5a00cc0011182 0x416e40238002) (w 0xae00082de804b 0xada017c001020d 0x415a40318002 0xde0008e1c8067))))) (q (q (q (q (w 0x272201cc0011321 0x448c403b8002 0xfe0008a3c807b 0x22e2023c0011485) (w 0x445940498002 0x13600080ee8097 0x2f62027c0011b9d 0x41af40538002)) (q (w 0x15e000830a80ab 0x2a202dc0011b39 0x433e405d8002 0x18e000863880c3) (w 0xb82032c0011181 0x408040698002 0x1be000873a80d7 0x210a038c0010619))) (q (q (w 0x43d340738002 0x1de000809c80eb 0x47203cc00102a9 0x225400840018002) (w 0x46031806500de 0xc401780550439 0xca43a3805104be 0x370420a40559a3e)) (q (w 0x1ee6358e9d1ae6 0x183c35f803d14c5 0x178c0398cd70bee 0xccc14f403d8012) (w 0x21a441f8a790646 0x1cc123891080e7 0x29e42fb85bb1a82 0x2c06f851880e7)))) (q (q (q (w 0xe401980010316 0x29344d583f9043a 0x633a805b0b2a 0x16ec6a0895d1221) (w 0x18c03280148073 0x10bc3418bce802b 0x2b42a385690d82 0x24032807680b7)) (q (w 0x7e00f86a680ef 0x17203ec0870281 0x11423980ad093a 0x2c4c00d404580c6) (w 0xec6e9401b8d0a 0xee02883291a3e 0x19c0cf82650409 0xd2028c069054a))) (q (q (w 0x1c401340358cde 0x663c087df0032 0xbc061896d0ecd 0x643c08747027a) (w 0xbe00787db0fbe 0x3c3ed80550fbd 0xbe3c0802f004e 0x2c3c0a084c300d5)) (q (w 0x180c03d8ce712e6 0x1a1453c883f044a 0x1343f183791522 0x1f542eb86b902ee) (w 0x1f8400487d7005e 0x3c3ed87df04c6 0x16c66440558032 0x1d9c18e81a703c2))))))) (q (q (q (q (q (q (w 0x1e041bd8bdf072e 0x6400787db0fbe 0x1f8a013c055004e 0x16541bd8073007a) (w 0xbc01387dd022e 0x1f8a00cc7df0032 0x1f5c03180450036 0x3c3ed87df0012)) (q (w 0x13401d80bc8037 0x1f6c3ef80090fae 0x3062013c145001e 0x1a141bd822515d6) (w 0xee212805e805f 0xbec013802f0fc5 0xe3c00c81450036 0x6600487d704c6))) (q (q (w 0x7425584b10129 0x254c2ca804700a2 0x83410286850082 0x11403482a50fc6) (w 0x4c0a287d300c6 0x3c3ed87df0032 0x1346de80bc8037 0x51400487d70fc6)) (q (w 0x1f6c3ef87d30026 0x2354312401d801e 0x23c2013c4ab0762 0x56401381a30356) (w 0x243eb81450fa6 0x1ae400c801b0026 0x9e00787db0fbe 0x1bdc37081d3009d)))) (q (q (q (w 0x863a78020805f 0xbe07b80e9005d 0x73c06c8dc70001 0x3dc017804f0fba) (w 0x1f4c0d1815101c6 0xec01086f70d42 0x1f542eb806d1baa 0x1ae400e8685004e)) (q (w 0x1f8400c80130036 0x3c3ed87df04c6 0x1f2000c0090fae 0x175c6ea8001116e) (w 0x1a1401387d500da 0x4c0a2801b003a 0x1f5c13187e10032 0x49468740018012))) (q (q (w 0x152c3f080170f02 0x243eb80010fb2 0x1c0f64001801e 0x600480010fca) (w 0x240068053024d 0x4fc03a800a801b 0x16bc1e684ff0c36 0x2dcc35f85470c8e)) (q (w 0x18ac351400b8bf2 0xc00840178d0a 0x662ea86b68023 0x1c00086270021) (w 0x3c3ed80350fc2 0x5403b40118012 0x2a00ac0010c4e 0x3a0400a87dd1522))))) (q (q (q (q (w 0x1f84003802d0022 0x18c01a806500de 0x13b400480010c4e 0x1f92005c7810026) (w 0x2c0008013124a 0x19cc33c87e08017 0x189c004800b000a 0x9dc1f040058002)) (q (w 0x241c1bd85670502 0x7a005c5f91bde 0xc400640118d0a 0xdc0158023007e) (w 0x18c03480110fc6 0x3400587d2801b 0x100400187dd107a 0x1c0a280010c4e))) (q (q (w 0xd43f084ed005a 0x24002800f0fb6 0x34fc0c2845a8017 0x24bc2e0400d8bf2) (w 0x20410381db043a 0x111401283cb0066 0x1842ce80290bb2 0x1d9c00687dd0b2a)) (q (w 0xa241408277063a 0x241c1bd89a904da 0x43138e8100c6 0x15a006c009000e) (w 0x1f8c3428c110826 0x3c3ed817706b6 0x24c2008c0010fa6 0x28ec63b82ed067a)))) (q (q (q (w 0x16ba009c6851822 0x12c2518cdf07b2 0x1f8c01b80230cc2 0x443cd88b70026) (w 0x1a403c87dd0bf2 0x3c3ed800d0fa6 0x189c7408063028a 0x1f5400487d70002)) (q (w 0xd43f0802d0016 0x2005c00509da 0x282006c00b124a 0x34008c4ed005a) (w 0x28ec63b8d3a801b 0x284c02140138d0a 0x1f8c20081770346 0x2b45eb40158fb6))) (q (q (w 0x5445b815d1d66 0x51427687e3006e 0x1f4c00487d7000a 0x4c00787db001a) (w 0x4435c80030fba 0x243eb80010c4e 0x3c3ed800b000a 0x2104341897c8007)) (q (w 0xdc0d585330092 0x24943b387d30156 0x51400980190fc6 0x1f5400787db0016) (w 0x1400487d70006 0x215a006c0010bf2 0x4b46e3886508e2 0x5140a8814f116e)))))) (q (q (q (w 0xb43f080c70ade 0x1f6c276800d0fca 0x1b400487d7001e 0x1400580030faa) (w 0x460a280aa801b 0x2f3442082690071 0x6ac2ca80370a66 0x13b401689250fa6)) (q (w 0x1f6c08b8e2b0ece 0x1f840088001001e 0x1f5400687dd0cda 0x1f5c002800b0006) (w 0x18a42e040118012 0x45c2fb8017143a 0x443f180070b2a 0xc3ea85d500da))) (q (q (w 0x1f84276802d0002 0x2c00687dd0cda 0x253402c80050012 0x1f5400080110fc6) (w 0x14276802d0006 0x19b43f080090fae 0xe005800d0fba 0x55c00081af1c09)) (w 0x19b43ee87d70fb2 0x24001854b0fc2 0x1e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h27 h28 h44 h46 h58 h59 h64 h91 h108 h114 h116 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2598599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4110,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1032,Z1818,Z2815⟩,⟨Z179,Z1197,Z2022,(R (R (R (R Z3104 u108 108) u116 116) u122 122) u128 128)⟩,⟨Z480,(R u21 Z1452 21),(R Z2219 u108 108),Z3517⟩,⟨Z700,(R Z1575 u27 27),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R (R Z3924 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4134,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1077 21),(R (R Z1870 u108 108) u116 116),(R Z2855 u117 117)⟩,⟨Z291,Z1223,Z2048,Z3158⟩,⟨Z504,Z1503,Z2359,Z3632⟩,⟨Z818,Z1653,(R (R u114 Z2592 114) u122 122),Z3950⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1111 85),(R u101 Z1935 101),(R Z2909 u128 128)⟩,⟨Z400,Z1296,(R u57 Z2070 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z559 u79 79) u91 91),Z1524,Z2379,Z3703⟩,⟨Z923,(R u114 Z1754 114),(R Z2645 u116 116),Z4033⟩⟩,⟨⟨Z155,(R u85 Z1166 85),(R Z1983 u167 167),(R u121 Z2941 121)⟩,⟨Z455,Z1431,Z2152,Z3327⟩,⟨(R Z613 u108 108),Z1545,Z2399,Z3895⟩,⟨(R (R Z983 u81 81) u91 91),(R Z1787 u33 33),(R (R Z2778 u50 50) u53 53),(R (R Z4062 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1039 u116 116),Z1831,(R Z2830 u53 53)⟩,⟨Z183,Z1202,Z2028,(R u57 Z3112 57)⟩,⟨Z489,(R u21 Z1467 21),Z2276,Z3524⟩,⟨Z719,(R (R Z1602 u79 79) u91 91),(R Z2483 u108 108),Z3930⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4150,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1082 21),(R u101 Z1889 101),Z2862⟩,⟨(R Z298 u69 69),Z1228,Z2052,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z509,Z1510,Z2366,Z3644⟩,⟨Z822,(R Z1657 u128 128),Z2606,Z3957⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1130 21),(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨Z404,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2086 u33 33),(R Z3259 u128 128)⟩,⟨(R (R (R Z587 u16 16) u44 44) u140 140),Z1530,Z2383,Z3774⟩,⟨(R u114 Z927 114),(R u114 Z1758 114),Z2654,Z4041⟩⟩,⟨⟨Z159,(R u85 Z1170 85),(R u101 Z1988 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z463,Z1435,(R Z2168 u122 122),Z3412⟩,⟨(R Z617 u108 108),Z1549,Z2409,Z3903⟩,⟨Z992,Z1797,Z2793,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4122,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1046 21),(R (R Z1844 u44 44) u164 164),Z2840⟩,⟨Z187,Z1214,Z2033,(R Z3129 u53 53)⟩,⟨Z496,(R u85 Z1482 85),(R u101 Z2304 101),Z3547⟩,⟨(R u15 Z736 15),Z1608,(R (R Z2487 u108 108) u128 128),Z3937⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4164,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1103 85),Z1905,(R (R Z2884 u64 64) u184 184)⟩,⟨Z333,(R u57 Z1245 57),Z2057,(R (R Z3206 u122 122) u128 128)⟩,⟨Z516,Z1514,Z2370,Z3661⟩,⟨(R Z827 u79 79),Z1727,(R (R Z2616 u59 59) u179 179),Z4017⟩⟩,⟨⟨Z139,(R u21 Z1140 21),(R u37 Z1959 37),(R u57 Z2928 57)⟩,⟨(R u65 Z434 65),Z1326,(R u121 Z2102 121),Z3263⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1537,Z2388,Z3820⟩,⟨Z943,Z1771,Z2664,Z4049⟩⟩,⟨⟨Z164,Z1188,(R u101 Z1998 101),(R u121 Z3036 121)⟩,⟨Z471,Z1439,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3489⟩,⟨(R (R Z665 u69 69) u79 79),Z1553,Z2416,Z3909⟩,⟨(R (R Z1014 u28 28) u148 148),Z1801,(R u114 Z2797 114),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4129,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R Z1866 u108 108),Z2850⟩,⟨Z284,Z1219,Z2043,(R u121 Z3143 121)⟩,⟨Z500,(R u85 Z1493 85),(R u101 Z2322 101),Z3602⟩,⟨Z814,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u114 Z2586 114),Z3944⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1107 85),(R u37 Z1912 37),Z2901⟩,⟨(R (R Z375 u16 16) u136 136),(R u121 Z1280 121),Z2062,Z3211⟩,⟨(R u15 Z525 15),Z1518,Z2374,Z3670⟩,⟨(R (R Z906 u17 17) u50 50),(R u114 Z1750 114),(R Z2641 u116 116),Z4024⟩⟩,⟨⟨Z149,(R u85 Z1156 85),(R u37 Z1970 37),(R u121 Z2937 121)⟩,⟨(R u65 Z446 65),(R Z1337 u122 122),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3321⟩,⟨Z599,Z1541,(R u15 Z2392 15),Z3854⟩,⟨Z968,Z1775,Z2753,(R (R Z4055 u27 27) u91 91)⟩⟩,⟨⟨Z175,Z1193,Z2016,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u128 128)⟩,⟨Z475,(R Z1444 u91 91),Z2213,Z3500⟩,⟨Z677,Z1562,(R Z2434 u79 79),Z3917⟩,⟨Z1021,Z1811,Z2811,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4112,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1036,Z1822,Z2823⟩,⟨Z180,Z1199,Z2023,Z3105⟩,⟨Z484,(R u21 Z1455 21),(R Z2220 u108 108),Z3519⟩,⟨Z709,Z1583,(R (R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64) u176 176),Z3925⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4137,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1078 21),(R u37 Z1873 37),(R Z2856 u117 117)⟩,⟨Z293,Z1225,Z2049,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z505,Z1504,Z2361,Z3635⟩,⟨Z819,(R Z1654 u128 128),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3951⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1112 85),(R u101 Z1936 101),(R (R Z2910 u116 116) u128 128)⟩,⟨Z401,Z1305,(R u57 Z2074 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z564 u79 79) u91 91),Z1525,Z2380,Z3756⟩,⟨(R u114 Z924 114),(R u114 Z1755 114),Z2646,(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨Z156,(R u85 Z1167 85),(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨Z459,Z1432,(R (R Z2164 u108 108) u122 122),Z3328⟩,⟨(R Z614 u108 108),Z1546,(R u15 Z2400 15),Z3896⟩,⟨(R (R Z988 u81 81) u91 91),(R Z1788 u33 33),(R u114 Z2790 114),(R (R Z4063 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4117,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1040 u116 116),(R (R Z1839 u44 44) u164 164),Z2837⟩,⟨Z184,Z1205,Z2029,(R u57 Z3117 57)⟩,⟨Z491,(R Z1470 u157 157),(R u37 Z2287 37),Z3525⟩,⟨Z720,(R (R Z1604 u79 79) u91 91),(R (R Z2484 u108 108) u128 128),Z3931⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4152,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1083 21),(R u101 Z1891 101),Z2863⟩,⟨(R u15 Z308 15),Z1230,Z2054,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z510,Z1511,Z2367,Z3645⟩,⟨Z823,(R Z1658 u128 128),Z2610,Z3958⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1131 21),(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨Z405,(R (R Z1313 u58 58) u154 154),(R u121 Z2093 121),(R Z3260 u128 128)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1532,Z2385,Z3810⟩,⟨(R u114 Z929 114),(R Z1760 u97 97),Z2655,Z4043⟩⟩,⟨⟨Z160,(R u85 Z1171 85),(R u101 Z1995 101),(R u121 Z3026 121)⟩,⟨Z466,Z1436,(R (R Z2169 u108 108) u122 122),Z3417⟩,⟨(R u15 Z621 15),Z1550,Z2411,Z3906⟩,⟨Z1001,Z1798,Z2794,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4123,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1050 21),Z1845,Z2841⟩,⟨Z188,Z1215,Z2034,(R u121 Z3132 121)⟩,⟨Z497,(R u85 Z1487 85),(R u101 Z2310 101),Z3560⟩,⟨(R u15 Z741 15),(R (R (R Z1627 u16 16) u28 28) u160 160),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3938⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4165,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1104 85),(R u37 Z1906 37),(R (R Z2885 u64 64) u184 184)⟩,⟨Z336,(R (R Z1256 u17 17) u27 27),Z2059,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u15 Z517 15),Z1515,Z2371,Z3663⟩,⟨Z883,(R (R Z1735 u33 33) u50 50),(R (R Z2618 u59 59) u179 179),(R (R Z4018 u27 27) u91 91)⟩⟩,⟨⟨Z141,(R u21 Z1141 21),(R u37 Z1960 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z437 65),Z1328,(R u121 Z2106 121),Z3317⟩,⟨Z592,Z1538,(R u15 Z2389 15),Z3821⟩,⟨Z946,Z1772,Z2665,(R (R Z4050 u27 27) u91 91)⟩⟩,⟨⟨Z172,Z1189,(R u101 Z2000 101),(R u121 Z3037 121)⟩,⟨Z472,Z1440,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3491⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1556 15),Z2420,Z3911⟩,⟨(R (R Z1015 u28 28) u148 148),Z1808,(R u114 Z2798 114),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4130,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),(R Z1867 u116 116),Z2851⟩,⟨Z285,Z1220,Z2044,(R u121 Z3144 121)⟩,⟨Z501,Z1496,Z2325,Z3609⟩,⟨Z815,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R (R u114 Z2588 114) u116 116) u122 122),(R (R Z3945 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1108 85),(R u101 Z1932 101),(R (R Z2906 u116 116) u128 128)⟩,⟨(R (R Z377 u16 16) u136 136),(R (R Z1282 u81 81) u91 91),Z2063,Z3231⟩,⟨(R u15 Z530 15),Z1519,Z2375,Z3689⟩,⟨(R (R Z908 u17 17) u50 50),Z1751,(R Z2642 u116 116),Z4025⟩⟩,⟨⟨Z150,(R u85 Z1157 85),(R u37 Z1971 37),(R u121 Z2938 121)⟩,⟨(R u65 Z447 65),(R Z1338 u122 122),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3322⟩,⟨Z603,Z1542,Z2394,Z3866⟩,⟨Z969,Z1782,Z2767,(R (R Z4056 u27 27) u91 91)⟩⟩,⟨⟨Z176,Z1194,Z2017,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨Z477,(R Z1445 u91 91),Z2214,Z3501⟩,⟨(R (R (R Z694 u16 16) u46 46) u142 142),(R u15 Z1563 15),Z2435,Z3918⟩,⟨Z1026,(R Z1813 u97 97),Z2812,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4113,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1037 u116 116),Z1824,Z2824⟩,⟨Z181,Z1200,Z2025,(R u57 Z3106 57)⟩,⟨Z486,(R u21 Z1456 21),(R Z2221 u108 108),Z3521⟩,⟨Z713,Z1588,Z2465,Z3928⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4139,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),(R u37 Z1875 37),(R Z2858 u117 117)⟩,⟨(R Z296 u69 69),Z1226,Z2050,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z506,Z1506,Z2362,Z3639⟩,⟨Z820,(R Z1655 u128 128),Z2594,Z3952⟩⟩,⟨⟨(R u65 Z125 65),Z1128,(R u101 Z1937 101),(R (R Z2911 u116 116) u128 128)⟩,⟨Z402,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2076 57),Z3257⟩,⟨Z565,Z1527,Z2381,Z3765⟩,⟨(R u114 Z925 114),Z1756,Z2652,Z4035⟩⟩,⟨⟨Z157,(R u85 Z1168 85),(R u101 Z1986 101),(R u121 Z2943 121)⟩,⟨Z460,Z1433,(R (R Z2166 u108 108) u122 122),Z3351⟩,⟨(R Z615 u108 108),Z1547,(R u15 Z2401 15),Z3900⟩,⟨Z989,(R Z1791 u33 33),(R u114 Z2791 114),(R (R Z4064 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4120,Z35,Z35⟩,(R Z1041 u116 116),(R (R Z1842 u44 44) u164 164),Z2838⟩,⟨Z185,Z1206,Z2030,(R u57 Z3118 57)⟩,⟨Z492,(R u85 Z1475 85),(R u37 Z2296 37),Z3545⟩,⟨Z723,(R (R Z1605 u79 79) u91 91),(R Z2485 u128 128),Z3933⟩⟩,⟨⟨⟨Z87,Z4153,Z87,Z87⟩,(R u21 Z1085 21),(R u101 Z1895 101),(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z323 u5 5),Z1231,Z2055,Z3204⟩,⟨Z512,Z1512,Z2368,Z3649⟩,⟨(R Z824 u79 79),Z1712,Z2613,Z3959⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1132 21),Z1957,(R u57 Z2926 57)⟩,⟨Z406,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2096 121),(R Z3261 u128 128)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1533,(R u15 Z2386 15),Z3816⟩,⟨(R Z930 u81 81),Z1765,Z2656,Z4046⟩⟩,⟨⟨Z161,Z1182,(R u101 Z1996 101),(R u121 Z3027 121)⟩,⟨Z469,Z1437,Z2170,Z3445⟩,⟨(R Z643 u5 5),Z1551,Z2413,Z3907⟩,⟨(R (R Z1011 u28 28) u148 148),Z1799,Z2795,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4124,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1851,Z2842⟩,⟨Z189,Z1216,Z2035,(R u121 Z3137 121)⟩,⟨Z498,(R u85 Z1488 85),(R u101 Z2311 101),Z3598⟩,⟨(R u15 Z743 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 (R u114 Z2516 114) 121),Z3939⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4166,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1105 85),(R u37 Z1908 37),Z2888⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 Z1268 121),Z2060,(R Z3209 u122 122)⟩,⟨(R u15 Z519 15),Z1516,Z2372,Z3665⟩,⟨Z894,(R (R Z1737 u33 33) u50 50),(R (R Z2619 u59 59) u179 179),Z4019⟩⟩,⟨⟨Z146,(R u21 Z1142 21),(R u37 Z1961 37),(R u121 Z2935 121)⟩,⟨(R u65 Z440 65),Z1331,(R u121 Z2109 121),Z3318⟩,⟨Z594,Z1539,Z2390,Z3823⟩,⟨(R (R Z957 u17 17) u27 27),Z1773,Z2666,(R (R Z4053 u27 27) u91 91)⟩⟩,⟨⟨Z173,Z1190,Z2009,(R u121 Z3039 121)⟩,⟨Z473,(R Z1441 u91 91),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3495⟩,⟨(R (R Z670 u69 69) u79 79),Z1557,Z2425,Z3914⟩,⟨Z1018,Z1809,(R Z2803 u117 117),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4131,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z1868 u108 108) u116 116),Z2852⟩,⟨Z287,Z1221,Z2045,(R u121 Z3150 121)⟩,⟨Z502,Z1500,Z2356,Z3610⟩,⟨Z816,Z1633,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3946⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1109 85),(R u101 Z1933 101),(R (R Z2907 u116 116) u128 128)⟩,⟨(R (R Z379 u16 16) u136 136),Z1288,Z2064,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z542,Z1520,Z2377,Z3691⟩,⟨Z920,(R u114 Z1752 114),(R Z2643 u116 116),Z4027⟩⟩,⟨⟨Z151,(R u85 Z1158 85),(R u37 Z1972 37),(R u121 Z2939 121)⟩,⟨(R u65 Z449 65),(R Z1339 u122 122),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3323⟩,⟨Z605,Z1543,(R u15 Z2395 15),Z3868⟩,⟨Z972,Z1784,Z2768,(R (R Z4058 u27 27) u91 91)⟩⟩,⟨⟨Z177,Z1195,Z2019,(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨Z478,Z1447,(R Z2217 u108 108),Z3505⟩,⟨(R (R (R Z695 u16 16) u46 46) u142 142),(R u15 Z1569 15),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3922⟩,⟨Z1027,(R Z1814 u97 97),Z2813,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1038 u116 116),Z1825,(R Z2829 u53 53)⟩,⟨Z182,Z1201,Z2026,(R u57 Z3111 57)⟩,⟨Z488,(R u21 Z1462 21),Z2222,Z3522⟩,⟨Z718,(R (R Z1600 u79 79) u91 91),(R (R Z2482 u108 108) u128 128),Z3929⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4140,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2859⟩,⟨(R Z297 u69 69),Z1227,Z2051,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z507,Z1507,Z2365,Z3641⟩,⟨Z821,(R Z1656 u128 128),Z2600,Z3954⟩⟩,⟨⟨(R u65 Z126 65),Z1129,(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨Z403,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2080 57),(R Z3258 u128 128)⟩,⟨Z567,Z1529,Z2382,Z3769⟩,⟨Z926,(R u114 Z1757 114),Z2653,Z4038⟩⟩,⟨⟨Z158,(R u85 Z1169 85),(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨Z462,Z1434,(R (R Z2167 u108 108) u122 122),Z3385⟩,⟨(R Z616 u108 108),Z1548,(R u15 Z2402 15),(R (R Z3902 u27 27) u91 91)⟩,⟨Z990,Z1796,(R u114 Z2792 114),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4121,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),(R (R Z1843 u44 44) u164 164),Z2839⟩,⟨Z186,Z1213,Z2031,(R u57 Z3124 57)⟩,⟨Z495,(R u85 Z1481 85),(R (R Z2299 u46 46) u173 173),Z3546⟩,⟨(R u15 Z735 15),Z1606,(R (R Z2486 u108 108) u128 128),Z3936⟩⟩,⟨⟨⟨Z88,Z4163,Z88,Z88⟩,(R Z1102 u150 150),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2881 u64 64) u184 184)⟩,⟨Z332,(R u57 Z1242 57),Z2056,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u15 Z513 15),Z1513,Z2369,Z3651⟩,⟨(R Z825 u79 79),Z1723,(R (R Z2615 u59 59) u179 179),Z3960⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1133 21),Z1958,(R u57 Z2927 57)⟩,⟨(R u1 Z408 1),Z1325,(R u121 Z2100 121),(R Z3262 u128 128)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1536,Z2387,Z3817⟩,⟨Z936,Z1770,Z2657,Z4048⟩⟩,⟨⟨Z163,Z1187,(R u101 Z1997 101),(R u121 Z3028 121)⟩,⟨Z470,Z1438,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3488⟩,⟨Z651,Z1552,Z2414,Z3908⟩,⟨(R (R Z1013 u28 28) u148 148),Z1800,(R u114 Z2796 114),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4126,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),(R (R Z1865 u108 108) u116 116),Z2849⟩,⟨Z190,Z1217,Z2042,(R u121 Z3138 121)⟩,⟨Z499,(R u85 Z1490 85),(R u101 Z2316 101),Z3601⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u114 Z2574 114),Z3943⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),(R u37 Z1911 37),Z2889⟩,⟨Z359,(R u121 Z1271 121),Z2061,(R (R Z3210 u122 122) u128 128)⟩,⟨Z521,Z1517,Z2373,Z3668⟩,⟨Z897,Z1749,Z2639,Z4022⟩⟩,⟨⟨Z147,(R u21 Z1144 21),(R u37 Z1969 37),(R u121 Z2936 121)⟩,⟨(R u65 Z443 65),(R Z1336 u122 122),Z2117,Z3319⟩,⟨Z597,Z1540,(R u15 Z2391 15),Z3825⟩,⟨(R (R Z962 u17 17) u27 27),Z1774,Z2667,(R (R Z4054 u27 27) u91 91)⟩⟩,⟨⟨Z174,Z1191,Z2011,Z3052⟩,⟨Z474,(R Z1442 u91 91),Z2207,Z3496⟩,⟨Z671,(R u15 Z1561 15),(R Z2430 u79 79),Z3916⟩,⟨Z1020,Z1810,Z2806,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4132,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,(R (R Z1869 u108 108) u116 116),(R Z2853 u117 117)⟩,⟨Z288,Z1222,Z2046,(R Z3155 u117 117)⟩,⟨Z503,Z1501,Z2358,Z3613⟩,⟨Z817,Z1643,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3949⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1110 85),(R u101 Z1934 101),(R Z2908 u116 116)⟩,⟨Z399,Z1294,(R u57 Z2067 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z547,Z1521,Z2378,Z3694⟩,⟨(R u114 Z922 114),Z1753,(R Z2644 u116 116),Z4030⟩⟩,⟨⟨Z152,(R u85 Z1159 85),(R u37 Z1974 37),(R u121 Z2940 121)⟩,⟨(R u65 Z450 65),(R Z1340 u122 122),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3325⟩,⟨Z612,Z1544,(R u15 Z2398 15),Z3872⟩,⟨Z981,Z1785,(R (R Z2776 u50 50) u53 53),(R (R Z4061 u27 27) u91 91)⟩⟩,⟨⟨Z178,Z1196,Z2020,(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨Z479,(R u21 Z1449 21),(R Z2218 u108 108),Z3506⟩,⟨Z698,(R u15 Z1573 15),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64) u176 176),Z3923⟩,⟨Z1029,(R Z1817 u97 97),Z2814,Z4107⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
