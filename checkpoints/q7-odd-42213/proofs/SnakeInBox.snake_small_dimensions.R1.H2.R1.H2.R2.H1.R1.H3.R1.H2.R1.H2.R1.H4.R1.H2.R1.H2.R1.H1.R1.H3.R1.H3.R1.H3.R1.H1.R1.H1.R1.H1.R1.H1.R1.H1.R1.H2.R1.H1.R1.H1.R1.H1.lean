import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2711946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126459138850916) (lf 57349) (lf 57349)) (lf 11879702695) (lf 101553901350691461298487312) (lf 2056403)) (node (lf 44533509398537) (lf 34088551858214) (lf 136904298930389) (lf 141303956250817)) (node (lf 118209782161559) (lf 140200551833775) (lf 53332690051153) (lf 3350935)) (node (lf 11611185285) (lf 7047094281) (lf 62129722466349) (lf 105563317338136))) (node (node (lf 10000343173) (lf 11215908654132681342992) (lf 5839151123) (lf 2089211)) (node (lf 3025491222364862709779) (lf 12819341499) (lf 4501428942933745877018) (lf 3293449)) (node (lf 119307817394327) (lf 141300197744801) (lf 6913040483) (lf 3162451)) (node (lf 15503581351) (lf 7315529805) (lf 69826572574799) (lf 1884262))) (node (node (lf 10134560903) (lf 8855301943827497320592) (lf 121510599237781) (lf 69827243663423)) (node (lf 10182981044251920580612) (lf 12953559227) (lf 14832853205) (lf 3326241)) (node (lf 10403094669) (lf 6778560517) (lf 125909249589412) (lf 3228003)) (node (lf 163831125229612) (lf 6376005711) (lf 131407143362735) (lf 117659958689846))) (node (node (lf 9731907719) (lf 33538661834789) (lf 122610110881991) (lf 1148555359906676926)) (node (lf 117110136283269) (lf 35738356244535) (lf 69825498701911) (lf 3309867)) (node (lf 10805780625) (lf 5839052807) (lf 127008761233574) (lf 3309947)) (node (lf 12684992677) (lf 16040845519) (lf 132507191877809) (lf 123159530176596)))) (node (node (node (node (lf 1106053) (lf 131956831289446) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 132506252353741) (lf 1728691)) (node (lf 7674566190327676371080) (lf 104465887019174) (lf 1117015867454570708) (lf 3162371)) (node (lf 963853893275631750) (lf 1581121) (lf 53332622934096) (lf 3211591)) (node (lf 15369281669) (lf 57179973910536) (lf 132507057823949) (lf 125354526933016))) (node (node (lf 13221601413) (lf 16174686383) (lf 14295916691) (lf 17114816699)) (node (lf 10403111059) (lf 12819325107) (lf 9224371956933029675162) (lf 3227925)) (node (lf 720660063086346376) (lf 869299194305052832) (lf 1876069) (lf 3195229)) (node (lf 127005875364007) (lf 6241755149) (lf 69826438094895) (lf 100067638165556))) (node (node (lf 11208351879) (lf 3557187603) (lf 990909030104334484) (lf 69827176546366)) (node (lf 12147925139) (lf 1548475) (lf 15101305045) (lf 3309861)) (node (lf 990895282853200020) (lf 11953940565911115702276) (lf 57731273252903) (lf 3260781)) (node (lf 12483674284) (lf 5302181903) (lf 1144045712428351662) (lf 131953610063926))) (node (node (lf 10268778629) (lf 32988906012708) (lf 122609976533143) (lf 17249067201)) (node (lf 30238247673863) (lf 69823350956079) (lf 12913153249393756520526) (lf 3244337)) (node (lf 15100813457) (lf 12027736550504854511622) (lf 66527500755045) (lf 98965710602256)) (node (lf 15906218125) (lf 6510223439) (lf 1085498367919390896) (lf 136353669906516)))) (node (node (node (node (lf 872488965) (lf 139654083887216) (lf 872488965) (lf 872488965)) (lf 16040452239) (lf 1080987069898670284) (lf 2097401)) (node (lf 7674638256168252833928) (lf 855784546461073558) (lf 1117015867454554264) (lf 3252619)) (node (lf 13745439023113) (lf 35738221944865) (lf 123710025179297) (lf 3342663)) (node (lf 56628540203047) (lf 181425459019852) (lf 15906676941) (lf 139648178307096))) (node (node (lf 7231862348606289805445) (lf 11879686289) (lf 1744981) (lf 17248919741)) (node (lf 29138736029715) (lf 16845856923) (lf 1567305453124927572) (lf 3293463)) (node (lf 972865490711117960) (lf 1153027620231053472) (lf 59930162274341) (lf 3342685)) (node (lf 11812520100) (lf 15906513101) (lf 140203907735783) (lf 123157382692916))) (node (node (lf 1122313) (lf 12282405043) (lf 52232641470487) (lf 141304358887615)) (node (lf 12147957909) (lf 12953559213) (lf 14832804045) (lf 3227943)) (node (lf 1318945) (lf 125908377182341) (lf 495453140528414790) (lf 3244399)) (node (lf 3288702989) (lf 4058707078566841466894) (lf 62129856716849) (lf 117660629778496))) (node (node (lf 9731940485) (lf 103366241173668) (lf 999917878962077846) (lf 141304358772929)) (node (lf 47832446984199) (lf 11732696719620923932718) (lf 140202833862875) (lf 3309875)) (node (lf 123708011454617) (lf 126457663250566) (lf 8121032807) (lf 123154966773776)) (node (lf 4228259887) (lf 6510223437) (lf 1007715) (lf 126458199326806)))) (node (node (node (lf 4630618117) (lf 62126769446959) (lf 5839167571) (lf 2056315)) (node (lf 3422724115) (lf 8254890043) (lf 8255152219) (lf 3326211)) (node (lf 13745371906056) (lf 35738154827808) (lf 9445746397716005126304) (lf 3260747)) (node (lf 1324114368627269638) (lf 14631420108) (lf 1957999) (lf 1736788))) (node (node (lf 4764803079) (lf 12953460881) (lf 50583239802900) (lf 137454792966332)) (node (lf 46730922074117) (lf 35738221977645) (lf 123709890978005) (lf 3244315)) (node (lf 14698111123) (lf 6778626117) (lf 486445941139210276) (lf 3293535)) (node (lf 11812503688) (lf 15906611405) (lf 140203907735727) (lf 136351522422836))) (node (node (lf 1677795333) (lf 12282388627) (lf 51682885648406) (lf 1153061709118554334)) (node (lf 117110136316053) (lf 12685058221) (lf 1826911) (lf 3162411)) (node (lf 53330676293649) (lf 5839118407) (lf 131407143526599) (lf 3342703)) (node (lf 7315365933) (lf 14027448463) (lf 508967238012370992) (lf 131954281152576))) (node (node (lf 918828891648401540) (lf 103366241058964) (lf 119311441764505) (lf 17248952545)) (node (lf 100615582834835) (lf 106115691372719) (lf 140202699612375) (lf 3326269)) (node (lf 55528894275589) (lf 7047094343) (lf 8121098345) (lf 139647641436176)) (node (lf 7449468967) (lf 7584096337) (lf 811059) (lf 125359358771296))))) (node (node (node (node (node (lf 155653) (lf 131956697071716) (lf 155653) (lf 155653)) (lf 12819243183) (lf 132506252353743) (lf 2056371)) (node (lf 2951695233922430500872) (lf 34088551858198) (lf 123709622493337) (lf 141303956119745)) (node (lf 118209782145171) (lf 864796144299327662) (lf 53332690051105) (lf 3227973)) (node (lf 15369347237) (lf 57179973926980) (lf 1639371844329504812) (lf 116558433779736))) (node (node (lf 11074084997) (lf 11216124826914795126800) (lf 12470404365078758055954) (lf 2056411)) (node (lf 10134659219) (lf 12685107379) (lf 14967087323) (lf 3244303)) (node (lf 119307280507017) (lf 106115557105825) (lf 194620404039779) (lf 3277139)) (node (lf 12282290311) (lf 6241755205) (lf 69826572574767) (lf 1966192))) (node (node (lf 11208302727) (lf 1466419) (lf 990910679573217476) (lf 69827243532351)) (node (lf 10268876947) (lf 12953559227) (lf 1810651) (lf 3178789)) (node (lf 12684894357) (lf 55531042086981) (lf 1062975421309026468) (lf 3309923)) (node (lf 1433773) (lf 7449747535) (lf 140203773255855) (lf 123157516910646))) (node (node (lf 10268778631) (lf 33538661834773) (lf 122610110881943) (lf 17249067257)) (node (lf 1237015) (lf 69823350956091) (lf 69825498701903) (lf 3326251)) (node (lf 12953329817) (lf 6912794631) (lf 130857387475110) (lf 3342715)) (node (lf 11611185293) (lf 14966972559) (lf 132507057660081) (lf 125358553464916)))) (node (node (node (node (lf 1204357) (lf 136354877866086) (lf 1204357) (lf 1204357)) (lf 11745419407) (lf 123709085556881) (lf 137454121795762)) (node (lf 7674638247921714299016) (lf 104465887019158) (lf 1008925627905638552) (lf 3187075)) (node (lf 963870385950048390) (lf 35738356260913) (lf 53332622934048) (lf 3227975)) (node (lf 99517413499013) (lf 647245) (lf 132507057823917) (lf 126454038577176))) (node (node (lf 11074183301) (lf 106114751783057) (lf 14698602707) (lf 16846119099)) (node (lf 12013723795) (lf 12819325083) (lf 1810525) (lf 3211543)) (node (lf 972865490711134356) (lf 1153027620231151792) (lf 59930162520133) (lf 3244381)) (node (lf 127005875298439) (lf 3984911095072614285324) (lf 13503521126143398363182) (lf 105565196386356))) (node (node (lf 11208417415) (lf 3959873587) (lf 990910679573102740) (lf 69827176415294)) (node (lf 14295408787) (lf 106115557138605) (lf 15101305037) (lf 3326245)) (node (lf 990895282853200012) (lf 125908377247941) (lf 61029808365607) (lf 3309933)) (node (lf 1417261) (lf 7449862223) (lf 1974385) (lf 136351656640566))) (node (node (lf 10268844169) (lf 32988906012692) (lf 999917878962176198) (lf 141304358969569)) (node (lf 47830433718279) (lf 69823216705591) (lf 12913288357932669026382) (lf 3309873)) (node (lf 15101075617) (lf 127008023109831) (lf 7047274597) (lf 100065222246416)) (node (lf 8707709976289488437388) (lf 7583965263) (lf 9445818464107209818288) (lf 139652204838996)))) (node (node (node (node (lf 1409359877) (lf 139654620758136) (lf 1409359877) (lf 1409359877)) (lf 8781505959783715618958) (lf 1008921229322190992) (lf 17181909208)) (node (lf 1204243) (lf 4228358203) (lf 1794139) (lf 3260675)) (node (lf 18143619768329) (lf 35738289143856) (lf 9445746397716005191888) (lf 3162443)) (node (lf 56628003266567) (lf 1695949) (lf 15906676909) (lf 1474612))) (node (node (lf 1105927) (lf 16174686381) (lf 51132995625029) (lf 140754267504860)) (node (lf 46730922074131) (lf 9224227824150620029082) (lf 1567305453124927564) (lf 3326231)) (node (lf 155035032051730) (lf 1153027620096835744) (lf 486445941139456068) (lf 3211615)) (node (lf 96768164659336) (lf 14832738501) (lf 132507192058063) (lf 125356405981236))) (node (node (lf 1140924423) (lf 12550840499) (lf 47834326425623) (lf 141304358756543)) (node (lf 14295441557) (lf 12953559213) (lf 14832804045) (lf 3260711)) (node (lf 35736342700049) (lf 116561924366468) (lf 495453140528414758) (lf 3260783)) (node (lf 7315267629) (lf 14027448519) (lf 62129722499121) (lf 123158187999296))) (node (node (lf 95117487743109) (lf 103366241173652) (lf 999917328870719638) (lf 17249018097)) (node (lf 10256632912558071889926) (lf 11732696719070832541742) (lf 123710025162959) (lf 3178813)) (node (lf 123708011454609) (lf 5436399685) (lf 66528037642341) (lf 125353990062096)) (node (lf 7449485359) (lf 7583965261) (lf 1007699) (lf 131955757547606)))) (node (node (node (lf 2483200005) (lf 35737416605713) (lf 6107603027) (lf 8523833435)) (node (lf 5570207763) (lf 4228341787) (lf 6376087635) (lf 3350935)) (node (lf 17593863946248) (lf 106115691421873) (lf 9445746397715736690848) (lf 3293515)) (node (lf 1324114369164140550) (lf 1679437) (lf 69826572574823) (lf 1753174))) (node (node (lf 2617434119) (lf 16174817457) (lf 46734747664404) (lf 140753327849660)) (node (lf 46732801155093) (lf 1423172670715281452) (lf 15101305051) (lf 3326235)) (node (lf 119859250946194) (lf 5167947781) (lf 130307497435301) (lf 3318163)) (node (lf 385069) (lf 15906480269) (lf 132507191861423) (lf 139650057355316))) (node (node (lf 1677860873) (lf 12550824083) (lf 47834259308566) (lf 1153061709118554302)) (node (lf 12147925125) (lf 1548469) (lf 53332690034775) (lf 3195179)) (node (lf 1297089471455625232) (lf 6912860231) (lf 127008828350631) (lf 3252619)) (node (lf 11879686309) (lf 14966972615) (lf 508966138500743216) (lf 136352327729216))) (node (node (lf 1216014783430647814) (lf 1499191) (lf 136904298930391) (lf 17248952513)) (node (lf 118207768879251) (lf 140200686117047) (lf 140202699579599) (lf 3211583)) (node (lf 1315079681447600132) (lf 5436399625) (lf 1941613) (lf 1245208)) (node (lf 4228243471) (lf 6510223377) (lf 679987) (lf 126458870415456))))) (node (node (node (node (node (lf 155655) (lf 136354743648356) (lf 155655) (lf 155655)) (lf 11879702671) (lf 123709085573265) (lf 1859795)) (node (lf 2951695242168969052172) (lf 30239925518358) (lf 136903762026649) (lf 141303419248833)) (node (lf 118209782145159) (lf 1144019871287689390) (lf 53332689952801) (lf 3293509)) (node (lf 12148056197) (lf 57179302821896) (lf 1639370194458083372) (lf 117657945423896))) (node (node (lf 13221568645) (lf 12953460911) (lf 14430150867) (lf 2056379)) (node (lf 10403094675) (lf 12685107355) (lf 14967070931) (lf 3178773)) (node (lf 119307280490633) (lf 141300197728433) (lf 15504023779) (lf 3342675)) (node (lf 15503646887) (lf 7315497029) (lf 69826438291535) (lf 2031736))) (node (node (lf 13355786375) (lf 3691421747) (lf 990910679573217428) (lf 69826438225983)) (node (lf 99516071190675) (lf 12685107381) (lf 123709890928845) (lf 3195173)) (node (lf 846764701211852940) (lf 46734412128261) (lf 129757741613220) (lf 3342691)) (node (lf 1532077) (lf 6375989319) (lf 1080995317645164718) (lf 125356540198966))) (node (node (lf 84122371432581) (lf 29140480991253) (lf 119311441649815) (lf 17249067249)) (node (lf 30238247673875) (lf 35738356211759) (lf 69825364451415) (lf 3178801)) (node (lf 15100813465) (lf 56630687948871) (lf 1071983720075411622) (lf 83572547584016)) (node (lf 15906218149) (lf 16040714383) (lf 1153054011731837136) (lf 126458065109076)))) (node (node (node (node (lf 9798992004) (lf 139653412798566) (lf 9798992004) (lf 9798992004)) (lf 16040452263) (lf 132505178579089) (lf 2039929)) (node (lf 7674638256168252850316) (lf 100617260679318) (lf 1117012018962530456) (lf 3195139)) (node (lf 1253401) (lf 35738356260897) (lf 53332622835744) (lf 3260743)) (node (lf 1026919682631049348) (lf 745549) (lf 16175177933) (lf 131951596797976))) (node (node (lf 13221666949) (lf 132504104607919) (lf 14430134419) (lf 17249034477)) (node (lf 12013756563) (lf 16845889723) (lf 53332555817045) (lf 3227927)) (node (lf 972861642219094152) (lf 1153027620231151776) (lf 59930162520101) (lf 3277149)) (node (lf 11879637157) (lf 14027432133) (lf 13503584177088541343790) (lf 116560312827956))) (node (node (lf 13355901063) (lf 3691405331) (lf 1761367) (lf 69826371108926)) (node (lf 117110136283283) (lf 12953559221) (lf 15101305037) (lf 3162407)) (node (lf 990895282450497676) (lf 117111747289221) (lf 56631493189671) (lf 3342701)) (node (lf 3288703013) (lf 6375989263) (lf 62129856946257) (lf 139650191573046))) (node (node (lf 684626317392527492) (lf 29140413874196) (lf 999917878962176150) (lf 141304358904033)) (node (lf 47832447000599) (lf 69823216672815) (lf 12913288357382577635406) (lf 3326257)) (node (lf 106113677861009) (lf 127008023044231) (lf 66528037642343) (lf 105562780467216)) (node (lf 1433647) (lf 62128917192783) (lf 1153054011731607728) (lf 123159664394326)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 1080978823360118928) (lf 2040024)) (node (lf 1543675923) (lf 4094124083) (lf 6376104027) (lf 3293443)) (node (lf 18143619751945) (lf 35738289143840) (lf 8302034753247350751392) (lf 3195211)) (node (lf 56628540137479) (lf 1794253) (lf 15906480301) (lf 1490998))) (node (node (lf 1543577607) (lf 106114751766673) (lf 51132995510293) (lf 140754267504828)) (node (lf 46732801122323) (lf 1548349) (lf 1567303803656110156) (lf 3162395)) (node (lf 155037179535378) (lf 1613893) (lf 486445941139456036) (lf 3244383)) (node (lf 11141415048) (lf 15906480325) (lf 132507192058031) (lf 126455917625396))) (node (node (lf 1677795335) (lf 12148170899) (lf 52232641372183) (lf 140204578824383)) (node (lf 99516071190661) (lf 1581245) (lf 1810645) (lf 3309863)) (node (lf 53328528744465) (lf 125358017388676) (lf 468430992672604198) (lf 3285391)) (node (lf 4094009381) (lf 14966989007) (lf 508967238281003088) (lf 125357211287616))) (node (node (lf 11611021453) (lf 99517749035156) (lf 123709622509781) (lf 17249018081)) (node (lf 10256777027746147745798) (lf 106115691405495) (lf 140202833862871) (lf 3277117)) (node (lf 1351717) (lf 7047012421) (lf 7584161893) (lf 126453501706256)) (node (lf 4228243495) (lf 62128917192781) (lf 1007667) (lf 136353804124246)))) (node (node (node (lf 4630683653) (lf 62126769446957) (lf 5704933395) (lf 8523833403)) (node (lf 1812127763) (lf 8254906427) (lf 8255168603) (lf 3178761)) (node (lf 17593863929864) (lf 106115691323553) (lf 9445746396616225063072) (lf 3342667)) (node (lf 12282355879) (lf 5436448837) (lf 62129856897103) (lf 1835104))) (node (node (lf 4764917767) (lf 16174686353) (lf 50583239688212) (lf 2089087)) (node (lf 46732801122309) (lf 1423171021246464044) (lf 15101305051) (lf 3178785)) (node (lf 10805797013) (lf 6778691653) (lf 129757741859012) (lf 3342687)) (node (lf 483373) (lf 1695823) (lf 140203773452495) (lf 105565330604086))) (node (node (lf 9739988966106397196292) (lf 837769598330101906) (lf 51682885550102) (lf 1153061709118423230)) (node (lf 14295408773) (lf 1548461) (lf 69825498701915) (lf 3244331)) (node (lf 1297089473536073752) (lf 5302181895) (lf 130857387704518) (lf 3187075)) (node (lf 12685025453) (lf 16040714439) (lf 132507192107217) (lf 139650862661696))) (node (node (lf 113261375774854) (lf 30239992635415) (lf 123709622509721) (lf 17248821441)) (node (lf 100615582834823) (lf 140200686117039) (lf 1144036915530088654) (lf 3277119)) (node (lf 1315106069726666756) (lf 5436383241) (lf 62129722662989) (lf 98966247473176)) (node (lf 7449600047) (lf 7583965201) (lf 67076786634802) (lf 131956428636256))))) (node (node (node (node (node (lf 141838207991812) (lf 139653278580836) (lf 141838207991812) (lf 141838207991812)) (lf 16040468655) (lf 132505178595473) (lf 1859763)) (node (lf 6493974569610265067656) (lf 34088551759894) (lf 136904298930329) (lf 9482770504547611443392)) (node (lf 819738705199775878) (lf 1144019321196298414) (lf 53332555735073) (lf 3162439)) (node (lf 15369412773) (lf 57179973926920) (lf 16175177957) (lf 123155503644696))) (node (node (lf 11074117765) (lf 11879702673) (lf 14698586323) (lf 17114816731)) (node (lf 12013707411) (lf 16845873339) (lf 16846119067) (lf 3195157)) (node (lf 119307817394313) (lf 141300197630113) (lf 15436906723) (lf 3178845)) (node (lf 15503515783) (lf 7315628109) (lf 69826438291503) (lf 2080894))) (node (node (lf 10134610055) (lf 3959857203) (lf 972894631594852500) (lf 69827176546398)) (node (lf 117108257235091) (lf 12685107381) (lf 15101305045) (lf 3227941)) (node (lf 990879889287708812) (lf 55531042021381) (lf 1892455) (lf 3178861)) (node (lf 1532079) (lf 7449731143) (lf 1144046262788145326) (lf 126456051843126))) (node (node (lf 9731907717) (lf 33538661720085) (lf 118211661586583) (lf 17249067233)) (node (lf 47830433718291) (lf 69823350956087) (lf 69825364418639) (lf 3211569)) (node (lf 12953329809) (lf 56630687883271) (lf 62129454243941) (lf 1179664)) (node (lf 15906349229) (lf 1712209) (lf 1153054011731837104) (lf 131955623329876)))) (node (node (node (node (lf 1089541) (lf 136355548954736) (lf 1089541) (lf 1089541)) (lf 16040583343) (lf 132506252353681) (lf 17181909208)) (node (lf 7674638256168252850312) (lf 104465886920854) (lf 1117015867454570648) (lf 3227907)) (node (lf 18143619768341) (lf 35738356162593) (lf 53332488618016) (lf 3293511)) (node (lf 1368103) (lf 745551) (lf 16175177901) (lf 136349643374616))) (node (node (lf 13221798021) (lf 12953460909) (lf 14698569875) (lf 17248919773)) (node (lf 1220629) (lf 12550824091) (lf 53332555767885) (lf 3277079)) (node (lf 972865490711134344) (lf 9445602264933595480224) (lf 55531981545509) (lf 3293533)) (node (lf 96768164659336) (lf 14832771277) (lf 13503584176538181550126) (lf 117659824472116))) (node (node (lf 13356032135) (lf 11289668611578937106450) (lf 52232641470535) (lf 141304358887647)) (node (lf 10268876933) (lf 12953559221) (lf 1843421) (lf 3211559)) (node (lf 990895282853150860) (lf 125907840311429) (lf 61029808136231) (lf 3211631)) (node (lf 4094042157) (lf 7449731087) (lf 62129856946225) (lf 116561118134336))) (node (node (lf 1155085) (lf 32988905898004) (lf 972895731106496662) (lf 141304358904001)) (node (lf 47832446984211) (lf 11732417495893935570990) (lf 123710025195735) (lf 3195187)) (node (lf 123705863905425) (lf 117661570228358) (lf 7584161895) (lf 117657408552976)) (node (lf 3288719399) (lf 53331750412305) (lf 1153054011597390000) (lf 125358687682646)))) (node (node (node (lf 4630585349) (lf 35737416622097) (lf 1728595) (lf 17181909208)) (node (lf 1812111379) (lf 4094124059) (lf 6241869907) (lf 3318163)) (node (lf 17593863946260) (lf 35738289045536) (lf 9445746397716005191840) (lf 3244363)) (node (lf 1324087980348203014) (lf 1794255) (lf 1080994217999302828) (lf 1572928))) (node (node (lf 2617319431) (lf 132504104607917) (lf 50583239802948) (lf 140754267373756)) (node (lf 29138736029701) (lf 35738222026805) (lf 1567305453124878412) (lf 3195163)) (node (lf 155037179789339) (lf 5704884293) (lf 468429893160960036) (lf 3277151)) (node (lf 11812520072) (lf 13758931085) (lf 140203907735759) (lf 131953475846196))) (node (node (lf 13745036271621) (lf 12550856883) (lf 51682885648454) (lf 140203773386943)) (node (lf 117108257235077) (lf 12685058221) (lf 1810637) (lf 3326247)) (node (lf 53330676293657) (lf 1630279) (lf 495453140528185382) (lf 3309935)) (node (lf 7315234853) (lf 16040730831) (lf 508967238281003056) (lf 126456722931776))) (node (node (lf 13758505101) (lf 846776247694688404) (lf 136903762043093) (lf 17249018049)) (node (lf 10256777044238822162438) (lf 140200686117051) (lf 140202833862863) (lf 3309885)) (node (lf 55528894341157) (lf 4765294601) (lf 8121032805) (lf 131951059927056)) (node (lf 3154436111) (lf 53331750395921) (lf 811091) (lf 139652339056726)))) (node (node (node (lf 4630814725) (lf 62126769446929) (lf 6107619411) (lf 1702429936633724986)) (node (lf 5570224147) (lf 4501284810151336230938) (lf 6376087579) (lf 3211529)) (node (lf 88520954929301) (lf 141300197744817) (lf 1859683) (lf 3293521)) (node (lf 11745419399) (lf 6241787981) (lf 62129856897071) (lf 1867876))) (node (node (lf 4765048839) (lf 132504104607889) (lf 117112149942421) (lf 69827243663455)) (node (lf 10182836929063844724740) (lf 106115557187765) (lf 14832853205) (lf 3244321)) (node (lf 12684894363) (lf 5704818693) (lf 129757741858980) (lf 3162467)) (node (lf 483375) (lf 5436465223) (lf 140203773452463) (lf 116560447045686))) (node (node (lf 84122371432583) (lf 1482805) (lf 119311441748167) (lf 1153061708313116862)) (node (lf 14295670933) (lf 1564735) (lf 53332690001999) (lf 3260715)) (node (lf 1297089473536073744) (lf 6912925767) (lf 130857387704486) (lf 3219847)) (node (lf 15906250925) (lf 13893165199) (lf 132507192107185) (lf 117661971955796))) (node (node (lf 26940249612297) (lf 34638307581975) (lf 136903762043033) (lf 141303956250849)) (node (lf 118207768879239) (lf 140200551866551) (lf 1843297) (lf 3326271)) (node (lf 12148121765) (lf 7046995977) (lf 62129722662957) (lf 100065759117336)) (node (lf 4058562945784431820814) (lf 62128917192721) (lf 2056419) (lf 139653010145376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x115a40ac35f08ad 0x9e240bc36509be 0x62e06d818b05ae 0x9e240cc2510515) (w 0x116240dc0db030a 0x78c0a2481d8832 0xbf40e4481f83c2 0x17cc325482185ee)) (q (w 0x2096338851c9047 0x914413c0bb04d5 0x20ae27d846a9053 0x5f2416c0bb022d) (w 0x1c344868b0d86 0x20c6303855e905f 0x1922419c0ed022d 0x5fc2cb48358b36))) (q (q (w 0x10fc1da8277030e 0x180432c443f8c12 0x161c0168354906f 0x188c3198443088a) (w 0x17d41414839884e 0x20f62fd84589077 0x1112065c0cb0019 0xa0a41fc6330c02)) (q (w 0x18843194841848a 0x211620c84389087 0x210a369c7550da5 0x161c3d948478cc6) (w 0x19d43e948498f6e 0x14842a8484b8cee 0x18843348636909b 0x214606c8444909f)))) (q (q (q (w 0x214e33186770fb9 0x1f5442ac5871085 0x1c5242bc7dd0fb2 0x1d543a448598ebe) (w 0x216e0b8879c8e93 0x213a42ec6210c6d 0x19c428b485f859e 0x188416c863690c3)) (q (w 0x198c30748638cce 0x219e2fb853690cb 0x115c434c5f30c8d 0x21b620c843a90d7) (w 0x192a437c6210c69 0x199c42e487185ce 0x21d62b487f890e7 0x1e5a35bc75f0d6d))) (q (q (w 0x5fc0e4487782c6 0x21ee11781c890f3 0xa0243ec24504d9 0xcca0fbc1fb03ee) (w 0xeec31c487f8476 0x220e16f83169103 0x12ac442c57b0c71 0x22262c3863a910f)) (q (w 0x1faa34bc6970d61 0x1f9a358c7bb01b2 0x1c6a445c7b701b2 0x7041c886e10e76) (w 0x223e2dc81c8911b 0x9ca448c1a30519 0x334006489384aa 0xf241e7886a912b))))) (q (q (q (q (w 0xf3e11d832a8793 0x18da44bc17f04f1 0x1a6c3714899859e 0x109422246e38382) (w 0x227641184569137 0x14da44fc1a3051d 0xb6c31b48a18bf2 0x229631281c89147)) (q (w 0x1eb2356c75b0d59 0x19323d6c0d101a6 0x135422248a78b36 0x130426983989153) (w 0x134e12882728983 0x722359c69b0d65 0x163431d48ab83b6 0x32457c4d7115b))) (q (q (w 0x6942b148b184b2 0x22d616d82729167 0x72245bc19d051d 0x182422448b985fe) (w 0x198c30848bb84ee 0x22fe0b2879c917b 0xcca460c57b0c75 0x192a461c23b0cf6)) (q (w 0x182414648c58c36 0x232631184a8918f 0x10ea465c4c30731 0x1b840e048cd8bf6) (w 0x233e26788a28dc3 0x4e621781390951 0x1162468c5990c99 0x3ec00648d39046)))) (q (q (q (w 0x94445a48d581fe 0x3f407c800c91af 0x236e270850c91b3 0x23760b182d50665) (w 0xa0244ac0e11129 0x80419448df85ce 0x30c00648e18412 0x4c2472c0cf11c7)) (q (w 0x18ac30548e7819e 0x23a62fd826a8c57 0x23ae1c888590e9d 0x21c2476c2e90b56) (w 0x138446f88ef8bea 0x23ce310865891e3 0x6e247ac75b0d1d 0x72247bc1df03ca))) (q (q (w 0x1c5a47cc2c705b2 0x23d61c8800711ea 0x9d247dc24504d1 0x138422b48fd84a2) (w 0x2406173831691ff 0x182a481c5910a7d 0x241e12d89058c4a 0xd3c0c1800d0392)) (q (w 0xd3e2c8853d0a7e 0xa02484c5f90501 0xb740e4490b848a 0x135c465490d8592) (w 0x24463118138921f 0x1a62105c20b00f9 0x17dc29946998d36 0x32489c4370d37)))))) (q (q (q (q (q (w 0x245e06d89158192 0x14f248cc2570c15 0x224a48dc437066a 0x247600688938192) (w 0x32446b491f9036 0x248e12b81c89243 0x115a492c0db11ad 0xb9c48549278832)) (q (w 0x24ae311860a9253 0x1f52496c2f50659 0xfe4287492f867a 0x24ce23b860e9263) (w 0x1172314c6290391 0x24de270893581da 0x10da49ac9350f79 0xf9c2874939867a))) (q (q (w 0x1b7636e81c09277 0x24f6003868f0d22 0x1a3e348868f000d 0x1a4610482010655) (w 0x24fe13685fb0871 0x1d624a0c4e10f35 0x38c08b49438dc6 0x251e19e87c4928b)) (q (w 0x1ea24a4c215062d 0x944138494b834a 0x206c12a800c929b 0x6840e4494f84e6) (w 0x254e05d887c92a3 0xd4a4aac2390651 0x17d41354957876a 0x256e122826a92b3)))) (q (q (q (w 0xe0a4aec33d0879 0x6943e6495f87f2 0x258e2f8853292c3 0x72238bc7170721) (w 0xcf41c14965857e 0x1e5a4b3c57507f2 0x55c498496982ae 0xcf42ba838292d7)) (q (w 0x25be33187a692db 0x10b448349718c22 0x6240c1800d0392 0x25ce0f08272920f) (w 0x5fc12a89050391 0x241448587b6920b 0x63c3ec87c905ce 0x1eca4bac1a1034a))) (q (q (w 0x63c4b687c51252 0x25dc4b687d492ef 0x241c482897787f2 0x13c1ab800d12ea) (w 0x24160d081a50ab6 0x25dc3e489530f6d 0x69448281850312 0x19dc339861508be)) (q (w 0x25c41ab81750c22 0x2ec13649058ef6 0x25d63398610920f 0x63c3cb89290f92) (w 0x1eda4bbc971034a 0x18424bbc97712ea 0xb6c4a749798cee 0x94c305494f815e))))) (q (q (q (q (w 0x1ddc11881c90c4a 0x474028805b0372 0x1f6422f8157129e 0x25dc30886730c2a) (w 0x24143bd855b009e 0x9724a7c9790342 0x259c3b940ad815a 0x243403a81ea92cf)) (q (w 0x243c31c41eb8462 0x724312860b0546 0x237c3ca41eb83d6 0x182c12181a5031e) (w 0x6842ad81eb0c5a 0x182c15781c883d7 0x18bc31685930952 0xa8e1a7853f0732))) (q (q (w 0x1e5c15181eb12cd 0xd5c2ad81a1009e 0x24044b687c483d7 0x7ac10f83ff0546) (w 0x118422f89690f2e 0x156c02783570c2a 0x25e40d081a506d6 0x22e03e808a83d7)) (q (w 0x7aa151c1570a19 0x1dec4b8894f120a 0x164c29f41eb8c22 0x156e19a843a869f) (w 0x1a317c5f50c95 0x116a344c68b0d12 0x1384493468b81da 0x253e071845c920b)))) (q (q (q (w 0x247a4b3c4190d15 0x24d43bd491f85b6 0x7ac3e8885309c2 0x214e0d283570cee) (w 0x24d60d289290f81 0x55c419866312c1 0xd5c20c88ff0176 0x258449a87f692c3)) (q (w 0x252a49ac663031e 0x63c3d787bb11e2 0x252e05781168f5f 0x24d43d7804f123d) (w 0x1dec0f5866310a6 0x1ebe310865a83d7 0x250a0f5c1eb0c21 0x192c0fe85ab05c6))) (q (q (w 0x91414248538c8e 0x7ae0f58798923f 0x11141d984bf0731 0x13042214935888e) (w 0x24d4051800d005a 0xdac23b842508da 0x24d626c8941009e 0x23c415183f90fe5)) (q (w 0x24dc3e842a38f2a 0x185423b82a30f7a 0x63c1ab8935034a 0x184433986770ef6) (w 0x7ae308896f03d6 0x1502151c4290019 0x2dc08e493586a2 0x250e23b86149283))))))) (q (q (q (q (q (q (w 0x1ad24b0c04f06dd 0x90c14546b58eba 0x25de0d287bc92df 0x10424bdc93306dd) (w 0x584043808f00ee 0x25f60328088811f 0x18524bfc4850c29 0x260e0f5898188fe)) (q (w 0x1e6c0c788f10f29 0x17b2478c983034a 0x24143e749858ce6 0x25fc30886770fa2) (w 0x260c0f5835711e2 0x25fc3cc41eb92e2 0x2416212846c91e3 0x25fe15882af0c15))) (q (q (w 0x21661c888590e65 0x1a4006498389da 0x2626071845a930f 0x1e9a4c5c21f0ecd) (w 0xb2c4b2498d89c2 0x25961da853e8597 0x1e72243c4870c29 0x7ac30887a70cd6)) (q (w 0x17b41d885e6931f 0x264e1b5848a9323 0x116c4cac5f70aa1 0x266623d8612932f) (w 0x18d430181db04e1 0x166c323499b83be 0x267e2408612933b 0xc124d0c67f0c21)))) (q (q (q (w 0x15824d1c1c3038a 0x2408449a58a4a 0x16fc0e449a78016 0x1a0e34189989353) (w 0x11ba4ccc4f308d5 0x324d5c103085a 0x13d432e49ad8206 0xb440e449af85f6)) (q (w 0x24bc21d42c18582 0x26c6290855285a3 0xa324d9c16b0665 0x171a4dac04d009e) (w 0x17dc2aa49b787ba 0x26ee292855e9373 0x354098802304e9 0xccc17c82c0937b))) (q (q (w 0xb0449649bf8662 0x26fc11b822d0392 0x26fe2f88550925b 0x146a4e0c57b0c69) (w 0x145a4e1c40309e6 0x159225ec4ef097a 0x271e2cc89c586ae 0x4aa4e4c0e30519)) (q (w 0x185a4e5c12f0042 0x34413c467f8cfe 0x273e1008330939b 0x18dc4e8c60304e5) (w 0x10ec25580af13a7 0x26e422d49d5886e 0x27661af845c93af 0xa224edc3570aa9))))) (q (q (q (q (w 0x8c13c49dd85f6 0x19c44d749df8042 0x27862c38634935f 0x278e3f3859b0fc9) (w 0x22aa4f2c35f08b5 0x1142b048ab8406 0x9e412988aa93cf 0x9c24f4c33304e6)) (q (w 0xcd41c449eb8c0e 0x27be1fe838893db 0x14724f8c60704e9 0x1a6400349f38762) (w 0x27d615083048d33 0xa2245cc3011171 0xc0432d89f7841a 0x82414649f98c42))) (q (q (w 0x7244fdc2511032 0x27ec4fa49fd8c4a 0x25cc13a49f59032 0x27ee16f828e92e7) (w 0x166c2eb49ff831e 0x280e2cc86609403 0x176a502c2df0511 0x22e440c4a0787fa)) (q (w 0xd7c29085549413 0x9444fa82729417 0x9444fc88f893eb 0x2836314865a93f3) (w 0x1112507c04b0511 0x81c3d74a11898e 0x14942ae4a138582 0x19742dc8628942b)))) (q (q (q (w 0x17fc2a14a178cbe 0x27a41964a198c66 0x12410549e9859e 0x2b615780ac8093) (w 0x266a105c56b1415 0x139c1e442af85b2 0xc961928a128793 0x1a34ac695000d)) (q (w 0x1a4c003468d8d1a 0x1a4e36c81c0800f 0x70236cc6db0381 0x1bbc12741c18dbe) (w 0x93e378824e8db7 0xe4236fc7130721 0x1c641c846ef8e2a 0x1c4e38d83908de3))) (q (q (w 0x108a1c8c71d0721 0x1c9421147158e46 0x108e39084228e33 0x148a38dc7410a45) (w 0x1d0c291471d8e8a 0x148e39f85228e43 0x187a391c7630c3d 0x1d74366461f8ec2)) (q (w 0x1c1e3ae87068d9b 0x1b7a349c75d0d25 0x1d7421146df8eba 0x148e3ae85228847) (w 0x1b12353c75f0d4d 0x1d7c39446c58ebe 0x1a363af868c8e4b 0x1b6a36cc75f0db1)))))) (q (q (q (q (q (w 0x1d7c37746db8ebe 0x1aa63ad86a88ddf 0x1b42363c75b0d8d 0x1d6c38146d18eb6) (w 0x1c2e3ad870a8e07 0x1d4a38dc75b0e35 0x1d5438647298eaa 0x1e3aa80068e1b)) (q (w 0x1bc20e0c7550381 0x1cec35046f18eaa 0x1c1639d87048d43 0x1c7a387c73b0e1d) (w 0x1cec397471f8e76 0x1ce639d87388e5f 0x1c4a34ac73b0d29 0x1c0437f47138e76))) (q (q (w 0x1b2e38086ca8dff 0x1b5a35dc7010d75 0x1c0437c46d78e02 0x1b0638086c08df3) (w 0x20e2376c7010dd9 0xc6c1924701872a 0xc962fc826c8637 0x24f239dc4f70731)) (q (w 0x158239fc249048e 0x13c439d4741834a 0x1d0e0f386368e77 0xed430087458b2e) (w 0x131c41f84450896 0x90610182408ea7 0x22323aac8b90515 0x14d429b81d3074a)))) (q (q (q (w 0x1d761af87b48eb7 0xc0a3afc5b10bcd 0x1884479865d041e 0x1d861b0868e8607) (w 0x1d8e22c845d0842 0x9d241cc21f062d 0x15cc3e4499b830a 0x15dc4034a0b8f8a)) (q (w 0x286e2bb879e9427 0x202250ec5770f89 0x3250fc5690ae6 0x1d143194a218346) (w 0x288e20185128e8b 0x289622183b50e89 0x281a513c5770f65 0x6942af4a078af2))) (q (q (w 0xc6c17e83309453 0xbe4198431b8582 0x28b619a84489457 0x1922517c31b0659) (w 0x17fc30c85650b32 0x28ce01582709463 0x28d620e841b11e9 0x14da51bc3f90711)) (q (w 0x2bc2fb827902ea 0x165a51cc43d086e 0x9aa51dc3b903ca 0x77c4524a3d919a) (w 0x1972452c63b0c6e 0x8ac0e44a3f8c42 0x394347422b846a 0x231626e88c49483))))) (q (q (q (q (w 0xfb61f683f50721 0x17f2521c57d0721 0x15f42ea4a458c82 0x143c44385da948f) (w 0x166426c8658910f 0x292e322850c9493 0x3dc526c0070d5d 0x1c4c3a58584949f)) (q (w 0x294e126828294a3 0x5444a24a5581ca 0x295e2568436928b 0x296625684dd0a15) (w 0x1e9a52dc52f0bf9 0x165a52ec79505f6 0x17ec1414a5f8772 0x298e312863694c3))) (q (q (w 0xaf437ac1c10de9 0x135406f8444857b 0x299e1dc863694cb 0x29a6290859b0aa1) (w 0xa02535c5310bb5 0x19a451f4a6d8bea 0x29c61fa850e94df 0x1752520c0e91481)) (q (w 0x70437e4a738b36 0xd520e0c29305e2 0xbc622483b70052 0x192253ac1051359) (w 0x193253bc1f103e6 0x21ba53cc1f103e6 0x1d1c2c14a7b8cd2 0x29b453b4a7d8dbe)))) (q (q (q (w 0x160a536c1f103de 0x19944794a7f83a6 0x2a0e2d888f29503 0xa1a542c6ed0721) (w 0x1552543c1f103de 0x7bc4d84a89807a 0x148429a4a8b83e6 0x10f41a18a34951b)) (q (w 0xf2c2a84a8f8872 0xb3c2694a91878a 0x2a2601d8a889527 0x17b254ac68f0dd1) (w 0x14842994a978b62 0x2a6e167894c9533 0x2a763de867b0f91 0x2a7e1d183a70a71))) (q (q (w 0x1a3c39680b30969 0x18da550c7170de2 0xb3c551c2770c06 0x29fc371874c954b) (w 0xb8c30e864a94ff 0x199433487d8954f 0x1f7433d88109553 0xe9c2994aa99552)) (q (w 0x2ab62908a889557 0xc52557c4250891 0x15ec3194ab1856a 0x14341e186469567) (w 0xbc0064ab589c6 0x2ae635b8134956f 0x192a55dc3fb0711 0x13642384abd85be)))))))) (q (q (q (q (q (q (q (w 0x2b060ba8538957f 0x2b0e1ce83a11225 0x192a55fc357157d 0x18743244ac589c6) (w 0x2b262db88f2958f 0x2b2e16c858f10dd 0x16aa566c66510b9 0x16c42af4acf8eb2)) (q (w 0x16d40d4855e95a3 0x2b563328aca95a7 0x2b2c56bc8b90cb9 0x11ca56cc6210cca) (w 0x2a9c4464adb884a 0x2b7e20d843695bb 0xa0a570c6250c71 0x208450648ef91de))) (q (q (w 0x28363378237045a 0x191a571c3410709 0x8340e44ae58b32 0x17fc31285610aba) (w 0x2b9e31d86370b1e 0x111422383b306a9 0x18d2574c00b019a 0x16d42b14aeb8c4a)) (q (w 0x2bbe19a838495db 0x2bc627184dd0e25 0x2bce27184dd0e2d 0x295a276c49509d9) (w 0x8b40e44a578836 0x2b2c4104237846e 0x38c1ab84729597 0x11cc302856095eb)))) (q (q (q (w 0x2be6166827895ef 0x9ca477c2e711dd 0x83c2e24a339466 0x2bf651f88f315f7) (w 0x1e8257fc4ab1145 0x10b40064b018b36 0x163426888429607 0x2c1e1eb85c6960b)) (q (w 0x2aea584c71106d1 0xf142864abb80b6 0x46a585c3e90706 0xed41aa4b0d86f6) (w 0x2c460ba81b2961f 0x6ca589ca910a19 0x6441404b1580a2 0x6541424b1785ca))) (q (q (w 0x1b7434a8a411633 0xefc2a84b1b8dc2 0x2c4e58983c38786 0xa2258ec74f0b59) (w 0x13e42354b1f833a 0x2c8e0eb817a9643 0x18f42ae898f0abd 0x12e625c8398931f)) (q (w 0x1341ed846906dd 0x2c96054813a88d3 0x3ca309c47f0c25 0x1432593c0070d5e) (w 0x662594c15507f6 0xb9c18a4b2b81e2 0x63c071828e965b 0x2cc60688272965f))))) (q (q (q (q (w 0x18ca307c6750c1d 0x131c2254b338cf2 0x2cde2c38632966b 0x2832517c2fb145d) (w 0xcf41c24a0d8b62 0x13cc02283709673 0x279a59dc46d08de 0x10c09649e78086)) (q (w 0x15ec2994b3d851a 0xcac2ef8a7a967f 0x177e3d785b90582 0x1eba517c669145d) (w 0x19ec4964b418cd2 0x2d0e1fc850c925b 0x2d1608088c708dd 0xdc25a3c3ff0bb5))) (q (q (w 0xd6c2a84b4987b6 0x1040984b4b8b3a 0x27c42a04b4d8256 0x26e64dc8814969f) (w 0x7ae2ae81eb0abd 0x4a25a8c5250a7d 0x14f25a9c0cf00ca 0x83c4fb4b558a4a)) (q (w 0x2d5e212846e93ef 0x213a2efcacb0bbd 0x7aa565c2d509aa 0x19dc4994b598a4a) (w 0x2d6e2d086469267 0x1a625aec1d714f9 0x1d8c5afc0e701d6 0xcaa5b0c7170722)))) (q (q (q (w 0xf241e84b6383be 0x1c5a1e4c5a106b2 0xcf429b43d18d8e 0x2d9e23a889a96cb) (w 0x18ea5b4c05b13dd 0x4145ab4b6b898e 0x125424d843896db 0x2dc6292860a96df)) (q (w 0x2dce221802d0889 0x2ada5bac06911cd 0x2dde13c827304aa 0x11225bcc157022d) (w 0x19dc44c4b7796ee 0x2146241885096f7 0x103e33c840f0a31 0x19625bec18704f1))) (q (q (w 0xb5431d4b7f8b62 0x2e0e11d88dc9703 0x18e25c2c2d50c6d 0xb4c31a4b8789aa) (w 0x5f25c4c5930c42 0x18844674b8b8d8e 0x233e33a88ce971b 0x28fa5c7c4050a35)) (q (w 0xecc2234b918cc6 0x8540d94447888a 0x2e561b5882a9727 0x11b25cbc4c50895) (w 0x165a5ccc46b009a 0x11ec33f4b9b876a 0x2e762c3853e8cff 0x2e7e2c3858d06a9)))))) (q (q (q (q (q (w 0x19725d0c05b0235 0x9aa57dc65915f6 0x18c0db4ba3815e 0x2e9e06988a8974b) (w 0x157a5d4c42508f2 0x27cc31d4bab834e 0x19f40b8851693e7 0x2ebe12285fc975b)) (q (w 0x2baa5d8c23b0bdd 0x80c2f54aeb8b0e 0x2ed629285409767 0x22625dbc4ef1191) (w 0xb9c1894bb98cfa 0x13c431384a89777 0x110c3008632977b 0xa0a5dfc3ad0762))) (q (q (w 0x2f0e1228bc185ce 0xff42ec4bc581da 0x10ac5cc4bc7843e 0x103403b80909793) (w 0x2f2e16d8888881b 0x2f362f783d70bcd 0x11aa5e7c5bb0bcd 0x11e444d4bd186e2)) (q (w 0x10ac236489b81b2 0x2f560d281b497a7 0x176a59ec0fd1679 0x2f6631c8bd78af6) (w 0x18ca5edc6791111 0x2f7631085870cca 0x110a5efcabd051d 0x199c4214be1898e)))) (q (q (q (w 0x6941464be3898e 0x94016812c97cb 0x10c0228b4497cf 0x2d8e5b1886e8087) (w 0x2fa60c380c504e9 0x2b22350c6a100b9 0x1b4c0cb4ac989ee 0x2fb60c388fc97d7)) (q (w 0x2c0a5f7c83d0509 0x2c0e238846d06da 0x9c25f8c2070b8d 0x21ea5f9c18704a6) (w 0x8a42f3487b844a 0x2fd631d890d0b6a 0x2fde0d08229036d 0xe425fcc41908b5))) (q (q (w 0x22325fdc3a7092a 0x65a5fec2eb05da 0x2ffe2a8855503f2 0x2d2a600c5250e81) (w 0x5643b34b4b8ade 0x30160ab877a9807 0x301e16a867b0c75 0x2b860e4890d15c1)) (q (w 0x302605a80bd0d31 0x2ede25d842b176d 0x302e2b885791011 0xa0a606c8b90f5d) (w 0x722607c0ed107a 0x18dc31981e70542 0x1cfe39f826a9823 0x4aa590c42b1641))))) (q (q (q (q (w 0x7c5934c138912 0x9ac13782450492 0x2e2c36e4c15886a 0x8441f285c49717) (w 0xa1401f845a982f 0x1c4c30f4c1981e2 0x307617c8b1e9837 0x2242070c0e11335)) (q (w 0x840da4891820a 0x2a40844c1f830a 0x308614482b30346 0x11624ddc1a91375) (w 0x10c097486990d2 0x308e30482748087 0x309626585970c69 0x18e2613c5b10f5d))) (q (q (w 0xc64255857b056a 0xffc0ac850f0bb6 0x15642394c29843e 0x1bc438a45598c16) (w 0x19ae33586108e2b 0x2bb2615c3fb0a1d 0x38c2394aed8342 0xafe15f8bf2985b)) (q (w 0xdba617c8eb0b59 0x4a2618c55f07ba 0xa22619c0fd00c6 0x7a42cb4c3584ae) (w 0x12bc5384c378776 0x30e6300844894e3 0x147261dc4d50c6d 0x186c2fe4c3d87aa)))) (q (q (q (w 0x31061cf84b4987f 0x2ad41df85f311fd 0x31161f3850c9887 0x181c22e89c710d1) (w 0x1384147828901c6 0x311e0348130938f 0x17ba017c02f06a5 0x27ca624c58d0812)) (q (w 0x11d450849f38996 0xb544574c4b884a 0x313e1db8354989b 0x2e22628c0510711) (w 0x19946134b898cd2 0x313633d8c4c984f 0x2ab2629c5691361 0xebc5df4aad8ad2))) (q (q (w 0x12fe25f8700977f 0x2a32380c56714d1 0x2aa442b4a698ad2 0xf2627383c890af) (w 0x2fa22efc66f0bbd 0x10a45744a8d84aa 0x2b0e1cf8ac295d3 0xf225f4c4e11029)) (q (w 0x15a43ba43c987d6 0x5fc54d4c558ee6 0x12b4257839098af 0x2f2e2678bca98b3) (w 0x135406f82db13a5 0x316e1dd859693a7 0x18ec62ecc37029d 0x318638e85fc98bf))))))) (q (q (q (q (q (q (w 0x24e2631c17904d9 0x199c4794c658832 0x31a6255843898cf 0xba635c3b50c75) (w 0x302462c4c6d8766 0x116a637c9390876 0x31c61af842101ce 0xa02246c48d0a2d)) (q (w 0x154a639c293052a 0x24260f981f11212 0x154263ac0630019 0x31e62908c7786be) (w 0xe0c63dc4171459 0x3b408c4c7d88ae 0x32061038b0698ff 0x18ea641c6210c15))) (q (q (w 0xe62642c58f05b2 0x155a643c4bb0996 0xdc0cb4c898076 0x18c0d181b49917) (w 0x1bbc39984ea991b 0x32462be8532991f 0x16ba649c5f70672 0x1a9405f4c9583f2)) (q (w 0xf041c34c978d12 0x2be264cc359124e 0x1e6a64dc0d9030a 0x15dc4014c9d931a) (w 0x2d0c3d14c9f8af2 0x9545d2800c9943 0x328e11280d904e6 0x9cc12a819f0019)))) (q (q (q (w 0xb3464d8ca301b2 0x5fc13982530392 0x326e06c82cd04f2 0x160a4d4c9a90ac9) (w 0x17dc29b853303ae 0x30f661e85168b07 0x3b407780f1192d 0x125c24d8508992f)) (q (w 0x7bc0fc85d89947 0x2d6e2f98b5a994b 0xe62653c47517c1 0x6944ee4ca989e2) (w 0x17640e98a5093bb 0xec07a4cab8baa 0x191a656c2830502 0x1922657c61b09ca))) (q (q (w 0xd1421d483b9076 0x1394273888c9963 0x32d62bb83829967 0xe62413c247104d) (w 0x1122205c40b080a 0xe7c2854cb78c0a 0x1b540cc4cb98a1a 0x15a43e34cbb8d2a)) (q (w 0x1bc43964cbd8f8a 0x65a660cc41197f 0xa32661c6950daa 0x14945144cc59062) (w 0x29605284a89453 0x2b84301819d0519 0x6740e44cc78c72 0x33263018625051a))))) (q (q (q (q (w 0x4ba09dc13b0299 0x1b440cb4ccb80d6 0x139c3264ccd8dba 0x183e23d860e999f) (w 0x306a668c3f90bb1 0x2a3e2fe8a8f0932 0x306e0068063025d 0x2dd65ba88d991b2)) (q (w 0xe0a669c52116c9 0x26ca66ac3e906b2 0x128c1cc49b38582 0x335e0b3832e8947) (w 0x11b6216810308d9 0x6c21d9c3b318d5 0x1472635c1b70046 0x53a66cc17108fa))) (q (q (w 0x158a0f4c1e903ce 0x4044824cdb92a2 0x9ac00d882e99bb 0x1cc0434cdf84d2) (w 0x14e2115c0650456 0xcf42bb843b04ce 0x139c1ac845699c3 0xd84604871c99c7)) (q (w 0x5dc1344ce586be 0x69c1b6856099cf 0x137c26d871699d3 0x33b60f985aa99d7) (w 0xa3c3aa819d1245 0x33c645c866099df 0xa0a679c33711e9 0x159267ac24501da)))) (q (q (q (w 0xbc29f4cf7834a 0x33ee022836e99f3 0xa3267ec1f90331 0x2ec08c4cff8202) (w 0x340e1ab85629a03 0x253a682c0ed17dd 0x15944a7c29106ae 0xa142fd868a9a0f)) (q (w 0x342e06781289a13 0x143a686c0ef08b1 0x4040974d0f8956 0x138407688ee9a23) (w 0x345631782809a27 0x345e0768a610d15 0x2dca653c425194d 0x1b6268cc4c7084a))) (q (q (w 0x10f268dc6cf03aa 0x76429a4d1d84ce 0xae43714d1f83aa 0x208c40a4d21856e) (w 0x26e61af89b89a47 0x275e1b380f113ad 0x208a692c157062d 0xdc24fdc0e313f6)) (q (w 0x167c4464d27809e 0x34ae19e886c9a53 0x28f2696c17504dd 0x3841aa4d2f8176) (w 0x15f44464d318c12 0xcf421d4d338afe 0x33d269bc0bb1a6b 0x1645204d3985be)))))) (q (q (q (q (q (w 0x34f60588b1a9a77 0x1c6269fc0e5022d 0x2dc6314d418d32 0x14dc59185329a87) (w 0x351605888f49647 0x351e27185a50c8d 0x352605d833d1479 0x143a6a5c249149d)) (q (w 0x35361f883890746 0xfc419c8aab0a1d 0x16402a8a949a9f 0xb8c5634a958446) (w 0x207408788449aa3 0x35561d085849aa7 0xdba6abc2b50c75 0x8741894d59809a))) (q (q (w 0x35760e985d49ab7 0xce41c14d5f8bb2 0x358e257850e9ac3 0x359615b82191119) (w 0x3b401c80371a11 0xa6e14d81369a13 0x176a6b3c6d90d9d 0xf141c14d69873e)) (q (w 0x359c0cc4d6b8782 0xba417186e09acf 0x26fe4df88349adb 0xe426b7caad17f1) (w 0x133c5c04d71878e 0x63c1434d738cfa 0x35de0e682689aeb 0x154a6bcc0d11825)))) (q (q (q (w 0x166c4ce8d7b8be2 0x35fe078868e9afb 0x154a4ebc19513ad 0x32b26c0c1f503fa) (w 0x1445774a4d949a 0x360e0ec85da95df 0x219a6c2c33d1471 0x6340d94867867a)) (q (w 0x362605e868e9b0f 0x362e1e583c10bb1 0x2d7c34c836708b5 0x363e24a8ade9b1b) (w 0x35ba6c8c4990bf9 0x1cb42594d6f86ce 0x1cc425946f18de2 0x116c22b8b5f16de))) (q (q (w 0x106421c843b0746 0xe3e1c784b29b27 0x364c39383c50dbd 0x10ec1d18b6f0966) (w 0x31626c9c4190872 0x140c26f811716be 0x12326cac4190872 0x12360b5867d099e)) (q (w 0x365e31c86190c8d 0x19226ccc16b0f39 0x187c2fe4d9b85ce 0x116c1bb81188c3f) (w 0x367e00b811c9b3b 0x10ec21c8d950a06 0x367421d4d958832 0x153c1434d9d8832))))) (q (q (q (q (w 0x87c2ed4da19076 0x1bd637a82ba9b47 0x143a127c695049d 0x5dc1374da582ae) (w 0x12646b84da78572 0x1a546b6864b0c9a 0x2e363338b8c9ae3 0x36a63be87870f22)) (q (w 0x158a6d5c0d111ad 0xd6447a48d191a2 0x19f419948f5867e 0x1a646b84dad859e) (w 0x36be14c85fc9ae3 0x27fe6be89ff114d 0x7220d5c1ab0ac1 0xa2c6d8c2f505f2))) (q (q (w 0x2a8c2bd8ac09b67 0x9441464aa38c76 0x1e3433288a29583 0xf1c2ea4db58c42) (w 0x186c1c84db7877e 0x36e6326864b078e 0x193430d83c70de1 0x16d42b24dbb8c96)) (q (w 0x23d46728c3e9b7b 0x2d420c833d066e 0x37062d1864c9b7f 0x370e30e82930c95) (w 0x1f344a388550f91 0x371e2d88a149b8b 0x12cc39383590dbd 0x1c4c39046df8746)))) (q (q (q (w 0x187a6e4c35906be 0x372e1ac8dc90e26 0x16126e6c2d50f79 0x133c3fc4dcf874e) (w 0x15162c385449ba3 0x1c8a1c7c38b071d 0x1ea391c4990532 0x21543d1407b83f6)) (q (w 0x372c6d7826a83f7 0x10646e488f50492 0x12bc62c8c090876 0x21561ac8419095a) (w 0x37263dd8a930f99 0x1f242c988b9147d 0x372e3108b370c66 0x374e33386650ff9))) (q (q (w 0x1e7c6e586650f45 0xad46968a189bab 0x161c5ed86791433 0x161c50c888897b7) (w 0xcdc1b088f49433 0x23cc150888e9baf 0x27842a281e1142e 0x2a0c3d0488f8c42)) (q (w 0x19ec3e94a178cca 0xe942ed4dd98cf2 0x1bc41d38d689bb7 0xe426b4cd8b092a) (w 0x29426edc3ed1bb6 0xbec5374ddd874a 0x37863e287d51bbf 0x1f4a6f1c67d0ffd))))))))) (q (q (q (q (q (q (q (q (w 0x1f726f2c6690cce 0x2826f1cde51bc6 0x3bc22d4de581de 0x2b462928ad09bcf) (w 0x116a6f4c2fb0cb9 0xe4435783c501e6 0x2f420c8c09000e 0x17fc29e4007816a)) (q (w 0x1f0c33c87c89bd7 0x37be2df8c669bdb 0xe22529c0ef14a5 0x5c44f44df18026) (w 0x378c3c887ff0fba 0x7cc2d74df38f76 0x36ba6fac5d50bb6 0x2545934daf8496))) (q (q (w 0x37e610a83289bef 0xe226fdc2e50dc1 0x27dc6784dfd8ba2 0xeec0f485969bff) (w 0x53c5668e018c72 0x33c44fb88f89c07 0x944310897304e6 0x2b5a4fbc7c30ffe)) (q (w 0x218e333862110c6 0x53a56bcc510251 0x18847014c519c02 0x5ac43f4e0185b6) (w 0x2ec3c94e03859a 0x381e3bd84391c0b 0x2ec21c4e098832 0x38363d587811c17)))) (q (q (q (w 0x3062707c0af1089 0x384e6048e11848a 0x1dea5a7c187169d 0x8bc4104e059c0a) (w 0x14fa70ac32d0666 0x155a2c5c1830b16 0x339439081910b3e 0xe2c1c684ea99cb)) (q (w 0x10dc6eb845a8717 0x37a420c879501da 0x1dec05986690c42 0x37a626c84db108a) (w 0x19a46cc89e90f25 0x12343c349e9815e 0x113421889e90176 0x37a442284d90c1a))) (q (q (w 0x1ffc218848c93d3 0x183422689e9131a 0xc6c70a448d89b2 0x58c4f4c6690637) (w 0x6e270bc48d1bd3 0xaac43d4e198306 0x133c46e832d0292 0x5c46f180af05aa)) (q (w 0x18946124e1b8ffe 0xabc43d88a5057e 0xb3c6d6887f044a 0xcb417a887a855f) (w 0x21ec51542bf8666 0xafe15f82c30582 0x385c4c68e1b0871 0x36ba246c419091a))))) (q (q (q (q (w 0x12343cb454b8a96 0x28ae4fc84d2891b 0x9cc612c2530605 0x2ec3bf4dad9456) (w 0x95c6104e178f52 0x384a610ccef0392 0x2a245ff4e138832 0xc603880309c37)) (q (w 0x46c34c803908b5 0x10640ab80b316be 0x387e49c879e9c3b 0x369470e839d0721) (w 0x211420c8437003a 0x337c0e683129b4b 0x15340cc4e2184d2 0xa0c14282e50a9b))) (q (q (w 0x281c2d64e2388aa 0x9fc18c855702b6 0x337c71081cd03ae 0x1b820adc24504d2) (w 0x1e7a712c2b70572 0x2ec3d84e2798ca 0x136c6d24e298f0e 0x16441cc4da589be)) (q (w 0x38b605788d69c57 0x116c71182e10c3d 0x325c002809914a6 0xd8422d4099817e) (w 0x187e2908536817f 0x9d60c38c2504e9 0x9d44f886310a85 0xc243cf818716fa)))) (q (q (q (w 0xcd405784d90f4e 0x10646328439086e 0x18846ff4275891a 0x9cc4b988f9193a) (w 0x13642268845015e 0x199c515454384a2 0x27de707827b13ee 0x10645f68939100d)) (q (w 0x9d42a189f71c1e 0x1994447427589b2 0x1e3405d87b68a87 0x106413a8e06911f) (w 0x1d403b859693ef 0x26203bc14f0c72 0xe4435486d11c26 0x137c20c8ceb0e26))) (q (q (w 0x150c3d146a989b6 0x7419b86a88a87 0x43420c8439086e 0x1aa624689f70f2a) (w 0x172515c2750f25 0x31966c58c99043e 0x2fa6ffc5990cbd 0xae436e40bf81e2)) (q (w 0x339422d815b056e 0x12742fe8e230e42 0x1a3c3ac8c65191e 0x914709873d0716) (w 0x1b5434486bd0d3a 0x2d420c8e110d2a 0x1e7426781fa82b7 0x14a4515815b1ba6)))))) (q (q (q (q (q (w 0x7435487951c4e 0x10642468439086e 0x56e3d389f7021a 0x1e7a0fdca170f45) (w 0xe2e19a83430a86 0x23cc22d85991911 0x1e8c0fd866506ce 0x13643c9838b000e)) (q (w 0x10dc42284db04f6 0x1d9a1c5cda50832 0x143c1ff854382c2 0x1ac09843ff82a2) (w 0x10c44988c030912 0x2bc27f860d089a 0x38241c5884507fe 0xffe486885c8717))) (q (q (w 0x1af633386a9899e 0x1aa24fbc2b91119 0x1e743338a3f0602 0x9d424684d90716) (w 0x2a820adc7a702b6 0x3b405c811b1a12 0x387213ac7bd0f02 0x9d43bd838b8172)) (q (w 0x140c24a84ab10be 0x56c26f8c59095e 0x123642f879684eb 0x2b343b38c290f45) (w 0x1aa631082db02c2 0x2df47004a17891a 0x2bc50b82db1457 0x9d60ad84ab04ea)))) (q (q (q (w 0xa0250bcd950f01 0xb842d783150a96 0x15ec37185d50496 0x221c31c8219043a) (w 0x36543bf8db505b6 0x1064310885f142e 0x316428185010956 0x125426f87130eae)) (q (w 0x28aa2a5c15b095e 0x123416d80d10d52 0x56c25582750a96 0x340d1828884eb) (w 0x24944a6817f1172 0x152e12882db1242 0x36342d7427584ea 0x1ca40f980b90166))) (q (q (w 0x1cf42ea8d690876 0x13ac1cf83a30e6e 0x259c2bd83c50de2 0x228c6d486391ba6) (w 0x1254255841905b6 0x1e54310827502b6 0x10ec6f88098910f 0x1ce435386d3091a)) (q (w 0xe7c1d187330e6e 0x12ac20c8c8f09d6 0x1e54086815b092a 0x326204cc88704ea) (w 0x22fc068812900a2 0x2641e28bf901c6 0x2ed204cc88704ea 0x9d43ce448d830e))))) (q (q (q (q (w 0x1a9e45c8b1e84eb 0xc0445c88f9112d 0x12ac43182748da7 0x1e4c04c84d902b6) (w 0x9d6338831a8133 0x304218dc66707fd 0x188432e83ff8602 0x3f444f48638cce)) (q (w 0x8a411981c8910f 0x294c14d8de4912f 0x9b421d801f0d1e 0x106470882451c26) (w 0x97c702429b8d76 0x1aec6ca877a8d77 0x3b46ce46bb8132 0x1aee35d879c913f))) (q (q (w 0x21de43b8a2f0f2d 0x228e6ea8d6f03f5 0x176414981fd05e5 0xbce10f88390632) (w 0x24860b087671146 0x16fc2ea890d1109 0x221631086610b32 0xc5c18a81cb1ac9)) (q (w 0x22144b3c2df1172 0x1e841b38382910b 0x140443b88a3110a 0x30243ca84350a06) (w 0x316425787170536 0x26435d849509be 0x285e26c815b0956 0x92413582b7151d)))) (q (q (q (w 0x10ec1a385210d1e 0x1c5c14d87949457 0x125426f8c59095e 0x7ea517c09902b6) (w 0xbcc0fdcdd51456 0x10640b089210ece 0x1bfc28185010956 0xa6c5178877142e)) (q (w 0x137c62c84af0e2e 0x1aec0ad84950132 0x38c4f242f389b2 0x7ec44287a11826) (w 0xbcc20c8a170c1a 0x12bc38b829b10ee 0x137c62c84950132 0x56c25585010a06))) (q (q (w 0x1aec5178431089a 0xd9c4c4492189b2 0x228c44287a11826 0x113421882f31242) (w 0x1404255860d0832 0xa6c51788770a06 0x137c62c84af0e2e 0x1aec0ad84950132)) (q (w 0x259c0fd42f389b2 0x33c0068033110e 0x12ac20c82f30186 0x28bc43b8a170a06) (w 0x316425787170536 0x1aec0ad849509be 0x7ee3ce809909b2 0xe8c39e8c090875))))))) (q (q (q (q (q (q (w 0xbce24a8c8f09d6 0xe3c398829b0e55 0x1064708849505e6 0x21de0b587968d77) (w 0xaea442c2750f2d 0x57c1238083039e 0x9b413786f90d82 0x7c00c8731023a)) (q (w 0xf041e6838f002e 0x364c00082f30876 0x2640ad84190176 0x7fa00cc1fb09fe) (w 0xae436686930336 0x91c2a88311061a 0xf141e683cb0e4e 0x474136832504de))) (q (q (w 0x7c00086f10966 0x646c983a3002e 0x10643bd80bb0876 0x13fc04c815b092a) (w 0x5ac13a401983f6 0x57e6ef87968107 0x66e27f88bf1109 0x62179cc010fad)) (q (w 0x22fa0cdc1fb0336 0x373c2ea432589fe 0x1cb41e5821d0e92 0xcf425986f11ad2) (w 0x125425583a31b8a 0xc6c6f787c6879b 0xf9c1e6838306be 0x12ac26c86670a32)))) (q (q (q (w 0x640cd832509fe 0x1364431815b03f6 0x660ad81fb0956 0x56a0cdc54d0bf9) (w 0x640fd84ff0d76 0x61c4a640198132 0x6600c87a68133 0xafa0adc52117fd)) (q (w 0x61c03b41fb82d6 0xb6c13982790c06 0xc6e071881c80ef 0x2c9a192c9e90f2d) (w 0x142c00e803d1aa6 0x211404a843708ae 0x1ef21e6c419103a 0x1536255885f0a96))) (q (q (w 0x15343d582d5109d 0x1dfa2a6c3cd0956 0x367c21d454b8a96 0xe2e20c838b16be) (w 0x31622a5c54b0ef9 0xe2e1c5850d077e 0x207422b854b02ae 0x6420c83cd0a9a)) (q (w 0x8941178c20879b 0x33ba2a5c2fb0656 0x19a42a582d30636 0x11343bf82fb0c42) (w 0x97c20c8e0d1c16 0x19a416a854a8a9b 0x1aee3bf87810c42 0x106422b80eb11e9))))) (q (q (q (q (w 0x2ec40e843b01ce 0x12b420c844d0d76 0x641e6854d095e 0x1aee05e8df68a9b) (w 0x106422b803d108a 0xdcc43646c1903a 0x14341df8c591812 0x2152431c41908ae)) (q (w 0x30144314885867a 0x106422b803d0d82 0x641e6854d103a 0x55c1c58e0a8d83) (w 0x153440e84570d82 0xe2e00c8419079a 0x1dec1e6c0ed1039 0xe2e00c838b0a9b))) (q (q (w 0x210a360c8b919dd 0x77c0d748638b1e 0x1c8c2fe48a383ca 0x31ba391c6990a5e) (w 0x215642a8359110a 0x17aa442cde90715 0xb1c47c88970b72 0x16343198635075e)) (q (w 0x106442a48f58c42 0x2216442879690ab 0x9b41358c630e45 0xdcc21b47238876) (w 0x248620c84570a12 0x35e2431c66510c5 0x1e4c27f860d0d52 0x24842558431089a)))) (q (q (q (w 0x221400c881d01c6 0xf435d438b8716 0x2152442c4570d53 0x106422b881d007a) (w 0xe2e00c89210716 0x220a0f0c1e10c75 0x2d3c4a34855842a 0xd5c22b4883866a)) (q (w 0x26265c985da92cf 0x1e4c1c58b8d0f39 0x1fec60087f893d3 0x28ae1c5879c942f) (w 0x9d2517c2b919cd 0x28ac1c587971b32 0x2a3e05d86ba84eb 0x1064566c457007a))) (q (q (w 0x2c7e4f48019103a 0xcf43d08c010f3d 0x10ec22b835706be 0x6458f87950832) (w 0x2d3e00c854d163f 0x24325c6c25917c9 0x149443985610342 0x4343544b93899e)) (q (w 0x16c411985e68d53 0x317c1558c2697f3 0x308648681c90292 0x66437082e11215) (w 0x18ec2c78c5e98cb 0x31940f6890d1842 0x1e845c9879f145e 0xd7c2678667048a)))))) (q (q (q (q (q (w 0x1a34367869506ae 0x2bc05a803d017a 0x106422b86a9117e 0x6413a881d1456) (w 0xe2e5a7838b13d2 0x1c8c00f82b9105d 0x914077887d04d6 0xe2c21c843b163e)) (q (w 0x9d440e8457007a 0x1e9c00c841913d2 0x9d61288be48033 0xe2e1728219062d) (w 0x1aa65f286070e81 0xe42391c1f50331 0x296465c8b5f077e 0x138408780b90a1a))) (q (q (w 0x23fc270881d0ef6 0x14d24f4c4190032 0x331c29081750af6 0x1e2c3c48a9b18ae) (w 0x1dfc166809904ea 0x338c19f8b610f02 0xe8c270881d01c6 0x10e425684ab0876)) (q (w 0x1e4c00c841913d2 0x1e43018880859b 0x53c139807702fe 0xb3203bc81b04f2) (w 0xb3600c84e10a9a 0x1c5a2a6c1a50511 0x28c00647618ec2 0xabe33e82ae9037)))) (q (q (q (w 0x1e5c1668d990f3a 0xbb40cd42cd8f26 0x66e14182850c86 0x220616789d11131) (w 0x7ea4f4c897036d 0x1a1470141fb8cfa 0x64270879c9457 0x138442d82ae9537)) (q (w 0x216e1668a9b0032 0x1e5a54dc57b0a71 0xb3242dc79310b6 0xc6c6094b1f82c6) (w 0xabc306844d0862 0x344166885b163e 0xb363c98797059a 0xc6e3db88490bcd))) (q (q (w 0x16ac21b821d1ad1 0x1a3436c8759068a 0x66436786d70dde 0x153c0fc824b007e) (w 0x116c41d8283050e 0x4c1c2485b8832 0x33ca58fc33f0876 0xfcc6f84b4f867e)) (q (w 0x1d641a285ab0876 0x1b3c36b86ef0d1a 0xf1c2a781f90332 0x3bc3268d150c36) (w 0x115c01e82e710e2 0xd1600c881d0832 0x2e4e05980b90d31 0x133c03b867913a9))))) (q (q (q (q (w 0x235c3ca49d585b6 0x30861d186f09827 0x139c27284e110b5 0x216e00c82e714a6) (w 0xb3442d80ed0ef5 0xcfc5af4c659826 0xe8c1c8877b1b3a 0x10ec27384e5108a)) (q (w 0x31be00c8419015e 0x32263c58c010f11 0x1922632cc6f18c9 0x27542444c6f8b46) (w 0x10c41c480510262 0xe7c3068419089a 0xe124eac8bf0de2 0x32661b0845b006a))) (q (q (w 0x1394270843513a9 0x331e632801909ce 0x10dc441c8d71105 0x10ea46bc419198e) (w 0x106446b88839106 0x10ea46bcc6501a2 0x10645a78b1f192e 0xb3400c82e714a6)) (q (w 0x235c42d845501e2 0x6416684e509ce 0x16ac2e6853890b7 0x17f46dc81fd0e42) (w 0x1ca41c68499195e 0x10dc4ea83890db6 0x1aac35786b30d2e 0x3cc19f80130036)))) (q (q (q (w 0xd7c01e8aa7164e 0x338c40e809508ae 0x216c08680190832 0x1acc07945cd859a) (w 0x2542e6892118b2 0x216c40e8457007a 0x6420c8ce3021a 0x173606884191106)) (q (w 0x106421d80af1825 0x1dfc13a878a8d5f 0x1b6e38e8c3e8d67 0xcf46eb8b5f049e) (w 0x1acc35780e7067e 0xf40718aa706be 0x216c40e841908ae 0xd142e68019059a))) (q (q (w 0x93e3c982cd10b6 0xb3660089b71451 0x1e7c54f81750369 0x1443d081a51802) (w 0x116c4f2838906ae 0x10ec00386bb073e 0x139412784191932 0x10ea003c10d0032)) (q (w 0x93c12f84191c0a 0x1abe2ee85628b9b 0x10dc2e680070f29 0x22fc09440078832) (w 0x95c4f445cd815e 0x1aee0eb82688d67 0x1c8633c84030a31 0xd5c394cc010f41)))))))) (q (q (q (q (q (q (q (w 0x216e071845b13ca 0x139c27284e11841 0x1e8a441c0070032 0xf9c1fe85190cf2) (w 0x14403583870ece 0x2d42e68dd7099e 0x387c42d824f108a 0x136420c8883117e)) (q (w 0x1c00c84e509c2 0x1e5400c84e10f3a 0x17362d185d6800f 0x220c20c8e0b0ef5) (w 0x1f5a003c24f000e 0x216e0d2884583f6 0x2c9a441caed1821 0x2b3421d48d7807a))) (q (q (w 0x1c1278419103a 0x9243718c609243 0x186c60a8b270572 0x10646dd86df05d2) (w 0xcfc553803d0746 0x2f7a4eac35f067a 0x13fc36f885b0c36 0x2cdc2c38dea90b7)) (q (w 0x2d7c5678cae93d3 0x36ec4ea86df05d2 0x1b7e1af833f0746 0x9bc566c1d70bb5) (w 0x4746b8830d061e 0x36ec4ea86df01ce 0xcfc1b98ce306ee 0xf41d184350032)))) (q (q (q (w 0x1c40e841908ae 0x1b7e27f8373849e 0x216a168c2f305a1 0x106422b80e306be) (w 0x1b6437d82ee85e7 0x207436f82f290b7 0xbce49080070032 0x1b7e635818d0361)) (q (w 0xae4124817d04d9 0x316460a8b270d96 0xf421a824f06e6 0x338c19e833f103a) (w 0x1c20c84570032 0x24c4e58c1a86e7 0x38c0868b2702c6 0xd7c244837305a2))) (q (q (w 0x18342268431067e 0x4341798921086a 0x106422b803d06ae 0x2e0a168c007103a) (w 0x2d8464443738cf6 0xd5c1af8a17095a 0xcf420c845719c6 0xbcc16883a3067e)) (q (w 0x1e5400c80071242 0x1c442881c85a3 0xb4420c84391c16 0x7540be4007849e) (w 0x1c746708ce685a3 0xbac36c8bfb0bfa 0x1b3c36b81f50c86 0xd7c0cd82850506))))) (q (q (q (q (w 0x139c122841908aa 0xbce1cf83828337 0x3bc34c8b4f0722 0x38440cd845b163e) (w 0x139412780070832 0x14e20cdc01909ce 0x1b7438e857f02ee 0xbb417585fd0b56)) (q (w 0x1bc46dc861b195e 0x193238ec759048a 0x35da442c90b19fa 0x1ec36e8085039e) (w 0x17444282ed05d6 0x1c741cf83a90712 0x1afc34e86cf02ba 0x1a3c344868d0d46))) (q (q (w 0x91421d80bd1c26 0x641af8ce3068a 0x3bc20c8e11124e 0x1ee003824f103a) (w 0xcf45a786990db5 0x338c1af807b067e 0x106470882450032 0x93c40e80ef124e)) (q (w 0xa6c38b407b800e 0x1ec62c84af095a 0xf3400c841919c6 0x1ee0cd8007049e) (w 0x6427284e7169d 0x10e405a8e11086e 0x93c003841900f6 0x2146df8926810b)))) (q (q (q (w 0x91403d84370872 0x93c00c84191c22 0x30c42b04007800e 0x1ee4db855e8033) (w 0x115a042c0070f49 0x3ac34a415d8eba 0x4c00e8a368337 0xa3c10789b6849f)) (q (w 0x27d214dcbe51062 0xd1612889731b66 0x280a165cc1d0595 0x334c3d0439f89b2) (w 0x1a8e33a848a8753 0x2172165c2510595 0x33ec0db46bf8cc6 0xf740e482330db7))) (q (q (w 0x20c43a0820f136e 0xa3412b8607051e 0x1c760e5888c8467 0x207242ec183069d) (w 0x16d42af492189c2 0x1a2c586850e924f 0x30aa4e5c0ed02ae 0x19e459b49d582b2)) (q (w 0x273616d89cc9407 0x72250bc5930391 0x5c41574acf869e 0x2c7e1ca84fc961b) (w 0x23e45f989eb159d 0x8060da81b90402 0x1c02194c1670651 0x1a463a4acf86be)))))) (q (q (q (q (q (w 0x7241298b30964f 0x251c21d4b6191f2 0xec427e85129707 0x1d143198393072a) (w 0xd7c38087a297bf 0x641038ba48e03 0x2cc40d086070abe 0xea25b0c2db16c2)) (q (w 0x2d821d4c9cd02ea 0x11341d48b6182fe 0x14fa1d4c79f139a 0x18c613c89f10c62) (w 0x2c9c100c1870401 0xea61d489f1951a 0x1842546c48b0c29 0xb6c4e84bf38cea))) (q (q (w 0x2a32467c0af119e 0x214226843117e6 0xb44ab43a98752 0x32016c5410a7e) (w 0x94c43c49578126 0x23e443cc27304f2 0x247616d891c93a3 0x63260ac3a90f25)) (q (w 0xb543d54c1d8012 0x30ae0fc86489843 0xd4a618cca51975 0x16f46334c3f8312) (w 0x31962928b9c98c3 0x16e40db82090cbd 0x36b416388f9112e 0x2df44f5802c858f)))) (q (q (q (w 0x7244a889269913 0x225c2dc831a992f 0xc6e2e582c9121a 0x20c41ee88970db5) (w 0x6945f286a904ae 0x173610c85cc998f 0x158a669c0550231 0x6941194ce18b32)) (q (w 0x339e2de836e99cb 0x13ac39ac68f0e69 0x660d2801889d7 0x7c51e4cef8a4a) (w 0x30c0678c1a99e7 0xa3c32888308187 0x32067c1a517ca 0x14408e4c1b936a))) (q (q (w 0xe1401b855499fb 0x3596297843a9aa7 0x30d26b7cce50f41 0x33ea18fc87b063e) (w 0x14726b8c5ed0806 0x86c6594d778812 0x35e6695879e8437 0x1e526c6cd350f3d)) (q (w 0xb0470a4d9381da 0x1b446754d9582c6 0xbf411283309b3b 0x33d43ca42fd9b2a) (w 0x58c17e433185be 0x36560ca893c85fb 0x20e2670c35719c1 0x1ad43614d9f82b2))))) (q (q (q (q (w 0xcdc3784137826e 0x221235ac43b0872 0x221634686cf05ce 0x9ac13682b902f9) (w 0x1b16362869e9b4b 0xe626d4c6951ad9 0x87c5a34dad87ae 0x36d61708dfa968f)) (q (w 0x36e650185ff1739 0x2ccc6dc81831991 0x89445241838b0e 0x243444b8bce9993) (w 0x225c5e64dbb8592 0x2f362c38dbb15d6 0x100c6ddc4090731 0x37160ea86f49b7f))) (q (q (w 0x18842a54dd38526 0x21433a879c8a97 0x3754331898c9bab 0x379640e8dd7810a) (w 0x10642268be91add 0x1e540428dd50cc6 0x198c3d38de501c6 0x2fa44424d6f810a)) (q (w 0x379407880ef0832 0x2f46b78dd51bae 0x37be20c843b182a 0x2fa46f7833f1109) (w 0x3c46eb8dd50832 0x30546b78de501de 0x1e9c04286770f2e 0x2b9a442c0850cc6)))) (q (q (q (w 0x1842573caed121a 0x1bc2442c085110a 0x243431b4d6f87e6 0x346e68d81989bab) (w 0xe226ebc2031149 0x38c4ff4de587e2 0x2e244104def88b2 0x28fa6f8c65d1713)) (q (w 0x37de310865b07c2 0x1e5a6fdc58f1041 0x28143174e0192f2 0x15bc3d14a058486) (w 0x128e1dc84a29c07 0x1e92042ce010109 0x37ec2f34e079c02 0x283650685b1184e))) (q (q (w 0x38264028575101d 0xcaa705c3b306a5 0x21ec0db4e0d844a 0x38562df8b409c1f) (w 0x9ca70ec5bf0abd 0x382c29e4e1f818a 0x14945ce85870312 0x1e8c2188a1b1c17)) (q (w 0x28347058a129c47 0xebc1eb84129c4f 0x17bc2f3817102da 0x8ec2c388890666) (w 0x388c605878b1002 0xdba209c5790aee 0x161c1e98789174a 0x16d42f685e719b6))))))) (q (q (q (q (q (q (w 0xb4c4a8823b0582 0x11343d18e238586 0x15e42bb84130f42 0x383a209ce07010a) (w 0x19ec3d14e2f92a2 0x21470384130af2 0x104e10385c4810b 0x278425585ff1235)) (q (w 0x1a48dc5871112 0x2160428e070ae2 0x1582718c2071375 0x36c4144407b80f6) (w 0x9440d28c571c67 0xb4c4108e149c6b 0x165c31c4e158582 0x38e662b8db09c6f))) (q (q (w 0x22da71dc5f11339 0xe6245bc2bf128a 0x332419749458806 0x1a4449387a0865f) (w 0x22642ff8625060e 0x54431e850b0956 0x8ec1958e3910fe 0xbe617c8e0c860f)) (q (w 0x20a2348cd99057d 0x128a664c95305a2 0x213c437865d1bee 0x1f3450586211712) (w 0x2df46e888809417 0x2ec44f4dd1815e 0x38f604287931c1b 0x27a236fc19d0dbd)))) (q (q (q (w 0x1064436833518d2 0x22de6d888b69c7f 0x39060ce8d2d0361 0x227c1e684e11c51) (w 0x15b440043cd821a 0x16d4160489f9006 0x8ec705ce0b0bce 0x289c3db87b51092)) (q (w 0x289e2c38e0a9093 0x382e11d87c50f8e 0x38c6638e3f1001 0x382c15f8151022e) (w 0x22da714c44d0862 0x1f2429282cd10ba 0x18f47148c0b193e 0x1c2bc85770ae2))) (q (q (w 0x15c442480bb1c1a 0x381c00385790aee 0x1b6a45bc0850862 0x28a40d28e310b82) (w 0x149454e8741059a 0x15e46058c9f079a 0x19ec33e8e07000e 0x18f4042844d116e)) (q (w 0x8de5758236879b 0xc1a36dc1871911 0x20ca183c2cf09c2 0x5443e283071ba2) (w 0x200c400887f1c6a 0x15e416784310db6 0xc1e00385710aee 0xc1c33d86db193d))))) (q (q (q (q (w 0xf341678e07000e 0x2032183c0850862 0xf367138e0b0a96 0xf34505854b1021) (w 0x214086844d1c7a 0xc1c55485770ae2 0x10c470380070af2 0x390470587c8879b)) (q (w 0xb0c160887b1052 0x212405d83cd056a 0x2aa42bb8571010a 0x381c0038579060e) (w 0x177c40140858862 0x21416786db100e 0x381c00385790aee 0x2163cb8431060e))) (q (q (w 0x3872183c58f17f1 0x157a1e6c1c912a2 0xe640e489510b82 0x10da36dc6230c4a) (w 0x130c31b48498956 0x22de2c781c890ff 0x17fc3128ad30c76 0x16341cc4aa98c6e)) (q (w 0xb742dc8c0c95d7 0x63c6704bf9921a 0xe641ea85e49913 0x135c26183030b72) (w 0x161c3e6890d0592 0x30342df890c8bcb 0x381e2df8c0c9ba3 0x38922e2c5c50f5d)))) (q (q (q (w 0x189450b4e0b8d2a 0x164426b8632942f 0xe861d08a509c1b 0x1d1270ec2471119) (w 0x285c31d4e278762 0x171250bc90d0c6e 0x37dc65445c59bee 0x389e71386329c53)) (q (w 0x24340e485950c75 0x164c0f0834e9c63 0xd3e10c8e2483c3 0x26ea71ec4cf142d) (w 0x167469449bb8b7e 0x38a6714865c9a53 0x3372070c25101c1 0x11d468c4cdd88f2))) (q (q (w 0x2b263338ac89a33 0x3122649c5751925 0x74c53f4c498cf2 0x28062b68a0094ff) (w 0x283247ac66511e9 0x19945fc4a0d8cde 0x30961288c2497f3 0x1da484c1911211)) (q (w 0xbac563407785b6 0x152e334854a9c7f 0x1b6a18dc6650635 0xb6c44946db8bfe) (w 0x2ddc0048b0e9c83 0x18e430484490a76 0x9e426a82730c06 0x267a5bbc2db01be)))))) (q (q (q (q (q (w 0x15ac63c46758cea 0x8ae0b6822a933f 0x157218dc2db0635 0xe842ec4c7987a6) (w 0x18ec31288b68743 0x390e48688b78c6e 0x2212722c1871739 0x33ba723c8110aea)) (q (w 0x472672cce501fa 0x39260a98cef80b6 0x1e82725c9750f45 0x15bc226863d19ca) (w 0x1854245879f1c96 0x1e542188d2b089a 0x2ed2726c88517e6 0x1b0c6d2455b8ab6))) (q (q (w 0x3bc21d833f0d12 0x1064122881d01e2 0x9b240ec79309c2 0x1fec122855b02ea) (w 0x15bc40e87f90f62 0x21472684191c96 0x2fcc44289711a56 0x20764ba8e468ab7)) (q (w 0x18c430a81250d45 0x49610081870c22 0x35e2100c81d100d 0x156c218844d024a) (w 0x188c25d8bde8ab7 0x156e2ad87a48c63 0x18e2351c6030521 0xf746ac481d8bfe)))) (q (q (q (w 0x28a46008cc717bf 0xcd46f586389a57 0x15d460a4d598956 0x35e60ec85d6982b) (w 0x2b82533ca6710dd 0x16f44c74deb838e 0x38142ad498f8a4a 0x1cee2c8873a9c0b)) (q (w 0x38142268ce50f29 0x1e7c3d089710c7a 0x184433987a30aea 0x221430886731c06) (w 0x33960358766910b 0x367c07185430252 0x1e8c3ce82e71242 0x156c05780850ce6))) (q (q (w 0x38144b88611110a 0x2a32243ce05090e 0x2732442c44d0862 0x11344ba880916c2) (w 0x24842ba83a89243 0x10c422681250f3e 0x10645f48487110a 0x10c422681250402)) (q (w 0x1fe2100c487117a 0x25d410087fd182a 0x97c218844d024a 0x233c2ad4125890e) (w 0x4963d28125090e 0x80610e82190dc5 0x10644368d590871 0x121e18689588753))))) (q (q (q (q (w 0x23fc68a8c890c99 0x212431c455b89c2 0x259c2ae48498b0e 0xb9c2ad488589b2) (w 0x2486303828a919f 0x199461383071171 0x16c44428b7e860f 0x10643d386210cca)) (q (w 0x12ac1ba8436910b 0x115c1ab8aed1822 0x19946138b7f09b2 0x106444285ff0f4e) (w 0x2032442c125000e 0x1e824acc8070ad2 0x22143cf80070ad2 0x21d43fd4967824a))) (q (q (w 0xa4416f864c90eb 0x15842b186070b32 0x23fc22c835701c6 0x2a363fc897189c2) (w 0x1f125b0c577000d 0x10645b087f9119e 0x6945b08a8c97d3 0x2144b3841917d2)) (q (w 0x286c0034967824a 0x15c44004a8d824a 0x23fc46b845896c3 0x1e9a467c4e1119e) (w 0x6b43af48d797ba 0x161c5a8866515a2 0x2ec467879c835b 0x106443680b5017a)))) (q (q (q (w 0xcd404288850f26 0x2a342c385250a7a 0x161c2678bf48ebf 0x2a343af88858cf2) (w 0x205c7098c588ebf 0x12ac5ee880d0f9a 0x2a3420c886d086e 0x2f470548178ebe)) (q (w 0x384458b8269016a 0x20343e6824510fa 0x23ec2f248cf8832 0x19945ee886f056a) (w 0xcd42a28175119e 0x2a342c38309102e 0x21ba2f2c0850ebe 0x161c3d3866517f2))) (q (q (w 0x17943ce4817951a 0x24ec2f745e5902e 0x21ba40bc319042a 0x17943dd86650636) (w 0xc6e54685870a52 0xf454783750875 0x106427088ff08b2 0x15121bac125000e)) (q (w 0xad419a826f02ea 0x161c20c83a90876 0x9ec1ba879c8753 0x15240fc8cba8bcb) (w 0xf417389290c9a 0x138447f837511de 0x49404280070832 0x6447058e2086eb)))))))))) (q (q (q (q (q (q (w 0xb9c49482451c22 0x17941ba87fb0f86 0x10641d480b5017a 0xc6c3af8a8d0a52) (w 0xe6218dc793010a 0x2f7425d84cb1592 0x1d7c18d8571101a 0xdd60928007151a)) (q (w 0x27a461980f9156d 0x133c0b28db90306 0x15c405786790f16 0x9147088e208307) (w 0x15c43e345e585ce 0xad40c185e5119f 0xea405a80bb1236 0x1c042841906ea))) (q (q (w 0x1d7c5468529024a 0x1ed20c1c31b0cf2 0x1c3af81830ae2 0xc1c5094183824a) (w 0xf8425283988637 0x199456c88f5181a 0x149c4ac8c8315aa 0x1a18dc2510636)) (q (w 0xd5c44143759426 0x106421c84570956 0x19945bf84d9184e 0xea609283750c42) (w 0x33ea1bac3750249 0x27445fb8aed07b6 0x2dfc0578183089a 0xea41ba86210cca)))) (q (q (q (w 0x19943108afe86eb 0xf8620c89ca8753 0x12963c485690f15 0x136462a806b058d) (w 0xf9c287850902b2 0x274411485b90bda 0x10e405783e1094a 0x199443a8cbd0752)) (q (w 0x106418d837512b2 0x4940428309000e 0xddc47f42c78306 0x10640ab886d023a) (w 0xc6c6d584a48637 0x4940038875010a 0x259c16381831c5a 0x23fc2a487a08637))) (q (q (w 0xc6c65e82e71a2a 0xb1c4b3887509c2 0x49404280070832 0xcd416d8848810b) (w 0x61c5ce85450bfe 0x2160c18419010a 0xb1e47c8a630391 0x1e2218dc57716c1)) (q (w 0x35c466d43758aee 0x71c11485b517ee 0x31a464282c70753 0x21433c8419089a) (w 0x70c1d443e18306 0xc6c1f080af13a2 0x60c0928007089a 0x19e45e580850cf2))))) (q (q (q (q (w 0x227a042c183010a 0x17fc31b4183943e 0xb3610782cc8753 0x337a1f0c5790f91) (w 0x1e8a20cc1bd056e 0x151600384a58af2 0x2f0a042c125010a 0x2ad4476412581c6)) (q (w 0x9b22a4c8230c8e 0x5e439f45e58492 0x37da3afcda704de 0x13545c0484985f6) (w 0x213e70a884e90db 0x1d0e31087431085 0x25ba43ac41f11fd 0x220e18a826b05be))) (q (q (w 0xa4244fcc430a19 0x9ac6d881a90486 0x6a615a82d30582 0x23b633c86650ffd) (w 0xd3e18a834f062d 0x3740a748f59ada 0x7342ed491b80e2 0x375c199493b83ae)) (q (w 0x18443d24959865a 0x694067823292cf 0x6402687408467 0x31ac0f2818c92df) (w 0x30143cb49cb8362 0x113411980e3022e 0x2fc40d94a1f92ce 0x2a3610181c894c7)))) (q (q (q (w 0x1d7a50fca1f0f39 0x287c3ca4a8f8432 0x2b565f987a4943f 0x157a56cc3f30ba9) (w 0x2b5450f4aed960e 0x18d40f281b0943f 0xa3c301831d1b62 0xc7615f81a517ca)) (q (w 0x287e50f89790f49 0x9ac55a82e913ed 0x17ec2f9841f1046 0x13844b88aa71972) (w 0x2b56042879893ef 0x2aa656a84d51551 0x47457fc2151629 0x55c3ce4b158632))) (q (q (w 0x2d861378175162a 0x23a44b84b81834a 0x2f2e3d587d30fba 0xad45e58b810f25) (w 0x2aa60d283071552 0x55c18686490ffd 0x83c35180e3022e 0x157c3a08599136e)) (q (w 0x135431b83a90c32 0x188461d4b81834a 0x6945b08ad51702 0x2e0415a8b609703) (w 0x8746b64b61834a 0x2aa45b087929703 0x27dc3d34aa98f2e 0x2c524fbc1a502ae)))))) (q (q (q (w 0x27dc3ce4b159a5a 0x107c2a449f78cca 0x138465c89710be6 0x27dc3d887bb02ae) (w 0x6942a385cb0cca 0x77c26086388a93 0xf342de81750366 0x181c12b883104da)) (q (w 0x77e31081a50486 0xa4445c88a3170d 0x77e31081a503be 0x1e640ef82b51629) (w 0x45c08e80e300a2 0x2143ce81a502ae 0x14940c4893483bf 0x1a1c0ef87929147))) (w 0x287c554860d0a92 0x3bf 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(12,1040455773099319430),(22,1031448573710205077),(23,116561924366501),(24,7231862348606625349765),(33,65289927183388373549236359),(36,13825794191),(59,1080984868995989652),(61,9372026980363782176934),(65,17114603713),(66,712789),(69,515045322516465967765447049350),(71,594278926303732227210487120008),(76,125906699346101),(82,75566055071195379098886291),(86,100067639189659),(95,47834259185671),(97,972865490711134357),(101,117107988676740),(103,1157565307470405782),(112,117110270763141),(146,680113367083835445),(155,161084493742107),(156,1126021967399051411),(157,66498963705999736433688716),(173,88859885128368867582066694),(174,8486312973522206081076),(175,140202632208448),(193,1080990369707925609),(197,12148121733),(205,14942254526617757040644),(212,69822587377238231679934484),(213,1040455772025577607),(214,140203907670245),(224,4648867771589669011500),(239,314458129313504902247368699148752902103060),(240,1153047413856633005),(244,1067474069577007252),(245,1121527164602957921),(251,30239925592079),(253,15101075639),(256,1842034374364053553),(261,56631627538470),(269,2576101254568167140576785053630481),(277,58337533764408135539343493),(281,1157552112190021782),(283,9445818459156521648305),(288,8855301951524280041616),(295,508963939007242245),(314,127005875413142),(333,76775645023125260790448278),(337,117112149426308),(343,123708011618464),(350,274751466596843564),(351,140750441865376),(352,12953559214),(355,1153042463034032300),(357,106115557154997),(358,76775645059171653082669239),(360,1315106070867517444),(376,8412706206641659478157),(377,468425493705179204),(380,1153027620096893103),(382,140754602696857),(385,9445881505702947012790),(387,140203907670199),(397,126459139006569),(398,9445773403368703058070),(399,1157531219388670118),(402,17114071104),(404,869299194305052817),(407,9445723863772936241312),(408,860287590224797721),(418,1144014922813980820),(423,14905478154053499658272),(441,16174817433),(442,1026904286045216792),(453,508942495712141344),(455,191321466445903),(456,224306412503116),(463,1148555356684542047),(464,2292184664968347499241939795312684),(468,140752723869884),(473,140751247286460),(481,468430992672694351),(484,69826572378191),(486,1148544913740611756),(487,1153054008711561404),(488,161084493905996),(496,1080963974248079414),(502,1837530776884428881),(511,9445881521097988890807),(517,123709689569425),(518,8892253978219376681096),(519,8892344075504718184593),(521,1080995317645164721),(524,30225543832836830037950470),(529,14351972260597132320786),(543,72544293892951421138469045),(547,972894631594926228),(564,14966907031),(566,999917878961954963),(579,4538191810746502094868),(582,127008962543797),(593,130307094978766),(594,16107118697),(604,1013431426489106636),(606,9445746396066469306528),(607,1153054010456604885),(608,14832804046),(617,103366375415956),(629,311989907624873321228211896324),(630,12913288357382778961998),(657,213861857525859),(673,10805780496),(674,131949516218453),(677,9408803354027618656408),(678,127006345191602),(684,619042261483807790925434208406),(685,69820151992636555179573303),(705,110016382124033657992216644),(709,132506520928429),(738,9445881515601101832366),(742,4685981960860726730799),(751,140203907358901),(754,29139474219027),(775,16711950551),(777,140754200223897),(783,468430992873914404),(788,140204578291884),(789,1017933926403367090),(791,69825297104947),(792,633902075759124329506327429334),(821,17114800353),(826,16711950549),(831,136905372737751),(833,136904298913985),(836,213856219611140),(837,391858252256043033),(838,216055242866692),(839,218254266122244),(840,140750441865312),(841,213858904293420),(842,222652312633348),(843,3318039),(844,224851335888900),(845,486445941139333188),(848,14941970794892490752004),(849,1130507972356915350),(851,1148518522240229548),(852,127006882062486),(854,3252503),(855,8892398123647311069350),(856,9371635122109512581172),(857,1085468127524077704),(858,3542180232853445001236),(859,3219739),(861,490925348289396781),(862,17114603694),(863,140204444451004),(864,140200014872726),(866,2400521),(867,3252517),(869,3350821),(870,3186983),(872,3252519),(873,1148522920622334100),(875,3350823),(876,216057927548972),(877,138004213104812),(878,217707194990636),(879,8412539555311223431340),(880,222105241501740),(881,224854020571180),(886,3350833),(887,216060075294796),(888,432396697558696012),(890,288263915149049900),(892,3350845),(895,3350847),(896,1080933736470323287),(897,3252549),(898,3318085),(899,3187015),(901,3252551),(902,3285319),(903,3318087),(905,222657145061452),(906,27204004159657838140555282),(907,217709342736460),(908,15052948535398095282194),(909,218259904036963),(910,6382978816356022435886),(911,3318097),(912,8892344075504718569632),(913,1324114369768120326),(914,3219805),(916,125907370434662),(919,3318109),(922,192965498683396),(924,3318111),(925,1148548212477141215),(927,18135842856281024290144260),(928,127008761233591),(929,140754602918061),(930,9445858997602831007948),(932,3285357),(937,77380107919436072361828500),(938,1148518522240204950),(941,2109620692289712716710386317246500),(942,1035926876180766772),(943,30527775292244086690578438),(944,27204041026120539034501124),(945,1787980734951243780),(982,84122639433780),(983,140754603065534),(1034,56631157776466),(1035,633898146602046584692788396064),(1036,104465887043734),(1037,83023128215684),(1038,129757607592124),(1039,779213455983067284),(1040,140200686117036),(1041,69825297276990),(1042,77077323026176458423279776),(1043,382838957635182617),(1044,382838957366747161),(1045,9408812373322977894598),(1046,382835107532316694),(1047,3689546993467687747588),(1048,130857387319462),(1049,391843406298685460),(1050,572024230469492798),(1051,1153061708313116883),(1052,508942496181780497),(1053,572017629976780822),(1054,51682885394454),(1055,9445795936212126179476),(1056,34088551882774),(1057,140754603049180),(1058,1035951621635096640),(1059,140204444582108),(1060,1153061706232504503),(1061,141303955062848),(1062,495453140528439366),(1063,140203236491457),(1064,8302025742199402438809),(1065,314473646348514927369418973228),(1066,105015239254048),(1067,8117432152837407408192),(1068,192970331111500),(1069,2361467000100808409132),(1070,15369781421),(1071,140202498072757),(1072,77077323035185857238147232),(1073,140203907580077),(1074,17114800344),(1075,468429892288667684),(1076,572017632124526614),(1077,572017632124526662),(1078,140753327792321),(1079,140754603049148),(1080,572024229194113079),(1081,140202833838268),(1082,572010485097619526),(1083,15100813376),(1084,103366241140884),(1085,12953534641),(1086,30240126828564),(1087,140754267365564),(1088,1153042463839395988),(1089,55313890563358362293239828),(1090,132506655170785),(1091,104465886814343),(1092,1153054011127726268),(1093,8855126288044705611828),(1094,3320765255823988736044),(1095,8855247886883912065045),(1096,118209782366343),(1097,12617949331),(1098,117110136283270),(1099,16174760113),(1100,1153058958325850293),(1101,990910129817165977),(1102,572008835561603134),(1103,4685909895568966672416),(1104,468429891147554852),(1105,127008962683013),(1106,1153042463503818926),(1107,572019281996005438),(1108,118761551708308),(1109,105015844151461),(1110,1153054010523623612),(1111,140753663271100),(1112,100617327526020),(1113,130857387475127),(1114,12148162708),(1115,1153054010523484334),(1116,140200551833772),(1117,66498779274588898083504276),(1118,2089209),(1119,10805780576),(1120,140752253845613),(1121,132504104698016),(1122,69825498669118),(1123,116010759012502),(1124,999920078253867162),(1125,14832746700),(1126,46733808001044),(1127,1035927977974374454),(1128,8523287566048020906046),(1129,572008835561537558),(1130,118207768879236),(1131,132506520879230),(1132,7969817686545534173316),(1133,572010484829126688),(1134,140750441808025),(1135,571992890495352870),(1136,869298093920936096),(1137,84122639843460),(1138,10268876934),(1139,972865490711019653),(1140,45633759518740),(1141,201766424133708),(1142,141303418437728),(1143,572008834085085206),(1144,16711360596),(1145,140754603065566),(1146,122106193763014764449333280),(1147,15906218120),(1148,12685058222),(1149,32989040255012),(1150,100617461989524),(1151,572010484829143110),(1152,571992890495336480),(1153,125909249663140),(1154,999917878962200726),(1155,382835108740366361),(1156,468430989786751023),(1157,34088551882790),(1158,1548462),(1159,1810638),(1160,122060556427411),(1161,3984965149814021595204),(1162,99515802632324),(1163,12147925126),(1164,1126024165750956215),(1165,8117526762517664243845),(1166,12147802244),(1167,30240126844950),(1168,124807321936022),(1169,100617327853740),(1170,12282404997),(1171,1085494518957334694),(1172,571992890495377446),(1173,124259512500402),(1174,132504104657056),(1175,1026926273861558336),(1176,62128917282848),(1177,136903627808961),(1179,4685909891719534927897),(1180,55531511914578),(1181,508963937866588197),(1182,2140029502323630850052),(1183,414377898519330836),(1184,238708374114467845),(1185,16711868629),(1186,1085491219885859020),(1187,1026920776303419446),(1188,97311141642272),(1189,81915763957782),(1190,103366375415972),(1191,60151070112832410555760727),(1192,127006076666023),(1193,382836208453320729),(1194,869299194304921745),(1195,8993669139),(1196,1153042463839453344),(1197,32989040254996),(1198,55531511914516),(1199,508963939007643716),(1200,117661570228391),(1201,554002134774620228),(1202,1031448573240713380),(1203,2097272),(1204,105559626096665),(1205,508960090381361177),(1206,508962288934977606),(1207,1040455773099319447),(1208,69822218338743176177311826),(1209,99517749108884),(1210,2040049),(1211,1040437078246555702),(1212,2040001),(1213,9445854479158320095366),(1214,62870046267194771252543621),(1215,124258908332187),(1216,16711868569),(1217,4649007398023202455628),(1218,1121528814340014256),(1219,84122438541446),(1220,50176472658614966461202512),(1221,79172421034033),(1222,139644487065687),(1223,1148554809681158351),(1224,1153054011731583152),(1225,69823731201487537983512728),(1226,495453140528291910),(1227,4058752127208035762198),(1228,8302007728900404797638),(1229,99517748904069),(1230,572024230469492830),(1231,60480052568151),(1232,16712081633),(1233,139650863194285),(1234,127008962560166),(1235,117657945956485),(1236,77077544414117043620905126),(1237,972895730301067411),(1238,968374535333134468),(1239,9408965501208202059959),(1240,495453140528439334),(1241,1153045212618424494),(1242,109413689344135),(1243,1144046262788087982),(1244,468430992404308006),(1245,1148544913941913775),(1246,7969808689242353901701),(1247,38387564232378275183771710),(1248,140754267111533),(1249,77380144799408473029337248),(1250,1071983720075149383),(1251,69822476669742844266422359),(1252,100617260679191),(1253,1067478468093411494),(1254,12148048025),(1255,9445602264932722991264),(1256,12148129940),(1257,17181614261),(1258,53332488495121),(1259,468430991934283783),(1260,56631157776406),(1261,896273507364388902),(1262,1148544911525994674),(1263,103366240837765),(1264,1153058959735431356),(1265,8855473099851636269140),(1266,56630687973398),(1267,127008760733831),(1268,1153054011127726276),(1269,124807187701924),(1270,108308875313160),(1271,508963937061052424),(1272,15369412761),(1273,9445746394416463446176),(1274,9371810781190369230996),(1276,1153061705024463029),(1277,6752255998341136670743),(1278,1130504123932049558),(1279,55313890842610679671480414),(1280,4686017992406793510960),(1281,1126032413363544284),(1282,824249999797502003),(1283,544997684566949905),(1284,1148518522441531542),(1285,5192891128091292202964429914841142),(1286,140203907670209),(1287,855784546460950663),(1288,1013428677710069908),(1289,1144039658134380649),(1290,130857387729094),(1291,140752858087598),(1292,77380144817425069285744660),(1293,15301812329),(1294,1026920778719633462),(1295,69821074433423030207324180),(1296,100616522317956),(1297,77380144799411771899838671),(1298,5192915901098764279178310517956818),(1299,77380144826437217417699504),(1300,130857387729079),(1301,132506252222645),(1302,990909030103941189),(1303,454899300049502253),(1304,9261305965378909757502),(1305,103366241173637),(1306,3136320334185749331972),(1307,508963939007627272),(1308,56826191711672146827321412),(1309,1080994217999442085),(1310,382843355748802580),(1311,140754602934462),(1312,1787959290313760772),(1313,15053052130835049431118),(1314,4685972948162437439538),(1315,4169459613798752714829),(1316,1153061709117513823),(1317,4685972947612547407904),(1318,212944427136656475319624056836),(1319,3173083187703512612868),(1320,4021840617514677665836),(1321,47832917008403),(1322,34088551653395),(1323,53332421550148),(1324,572010485097603104),(1325,4501460462632102674469),(1326,106115690905654),(1327,1080994217999442092),(1328,45633893752854),(1329,76775645059157904959242376),(1330,118761551708341),(1331,1153061709118283964),(1332,544994935452770340),(1333,34155991781788153232621605),(1334,69822679752751),(1335,140202632290494),(1336,508960089911697440),(1337,4685981960860727042128),(1338,118209782145156),(1339,69827176046639),(1340,69825296998447),(1341,140203571814588),(1342,4132561614353581309996),(1343,4132561606655657517102),(1344,140203907727582),(1345,1153061708514517214),(1346,167681563672652),(1347,30239858483222),(1348,468430992672219143),(1349,468430992873758767),(1350,105015844151468),(1351,279804976653788186214093979654),(1352,468430992672809039),(1353,106115154485396),(1354,277313379838514087694780465161),(1355,9445881516150924902576),(1356,486445941273698372),(1357,1067410293070004260),(1358,1157525167309062198),(1359,468429892825489444),(1360,230284051016056423103342886916),(1361,633891797970984509971146514500),(1362,9445723863772332064916),(1363,69825297129531),(1365,3837377684776262672452),(1366,544992186538844167),(1367,990910129817288852),(1368,103908211408928),(1369,140754267373677),(1370,572024229395554336),(1371,108312969494662),(1372,216060074876946),(1373,468427692124086289),(1374,105011884277854),(1375,972895727079120967),(1376,100617462005910),(1377,468429892288651341),(1378,572024229395554366),(1379,69826370846779),(1380,140203907621071),(1381,17114505409),(1382,4169432579003291901989),(1383,572019281996062807),(1384,1148550411634647206),(1385,1085494518957400239),(1386,1736791),(1387,48362678163893037057048644),(1388,508967238281003085),(1389,999917329072046230),(1390,314465183056012789434441646124),(1391,50583642480708),(1392,129757137453228),(1393,468429891281420293),(1394,131400163344478),(1395,1153054011261944006),(1396,1026939476591943827),(1397,132507057733838),(1398,76775645023140105942319270),(1399,108311090102342),(1400,1824027674583752780),(1401,1783495277937418316),(1402,999917328869679127),(1403,8523395679381877997718),(1404,106115020128404),(1405,77380661420845722727334094),(1406,9445881515601102094542),(1407,91270471360521),(1408,126452360945775),(1409,8523395679932774531204),(1410,1153061708514369741),(1411,1144046262788169902),(1412,15053002578593220976646),(1413,468427692862636064),(1414,123708011618457),(1415,130307430326404),(1416,96768164429861),(1417,3837386691975785865248),(1418,50172819860981809840070676),(1419,463906499438460975),(1420,463901001544548359),(1421,2089231806845254059076751080964100),(1422,14462814868921438027822),(1423,1144036915261587661),(1424,1148538315999994054),(1425,88255422209552704338296836),(1426,119859250946199),(1427,10268852361),(1428,53332622385169),(1429,88859811269309688327757847),(1430,571992890830938144),(1431,104465885880343),(1432,103366241173657),(1433,1126032413833306332),(1434,1013428677709955220),(1435,1153058959735431388),(1436,468429892288561160),(1437,69521536635570077949935753),(1438,7969817696441138839687),(1439,1067410293070250052),(1440,140203706032318),(1441,62128917299232),(1442,7969961822626344386713),(1443,4169450606599229415441),(1444,126458804101254),(1445,62129319985231),(1446,972865490711117959),(1447,3320796782121629925382),(1448,129757876101284),(1449,720660063086321797),(1450,129757876101316),(1451,972895731307823254),(1452,1121527164602982497),(1453,572019281391935567),(1454,4132561614353581309989),(1455,1842020078028251140),(1457,9445881489759894208685),(1458,468429893161099300),(1459,1013430876867567764),(1460,508963937061117969),(1461,1153051262080164028),(1462,7969961830873688367239),(1463,52232909922324),(1464,1126026915805282482),(1465,990910679573217413),(1466,972878135564640402),(1467,1745077),(1468,436884899660742676),(1469,1126036810805813429),(1470,125906699329684),(1471,9445881521099398504670),(1472,14905541230836763320369),(1473,8412534999478484516884),(1474,140754267373761),(1475,137454792908988),(1476,140203102052543),(1477,3689610048812018343940),(1478,127005875159187),(1479,77379554490087314904318097),(1480,140204444467390),(1481,1842018978516606982),(1482,9408879927867479834831),(1483,8302007727800557535380),(1484,999917878962176135),(1485,1080994217999245484),(1486,132506520928420),(1487,132507057561732),(1488,17593863946257),(1489,81917643235378),(1490,96768164569223),(1491,118761551708313),(1492,14430150809),(1493,130857387704455),(1494,8302034753247350628505),(1495,549493036112338997),(1496,1153054011597390017),(1497,77380144857966262831538351),(1498,127008962543780),(1499,123709756727450),(1500,1126023616666280117),(1501,571992890830938160),(1502,9408852908469007302810),(1503,1153040266158547149),(1504,571992890495352854),(1505,571992890495377430),(1506,4685864843627626668057),(1507,508967238012248081),(1508,999919528296767623),(1510,140753663467727),(1511,9445818463005751771311),(1512,69521425955105635693084806),(1513,999919528296767638),(1514,127005875273864),(1515,1067415241073754160),(1516,75565981140045614954446896),(1517,72846230253998042341875732),(1518,140203907653852),(1519,131406002446487),(1520,1013428677710069956),(1521,140203572076757),(1522,127005875388566),(1523,972885831676248197),(1525,1805973140476846086),(1526,125906363785364),(1527,423386197419933718),(1528,1144046262788145329),(1529,2040033),(1530,1153054011597578460),(1532,140203907326135),(1533,1837528577726980174),(1534,38386715538020300621275180),(1535,88859885128367218314625030),(1536,127008962560183),(1537,79171347292193),(1538,83569393803297),(1539,132506990641345),(1540,1842018980395655174),(1541,131956831363177),(1542,1153061708312797356),(1543,423386197889835033),(1544,1153058958325833902),(1545,12147916854),(1547,131957436235919),(1548,391858251249369095),(1549,896316943107244164),(1550,1026919682631049351),(1551,99516943605893),(1552,103915928944692),(1553,116010624778388),(1554,9445881505702946971827),(1555,140203907670206),(1556,9223881000793783410705),(1557,572024227046481959),(1558,999917328870719511),(1559,38085295888482371839295534),(1560,279805884713302022934367354884),(1561,824246703007891591),(1562,104466155495590),(1563,131957302001805),(1564,1130524467044843668),(1565,140754267316412),(1566,9445746396616225054880),(1567,1031440876592210085),(1568,1567303803656110161),(1570,114905475432480),(1571,972865490711117957),(1572,132506252320944),(1573,123709488275604),(1574,16174915777),(1575,125357547167876),(1576,75566719190011377941217428),(1577,544996034964398118),(1579,106115154485421),(1580,1837521980522930254),(1581,1080994217999040653),(1582,72544293960510362747142292),(1583,77380107919433321703276692),(1584,1148544913673797839),(1585,454892702778163205),(1586,132506655170724),(1587,140203706294494),(1589,11812520069),(1590,121510263562405),(1591,572024230469156911),(1592,56630687506451),(1593,33539064520742),(1594,84122438541444),(1595,495453140528414807),(1596,1071983720075501775),(1597,990909025942659141),(1598,544757998046166471821327204422),(1599,391843405828882440),(1600,1144046262788169905),(1601,140202900865202),(1602,1153054010523426989),(1603,15101305038),(1604,127001042673703),(1605,1324087980348203017),(1606,100616321048711),(1607,4649011904371877331020),(1608,4169432590551519699012),(1609,62129185644621),(1610,13503584176538181550119),(1611,1085494518957424812),(1612,468422195505823751),(1613,117110941851801),(1614,139652338819167),(1615,131956697145449),(1616,131947905663008),(1617,53332421533776),(1618,508963937866604583),(1619,123709488275652),(1620,1148541615004565708),(1621,279807698175908521207222878284),(1622,84023517582450822507331602),(1623,69826371084375),(1624,382851053470777349),(1625,38386900045993434027507756),(1626,544991085618315332),(1627,1022438075987951764),(1628,53332622811168),(1629,3763342978061292322820),(1631,191870819483724),(1632,3431499767861364768844),(1633,1992455546985175367684),(1634,1071983717189468310),(1635,1085494518152093846),(1636,88255274563518880117104644),(1637,972865490711134353),(1638,2140065532221906542598),(1639,572017631654699070),(1640,508967238012510256),(1641,13745371906055),(1642,468427693399597124),(1643,9445602264933595480209),(1644,77379554481079565961142425),(1646,999917329071923353),(1647,30225359338372845508116486),(1648,127004733988935),(1649,69824827506767),(1650,10268778512),(1651,9408915964910768808070),(1652,127008761372807),(1653,1783478785128718412),(1654,13503521126143398363185),(1655,17593863929873),(1656,9408965508355497320620),(1657,3136216737647807332357),(1658,391847256133115929),(1659,1071983720075411639),(1660,8707894651364618895557),(1661,117661570228361),(1662,75318694191124),(1663,968374537145335961),(1664,382835107062530056),(1665,130857387212871),(1666,423386197419933721),(1667,4827785482278566801817606686490711),(1668,391843405828792327),(1669,720660063086248069),(1670,423386199232012307),(1671,121502545084448),(1672,7969961814378463568008),(1673,4685909891719199383577),(1674,572008833883758630),(1675,391851654649405465),(1676,123709488275589),(1677,30829859164184106292781062),(1678,3394583752918373408805),(1679,468429893160902701),(1680,1842007985816510510),(1681,572013783833829438),(1682,436884902143983641),(1683,126457663250599),(1684,34156250045217882449068076),(1685,1085494519158980791),(1687,382843355748802585),(1688,8412674680344354005173),(1689,34156176249234388490338350),(1690,55531042127892),(1691,454910297111961625),(1692,860235361274994713),(1693,1787959290313760777),(1694,17114986961677228093904426061900455940),(1695,247715573369307155),(1696,27204004159657834113449988),(1697,454892702778204165),(1698,222852783928994738480156295172),(1699,572024229798355023),(1700,454910295635566617),(1701,25993897608793307228454916),(1702,468427692728123400),(1703,3837377684776531107872),(1704,69826370871355),(1705,3837386691973973835783),(1706,1639370194458124332),(1707,140753327849533),(1709,508942496182009901),(1710,4169459613797343174701),(1711,508967238012370989),(1712,468429891953074246),(1713,436895898468458528),(1714,3726688205987186515988),(1715,3763397025106856566790),(1716,4169432587802539434032),(1717,57180980633668),(1718,1819524072808636460),(1719,4169396557355917385806),(1720,633898146676410088819132858505),(1721,15839535297),(1722,91813382119446),(1723,77380144799410672119685280),(1724,4169459613796068098093),(1725,554003234286264358),(1726,4685981958661636603942),(1727,14647106637931078631428),(1728,468430992672546863),(1729,4169432579004164341805),(1730,6936790980428728860757),(1731,68915413338628501955215492),(1732,14647097629632178044934),(1733,508963938873499696),(1734,125350030491668),(1735,52232909922372),(1736,441403896880578610),(1737,100061396803607),(1738,255033179546521786635035754500),(1739,8707854098071546609758),(1740,12953329760),(1741,572024230267854903),(1742,1328615222764298316),(1743,508960088569397265),(1744,4685936904520669257750),(1745,4169450606598088564753),(1746,88255274473445787856699396),(1747,454899300049461268),(1748,38385793133245025526792196),(1750,131406270963916),(1751,441397847553171511),(1752,106115691372716),(1753,869295345343234198),(1754,1819489987813892140),(1755,508966138500735047),(1757,1085491219885859022),(1758,8892371099300029391014),(1759,132506252427473),(1760,572019281391763503),(1761,69825297096763),(1762,288263915149049893),(1763,1148550411634647238),(1764,9371815265544851341364),(1765,77380661326260234275913782),(1766,103916063162422),(1767,1639370194458222636),(1768,9445881510650547986604),(1769,288265014862004261),(1770,140754267373742),(1772,141303418191936),(1773,1010193228048634083570570797104),(1774,4021840617514677608492),(1775,140202632290487),(1776,9408866420359413891126),(1777,141295700672576),(1778,468427692728418312),(1779,391858252256043027),(1780,17114341529),(1781,129757137559724),(1782,1157525167309324342),(1783,453124441942654536740139360338),(1784,9445881521098593124545),(1785,76772250349281104523329560),(1786,906210194089666828644727259214),(1787,140754602811582),(1788,869299194304921649),(1789,1148550412037005503),(1790,4169464117396165238792),(1791,1153061707239112815),(1792,2039872),(1795,9445881510650145267884),(1796,1117024664285020265),(1797,19647295310230786880356356),(1798,140754267447501),(1799,106115355689096),(1800,391858251249393671),(1802,140203236270269),(1803,6715425574331791884309),(1804,125905893957768),(1805,88859885128367218314625047),(1806,27203708975707367282163756),(1807,846776247694598291),(1808,247607655189311302961954177030),(1809,633898146418106120645754257432),(1810,1819489987679658030),(1811,9445858997602831007953),(1812,9445881521098324541630),(1813,130307497607374),(1815,1040437629278322824),(1816,1153042464644743342),(1817,869295345343234214),(1818,127006546518197),(1819,75566719190011379015188652),(1820,106115691372725),(1821,572019281996046430),(1822,140752858128558),(1823,69826370822199),(1824,1482899),(1825,140753663393966),(1826,132506520928437),(1828,35735805788177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711946,get4 s2711946 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711946 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16642b18831129d 0x17cc411864705be 0x1e5a2a4c4e112e2 0x83c18241df83be) (w 0xea431286a30abe 0x1a8e26781a50c6e 0x1d040ba83dd14c5 0x90c303883104da)) (q (w 0x12c41d54935834a 0x5c00885d10b9e 0x1a543248cb309ca 0x8642fa862f0e5e) (w 0x1e8c3d3826d11ea 0xc5c10a81b302ea 0x19e449a829105be 0xad415c82b70d46))) (q (q (w 0x39c0758051162a 0x21408b811d01c6 0x25ba008c1a509fe 0x133c22686a30752) (w 0x1a8e2ff8c108b9f 0x14642b185e11901 0x14426c83570366 0x17ec08c883d08b6)) (q (w 0x1d7c514879e8bc3 0xc141898a77041e 0xa4416f82a10f4e 0x5d42f080e301d6) (w 0x9ac13782430bea 0x69426785cf056a 0x14d41d28cb28b9f 0x9843178c6f0a6e)))) (q (q (q (w 0x290a2f0c5f50bf2 0x168c2e68ccf195e 0x318c5af868f0dba 0x39c6d382b70bc2) (w 0x2a3c18945e181d6 0x17862b980eb0bc2 0x18e404885ff15d9 0x6940d981e503c6)) (q (w 0x279c00c494f8462 0x24d6303893512e3 0x52a166c2cd1451 0x2b8415585970776) (w 0x6340d98203060a 0x2c420a5c9a31236 0xad4486826f0406 0x178408c80510296))) (q (q (w 0x1e6416f82cd0f3e 0x1e8c3d381a5010a 0x42402380888297 0x165c05481410762) (w 0x2b8431282b318ba 0x694148894f0392 0x2a61138d86808f 0xa444d380470386)) (q (w 0x2f7c5144047834a 0x2a448641419802 0x1440a0804705ba 0xa4407189a70232) (w 0x19e449a87670296 0x440a881530b9e 0x460d284cf089a 0x199c31981e71ba1))))) (q (q (q (q (w 0x44023c8730c42 0x11a008c793099e 0x443cb4047898e 0x1d7a008c1df143e) (w 0xc343af40a99c4a 0x66a0a5c2e90283 0x318c186811701ce 0x2e0418c419b84d6)) (q (w 0x15f456c41df862a 0x2282101ccaf0722 0xace0bc8c630682 0x1d8c20f8c930e2d) (w 0x16c3b345cf88b2 0x6a418e45e1823a 0xafc0a8811701c6 0xc7633e87930353))) (q (q (w 0x14449a89c90231 0x19ec334831f036e 0x152a0d4c1a50352 0x15243dd454b9c2a) (w 0x69422681a90f62 0x1134008854b063a 0x6a600b85368023 0x23d40ef81bb1c49)) (q (w 0x1e5218ec69503bf 0x2f62008c77b0022 0x9aa2a5c2b50622 0x340c68b4763848e) (w 0x35d4076883b0b32 0x108465d47b181da 0x7541498d669143 0x31fc4ad81f51a12)))) (q (q (q (w 0x91443e8cf5050a 0x322443448f581da 0x1e4a48dc93717de 0x462a3801111ea) (w 0x2fbc22c82ed1141 0xc62450c0ed181e 0x24d615c826f039a 0x246e27080ed1235)) (q (w 0x1dea4a7c2b912b5 0x32940ff40118022 0xbb40fb8a6d0b46 0xfe415d86f30d26) (w 0x27262708dc30af2 0x156e27088230ab5 0xa144fbc03f08b9 0x2cac4944a1f81e2))) (q (q (w 0x13546ea4a439786 0xc4c08a8dfc94c7 0x15ec29c8267062a 0x2a3e19a857516d6) (w 0xeb41e9840b0829 0x2b660a883149553 0x254428c8aa91461 0x2a3c15a82dd15b2)) (q (w 0x189431184490c92 0x131c05786010c32 0xec456c85189463 0x18dc3198745056a) (w 0x28c629484c71462 0x139c2ba86e30405 0x28c4174864505c6 0x80e51787a309b2)))))) (q (q (q (q (q (w 0x2aa41cc85c10ac9 0x18043118449075a 0x14644868e270bfe 0x80c4bb887718be) (w 0x14a426384d9015e 0x25de0d08e428407 0x17740d98cfb0ac5 0x177628c87210bc6)) (q (w 0x16cc1cc88971891 0x17fc31286230abe 0x6cc2da8d708bc7 0xb2457388970392) (w 0xad40f3826902ea 0x25dc2f186370c66 0x79e263844d0406 0xcd43d185750a6d))) (q (q (w 0x131c05786010892 0xe641eb85648407 0xb741d68aa912a2 0xc62518cc5f0a32) (w 0xba40b487670436 0x14640a88877062a 0x80c3a28e270736 0x80e29484c709b2)) (q (w 0x1c842ee8c1d06dd 0x14d210dc5190d5e 0x18cc2bd87a51436 0x99410189770bc6) (w 0x79c2fc824704c6 0x11220f3c529098e 0x17fc30086231462 0x146462f8e270592)))) (q (q (q (w 0xf4c1cc4203898e 0x11244a8834b0ac2 0x149430086250c46 0x1abe2bc85d48bbb) (w 0x1e8c35785990abd 0x15ec16489510f4a 0xf9c2ee86370c66 0x131c29281e10a32)) (q (w 0x157c1ee83988bbb 0x11244a8834b0ac2 0x149430086250c46 0xc644c587a29463) (w 0x18dc15a898b82d2 0x17740a888771462 0x131c3cf852503c2 0x784442879e83c3))) (q (q (w 0x79c26c8011015e 0x341a0f0c79d0022 0x17fc301861915ca 0x1e8c5b4876683cf) (w 0x5a419a87a51436 0x131c30082030892 0x5444c588768407 0x18dc71382b50a32)) (q (w 0x79a101c4c70406 0x1e540f3c619157a 0x1d141c98b1e8bbb 0xb7416489510bba) (w 0x1134101851118be 0x2bc3a984c70c7a 0xd5c2cc886a8407 0x1e54288cc011452))))) (q (q (q (q (w 0x28c2101c0110406 0xf9c63e45dd898e 0x225c2da83570bda 0x1e9450d890d15ce) (w 0x131c2f186370592 0x131c1018977110a 0x7843ce8011015e 0x5a60b4840e83c3)) (q (w 0x2b52101c34b0731 0x6942a441e183c2 0x1f240ab8b42881f 0x1d4e270840f0f7a) (w 0x25dc2c382291395 0x1d4c26a8bf51c86 0x55c18a41e183c2 0x2140f087988ea7))) (q (q (w 0x3ac087831c83c3 0x1d82435c0b1016e 0x1d861c483870672 0x116c4c5cc7b0709) (w 0xfcc1c8869906c2 0x15418e47618ec2 0x2c405b886b0236 0x2a3c08a8760951f)) (q (w 0x2c405b80af0f3e 0xa3a3b0c57910d6 0x30041668019009a 0x1e8c3cb87610a4a) (w 0x18f422684e509ce 0x1e7a00cc1a5099e 0x21ac1e485110b9e 0x643cb80b70f46)))) (q (q (q (w 0x78431e86870f2a 0x6656a87a50022 0x78400c86790f39 0x6420787948033) (w 0x317c2c985dc8033 0x13546b9816b0c6e 0xc2434887c31b9a 0x14460b5895883c3)) (q (w 0x6400880af03c1 0x18dc4bb85e283c3 0x1a443e18dcd09aa 0x78600c81e10612) (w 0x18dc300848f1151 0x11342078dcd09aa 0x640f084ff0612 0x2143cc8011015e))) (q (q (w 0x78433e879c83c3 0xc840f445dd8032 0x79c4e38b871b62 0x135416a84e1034a) (w 0x17743cc8795015e 0x640f08011010a 0x15e41c240198f26 0xfc20b8449066a)) (q (w 0x32ec26a8d091832 0xa1417687cf0fb2 0x3b40428cf51786 0x2bc2a387a5048a) (w 0x86a0f0c0b1016e 0x390c5fa84d90386 0x376422e888510ee 0x32ec48d803f0fa6))))))) (q (q (q (q (q (q (w 0x63c0768547089a 0xbb404287cf09aa 0x3b467a8bc3050a 0x2dc05881e1048a) (w 0x79e17387b083c3 0x1eaa0f4c2e70ab5 0x6400881e103ce 0x19f416a832e83c3)) (q (w 0x24dc0a8879d099e 0x32ec01b803f0236 0xb7c12280ed050a 0x2c405b8cf505da) (w 0x228401f893683cf 0x86e27080ed17de 0x144616a867d0a21 0x640f0854703cd))) (q (q (w 0x27dc45040198022 0x1e4a0f0c0ed17de 0x19d43ce40198032 0x55c1b0831c83cf) (w 0x103c22e87bd0f92 0x17764bc81e709c2 0x1e54119c2330c21 0x2dc22685dd01c6)) (q (w 0x177600c80110162 0xf4c1aa800912f5 0x16342c38985196e 0x2b9c2da8229124e) (w 0x19cc4bb8e4317ea 0x4405784d50bba 0x15243f045dd8032 0x17743df8bf3034a)))) (q (q (q (w 0x622a4c019010a 0x151c10d401983ce 0x15240088019016e 0x1e9a00cc79315aa) (w 0x643ca879d008e 0x38441b0898a808f 0x2dc05781151976 0x91407682850162)) (q (w 0x32ea0f3ccf505ca 0xb940f3811b00aa 0x1f742bc8cf5050a 0x3b405880b71026) (w 0x16fc35e41e7848a 0x199c67a82df0f5e 0x79e2a384d503ce 0x33d414282e51975))) (q (q (w 0x1f4c4548417017e 0x151c22681e7091e 0x2c405b8019015e 0x2fe12280ed0022) (w 0x2b2c26a85110ffd 0x79c05f87a283cf 0x2143cc8019008e 0x1d0c7038a62808f)) (q (w 0x32a205fc62109aa 0x2f8c5bf8ac90b1a 0x643d341e78c42 0x11c47681e70437) (w 0x22ba0f3c79d0032 0xe643df851197f2 0xb7c26c84f1181e 0x18846138b7f1592))))) (q (q (q (q (w 0x23b40f387eb0fc2 0x11e00c8085008e 0x24c43a78bfb1be9 0x454346869908b2) (w 0x28dc66a8c990222 0x22a42258417066a 0x11342bc83f9091e 0x13fc05880b7015e)) (q (w 0x11c2a387a309aa 0x1e643d280110032 0x199405f4011810a 0x11e00880190f4e) (w 0x11c3d38331184d 0x2143cc80110032 0x4445e821a8023 0x290a00cc7930023))) (q (q (w 0x302023c6dd0da2 0x9a205fc6890d4a 0x1dea060c0bf0036 0x108468641118032) (w 0x63c67088fe83cf 0x138446f88230c9a 0x34c088421b85ce 0x10a40b28b748663)) (q (w 0x15262638483088a 0x1e722eec0f91719 0xcc619881110a92 0x152626c8bad0f2d) (w 0x31e06380d70019 0x31d206bc9a30481 0x2cd4096842917ce 0x44424180d31422)))) (q (q (q (w 0x178e33e89588483 0x2844214844d0215 0x42e088848301a6 0x1452214c3ad1b59) (w 0x10a422c84d9117e 0x42c026804b0aca 0x2cd420b8605084e 0x131c19880d31422)) (q (w 0x90407181110906 0x12fc6dd404b8f3a 0x120c263851d187a 0x9060b2810b8cf2) (w 0xcc612280c112b5 0x133c214cc3d0731 0x317a2b2c2b513e6 0x1f22348c0d309aa))) (q (q (w 0x37ec19546a583d2 0x2bc4ad46bd94f6 0x1af611d86bc8ec3 0x35823d8c6090511) (w 0xb3c3c9481387e2 0xb1a35ec6bd10d7 0xb3c64283a91b7a 0x22160058b0e90ef)) (q (w 0x163e2c781dd0bd5 0x18843d785b914c5 0xf561ea858e9143 0x182c22480a704b9) (w 0x23b626a8b848b1f 0x2cdc4f486230405 0x1d141da844a91ff 0x42a4bbc6211086)))))) (q (q (q (q (q (w 0xf54479410b82e2 0x252a1eac5b7181a 0x28b4551497b82a2 0x261644c8601059e) (w 0x72245bc2c1116d 0x189442e8897179e 0x182a4c5c5870bfe 0x14cc005851f04ba)) (q (w 0x2bc224833506aa 0x18dc2bd82b504d6 0xe5431184271666 0x17aa4e3c1c7098e) (w 0x271c1cc858d0812 0x272c59945eb8476 0x1e2a4e3c4c70c46 0x31241cc49cb933e))) (q (q (w 0x9142f5820d138e 0x9ec26388b70476 0x1b7a2f5c7930f3e 0x1e5236fc1c30476) (w 0x131c45b86df0bd6 0x271e5758b6a8bd7 0x1d8425f8aeb107d 0x120c25f89c7056a)) (q (w 0x1df23b0c77b098e 0xe623b0c7610482 0x1024289477d960a 0x12fc3be839909fa) (w 0x28fa27ec4c70906 0x1d0c45c839909e2 0x131c3c8877f160a 0x13f6226876109fa)))) (q (q (q (w 0x7242dc8d390cbd 0x109c2788bbd054a 0x2dc6848694854b 0x2fe43ca465f8162) (w 0x1d863d384c710e6 0x1b823bec6d10ea1 0x46c17282e10cbe 0x3b467a8a2f022e)) (q (w 0x2b243d3465f848a 0x3646988b34907f 0x271e263848310a2 0x20924c5c98b11fd) (w 0x2eb2412c48302e2 0x164426384831952 0x109c5d349e997c6 0x2efc1cc49f78906))) (q (q (w 0x120c0b8851d0c62 0x5c461e4631898e 0x59461e4a2d8906 0x27a47134a438906) (w 0x209631084c7104a 0x1eec157897b1101 0x334507800c9103 0x38e462b80e113fa)) (q (w 0x1f346e4889904a2 0x180c13849e98f76 0x22661678899030e 0x25da197c16b065d) (w 0x298e263848301a6 0x345c4cb82df1bfd 0x28b43184a8f81da 0x38341cc4631898e))))) (q (q (q (q (w 0x1f642b787d69547 0x131c0a188729553 0x13de27b8c609593 0xb1a572c0b70565) (w 0x136422e42c7990a 0x1e4a547c0ed151e 0x9fc4114ae793a6 0x2bae4dc89d9102a)) (q (w 0x17ec576ca2f1999 0x97c35e87969623 0x29fc1328a688d7b 0x1e42132c3190ebe) (w 0xb6c61046918d22 0x267414e82ee94ff 0x1864559429d914e 0x26742f98dee9567))) (q (q (w 0x26742f98814962b 0x175c2cc87ae963f 0x17622ebc8430af6 0x1ebe2cd8a011aaa) (w 0x2ace4ce8ab31401 0x53c5c3860105e1 0x1354069816318ba 0x8746da42f185aa)) (q (w 0x12d2595c319062a 0x2d7e54f8b33997e 0x2d8626a8c5d170d 0x2dd62ce83651099) (w 0x227a22dc42108b5 0x5845b04b8189c2 0xae436c4b8d81a6 0x229c0fa829c974f)))) (q (q (q (w 0x7f42d5429d9afa 0x17cc4118bad8c8e 0x11725dec7130eae 0x20541af85f71c36) (w 0x94450789fc9797 0x17b42da88b693fb 0x143428583e70956 0x2b2c3d34a0f8cf6)) (q (w 0xbc61b982f0979f 0x21f44ad81771391 0x103c3d04bd9848a 0xafc3ca4bdf8f2a) (w 0x19943d342bf82a2 0xad4060875e97cf 0x1354721863703da 0x21431087970f3e))) (q (q (w 0x287c17881e7021a 0x2b9c3d38665048a 0x21c43cb40c197ce 0x1d7e0428b330c36) (w 0xae432681f9008d 0x2a9c198892905ce 0x2ef620f8bbc808f 0x338c0cc877d0b55)) (q (w 0x208c07881f9102a 0xb9c4778d150c9a 0x3042e582f10f2e 0x1b5434b80f28183) (w 0x2f2c4ec803b0842 0x3102079c9b9102a 0x2f2c20f86cf0e4a 0x22843d34725902a)))))))) (q (q (q (q (q (q (q (w 0xc0426a8e428efb 0xc0633287950efa 0x2286060877d8f4e 0x20544ec818f13f5) (w 0x1ef420787d71372 0x1e8407189d89373 0x1ac20780d30252 0x27ee0a88c030f2a)) (q (w 0x43445080f317bd 0x2ddc3c940c18182 0x22860608ca081e7 0x173a5e5ce1d04d5) (w 0x1884628400f801e 0x2f6413587dd056a 0x2fa2e7c2450faa 0x1dc3d5424f849e))) (q (q (w 0x31f41b0824f0b9e 0x544086808501a6 0xfe428484ab03ce 0xbc406088a10f46) (w 0x188434386908b9f 0x256c02382b50a96 0x54427f860d010a 0x1a4628484ab03ce)) (q (w 0x1a445ecc0770f25 0x31f41af8361049e 0x79c0a8810d010a 0x1e8c1fc85090956) (w 0x22842e782f10182 0x38c007436181a6 0x30cc2ee8129001a 0x1e543cf87a100d6)))) (q (q (q (w 0xd7c1ac81511806 0xfe428484ab18fa 0xd843d1879701a6 0x3e45080c105e2) (w 0x1e9a060c67b1761 0x32e41b98bdd0ebe 0x12ac28683e9001e 0xbc65a187a30a16)) (q (w 0x11a1b0c3730f2d 0x91450f81e715d6 0x1a4626a88d68b9f 0x173c2ad882302b9) (w 0x27c41b0869105ce 0x576007810d010a 0x21f40ea89c90f4d 0x37a43d1824f12b6))) (q (q (w 0x5740f3810d010a 0x156e3cb8245143e 0x1eb453f8b7d0f25 0x156e00780850ab6) (w 0x18842bd86870c75 0xad4188854b0bb6 0x93c284895b0956 0x91450f87a307f2)) (q (w 0x43427f860d010a 0x156c184815d03ce 0x135403b424f85e2 0x12ac5ec40778f6e) (w 0x1eb403b83f90a12 0xbc40a8815d049e 0x34ac3da4077810a 0x19ec15f415d8f52))))) (q (q (q (q (w 0x172c4dc8856849f 0x1f34663880c857f 0x17a410a831885e3 0x32bc42985990572) (w 0x116407182bf05e2 0x2f74599841f0932 0x1c9425580c102ba 0x142c65c83e707d2)) (q (w 0x14a4042844d0a1a 0x5762e589f10b0e 0x14a412784d5057d 0xafe007807702ba) (w 0x57415f89fb0d21 0x1e520aec077001e 0x31f41ab835f0e52 0xfe428484ab01a6))) (q (q (w 0x3c03b815d0f46 0x1de64d87d4801f 0xf9c1eb8d0f11fd 0x19ec11d80c10bce) (w 0x222c5f640c18b0e 0x35fa0aec7c90f6e 0x353c61740ef81de 0x82c4cf85210322)) (q (w 0x3c2708bce857f 0xafc3d042f18f2e 0x1e7c310866516fe 0x138426c844d193a) (w 0x3c2e584db09be 0x38443508b2a857f 0x5e46a68c93056a 0x2d7c59980d316c2)))) (q (q (q (w 0xfe4614850f0a86 0x32743cf87a30c42 0x137c0868085089a 0xafc178800f09b6) (w 0x1bbc0fc8b1c857f 0x3ca24cc99f0416 0xad440b42bf857e 0x2f7433289e10956)) (q (w 0x32742adc5870c42 0x3c22680c10f2e 0x5c1a440c1857e 0xa122e7c3870706) (w 0x173c22a835f192a 0x1bbc381874f1956 0x136c26f84e119d6 0x63c4d245e987f2))) (q (q (w 0x11541af82850f42 0x143c1d1838306ae 0x14a43d185e907f2 0xafc12280c1010a) (w 0x1e52060c0f3001e 0x113464e815f82be 0x322a15fc00f09b2 0x167c1c38d4f1b3a)) (q (w 0xd7c4cf820b0a42 0x5d44c4445587f2 0x6945998a9f0afa 0x1d9c03584550f42) (w 0x1e8c1fc8c290a1e 0x137c04287950f3e 0x3c270877d09b6 0x327431080c1057e)))))) (q (q (q (q (q (w 0x33aa15fc00f089a 0xe0c1d185cf0e06 0xd5c1af87288b3f 0x1e8c1fc850f0b3e) (w 0x2143ca815f0ab6 0x14a4060800f09b2 0x167c28740c1857e 0x3c060898c82bf)) (q (w 0xd7c6b084988183 0x172c3328b7f0f42 0x63c0d942bf8c42 0x3c405f44998416) (w 0x198416f828314a6 0x5d424c87a10b7e 0x256c13482270036 0x34c5b0854b121a))) (q (q (w 0xc94601806b09aa 0x2143cf82bf0f46 0x137c27084d9021a 0x304282815109b6) (w 0x3c61228621001e 0x33ac34780ef08b5 0x275c1c183410672 0x3c407940ef86be)) (q (w 0xd062108de681e3 0x116e1af89d7017e 0xeac164806f029d 0x217419a857b079a) (w 0x1e842928bb50a7e 0x9a400d817508b6 0x1e8c2f4854b12b6 0xc9426a80d317ba)))) (q (q (q (w 0x14140a8810d010a 0x188400780c10a06 0x1be12280f10a52 0x17434f83410d19) (w 0x275c1c18387002e 0x1bc07940f186be 0x23a037c00f131a 0x33c411385c30422)) (q (w 0x2e3403582dd121a 0x1e543cf82bf1806 0x138426c862109fe 0x84628284db09be) (w 0x341a881890061 0x30cc035812901f2 0x34c0a887951806 0x30400782f10422))) (q (q (w 0x3c2268c9d00de 0x1c4c7128b2a801f 0x1be56587968063 0x1a62060c35f151d) (w 0x3792108c0b70162 0x1b3c63f86ef003a 0xd6465d819900b2 0x112a15fc03f06be)) (q (w 0x37c26a8a65087e 0xd7c077815e8593 0xbc6007877a81df 0x142c22c841f1881) (w 0xfe407743258a1a 0x137c1af89970b5a 0x1a243a78727064a 0xb946848cbb0d1a))))) (q (q (q (q (w 0x46c14280b70162 0xbc40768b7919ea 0x1bc122863d010a 0x3be007806f180a) (w 0x274a164c48f0591 0x3bc3c987a30cca 0xb6c1648b86864b 0x172c27f844d0f26)) (q (w 0x3c310860d064a 0x107c15f40ef81de 0x79c22e845903ea 0xbc40768c0f17de) (w 0x3be077844d193a 0x94416c86a711f1 0xd7c22a815e857f 0x113c2a8415f87f2))) (q (q (w 0x3bc3ca42c98bee 0x1434392850a85b3 0x6a2192c08501de 0x1e820d4c94102f2) (w 0xc960078111064a 0x1e8a1a0c2d51bf1 0xc9427080ef0602 0x57c192844d193a)) (q (w 0x1e8404280ef064a 0xf3a0afc00f0222 0xc061678e390cf6 0x14cc0ba83351175) (w 0x148431c857b14d2 0x57e5bb815e864b 0xbc40af815700dd 0xb5446187a286b3)))) (q (q (q (w 0x57c0ab879702a2 0x29744aa43cd85e2 0xb5458a83cf8ef2 0x1bf401d8bea887f) (w 0xa746be886914f2 0x1a1c26a859b1566 0xf342e5843f0fba 0x3bc27f860d06b2)) (q (w 0x57c0aa815702a2 0xf3a14ec2d905e2 0x138403787dd05aa 0xa743d042d982a2) (w 0x3bc007811105b2 0xbc40af815502ae 0x3be2b8800f96ee 0x8ec64e8a0f0f41))) (q (q (w 0x3bc56587a3089a 0xa762bc800e82bf 0x15dc3ea415f82be 0xbc600781ad05b3) (w 0x32e4285889f0ebd 0x1f6417887dd09c2 0x57c3eb87bd0af2 0x1e7a0afc00f01de)) (q (w 0x3c2ad82f18ad2 0x3c2b687a302be 0x85462285ec86b3 0x2dfc16f84d9062e) (w 0x19943d085b1184e 0x3a1e6c62102be 0xeb429e43cf9816 0xa743d143ad8762))))))) (q (q (q (q (q (q (w 0xd661ac83cd053b 0x2874122821b0f4d 0x57c1ac800f0636 0x14341bc889c8437) (w 0x1f1c40684e105ce 0x13545188b868763 0x21f413480af056a 0xf36292885d048a)) (q (w 0x32e41bc8bbd08ad 0x1f342708b810a1a 0xec45a88175079a 0x57c007821b0b0e) (w 0x86e2e580ef06b2 0x1ea43dd81e90f69 0x3bc1ac815f0436 0x15e435288108437))) (q (q (w 0xf3c1ac815f001e 0x199435e415f8436 0x1de03b87888437 0x39143c082cf13d5) (w 0x1de03b89f1030e 0x3a0afcb7702bd 0x19ec43643598636 0xec61ac85870f2e)) (q (w 0x3a1e7c0ef0f41 0x15dc03b443f9436 0x19ec711833280ef 0xad45c3444b8476) (w 0x1eac36d824504d2 0x14f40ba834b0896 0x161c2928b5110ba 0x544226843f0a52)))) (q (q (q (w 0xec4007815f00ee 0x1dc12787bc80ef 0x246c3ca407782be 0x43400c821b0f4e) (w 0x11a00cc3b100ee 0x20342708a1f03ce 0x1ed426a824517ba 0x55c18d8571010a)) (q (w 0x11e00c800f02be 0x11c07789f10f15 0x55c007831b119e 0x1eea023c15f0032) (w 0x2d440ba83cd03d2 0x1e5421f81ad0b0e 0x665bb80470032 0xa72023c5791021))) (q (q (w 0x8ec16c40198032 0x331c07e800d18d6 0x1f7203bc5dd034a 0x1dc0888301081e) (w 0xec4183800f089a 0x11341d88d2b0032 0xf5426040778032 0x161c3328bdd10de)) (q (w 0x57e2b8880c81df 0x32e41bc88751981 0x13845c0850b0a1a 0x3c04289fb035b) (w 0x138400c807704f6 0x641ac80ef02be 0xf541cc40ef801e 0x19944378b05097e))))) (q (q (q (q (w 0x15c43c541e78b0e 0x57c0d6815703d3 0x1134077848f03ce 0x3c27f860d010a) (w 0x1de1ac80770032 0xc1c007840f1425 0x1dc695801900ee 0x30d2007c019089a)) (q (w 0xb3203bce0f05ea 0x9d408888871172 0xf7442e836f009a 0x10fc5148c010a4a) (w 0x113400c800f079e 0xcd420b8be0801f 0xf9c26c8383102a 0x5c4241851d0a2e))) (q (q (w 0xe6200cc35f098e 0x1644077ca4313ee 0x14720d6c4c717c6 0x199c4bb8e271592) (w 0x1e020f3c4c70c42 0x1ac43c841ad835a 0x93e007879c8437 0x93c3bd810b0f2d)) (q (w 0x28b441286308217 0x11343cb84c70cfa 0x42e3bd810b049e 0x33d416f82d5065d) (w 0x366428c429d898e 0x16ec201821307c6 0xb7c45b85eb031e 0x9140768cf5050a)))) (q (q (q (w 0x97c11d84c7001e 0x22dc36f87948427 0x84e109825f098e 0x1e4a17ac75d151d) (w 0x42c18d82131456 0x1e5c0078dd9049e 0xa7633e829c8427 0xc064cf864513b1)) (q (w 0x7ec197cacf0f91 0x1eda14ec29d0f4e 0x25ec4c24359959e 0x3b44408359055e) (w 0xde633e8acb098e 0xec633e84c713d1 0x2ee406689fd0019 0x2a4c71c80e118ae))) (q (q (w 0xde41d8832f06b2 0x93c56584c7053a 0x92434640cd8f3e 0x190c0cb85fd0d9e) (w 0x334085429d9b02 0x3363cb82130306 0x348c31f84510bf9 0x2792109c521133e)) (q (w 0x9f4109432f94c2 0x323a109c20b065e 0x27644f2841f1926 0x20445ba820b04fe) (w 0xad45b0427d85ce 0x34c45483310c02 0x3c042827d14a6 0x120c00788bf13ae)))))) (q (q (q (q (q (w 0x2bbc09643318482 0xd7c1978b3501c6 0x84c24180850436 0x79c198800f04fa) (w 0x93c24180cd0482 0x20fc27e42138f3e 0x19e44e942418cf2 0x84e109877a8663)) (q (w 0xc02120c3310481 0x1e543cf820b165e 0x36fc289420b85be 0x131c25f8d2309b2) (w 0x1dec10584830cf2 0x82e109824f0482 0x93c24181e70f4d 0x16644e541e78416))) (q (q (w 0x1e443338743181a 0x131c0f387890efe 0x28020f3c213049e 0x1c043cf4213839a) (w 0xc6c10581e70603 0xb9c6d08d1683cf 0x17d4576420b81da 0x26c4426864706ce)) (q (w 0x2c421acc2e905c6 0x153c22e8457155a 0x333405b8da686f3 0x21341648367053a) (w 0xb8c29086451362 0x39c49e429d85d2 0x234c2d38a2f155a 0x350c3268aa70c5e)))) (q (q (q (w 0x2b9458d42c98c5e 0x3341228a2f18e2 0xbd43dd43b183ce 0xb841d882f58662) (w 0x14846c0824f0cf2 0x93c3b080cd03ce 0x19e467a82f48763 0x1d841d881e7049e)) (q (w 0xa943b042f5849e 0x21cc3a187b30732 0xbd44038331160a 0x93c33c84c7107e) (w 0x28bc6d442a583ce 0xbd622c883d0842 0x14dc53483a504c9 0x38940548177021e))) (q (q (w 0x114c34a85fd1ada 0x15541b382f501ce 0x82c1ac864106f2 0x99617482e30a42) (w 0x40d480b70295 0x1484105829d04ca 0x5a43b3414b8b96 0x17f422881168417)) (q (w 0x1d6c30c826104ce 0x2a2c15a82b70c6e 0x9862908317062a 0x139413081530415) (w 0x131c16484d909ce 0x2b8a0a5c14b0cf2 0x19e4573420b80b2 0x33412782a50296))))) (q (q (q (q (w 0x52e178879f03ce 0x36d405880b70d29 0x9141868a2f04d6 0x330a130c9d70cbe) (w 0x9964d8884d06ce 0x5060d480b70281 0x66e12480b10335 0x1b540cd814104c9)) (q (w 0x26c44268367032e 0xc920a0c5211b02 0x66e26a82db01be 0x79c0a5818304c1) (w 0x199c06041a9819a 0x3040cd87ba8183 0x304310827c8183 0x79c127800f0352))) (q (q (w 0x3060a58183019a 0x5042cc8c0d0f29 0x79c26386670e86 0x1e9c0a58183019a) (w 0x1e520a0c24f0182 0x131c4398793057e 0x93c06081410f4e 0x303460b808c8183)) (q (w 0x5440a987950ece 0x316c1898315042a 0x21cc3a18e27056a 0x131c3108be30cce) (w 0x3b419741418f4e 0x79c12780c10282 0x3063cf814b019a 0x3360758367132d)))) (q (q (q (w 0x3060a583010181 0x3ae263898b1405 0x2cd20a0cacb0359 0x120c52189f70406) (w 0x2bc3bd84c70cce 0x131c43982b512b6 0x131c33380ee8297 0x38a2077cbe30b22)) (q (w 0x18845f186670b22 0x60c45c877e8307 0x2f8c07785930296 0x52e060824f0f4e) (w 0x60e4cb827f0aad 0x166c32485f118ed 0x6a66ec80ea8337 0xd7c3d1859b0305))) (q (q (w 0x52c00780c10352 0x19f400c4183849e 0x1ef42a48b148033 0x120c26380190fb2) (w 0x1dec00780c10352 0x60e127814b0306 0x6a40cd80190fb1 0x60c3bd800f0182)) (q (w 0x3aa00cc14b049e 0xcec34a40eb8cf2 0xf9c7128cb30706 0xd7c69184d90a2a) (w 0x294c4eb8245162e 0x388420c82b905ce 0x9144eb8a53117e 0x8742ec418385ce))))))))) (q (q (q (q (q (q (q (q (w 0xec28a8ccd07ce 0x2c7c4cb855709b2 0xba417187c90b36 0x2cbc2ab41a986be) (w 0x6a43d1859b132e 0x6a616f848306be 0x105c4f280e3025d 0xe0c028833517c2)) (q (w 0x136428a83e7070e 0x120c263835f1a46 0x3c0c188bf0352 0x52c2948483098e) (w 0x30412780eb0032 0x1bbc2c08a008033 0x65c66686cf043a 0x265c2ab803b025f))) (q (q (w 0x166c657835f0792 0x1dea0a5c2e905c6 0x86c6f940198032 0x3c0428de30282) (w 0x1edc58687d88283 0x60c2a48b1e8307 0x131c2b880190282 0x304127848301d6)) (q (w 0x28440c38c228283 0x6a6241821b0f76 0x6b6173819b0f45 0x6b40ae814b0335) (w 0x2140a080ef0352 0x93c07585710032 0x19f444c40198182 0x6600c877a81df)))) (q (q (q (w 0x33d44ad830d1065 0x52e03787a68283 0x5764ec8645132d 0x66e1af80ed19ea) (w 0x1a341f98059070d 0x7d40cb86cf0dde 0x31dc2ab85f10c92 0x166c1e480cd195e)) (q (w 0x31c40a5819b0f46 0x52e12780eb06be 0x576076815d1a2d 0x131c3cb80ef0f25) (w 0x30400c814b049e 0x30412780eb1816 0x107c1e584ea81df 0x1a2c4ec8997016e))) (q (q (w 0xd7c076814113ae 0x1cec6e5414198e2 0x131c4088be30cce 0x8742fc8cde8297) (w 0x16642eb8c77019a 0xad43ca8c0d1172 0x131c33388730e86 0x10620cdcc710a52)) (q (w 0x66c3d341a9848e 0x3ac00781410296 0x30400c80ef049e 0x1d1c18587ae8283) (w 0x52e0d4869319be 0x87415c86bb1401 0x17e42f888350296 0x166c0d4812f0aa6))))) (q (q (q (q (w 0x369414b81368297 0x92405880a104d6 0xe842e641378006 0x52e0a581bb0432) (w 0x21a41b2844f026e 0x3345e28529132e 0x52a09bc59b195e 0x52e2cd8caf06ca)) (q (w 0x20d427382e9025d 0x155c2a885f11c76 0x4dc07381a90296 0x1e8c2cd80cd195e) (w 0x3ac2948141178a 0x6407780c1049e 0x3360c387928033 0x3ac605801901e5))) (q (q (w 0x663d080c1049e 0x306120866714c5 0x157a073c2151775 0x12a077c55d12c2) (w 0x302007c019001e 0x12e127810d0c7a 0x18042cb83b30891 0x2a945dc863b03ca)) (q (w 0x306263867d059e 0x1b2097c1c7058d 0x21dc0b98c6b008a 0x1e5c157823b1c1e) (w 0x19e4642812f12a2 0x3c12784c70032 0x252a097c10b021a 0xabc06081511b26)))) (q (q (q (w 0x93c00c87971c6a 0x306097810b001e 0x12e3bd804b0f4d 0x9cc5a682b515b1) (w 0x2cd4304834d001a 0x120c42889c715d2 0x3c127877b098e 0x12e060804b05ce)) (q (w 0x12c06cc0d90ef5 0x2cf43ca404b801e 0x2cd4304834d001a 0x120c42889c715d2) (w 0x3c127877b098e 0x12e00780d90096 0x131c16d88730f4d 0x16aa06cc00f049e))) (q (q (w 0x2eec36c8759043a 0x66415a86cf0dae 0x90c12581f904e6 0xa0c41d84e7007e) (w 0xb9c4778d17050e 0x642a380ed01b2 0x304c02580c1001e 0x12e00780df001e)) (q (w 0x9da060c095017d 0x38ba06cc6390a76 0x2efc20a82c300d6 0x6ca085c51d0bc6) (w 0x7244f38831040e 0x954129800d12a2 0x28c416d80d8825f 0x1234097824f098e)))))) (q (q (q (q (q (w 0x228c42e800f030e 0x37c00c804b0a4a 0x2c7c3ec400f801e 0x1b9200cc4e10fae) (w 0x192a025c2230d26 0x184206cc61d05d6 0x11d4235412f819e 0x10b459d4137884a)) (q (w 0x52e2d98a148283 0x10e20c3c41708e5 0x2dc347419b91d2 0x71e0ac850c835b) (w 0x16cc23289b506dd 0x7962af8561051a 0x18da0f3c209139d 0x1e6a104cbb7027e))) (q (q (w 0x188c104821b810a 0x12a2104c4bb0a2e 0x188c2138a11027a 0x12ec28b87990976) (w 0x2bd41c3413d8412 0x9146a542098236 0x474135803500b2 0x3c3cc4241822e)) (q (w 0x93e0a987668487 0x2143d286750f31 0x996042824284c3 0x9de635806d036d) (w 0x2e3a13ec33d1531 0x8e446e427f89e6 0x89446e429d8cfa 0x13bc09e42a58cfa)))) (q (q (q (w 0x11f416089f2827b 0xa941cc81710cfa 0xa9623e867d027a 0x1dac3e489c1140d) (w 0xb7c23880e31082 0x281c3b442c78f4a 0xc2416387b90306 0xa74157861303f6)) (q (w 0x270c1998215065a 0x146c1e986350af6 0x11f415284f302e2 0xcb443d82ad0cfa) (w 0x5c433e82c10666 0x8940f381ae8307 0x60c0348c470056 0x11c407f80fb001a))) (q (q (w 0xa94279851b07a6 0x60e33e847d02e2 0x138c0f3c5a10c99 0x16f41b5855c853b) (w 0x46c0098116854b 0x18e43108686855b 0x13c56842c78c76 0x1314221404f9b8e)) (q (w 0x28d2164c3990406 0x10f421c8035002e 0x1552178c117023a 0x2ab408d80370072) (w 0xc0606f8b6685eb 0x24f2185ca87062d 0xab408d824b006e 0x29541858283050e))))) (q (q (q (q (w 0xc2e00387d0855b 0xc96371874d0b09 0x2c7a196c3f5148d 0x292422e432f89c2) (w 0x32344c34331932e 0xcee2ee81a5036a 0xd66042800f0fc1 0x146a1b3c5f71a69)) (q (w 0xe8c179437988fa 0xe8642c84e885e7 0x40466e8b4908dd 0xe0a1d8c479084a) (w 0x27821e1c3c306b6 0x29321e4c6210cca 0xf3612280b5017a 0x155a1e7c0b51b11))) (q (q (w 0x10e21eac19506c6 0xde21f1c0b5083a 0x2aba1bcc67109ea 0xfd6057811513da) (w 0x100e36c86e70441 0x14ca180c4c90601 0x105e255840f9182 0x2ce05980b90d29)) (q (w 0x15842ae820d0b8d 0x10662418b34841b 0x2a0a20fc17110c1 0x2c434644218cda) (w 0x112e4338436887f 0x21a0a5c36b0295 0x1842227c09107b2 0x248c6d944518d02)))) (q (q (q (w 0x11560c4800c88a7 0x116602a803b0235 0x26620d6c0b10359 0x13146bb445b86d6) (w 0x7640e9831888bb 0x154074811a88d7 0x383c12b854c891b 0xe741a44499834a)) (q (w 0xad42fb840e898b 0x2d52207cd2f0876 0x35ba26dcc65187e 0x13bc5e944e587d6) (w 0x1066069841889cf 0x9ba242c4850255 0x32275c1cf039a 0xa8a27ec02b014e))) (q (q (w 0x2d340988445004a 0xa8e0b284c90832 0xa6a1a5c34b172d 0x32ec639429b88ca) (w 0x14742778dbe8833 0x117425c44c98a2e 0x117623a84c91386 0x2a62264c36d16d9)) (q (w 0x104c19545138ace 0xb0411b44138cb6 0x13d42104237845a 0x80c2c48b548583) (w 0x2f241b845178732 0x15434743719642 0x161c26d451b80b2 0x371c027836e89b7))))))) (q (q (q (q (q (q (w 0xbf633782fc809f 0xf5c1e988371055 0x5be0b78cca8a6f 0x2c6229dc59b137d) (w 0x19ec11b45499512 0x15365c48df6846f 0x15322abc6691be1 0xfc666456d8cd2)) (q (w 0x16164b1864a8b03 0x2a0211fc23f19ad 0x192a2c4c5b709f6 0x55c18c4597975a) (w 0xe2401c83688b3f 0xfa428445ab8706 0x149467445ad89c6 0x126c04d87148b6f))) (q (q (w 0x126e1b6846e8137 0xa322e1c1571659 0x32a2e6c2590206 0x75429c40cb81ba) (w 0x175e0e783168b9f 0x55c17382ad0b86 0x17a60aa8ba08bc7 0x2aba2f5c62715f5)) (q (w 0x73c156435186a2 0x19063328b048c63 0x1974608820f11e5 0x197e33286438c42) (w 0x2f1a2e3c20f0b8d 0xbd449e466d8aea 0x2172340c5211516 0x2dc21f468b8a4a)))) (q (q (q (w 0x19843018288887f 0xa840ee8a8c8d23 0x69460f88fc8d43 0x5443e46a5830a) (w 0x12c2353c941016e 0x18aa258c4b7071a 0xdb40d5442f885e 0x12de215892a8357)) (q (w 0x27d2315c4d10c71 0x1ac612889730eaa 0x1aee3c180850f09 0x1fd235ec2030a79) (w 0x2d5236dc7e9010a 0x244a1dbc3bb076e 0x95c45543bb867a 0x5cc13f46df836e))) (q (q (w 0x2d546368c6484ff 0x43c18a46fd8b0e 0xa0c39182848e03 0x133c33386428e07) (w 0x1c8e28f89c48e2b 0x8aa392c6691091 0x133c0b4422b838a 0xde60b8837882d3)) (q (w 0x38c229bc4fb0a6d 0x15dc59c44d789ae 0x10e07e80428e4f 0x1792225c33d0895) (w 0x15a417a45e58162 0x103e05d840e85eb 0x1f22b4c5690d01 0x8160488089040a))))) (q (q (q (q (w 0x327a210c4f10841 0x2143f144f18476 0x2e4a394c7ef0d03 0x1cee08e811b01d2) (w 0x2de23a3c3f11ac5 0x16402a8a411542 0x55c38b83910e76 0x34fa3a6c4af095a)) (q (w 0x16402a86991726 0x2143e8474f8e76 0x3fc006475b8f9e 0xa5414982828ebb) (w 0x1d8627a8b988ebf 0x1f923b4c67916d5 0x17523bcc085001e 0x2dbc1d0477d864a))) (q (q (w 0x1eae15a88ae8f53 0x181c12b858b0391 0xe1c26283848f5b 0x1ebe4cd8792898b) (w 0x7923d9c54f10d1 0x8e419441e5834a 0xb3616684988653 0x2d3a24cc66f152d)) (q (w 0x10f421c841b083a 0x1ed63538e0a8cdf 0x33b41f682f30a1d 0x1bbc387875906d2) (w 0x66436786d50dae 0xa646398d51158a 0x73c4628d13057a 0x29b42f180e90f6a)))) (q (q (q (w 0x170c1738a551202 0xb4c5b145e382ae 0x34d41d38a3485a7 0x2c2236ac33d087a) (w 0x69403b46d79726 0x14241cf85d880ef 0x2e0058106873f 0x3002083c74f0721)) (q (w 0xb32097c12f08ca 0x1aa2166c52512e2 0x31ac006810506da 0x1aa60d2823b0b9a) (w 0x18a60e486291231 0x197e32f85890981 0x1d663458deb192d 0x25b469a8357030d))) (q (q (w 0x1ed602c8388830f 0x17aa3dbc0e919a5 0x93438145eb872e 0x17640e984028f73) (w 0x28d421d41d38baa 0x1eee12a8e1e8807 0xe6425d86231405 0xabe15787928f9b)) (q (w 0x165a40ac0e51635 0x189c32e48178c36 0x92c175829e8cbb 0x2e24209424b8c3a) (w 0x1a02412c6210a9a 0x2d6c5fe4681801e 0x3fc24d48339046 0x17ae27c85ea8937)))))) (q (q (q (q (q (w 0x169c0c8890903fd 0x29020c8c2ed03ee 0x29b40ff48378d4e 0x1d7c0fa8dc483ff) (w 0x36523afc2850506 0x914420828503ea 0x217c51d827883eb 0x1e4a167c2cf14f6)) (q (w 0x2ec49f483d93be 0x1fdc04287ea907f 0x1124442813a9093 0x53430084a70562) (w 0xac63bc87f08277 0x1fba1acc3590fd9 0x2dc6a244a78d02 0x1de615b88268d03))) (q (q (w 0x149456987ad03c9 0x10be217839883cb 0x1eb613580b119bd 0xa6a119c96f0465) (w 0x18546008233025e 0x1852097c525034a 0x4443f641e583ca 0x1e540f2812e8537)) (q (w 0x1d042328232825f 0x194414481e58c0e 0x184430a81a5019e 0xa240f2828e819f) (w 0x20b20f2c615034a 0x1dec3cc823381c6 0x9c015814502a2 0xc1403382ab17aa)))) (q (q (q (w 0x1e4c18f86a101ae 0x11dc53a86a518d6 0x184430a81a51302 0x26dc3a0860717ca) (w 0xae06781e5041e 0x1fbc3f9857519a1 0x38da033c29b0222 0x2744138844103b6)) (q (w 0x2fcc10a848b00ce 0xe4c2cc86150d42 0x1d0430385ff0b8e 0x33c0f2820f136e) (w 0x232015c02b025e 0x19e4d181e30642 0x7240c682a110f1 0x1b400680a300ce))) (q (q (w 0x31ac0d881b70082 0x2c1c30881a50056 0x181c5f285c707ca 0x79410789b70e82) (w 0x25f2015c12f019e 0x6dc00680d7004e 0x48409180fd00ee 0x2f94015833b0bba)) (q (w 0x2c1c1f287410c0e 0x33c10785c7136e 0xae0f28615034a 0x6dc013808901ad) (w 0x4840918c1b00ee 0x9e0d2833b0bba 0xa6c0888d250f09 0x8540f282df17e6))))) (q (q (q (q (w 0x1dc08887d080ef 0xc7c08480a309a6 0x79435081a50c22 0xdbc1e983df004e) (w 0x18540f2804d08ca 0x19c720818c80ef 0x31ac0d88277001a 0x18440d2802700ee)) (q (w 0xdbc1ef83d303ca 0x9e026861508ca 0x2f540d8823100d9 0x46c3c34067834a) (w 0x1b449887a280db 0x207c0db815100a2 0x1124255806703b6 0x341aa85dd0916))) (q (q (w 0xdbc1c98615034a 0x269c0c0833a80cf 0x34051806680db 0x19ac17f8b2500da) (w 0xdbc1cb802719e2 0x11942ff860501c6 0x33144188469009a 0x79401588b30abe)) (q (w 0x1e5409781a50c2a 0xae57881de804f 0x251c34d8e171705 0xbec16940678f8a) (w 0x21b461b813a80db 0x1de16a84d511da 0x2262d9836b0ac5 0x249a013c975004d)))) (q (q (q (w 0x37c57c408d8342 0x23c43bd40a38f26 0x4262ba8d84819f 0x9b4090c03b0799) (w 0x9141738bc31252 0x33e10d80ce8247 0x91414181210501 0x12dc1548b908243)) (q (w 0x96c5b8412f89f2 0x63c57b413b8c4a 0x5165e1892901c6 0x1dea0c6c18f1251) (w 0x2c0a067c0cf1302 0x3ec58141db8eba 0x28e43c941db83b6 0x83e4b28bb483cb))) (q (q (w 0x2cca139c2730f25 0x190a13bc50d092a 0xdb42b1429b8cc6 0x2bcc0f387168543) (w 0xaa630d83a083cf 0x1e72107c525041d 0x2fcc3ce42ab88f6 0x16f427d88f285a7)) (q (w 0xc1647c879285ff 0xa8218fc3fb0eed 0x6da150c00d034e 0x122a0d3c1a719fa) (w 0xc8606f891719d2 0x6dc67d836d1239 0x81c2e08c6b0ac2 0x81e19089d10342)))))))) (q (q (q (q (q (q (q (w 0x1e9c1738949034d 0x22d405789170cc6 0x43401382070c0e 0x1e4c30884ff0c2a) (w 0x69e06782d302ae 0x36c06482a10915 0x1e4c067810d01be 0x32616984ff0c2a)) (q (w 0x22d206dc4d91685 0x69c0f586070192 0x25e43cb879305a6 0x46008879a8193) (w 0x69e0f781f919a1 0x33c086825f0021 0x33e45aa40118192 0x188c5b841eb8a4a))) (q (q (w 0x25444d24207884e 0x23240f584610b26 0x18240088477072a 0x9ec064825f015a) (w 0x2ec3cc41eb804e 0x1440a8811d0543 0x1a2c4a881b7028e 0x16441db884717e2)) (q (w 0x97405381eb0732 0x32412f827b015a 0x4423b80cf004e 0x366c3cb40a796b2) (w 0x25e422f8b710c32 0x164442387a7041a 0x9c05384b70732 0x442928b590b32)))) (q (q (q (w 0x11ec4ba879d121e 0x243c25440a78022 0x4bc4bf820d08c2 0x29c31285250856) (w 0x4ea097c01112ea 0x83c0c4800d085a 0x29c2db812f0732 0x6344d240a78022)) (q (w 0x11ec4c980270f4e 0x4423b80cf021a 0x1e5c053898f0192 0xadc5d340a792f2) (w 0x3a40cc83150d9e 0xb9c49481a71786 0x151c4bc87cf02ae 0x15d401380cf0192))) (q (q (w 0x11dc3f080a70fc6 0x11dc3f3801108f6 0x2502097c9750022 0x4ee074868f0a36) (w 0x12bc416883703cd 0x51e05d895d095a 0x17520c6c0591281 0x1c5c36e85a10afe)) (q (w 0x69c520882c834f 0x51c17582ed031a 0x2ec4ae84af095a 0x35220a3c57507f2) (w 0x63617582ed1b8a 0x63414181130711 0x15d4136814707f2 0x24bc3ec82450176))))) (q (q (q (q (w 0x16a432641478faa 0x4ec57987170dba 0x4ee07282e702ae 0x4ec25783370879) (w 0x20b446282b70572 0x9140ab82e704d6 0x25d44bc81470176 0x33c06480a7025e)) (q (w 0x3a418e413b804e 0x10f20a3c82d01ca 0x2ec2ba833d1ad2 0x69e5208bc2831b) (w 0x1b742d1818d0c99 0x51c17382b70622 0x2ec136817902ee 0x1f4c0d38d49048a))) (q (q (w 0x1ff4136897902f2 0x2ec4ba813b0ff2 0x9c0648245025e 0x29c008847b019e) (w 0x18844878636814f 0x29c3d3866305fe 0xad441440a78022 0x3240678027014e)) (q (w 0x185400884770f32 0x9e260884e8023 0x9fc2058c870a39 0x7b403d40a782e6) (w 0x1ee2a3818f1ace 0x10ba064caf301b1 0x443d040cf84b6 0x4ee10a8cd0825f)))) (q (q (q (w 0x13ec41583dd11e5 0x6365198792828f 0x17e42fb8d65120d 0x29e42ec41a78176) (w 0x34ec08b41e78b46 0xc043c941eb823a 0x37e06f8792841b 0x83e2dc8bb30cb5)) (q (w 0xdc2068c0d10f25 0x1e4a12dc39709f2 0x24d45e5425584aa 0x9fe18a831903e2) (w 0xb4e2d18a770bb1 0x5761af857102b9 0x14da180c1d71401 0x1e4a18ec3790ce2))) (q (q (w 0x5fc3c942d785ae 0x97612f825c82ff 0x1e4a138c2710f25 0x20643c9418b8316) (w 0x9e613c87928643 0x1e4a062c0c50f25 0x6143c940d581aa 0x9461288792830b)) (q (w 0x1e4a129c2530f25 0xb6c3c942c5858a 0xcee4a6879285b7 0x1e4a1aac9250f25) (w 0x97c056437191fa 0xe4e4fc8792815b 0x1e4a1caca090f25 0x27ac3c94397937a)))))) (q (q (q (q (q (w 0xf3642f8792876f 0x1e4a1efc8950f25 0x2dec3c943e58bbe 0x109e44d87928817) (w 0x1e4a217cb310f25 0x2b043c940e181c2 0xd161a2879288bf 0x1e4a232cc250f25)) (q (w 0x245c3c942cb8596 0x9d613a879288d3 0x1e4a23bc25f111d 0x1b4c3c940998132) (w 0x122e4e6879288f7 0x1e4a269c9150f25 0x21e43c9451d9126 0x158e72087928a6f))) (q (q (w 0x1e4a2c7c25f0b1d 0x97c08842bf857e 0x16a635887928223 0x1e4a2d9c7bb0f25) (w 0x97c03342cf859e 0x426084879280cf 0x97e1a388cd18c5 0xd1e21d85fb120d)) (q (w 0x1f9200bc017002a 0x9ba2dbc7e90022 0x2fea2dcc0bd19e6 0x27cc21445c79a42) (w 0x188433044298cfa 0x177e10d87988bbb 0x18462db80850fe1 0xa8a328c60904e5)))) (q (q (q (w 0x2b543ef42a38906 0x189c27c86588cd7 0x34645cf8ca68cb3 0x7ec3cb469b8ed2) (w 0xba4176879d0f2a 0x1f5428b87d88d43 0x443ed85770af2 0x1b6334806c8a2f)) (q (w 0x13d41bc83af083d 0x388415c8d66883f 0x15ac13e41a98352 0x1ac612c8b268d4b) (w 0x242a217c2db085d 0x34da0fec1f903fa 0x1ecc0f046d3946a 0x13840768d05126e))) (q (q (w 0x115a0f0c0b701db 0x137c2ce8365132a 0x188432983fe86cb 0x115e01c869887ff) (w 0x1d8a0e3c3fb038d 0xba46e044df856e 0x1d8e0e688fa8ebb 0x1752357c3f90d5d)) (q (w 0x5d41a3476987d6 0x2ec29e853f066a 0x17c07f8128868f 0x1e4e05d812080bf) (w 0x35ea3d9c7090b55 0x1eee2cd82d3194a 0x35ea2ebc5d70629 0x362a40cca7703de))))) (q (q (q (q (w 0x19ba1e0c3c11aba 0x40c239481f8066 0xcdc1e8482b885a 0x10f400f817d0836) (w 0xf4605d883f0872 0x20b6485803b1081 0xbc2423c3cf0cdd 0x1eca178c43d073a)) (q (w 0xfe4272439d8dde 0x1ece435827889cb 0x1a7c6b581c700b9 0x2d41e7868d0e2e) (w 0x2c2c18885d8879f 0xe0c36a8a3d078e 0xf3a427c57507f2 0x15d452b884f0176))) (q (q (w 0xfe41c180390afa 0x2f412f484f8aea 0xe0c01c83ce84bf 0xfe452b8a37095e) (w 0x17c459f8638879f 0x7642e748518c32 0x173e68e844a83b3 0x1d3e3a787470721)) (q (w 0x400a83690e4d 0x1bbc36587091646 0x17dc5b2841b0722 0xe241df87268ddf) (w 0x19bc1de8398877f 0x214e25584cb0976 0x19aa42bc4cb1159 0x30f2335c21b001e)))) (q (q (q (w 0x2166263867d02d6 0x217e42c84810f49 0x217c430c00f0f35 0x177a42cc85908ea) (w 0x219e42c885f8306 0x144c434c57b1ae5 0x1e2c3c68789067a 0x19f427b85890a9a)) (q (w 0x216443386bb0f06 0x9f6434827c8a27 0x15ec3c683e714e5 0x5ac6b98bcd0a32) (w 0x19f413e8789099e 0x144c3c886bb09e6 0x9f643388590f06 0x14942ae85c11c79))) (q (q (w 0x2bc1b345138f12 0x1c842bd8c5d0a66 0x133c0b58d7305aa 0xdac2898529067a) (w 0x1e0c33e827d0f16 0x216443386bb09e6 0x1e2c0a5878c84fb 0x15dc2b885790f12)) (q (w 0x216443386bb04fa 0x1aec307878e84fb 0x216442f827d10b2 0x214307879a84fb) (w 0x144e42c879886cf 0x18dc68086011859 0x9ac3b382b500b6 0x2ec28c840507a6))))))) (q (q (q (w 0x9f412284cf09e6 0xf4e289821b0cfa 0xf4c0a881730bc1 0x5ce13e85130176) (w 0x5e42e78aab0da5 0x31220bcc33d034e 0xb241cc8c9f09e2 0x9f62128475027a)) (q (w 0xb265db80ad096d 0x8ec62484db1435 0x1f3418d43d3894a 0x129411d8c4907a6) (w 0x3ac3f943d382e6 0xf4c13e800f094e 0x5cc33e85770af2 0x9f634187a501d7))) (q (q (w 0x1ca42ba83670fcd 0x9f40758e090cea 0x185c24085de86cf 0x42a1e9c27d0cfa) (w 0x44434581710906 0x203c3fa856f1016 0xd9c1e986db190e 0x3ac13e81730cfa)) (q (w 0x1b6c64388fe8217 0x4421b3c9750cfa 0x15ac25f880b0906 0x1b6c3fa88050732) (w 0x19f411d8c4907a6 0x3ac13e810b06ce 0xeb82e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(5,819738705199677573),(7,14295179351),(8,2040039),(11,3136185197056112009221),(12,72544035543912610829885504),(19,1148544912868360385),(21,314470925711986937148620578848),(22,1031448573710205077),(23,116561924366501),(24,2292135137996567806704209902288928),(33,7969961814378463568007),(35,1144046255204147305),(36,13825794191),(37,4132331908230449299472),(39,9408924972111030304974),(47,7932820611758059298951),(51,564555669647222515329218822197),(54,140200686051501),(55,17114505280),(59,9445813955008480682132),(61,628946084029563664857626370054),(65,17114603713),(66,712789),(68,1085494518219399334),(69,515045322516465967765447049350),(70,132506655146159),(71,594278926303732227210487120008),(76,125906699345972),(77,28715161434176124608938005),(81,117110941712436),(82,75566055071195379098886291),(83,77379554472072916931977361),(84,122105234316143551899140102),(86,100067571884085),(89,1824004580007124998),(95,3099161102320341663748),(96,3099161103420054618116),(97,972865490711134357),(98,84122639949876),(99,117108257235078),(100,14610393316862055637047),(101,14295408774),(102,15369281588),(103,1017926779175133331),(104,10268876852),(106,84122639835188),(107,9372026958920956649616),(108,69825297080375),(109,122603130593312),(111,14295408692),(112,117110270369844),(115,797206957395509303),(117,1013416026077323317),(118,4685909891718528049156),(119,1071983720075542734),(120,31435871731116694447521808),(121,1744948),(131,27203967239144243122667545),(132,6936484734004196188212),(136,127003794268213),(144,25995041347460474903658517),(145,314462765019847561098163421208),(146,680113367083835445),(151,2039910),(155,1013431976379195590),(156,1126021967399051411),(157,797199263834374241),(158,1153045214363582679),(160,69521536635570073923379337),(162,571995401465826033167269027893),(163,9445881502405955829967),(165,1085494519158989007),(173,88859885128368867582066694),(174,4686017986907825692697),(175,1144040757646008425),(180,132506252460177),(183,1013428673683046545),(185,1013423728564297781),(188,2109620688360261004541129220366342),(191,11611185204),(193,123709488111769),(194,11074052148),(195,549710362740045312775152074772),(197,11610923060),(198,103366039478324),(200,4685941425712012869679),(205,414377898989232148),(211,454917993894682649),(212,16949685348168987959449474318762917894),(213,1040455773166428295),(214,1787958190802116614),(224,4648867771589669011500),(227,53332622712849),(233,279807698175818434919547650064),(236,468429891147636781),(237,8523395679932774555780),(239,14905541230836763238432),(240,38386973832958183657906197),(242,56823350899569048402034740),(243,4685981958661032509487),(244,1035911485299957784),(245,1787959290783539220),(250,255033179546553311831286497284),(251,30239925592079),(253,15101075639),(254,61026586763311),(255,38387453335714109019439118),(256,1842034374364053553),(257,1031444175731146949),(258,62871743399174749788635270),(259,1040457422702551218),(260,549710364953614057675222622216),(261,468429891281559557),(262,123709488275508),(263,77380661420846272885686447),(264,1842001386330562566),(265,38387859393796452441759781),(269,1753173),(277,7121222419309793493125),(281,680090276534157337),(283,132506520658097),(287,9445818439365111021713),(288,3173110225794890932244),(289,8120885332),(293,571990141984759834),(295,79169199546393),(296,12282388532),(297,12550823988),(298,12013690932),(301,1148544363515281623),(302,837769598262722613),(303,55531041890309),(304,15100477527),(306,991319),(312,103366039732276),(313,103366039601204),(314,127005875159092),(315,29319882598398821862572064),(316,103365100077108),(319,222852783929048800919285923860),(333,140204444467420),(334,572019281593229374),(336,116551789518869),(337,123709353566356),(338,1148544913740849359),(340,38387933104204405648506956),(341,136903762042976),(342,19647332212725034982252566),(343,123708011446324),(344,126458199482470),(345,468429890140667909),(350,274751466596843564),(351,140200417615924),(352,1148550411634614487),(354,12685107252),(355,74962256316235061543829692),(356,8338941751643828830261),(357,106115557154868),(358,76775645023141755545460919),(359,9408920466859719032884),(360,1315106070867517444),(361,4686022496006152257583),(363,12684992564),(364,1026926276277772352),(365,1548340),(376,27808430162463454560198676),(377,57180846399558),(378,36573806527539157284364295),(380,1153027620096893103),(382,140203907358873),(383,1153061707843297487),(384,38387859393793699971702821),(385,9445881505702947012790),(386,12685000756),(387,140203907670199),(389,7896071221203576725568),(397,126459139006569),(398,77077323008161510090875033),(399,1080943082923106385),(400,104465886789684),(402,4021840609816753848364),(404,106115624304785),(406,4169459613798752854093),(407,572019281996030039),(408,633902378358955601204949336086),(413,103366375276596),(416,106115624075313),(418,1144014920733589556),(419,8707894651356094832665),(421,8449622214436684669076),(423,14905478154053499658272),(424,8449599695888791535749),(426,12282011700),(428,123159664599136),(432,16174489664),(434,4169432591650964299855),(440,100616321007668),(441,16174817433),(442,1026904286045216792),(444,9408852905719489896601),(453,508942495712141344),(455,191321466445903),(456,224306412503116),(457,1153061705024462900),(458,1148518521837371444),(459,7969795168547397214260),(462,257522359100560557044346224708),(463,5172633476378964512527236532404272),(464,3542202753600629358668),(468,140752723869884),(470,125909249695949),(472,8486470664936548933766),(473,140751247286460),(475,124807187562548),(477,486445941139406933),(479,36573843421020161032355848),(480,4169459613798350053421),(481,468430992672677956),(484,140203907653820),(486,140202498072628),(487,153824911779833403485494900672966397435908),(488,30226540074124144762257433),(490,495453140528062471),(495,117107988676660),(496,1080963974248079414),(497,50583239565331),(498,140203907358772),(502,1837530776884428881),(506,544758604907153001017950543893),(511,1148540515291488439),(513,25692551701197325070286852),(517,1126036810805813300),(518,8892253978219376681096),(519,633891794871571182980719616025),(521,5192928283521582371481575832928444),(523,77378188899537875133767748),(524,252558206309930223141543526404),(527,77077323008161509956657305),(528,1148550411634614491),(529,14351972260597132320786),(531,990910129816936500),(532,68010194902618802256052384),(535,11946631220),(543,1769943792292634630),(547,972894631594926228),(549,468429892758446116),(551,7637744768020833730696),(552,16712081601),(553,869295345074798742),(554,125905155539078),(555,1842011281465352196),(556,21442624430087),(557,8523409190731657134287),(558,9445818456958974992544),(559,100616455241780),(562,9445881505702946955316),(564,10000318516),(565,59927746158624),(566,999917878961954963),(571,8855121764102300934165),(573,1148522920622063668),(578,9187437903399185727636),(579,4538191810746502094868),(581,11007107124),(582,30238717452295),(588,9408924972109620846768),(589,8523368657784918974599),(593,130307094978766),(594,16107118697),(595,125358687854692),(600,191321466445908),(603,124259512541362),(604,1013431426489106636),(606,9445746396066469306528),(608,14832804046),(610,97926828761958441661038596),(612,8523368657785120546951),(617,81922609938484),(619,140751247196334),(623,35738087759892),(626,62128648831057),(627,1013430327178879126),(629,29140346839060),(630,12913288357382778961998),(635,140203236532431),(638,98417364869254),(648,1153061708514304183),(651,69823509822540955417124928),(653,218254735982601),(654,12617670708),(657,213861857525859),(667,103365771165748),(669,4685981958661636407358),(673,10805780496),(674,131949516218453),(676,3837386691972967055367),(677,619036514732201521058603835425),(683,1148555359302697153),(684,619042261483807790925434208406),(685,9408924971002659086368),(689,1204276),(690,9445746395516713041981),(692,20106662774517447867734071207283277828),(694,140203102167233),(704,2619698896935045136423),(705,110016382124033657992216644),(706,38387379737914290452594750),(708,140203907539151),(709,132506520928429),(711,5071162016309453935514758474547253),(715,110621398517234025747955790),(719,436884902009765913),(724,864791743836618804),(725,98531291680774055686422596),(726,69825498677327),(729,103364361871412),(731,116556286443604),(732,46733271146501),(737,4685909879624235933721),(738,9445881515601101832366),(739,269899643983874461590041829422),(742,118209782268051),(747,35738289020960),(750,140203706269886),(751,1753300),(753,38387232154952300551921689),(754,29139474259987),(756,53327991848977),(757,9445881515601102069975),(775,16711950551),(776,1035945576267448422),(777,140754200223897),(783,468430992873914404),(788,9408857406568660320428),(789,1126029663510569148),(791,69825297104947),(792,160950945708053964401347338262),(800,140203907522765),(801,140754602934492),(808,116011094409268),(812,1153061708313092311),(814,1153061707239350462),(815,1148550411030552789),(821,14362288215),(822,508967237810921489),(823,414377900196921350),(826,16711950549),(831,136905372737751),(832,27203708975707365537128454),(836,213856219611140),(838,216055242866692),(839,218254266122244),(840,9408911456361728368806),(841,213858904293420),(842,222652312633348),(843,3318039),(844,224851335888900),(845,1085491219684565180),(848,69825431330863),(849,1153046313942114478),(850,59380540940373),(851,247727118711201797),(852,1085494518219284663),(854,3252503),(855,544997684701659233),(856,100617327681673),(857,1085468127524077704),(858,3542180232853445001236),(859,3219739),(862,8707894651365021622478),(863,140204444451004),(864,140200014872726),(866,2400521),(867,3252517),(869,3350821),(870,3186983),(872,3252519),(873,250089580487348004608691716100),(874,32946955209650384962371588),(875,252565763055637102942576877574),(876,216057927548972),(878,217707194990636),(879,7047480493306289627272),(880,222105241501740),(881,224854020571180),(886,3350833),(887,164713947622735289678068531595621719113780),(888,432396697558696012),(890,288263915149049900),(892,3350845),(894,1085494519159038164),(895,3350847),(896,2398355985746165424149),(897,10847144912743133528070),(898,3318085),(899,3187015),(901,3252551),(902,3285319),(903,3318087),(905,222657145061452),(906,17114603742),(907,217709342736460),(908,15052948535398095282194),(909,218259904036963),(910,6382978816356022435886),(911,3318097),(913,1071983716048068679),(914,140201625657527),(915,544991085953859592),(919,3318109),(922,192965498683396),(924,3318111),(925,15089819488501457166344),(927,18135842856281024290144260),(928,127008761233591),(929,140754602918061),(930,9445858997602831007948),(931,53332018831392),(932,3285357),(934,29319882602901321105727513),(935,29319771922436878177140761),(937,436884902144081945),(938,1148518522240204950),(940,8892393620049026105564),(941,117661972824128),(942,572019281391788079),(943,2361457991252017717270),(944,9408852906269715611783),(945,270246217769164845),(948,508967238281003087),(956,382841706414252057),(958,2292184663457042560691373179519020),(969,3173222820734921252885),(980,29017724939481407440912404),(981,140753663270973),(982,30225359338372845508173830),(983,97866468073524),(984,116011228913830),(985,106113879146548),(986,468418346275250181),(987,30238247649287),(988,10847144912741254455302),(989,4685981958661636489263),(1033,468429893093924934),(1034,2089231806845254059076751081005060),(1035,110621398472192531379216462),(1036,4685968447862754123823),(1037,83023128215684),(1038,129757607592124),(1039,608036532934787092),(1040,140200686117036),(1041,69825297276990),(1042,77380661375804228828143804),(1043,382838957635182617),(1044,382838957366747161),(1045,999917328065290387),(1046,34088551882759),(1047,3689546993467687747588),(1048,130857387319462),(1049,314470925601283958557255327788),(1050,572024230469492798),(1051,14646962521644095184919),(1052,508942496181780497),(1053,572017629976780822),(1054,103363288014900),(1055,414377898519330841),(1056,34088551882774),(1057,140754603049180),(1058,1035951621635096640),(1059,14647129172425581174790),(1060,139652339761278),(1061,141303955062848),(1062,495453140528439366),(1063,18777556473201942259867728306929475588),(1064,8117414136789093621828),(1065,1013431417897648134),(1066,105015239254048),(1067,1153054010859167932),(1069,2361467000100808409132),(1070,15369781421),(1071,123709286785177),(1072,14363041913),(1073,140203907580077),(1074,17114800344),(1076,15101075565),(1077,12953559092),(1080,572024229194113079),(1085,12953534641),(1086,30240126828564),(1087,140754267365564),(1089,55313890563358362293239828),(1092,1153054011127726268),(1094,3320765255823988736044),(1096,118209782366343),(1099,16174760113),(1105,127008962683013),(1106,1153042463503818926),(1107,572019281996005438),(1108,118761551708308),(1111,140753663271100),(1112,100617327526020),(1116,140200551833772),(1118,2089209),(1119,10805780576),(1122,69825498669118),(1123,116010759012502),(1124,999920078253867162),(1125,14832746700),(1127,1035927977974374454),(1128,8523287566048020906046),(1130,118207768879236),(1132,7969817686545534173316),(1133,572010484829126688),(1135,571992890495352870),(1136,869298093920936096),(1137,84122639843460),(1138,10268876934),(1139,972865490711019653),(1141,201766424133708),(1142,140754267316417),(1145,140754603065566),(1146,3763527634444456501268),(1147,15906218120),(1149,32989040255012),(1152,571992890495336480),(1153,125909249663140),(1154,999917878962200726),(1155,382835108740366361),(1156,468430989786751023),(1157,34088551882790),(1158,1548462),(1159,1810638),(1160,122060556427411),(1161,3984965149814021595204),(1167,30240126844950),(1168,124807321936022),(1169,100617327853740),(1172,571992890495377446),(1174,132504104657056),(1175,1026926273861558336),(1176,62128917282848),(1177,136903627808961),(1178,292763115857379348),(1180,55531511914578),(1181,508963937866588197),(1183,414377898519330836),(1185,16711868629),(1186,1085491219885859020),(1187,1026920776303419446),(1191,292764215905984532),(1193,382836208453320729),(1195,8993669139),(1196,1153042463839453344),(1197,32989040254996),(1198,55531511914516),(1199,508963939007643716),(1201,554002134774620228),(1203,2097272),(1204,105559626096665),(1205,508960090381361177),(1206,508962288934977606),(1210,2040049),(1212,2040001),(1216,16711868569),(1217,4649007398023202455628),(1224,1153054011731583152),(1230,572024230469492830),(1232,16712081633),(1234,127008962560166),(1236,77077544414117043620905126),(1237,972895730301067411),(1238,968374535333134468),(1239,9408965501208202059959),(1240,495453140528439334),(1241,1153045212618424494),(1245,1148544913941913775),(1249,77380144799408473029337248),(1258,53332488495121),(1261,896273507364388902),(1262,1148544911525994674),(1265,8855473099851636269140),(1267,127008760733831),(1271,508963937061052424),(1279,55313890842610679671480414),(1282,824249999797502003),(1285,5192891128091292202964429914841142),(1286,140203907670209),(1288,1013428677710069908),(1289,1144039658134380649),(1291,140752858087598),(1292,77380144817425069285744660),(1293,15301812329),(1294,1026920778719633462),(1296,100616522317956),(1297,77380144799411771899838671),(1298,5192915901098764279178310517956818),(1299,77380144826437217417699504),(1300,130857387729079),(1303,454899300049502253),(1307,508963939007627272),(1311,140754602934462),(1312,1787959290313760772),(1314,4685972948162437439538),(1317,4685972947612547407904),(1319,3173083187703512612868),(1320,4021840617514677665836),(1322,34088551653395),(1323,53332421550148),(1324,572010485097603104),(1325,4501460462632102674469),(1327,1080994217999442092),(1331,1153061709118283964),(1333,34155991781788153232621605),(1334,69822679752751),(1335,140202632290494),(1336,508960089911697440),(1338,118209782145156),(1339,69827176046639),(1340,69825296998447),(1341,140203571814588),(1342,4132561614353581309996),(1346,167681563672652),(1348,468430992672219143),(1352,468430992672809039),(1354,277313379838514087694780465161),(1357,1067410293070004260),(1358,1157525167309062198),(1361,1153058958930034894),(1363,69825297129531),(1364,1080990367291875392),(1366,544992186538844167),(1367,990910129817288852),(1368,103908211408928),(1370,572024229395554336),(1371,108312969494662),(1372,216060074876946),(1373,468427692124086289),(1374,105011884277854),(1375,972895727079120967),(1377,468429892288651341),(1379,69826370846779),(1382,4169432579003291901989),(1385,1085494518957400239),(1387,48362678163893037057048644),(1389,999917329072046230),(1390,314465183056012789434441646124),(1391,50583642480708),(1392,129757137453228),(1395,17181614132),(1400,1824027674583752780),(1401,1783495277937418316),(1406,9445881515601102094542),(1407,91270471360521),(1408,126452360945775),(1413,468427692862636064),(1415,130307430326404),(1417,3837386691975785865248),(1418,55313042229327946379411543),(1419,463906499438460975),(1421,2089231806845254059076751080964100),(1427,10268852361),(1428,53332622385169),(1433,418884249006489676),(1435,1153058959735431388),(1439,1067410293070250052),(1440,140203706032318),(1441,62128917299232),(1442,7969961822626344386713),(1443,4169450606599229415441),(1445,62129319985231),(1446,972865490711117959),(1449,720660063086321797),(1450,129757876101316),(1451,972895731307823254),(1454,4132561614353581309989),(1456,75566719190007529650520212),(1460,508963937061117969),(1463,52232909922324),(1464,1126026915805282482),(1465,990910679573217413),(1468,436884899660742676),(1471,9445881521099398504670),(1474,140754267373761),(1476,140203102052543),(1477,3689610048812018343940),(1481,1842018978516606982),(1482,9408879927867479834831),(1485,1080994217999245484),(1486,132506520928420),(1489,81917643235378),(1490,96768164569223),(1492,14430150809),(1493,130857387704455),(1495,549493036112338997),(1501,571992890830938160),(1504,571992890495352854),(1505,571992890495377430),(1506,4685864843627626668057),(1508,999919528296767623),(1512,69521425955105635693084806),(1513,999919528296767638),(1515,1067415241073754160),(1516,1080984867586605108),(1517,72846230253998042341875732),(1518,140203907653852),(1528,1144046262788145329),(1532,140203907326135),(1534,38386715538020300621275180),(1535,88859885128367218314625030),(1536,127008962560183),(1537,79171347292193),(1538,83569393803297),(1539,132506990641345),(1540,1842018980395655174),(1541,131956831363177),(1555,140203907670206),(1556,9223881000793783410705),(1557,572024227046481959),(1560,279805884713302022934367354884),(1564,1130524467044843668),(1565,140754267316412),(1572,132506252320944),(1573,123709488275604),(1574,16174915777),(1575,125357547167876),(1577,544996034964398118),(1580,1837521980522930254),(1582,72544293960510362747142292),(1585,454892702778163205),(1586,132506655170724),(1587,140203706294494),(1591,572024230469156911),(1593,33539064520742),(1596,1071983720075501775),(1601,140202900865202),(1603,15101305038),(1605,1324087980348203017),(1608,4169432590551519699012),(1609,62129185644621),(1614,139652338819167),(1615,131956697145449),(1616,131947905663008),(1617,53332421533776),(1618,508963937866604583),(1619,123709488275652),(1621,279807698175908521207222878284),(1622,84023517582450822507331602),(1624,382851053470777349),(1626,544991085618315332),(1629,3763342978061292322820),(1636,88255274563518880117104644),(1638,2140065532221906542598),(1640,508967238012510256),(1644,77379554481079565961142425),(1646,999917329071923353),(1650,10268778512),(1651,9408915964910768808070),(1652,127008761372807),(1655,17593863929873),(1659,1071983720075411639),(1663,968374537145335961),(1664,382835107062530056),(1669,720660063086248069),(1671,121502545084448),(1672,7969961814378463568008),(1676,123709488275589),(1677,30829859164184106292781062),(1679,468429893160902701),(1680,1842007985816510510),(1681,572013783833829438),(1682,436884902143983641),(1683,126457663250599),(1684,34156250045217882449068076),(1687,382843355748802585),(1689,34156176249234388490338350),(1690,55531042127892),(1694,17114986961677228093904426061900455940),(1696,27204004159657834113449988),(1699,572024229798355023),(1700,454910295635566617),(1702,468427692728123400),(1703,3837377684776531107872),(1704,69826370871355),(1705,3837386691973973835783),(1707,140753327849533),(1709,508942496182009901),(1711,508967238012370989),(1715,3763397025106856566790),(1716,4169432587802539434032),(1717,57180980633668),(1718,1819524072808636460),(1724,4169459613796068098093),(1725,554003234286264358),(1729,4169432579004164341805),(1733,508963938873499696),(1734,125350030491668),(1735,52232909922372),(1736,441403896880578610),(1739,8707854098071546609758),(1740,12953329760),(1741,572024230267854903),(1743,508960088569397265),(1745,4169450606598088564753),(1746,88255274473445787856699396),(1751,441397847553171511),(1752,106115691372716),(1753,869295345343234198),(1754,1819489987813892140),(1755,508966138500735047),(1761,69825297096763),(1762,288263915149049893),(1763,1148550411634647238),(1767,1639370194458222636),(1769,288265014862004261),(1773,1010193228048634083570570797104),(1774,4021840617514677608492),(1775,140202632290487),(1776,9408866420359413891126),(1780,17114341529),(1782,1157525167309324342),(1787,140754602811582),(1792,2039872),(1797,19647295310230786880356356),(1798,140754267447501),(1802,140203236270269),(1804,125905893957768),(1810,1819489987679658030),(1813,130307497607374),(1817,869295345343234214),(1823,69826370822199),(1825,140753663393966),(1828,35735805788177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711946 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf4085c1a70a65 0x12ec3118b8484fb 0x31340b9867d0732 0xecc15a895a86cf) (w 0x284409e80af0732 0x19f4653842508ea 0x1e94007879b02e6 0x2bc69a43b38cea)) (q (w 0x14cc2fb816b18ba 0x15ec2c88789067a 0xd9c33e84cb0c76 0x3ac1d9878305aa) (w 0x1016311863687a7 0xf4c240c3990976 0xf4e0b9867d05aa 0x10f425584050731))) (q (q (w 0x101605d8829056a 0x101425dc5910f3d 0x18ec2bd853302e6 0xad433e843d0956) (w 0x2ec21d85f71052 0x1202202c3d301d6 0x20a415a81730cfa 0x12ec31d448187a6)) (q (w 0xad433e84810996 0x1012240c3d31052 0x254c240827d0a62 0xecc3cc83d301d6) (w 0x18dc311842881d7 0x217c0b8867d0906 0xb540b980eb190e 0x5ce1eb8c7881d7)))) (q (q (q (w 0x3ac435816b0851 0x9e213ec67d027a 0x133c13e43b3830a 0x3ac0b582ae84fb) (w 0x1e6c335826081d7 0x254c1e1817884c3 0x14842a4833d1a92 0x18044544179848a)) (q (w 0xf4e4168d66855f 0x101631a8a5f0c6d 0x10a61768c2b1215 0x6340bf8a750ea9) (w 0xafe12882bf0676 0x9d407088911359 0x14942c540e184a2 0xe0c009845684eb))) (q (q (w 0x119c14844578712 0x394074868888cf 0x340401b87028903 0x1b0c3668481123e) (w 0x339c2b040379992 0x91401b44838abe 0x12fe01e8a4e8977 0x132e07581fb0f81)) (q (w 0xb3a26dc3fd1b45 0x3541d942cf87ca 0xf341dc8a7a89e3 0x181c13943b990d6) (w 0x1a1411683328a27 0xc7e1fc831e845b 0x4a408083f90f91 0x2f62199c31f02da))))) (q (q (q (q (w 0x13c4006454d81a2 0x114328846e8abb 0x2e9207fc0ff025a 0x14dc43d800d11c2) (w 0x94c2d981630766 0x8c00643b384e6 0xeca011cb4d0262 0x1f2098c0d110d6)) (q (w 0x8d4115809107b2 0x196032816d0386 0x1f6266840919b1 0xa8a0b6ca250c65) (w 0x21544c8422b81a6 0xa4c56342358cb6 0xc7623e831c8547 0x3021d9c6a118dd))) (q (q (w 0x3142d440c18036 0x62c26940c581f2 0xa341ca847b0346 0x1e7207cc2510642) (w 0x300c3ce4321980a 0x3444885de872b 0x9442b1835501e6 0xf66128889086ab)) (q (w 0x13a219dc17f0675 0x22bc1cc438d871a 0x5a433c84ef09e6 0x102633c885682d3) (w 0x1df2237c62114cd 0x2c2c1e58219067a 0xac4c182b71b16 0x55c28689350482)))) (q (q (q (w 0x15e405d800707f2 0x1dac0b0854c88f7 0x1ef4163857b168e 0x13fc2e5813105b6) (w 0x484416866e899b 0x14de36a86a489a7 0x153605784c10891 0x160c18a82670875)) (q (w 0x29f43a58db50a72 0x295c3a38b0b0e26 0x14e61228a2f067a 0x1dea207c33d081d) (w 0xac430845838262 0x162e0b08b528563 0x155a20fc47d083d 0x94471945578c42))) (q (q (w 0x19600480648b67 0x29a1ddc5770775 0x2f463140a7827a 0x7ce0f988188b83) (w 0xefa2e7c8210cb9 0x2e400b43bf8aee 0x2e629082f4802f 0xbd618b86310629)) (q (w 0x6ca025ca770095 0x322f0c23d034a 0x14da2fbc0690b9a 0x12043af460186b6) (w 0x188c16a887e8c23 0x14342718c588c2f 0x169442646318a1e 0x3344188826a8c6b)))))) (q (q (q (q (q (w 0x9241b48b0b078e 0x1a7c34e868d0e0e 0xfe41c4803900ba 0x1b0c001817c8ca3) (w 0xae434b869301ea 0x9ac1368e25056e 0xa043c98283032a 0x199428840f5848a)) (q (w 0xa062ce8768832b 0xac2141c00f0f05 0x4462268111001e 0xa3a0c4c1890361) (w 0x356a082c1a3020a 0xf408c42b18572 0x8f41ca45118072 0x19763598cfe8cb7))) (q (q (w 0x19ae4538abf0a75 0x2d5a337c3db1a4d 0x17da020c041008a 0x30c0954045834a) (w 0xa3c36f828c8187 0x19603980648ceb 0x7600f801d10f9 0x1cfa039c6750369)) (q (w 0x83a0dac0050162 0x11bc3198305075e 0x190a107c6210b1a 0x149a1d7c4f90986) (w 0x243c5ee446f8792 0xf0c5ae458d8b12 0x18ce29086a50c3e 0x20ba341c2fb0209)))) (q (q (q (w 0x19641cc4689867e 0x9c60bf82708d17 0x344d5866f08d9 0x18c03481270bee) (w 0x1a611b8a2680c7 0x51c410860904e1 0x210a093c86b1bee 0x155c26084f91c56)) (q (w 0x118c0b642378ada 0x377c03686c10982 0x8dc21286210e4a 0xed4161858e80db) (w 0xf343a288430c6e 0xbfc013416d8c42 0x2e74624802e804f 0xa9c2ff88970a7a))) (q (q (w 0xbe2c38889166e 0x179a138c4f31445 0x234114851f167e 0x7ec3df42298b6a) (w 0x190a153c7cf01d6 0x13d417f82c3990e 0xad419a8d2e85ff 0xf3605d88891432)) (q (w 0x1f142bd8d571a91 0xf363bf83cd00ce 0x11b627a876117a1 0xe6420a80650b9d) (w 0x11f41bc841f03b6 0x12e2032c4f5063a 0xc761ef8445088e 0x8ec24c89911289))))) (q (q (q (q (w 0xe621bcc5b10842 0x5c44e184bd00fa 0x18e415a888280fb 0xc7c1ca850f0956) (w 0xb7c08288e487bf 0x10563b883951072 0x194c0c789db08e5 0x181428f892119fe)) (q (w 0x320a20fc1010c0e 0xf7a210c259085a 0x2c9c09480af11ee 0x40436086210842) (w 0x12404343df8f2e 0x6e40db81e3089e 0x2b5a043c06b0462 0x1dc420a833d07fa))) (q (q (w 0x1f843e987fd0ff2 0x21c42e8c0b07be 0x302c20f81010d82 0x2882043c7a10f2a) (w 0x343a0f1c6750302 0x7741188639063e 0x188421081e30372 0x107c08086c111ee)) (q (w 0x99c36a41dd9816 0x8544f7831900a6 0x5d40b081b90ee2 0x1a9412f861f1696) (w 0x1ff43fc833d0a42 0x21740ee87e10fa6 0x4043608c0b083e 0x21c3d0806302a2)))) (q (q (q (w 0x1f12029c5df0f2a 0x133406684ab0212 0x1efc3e482db0916 0x18e605860d0f86) (w 0x2362043c10101f1 0x288207cc251072e 0x3142d4845f01aa 0x47c3d7800c81ab)) (q (w 0x31407c80d501fa 0x18c12880870912 0xd3a029c60d00a6 0x2dbc23d40c58d2a) (w 0x2ec3a387a31686 0x1e5c60287990ef6 0x14e02980d58f3a 0xcea07cc2f31665))) (q (q (w 0x206c139411f85ae 0x67418281a3031a 0x47c36088b90512 0x14e3ca805304a2) (w 0x1ce41cc83bd09d9 0x2d0c1a784d70a1e 0x113431e87a307f2 0x171416f81c50bd6)) (q (w 0x113c1cc418d8386 0x135c035823100ea 0x7140e18151072a 0x4043608797031a) (w 0x1e7402985eb0f2a 0x17e46d240758bbe 0x6e618587ce831b 0xe4c08f80990809))))))) (q (q (q (q (q (q (w 0x14c31080630133 0x262031c0d500ea 0x8041c840758c42 0x1e5403180748133) (w 0xadc4ad405380a6 0xf042908435064a 0x2c4c585859d0502 0x2d0c28784950062)) (q (w 0x91458b874707f2 0x302c3d087a30063 0x3d42a7896c80c7 0xc441868cd11216) (w 0x1d61228b1707f2 0xe7c06ac435079d 0x16e43c982df061e 0x1e841fc807512b6))) (q (q (w 0x302c22680630f46 0xf0c29b40638c42 0x3d4290833d04be 0x47e3c98245162e) (w 0x18e3cc810d00c5 0x71605a843508ad 0x1e5a0eec1cf1b05 0xe22031c05300c6)) (q (w 0x10ec00a841b09ca 0x2f400e887d087a 0x18e031879c817b 0xb841878acd03e9) (w 0x4ac3c980b501c6 0x1d45d188fb12b6 0xc405e83f902a2 0x43400387f10fe6)))) (q (q (q (w 0xc660581b9048a 0x136c4ea85c70631 0x3c40ac821f038e 0x1f7c1b28b1707f2) (w 0x43401887e50fce 0x1e7460581b9048a 0x14c30680630912 0xb1c1708ab08063)) (q (w 0xcf42ea857b064a 0x260c58583cb0782 0xe2c28784950956 0x1c30687471686) (w 0x17c2ae406387f2 0x1d9c06882db0ac6 0x18f4614806302a2 0x1e6c3d186211816))) (q (q (w 0xc43cc8c0b000e 0xc63ce879700a6 0x1b0a02fca550189 0x18a03accc90c22) (w 0xc8460580530c7a 0x2132078c7a30062 0xe9c192888d078a 0x19842cc85d51abe)) (q (w 0x136416f82e105ca 0xbcc4c1412b892a 0x11c42bd83570502 0xab415a80e30c72) (w 0x113409587530bae 0x136425583f90c7a 0x18840ab8b43092a 0xd7c1b280f88373))))) (q (q (q (q (w 0x2d0c24a81b90fbe 0x1f943f3896b02ae 0x14c60580f10f06 0x1e5c30680310922) (w 0xb1423740318f3a 0x10ac23283030c16 0x1994107839909f2 0x14e3108589010e)) (q (w 0x251c043ca570c65 0x1f1c4878bdd0f8a 0x232c43140f18b96 0x1e5408086c1032a) (w 0xc4003879b0b12 0xc6c5fc83c881f3 0x3e601880f9119e 0x14e40f780f51001))) (q (q (w 0x2f7416f890b062e 0x275426c84ab147e 0x199400385cb038e 0x78e20683988373) (w 0xebc11e806b02c2 0x19942e585390ee6 0x156c08681b90b12 0x58429c87ee82c3)) (q (w 0x5862ad80070b96 0x1d1c043c33d010d 0x58402987f10fde 0xc400385cb0ab6) (w 0x8f40f1416181f2 0xe243ba8051075e 0x172c25785070c66 0xcf42c4866502a2)))) (q (q (q (w 0x1a542a487a08373 0x1e4c05a852d1b6a 0x6e44ae83bb0896 0xcf412f8a2f14ae) (w 0x163412281590f3e 0xc43cd81b9800e 0x58607c8161000e 0x584029c0530f35)) (q (w 0xe620b0c0070062 0x383426182df1bee 0x214310895b0242 0xf2415a8bdd0cca) (w 0x43404280530636 0x14e01880f902c2 0xe6c2c4819501e1 0x1e6c2c4825b0732))) (q (q (w 0x1eac41440f1800e 0x172c2ad85390f12 0x96c1cc81b90cca 0x156c3f740f98b12) (w 0x1e143f8815702f2 0x124401880f101f2 0x3c602980070c1a 0x162412d820f0731)) (q (w 0x21c25340f98cca 0x1fc40ab855b0e8e 0x172c07880f90f0a 0x1c30684910062) (w 0x24d440a408780a6 0x19942c48aa281e3 0x3e612d831b0c42 0x21407c85710fe1)))))) (q (q (q (q (q (w 0x14c043860d0922 0x125c6c840318062 0x1e5c018879880a7 0x13d438a40318f3a) (w 0xc601880850f36 0x36d436e80b303d5 0x21e172830d091a 0x1e6207cc51b0239)) (q (w 0x4866f480318062 0x4040068b271a15 0x1c9416a841282c3 0x1e5417d86690c42) (w 0x15b455141958062 0x96c33486210f3e 0xe620bccc0b02f2 0x49e33483b9024e))) (q (q (w 0x1e8412d877b02f2 0x4842488031032a 0xc417e81218c1a 0x1624626839882f3) (w 0x5e4306849104b6 0x1d2090c0310242 0x1d64a98829048a 0x5e61db802d04f1)) (q (w 0x1e6401880830241 0x54009887c8063 0x239a009c01d146e 0x1c3cd408382c6) (w 0x1e64018821a8243 0x65641b81168063 0x256c170821d1a79 0xe2c12287530b3e)))) (q (q (q (w 0x32420dcc1570d4e 0x19a441241e38686 0x295c4c141eb90d6 0x1e7c5a1833d1ad6) (w 0xf3c1dd41f594e2 0x25b41c48651109e 0x1e7c05e83f9067a 0x1e8c0fa879702b2)) (q (w 0x10f420d84e48403 0x1240d9421d9a6a 0x23ec035808f02ea 0x243c031854b1806) (w 0x1e5c31e862107f2 0x15ec1138ae08093 0x243c03185db1806 0x1e5c10a885d07f2))) (q (q (w 0x1494152863d0092 0x1e8c3bd80310f2a 0x327c1004049894a 0x11342a3863d0092) (w 0x1263ce80310f2a 0x1e5c3d1832103e9 0xc843cb408f821a 0x23a0d9c10d0d4e)) (q (w 0x14a464f844d0c7a 0xc42a381b30976 0x86c02487950f3a 0x40402280728093) (w 0x23e29281ab034a 0x2bc32841b38ef6 0xcf41fc812912da 0x367c3cf854304be))))) (q (q (q (q (w 0xa3c59382df0f46 0x327c22681010b9a 0x6942a381b30ef6 0x195c67b41b38062) (w 0x6cc3ce41f588e6 0x7d41ab896c8367 0xa3c46386070faa 0xfe40808cff011e)) (q (w 0x6cc3ec87d30f02 0x6ce0188049034a 0x22e4314860908cd 0x26944dd852510ba) (w 0x80601881f5834a 0x293c20e80bb1b19 0xd400b827b089a 0x2ec0ab811d022e))) (q (q (w 0x146c1df42158402 0x106c25986f10e56 0x34d40f1843d083a 0x1ff43fc81a7067a) (w 0x2ec1008c9f042a 0x6ce02481b30f2e 0x120c4f3804d00e5 0x1360d28525134a)) (q (w 0x134090cc9f0241 0x12601880490366 0x136018866705fd 0x12602482610092) (w 0x8d20d9c6fd17b9 0x19641cc89910cb6 0x16c431085890cca 0x8063cb80490062)))) (q (q (q (w 0x101c25186a301dd 0x1dbc11e85ed0bce 0xcf42bb8229038e 0x23cc0d984d90fde) (w 0x2143f68665184e 0x80402480310b62 0x86a077c2010eb6 0xc402480ef0582)) (q (w 0x8bc0c081b08093 0x3441885bf0c52 0x1a0c2e687b10c0e 0x1e5417d81a513ba) (w 0x4ea077c0490062 0x38545a0832b0b32 0x10746c6413b8cd2 0xfe461840b5816a))) (q (q (w 0x20b405a81b38026 0x4ec16f8b891216 0x12407785790a8e 0x2d63ce87a30062) (w 0x1e6a077c22f036d 0x15e43c6413b8a8a 0x283405a813a838f 0x19205ac0490062)) (q (w 0x26ba032c67106f2 0x42a09dc9dd0c06 0x282c31d89470af6 0x385464385571bc2) (w 0x19c4184863d09ee 0x19c41bc877f09ea 0x2d410d80650276 0x2d407580310092)))))))) (q (q (q (q (q (q (q (w 0x16fc5d540498092 0x94c0bf800d0392 0x158c24584f10a26 0x19616d80d1085e) (w 0xa24006818b1171 0x9440d285cd07b2 0x2d602480310f2a 0x1624332820f0d15)) (q (w 0x5ec362805c8217 0xd741e3857f0cda 0xfac00a896d1b6e 0xc200ac33d077e) (w 0x18a02ec04900ca 0x18e401878902ae 0x36dc10c88eb0b5d 0xb1c2bd85db0baa))) (q (q (w 0x19630684ab095e 0x112c64980150ddd 0x5619e896b1272 0x295c00a82db00c9) (w 0x561fc833d12da 0x55c52b8b0b0e9d 0x2f4a032c78d067a 0xd4c27c8bc90016)) (q (w 0x150415289030732 0x52005c525019a 0x19422685470c7a 0x1e5c64f863d00c6) (w 0x124413d800b0f3a 0x12405a805d0c1a 0x20418b400b8062 0xe44389873b1b6a)))) (q (q (q (w 0x561fb815707de 0x2c02485b10215 0x1eca005c21b0062 0xb629280cd005a) (w 0x124409386690c2d 0x12400581310c1a 0x2c016812080bb 0xf9402e80310092)) (q (w 0xb0a005c0490016 0x2a016c4f50cce 0x1e64042879b009a 0x353c2cc87228017) (w 0x293a018c32d05e6 0x7740e040499512 0x1761908b42809b 0x18e126841d0bf9))) (q (q (w 0x19612680950509 0x1a5405980e516f1 0x256c15a862a8103 0x111c22180af076a) (w 0x2ea400540b589a2 0xb7c05880c48217 0x16640718661022e 0xe9c1ab85d515b6)) (q (w 0x82402c805505e6 0x373a062c00b084a 0x1cb4290846b0e92 0x2ccc25a8b4b0502) (w 0x1364062c495018a 0xfe44b581571686 0x1f0c3e387bd0efe 0x302c00584310f92))))) (q (q (q (q (w 0x4ac02f41218c42 0xfe45a1896b091a 0x1e8c3bd87a10026 0x2de2093c621180a) (w 0x55c1228b1701e2 0x1e74605812681e3 0x48608581210f2e 0xaf4179854f18e5)) (q (w 0x15ec14085d51666 0xc5c15a8219058e 0x125409583150bae 0x18345a1850f0956) (w 0xfe400586210862 0x1e343c58321024f 0x1b4452087b88257 0x357c6da86dd0d2a))) (q (q (w 0xb8417286610b32 0x1064370413185be 0x34942eb86950432 0x1640988a550ea6) (w 0xfe4093820900aa 0x55c310800b084a 0x4ee02d8a94824f 0x48409581270f45)) (q (w 0x486605810b0f2a 0x1364095c3211941 0x1e5c3ce810b0242 0x48666e877a8217) (w 0x1743c6417b8016 0x5ee0bd810a80bb 0x40402081a300e5 0x10600583b108f2)))) (q (q (q (w 0x42c0bd84d900ba 0x10608580410f0e 0x2d0c49883f90189 0x55c00584310f42) (w 0x1e8c15f86211816 0x36a02ec0410216 0x10402e87a302ae 0x3c2020c7970f3a)) (q (w 0x55c353895b056e 0x4dc1ee8c6680bb 0x1094020847508da 0x19a457e40c58016) (w 0x972078c0c501b7 0xf7430584730156 0x29bc479852705ee 0x1094310856d0cd2))) (q (q (w 0x377c00580c501e2 0x11040a340ab818a 0x19a406d8643059e 0x314055842503d6) (w 0x13045b940ab8016 0x109423c81db172a 0x1234098805e818b 0x1e5c00983f902ae)) (q (w 0x1e8c31085470f2a 0x2c062877b0156 0x6ca06dc79d0156 0x3c652a890b105a) (w 0x23241cc85910d79 0x18842608b71015a 0x327c29282a50a4a 0x2c055842501b6)))))) (q (q (q (q (q (w 0x9e334802681b7 0x36c085c0ab0016 0x11d422d802c81b7 0x36c0558425005b) (w 0xc459940db8016 0x2c09080da8063 0xa441b688b08243 0x4c60d28a7508e6)) (q (w 0x165455780a50731 0x3415a82c7161e 0xb7c45c836d0ea6 0x183453a813108e6) (w 0x2ac0fa8621084a 0x1e7a052c00b0982 0x10c44b58b0b0062 0x22a018c1570016))) (q (q (w 0xb1c5cd81c30462 0xc2045c205027e 0xcd41a683990926 0x6940fa80dd155e) (w 0x36c09080a50156 0x1e743cb800b0982 0x1ddc04584a88063 0x9455d83990822)) (q (w 0x2abc19a834d0052 0x7d4260800901ba 0x1ff43ec80a50c42 0x2ac212860d0062) (w 0x2600580db0242 0x55c6928aff0235 0x22e13b850e8063 0x6043ce80310f2d)))) (q (q (q (w 0xb7c45c80e314ea 0x16f41b585dd08e6 0x69421281210012 0x2606d800b0156) (w 0x8401284c1155d 0x18a41178181035e 0x1a4430385bd0b7e 0x2417d89dd0262)) (q (w 0x36c05581a5084a 0x1094055802d0016 0x9642ac40098016 0x6ac2af800d0caa) (w 0x228c2928a750262 0x36c0d28009193e 0x2600580ab084a 0x2c05580c50ef5))) (q (q (w 0x2409387948043 0x1e5c3d1879d0042 0x116c18e40218216 0x9621284750ec2) (w 0x2dc412a8ce90019 0xa942a082030c4e 0x327c45180cd0a4a 0x2407080250042)) (q (w 0x197c00584250156 0x290448f40098016 0x2c23c877a8043 0x2c31080b4804b) (w 0xe6400584250f2a 0x9400484fb09f2 0xb6095879c804b 0x13d426c8797021a))))) (q (q (q (q (w 0x13e41cc86410012 0x2c004802509f6 0x8dc293816c804b 0x19042688669004e) (w 0xe640058025084a 0x9600484fb09f2 0x1d0a013c66900d9 0x95c67b89a90c9e)) (q (w 0x118423182910c0e 0x13e41cc84d107fe 0x1324065403189f6 0x694018844500db) (w 0x190426880270082 0xe6427a800b084a 0x9e00484fb09f2 0x92018c203155d))) (q (q (w 0x13640164025804e 0x13e41cc864109ea 0x1e5c005800909f6 0xe641dc84d1084e) (w 0x2c00484fb09f2 0x61c6554009804a 0x29c42cd8101038a 0x1e643d0879518b2)) (q (w 0x143c24987a709c6 0x245a184d907f2 0x357c44640258f46 0x29c42cd87bb1c7e) (w 0x1e9c27187990f42 0x124c013cb4307f2 0x9601287a30012 0x1e52016c0090f4d)))) (q (q (q (w 0x1c6c31f808f175e 0x10cc19e8cab0f3e 0x12bc579870b0b56 0xfe42a3844d0f32) (w 0x2d0c287804189c6 0x1e8c24983f9005a 0x20aa012c77b004a 0x144593838706ae)) (q (w 0x2ae2578982814b 0x12541de844d0fd6 0x4040c340b58012 0x9c2cd87951956) (w 0x12bc24a84d90f42 0x143c62c81c51686 0xef4013c00907f2 0x2d0c1fc850f016a))) (q (q (w 0x1abc1d38b32818b 0x125405a80c513c6 0xfe41de8b430a1e 0x143c24a80aa816b) (w 0x1fac1fc844d1686 0x125402040ab8012 0x2d45a1850f0156 0x2ae3bd83f9077a)) (q (w 0xc5418b81f31a41 0x1e8a05ac9351ada 0x9601283990156 0x146c369817d0bc9) (w 0x1b2c00b805503ba 0x18c408e824115e6 0x138c1fc80bb14e2 0x11343cc80ab9686))))))) (q (q (q (q (q (q (w 0x36e01280c5805a 0x1b1c28d82d10bc9 0x5c2718af30da6 0xdf420140dd80aa) (w 0x42e28683e901c3 0x90400b805501ba 0x11dc3a38121823a 0x113401680db0fce)) (q (w 0x9a012c025021a 0x2d0c26e84e30082 0xb43bd83f90a1e 0x314013c7a30f32) (w 0x204423b81208083 0x9c08680410fce 0x941cd8009089a 0x19742e68b26804b))) (q (q (w 0x17d40254027834a 0xcf418b82171b4a 0x35b415b8e25067e 0x2d449a827f0b56) (w 0x1d1c52c8391038a 0x1b1c38583610a1e 0x172c2268af315e2 0x24fa020c4e30e8e)) (q (w 0x12e4ae893502fa 0x134a05ac1010251 0x2d43ca40c585ce 0x2bc0628ce50a86) (w 0x1b1c1fd844d0096 0x1d1c57988470002 0xd84020850109c6 0x10601680250ef6)))) (q (q (q (w 0x2b746b68a79062d 0xd8c6a9404b8e26 0x9a42fa85f90b2e 0xc646048435039a) (w 0x142c02582b9126a 0xfa438987570722 0x12e3a38a590a1a 0x36e43e8dc512b5)) (q (w 0x1e2416f833d0b09 0x301c444823f0af6 0x1e043b2867b05aa 0xfec255804b06c2) (w 0x172c020850d0a16 0x3692012c02d004a 0x1e62020c68f012a 0x3741204025804a))) (q (q (w 0x2ec08e8747089a 0x16402a802d0216 0x1e6405d8747023a 0x207c4724025804a) (w 0x2f5c31d404b815e 0x235204ac2b50622 0x9aa038c12900e2 0x1e8406a81a5140a)) (q (w 0x25408089ff0b72 0x141c25587a30f2a 0x238c05a40958a06 0x25206ac06b0b16) (w 0x183400483090d0e 0x346c4ad409589fe 0x19343c9811f03fa 0x48c49482e70076))))) (q (q (q (q (w 0x37655382451782 0x40406a81a30cb9 0x42e3b3879500d6 0x414145825902c1) (w 0x3740858094820b 0x5640a8844d0a06 0x354057881e812b 0x1e540358101016a)) (q (w 0x54422680c50ece 0xc8404a85ad02b2 0x256012802d09fe 0xa742d1871d1b61) (w 0x193430e87a30f2e 0x40408282df0c96 0x12bc25681510f2a 0xb404a80250a06))) (q (q (w 0x21f40ea82ba818b 0x35637c81c512b6 0x168416f83410bb1 0x5443cb87a3053a) (w 0x140c06c80d518b2 0x7f432640d58a0e 0x35406240dd85da 0x316012802d012a)) (q (w 0x316062809506c1 0x14143ca80a50169 0xcca052c15109b2 0xd8418f87d900d6) (w 0x12c052850907f2 0x28da052c02d0b5a 0x74c5fe807f066e 0xbac1768d5f0bb2)))) (q (q (q (w 0x137426986450f46 0x1fe2d6844d0a0a 0x1ac11c80710121 0xf9c1fc831f0fb2) (w 0x2940a8807f0a12 0xd8401685ad0096 0x1dec04a8025018a 0x10f400e868c8097)) (q (w 0x20b465687930d56 0x209a035c3e3048a 0x18bc13540719b86 0x1bfc44682ef03ba) (w 0x12bc25680bb18b2 0x74c2d081e700e2 0xf42038c07103ce 0xf3203fc95d03aa))) (q (q (w 0x1c43d1892d153a 0x43425585070a06 0x12c0ab81550f4e 0x1c6004802502a2) (w 0x16b441f807f0335 0x243d3896900e2 0x1c602580bb004a 0xe2419f833d00e9)) (q (w 0x55c283875f0226 0x1d64a98829048a 0xf8c21e895d0d11 0x254c3db81d500ea) (w 0x2ec01280711052 0xac46b340258096 0x20d404e81b28097 0xb9c30e82b70496)))))) (q (q (q (q (q (w 0x9145e089290076 0x9601287988077 0xbac038c59b01e1 0x191403840759c7e) (w 0x176453681d280e3 0x1932038c07500e2 0x1e8203fc647090e 0x15c43ca8a1b011e)) (q (w 0x1d62048c77b004a 0x149437e80958b0e 0x28741f088cf013b 0x2d642e8ae0814b) (w 0xdfc21d40c58b0e 0xd400b8a4f083a 0x940ab8117023a 0x5e04880bb089a))) (q (q (w 0x386201ac0a50049 0xc6c60584530476 0x1e5c03981a5033a 0x45c08e80e300a2) (w 0x24b425240a58176 0xd405281510f2e 0x5e0128091002e 0xd62c38525068d)) (q (w 0x57c023809d1425 0x1ea048c0250012 0x18343438c0b0752 0x20745ce409d8012) (w 0x1fa052c31b0b0e 0x29b40fc83170a06 0x27405285471ace 0x5d40ea82b5056e)))) (q (q (q (w 0x1e4c09184ab12b6 0xb9c494882d00d6 0x9427f844d0122 0x3322048c309002e) (w 0x3a404086c90aee 0x2ec0ab8b790d4e 0x20600b80250122 0x1e5a048c90f0189)) (q (w 0xdcc0f4409d8102 0xdd433d8068814b 0x27425280a506c2 0x284a034c081004a) (w 0x5d40af804718ca 0x1bd2023c245120e 0x140c2f980d90852 0x74353843d0876))) (q (q (w 0x91448381d50176 0x15c425d409d9052 0x1a4023809d0aee 0x5c01280090102) (w 0xa8c37a40178f32 0x9ac6e9826c804b 0xb7423186c0808f 0x1e9414d86bf10ca)) (q (w 0x1a63ca87a70956 0xa7404c8b0119a1 0x16842ea408189be 0x18e40e5857b111a) (w 0x95c0ce890d0392 0xb7c145828f0c06 0x8cc04ec2e905c6 0x2ec1fc80110102))))) (q (q (q (q (w 0x77a040c7a502ae 0x12bc256829d0e26 0xc4c2d18d20814b 0xa7462c80990c9a) (w 0x31628184af095a 0x35628188a7025d 0x292082c1010ef5 0x12b4255809d01aa)) (q (w 0x1e9408283f9095e 0x12bc25684ab0102 0x2063d1827b00d2 0x86407280f90db9) (w 0x20346948cd1022e 0x137c15a82b90d7e 0x440ab824504d6 0x35614d87a6813b))) (q (q (w 0x1a43d280bb0139 0x1a625584ad095e 0x1e9c33186130ef5 0x312034c0690f4a) (w 0x1e54052850301b2 0x2741738794813b 0x1a63d1808100d2 0x1a4040c9750f49)) (q (w 0x161c29280b480d3 0x138c2d2864c813b 0x2d63018638814b 0x17fc2dd83ad0731) (w 0x1e82062c5ef0bce 0x25d43d180110ade 0x250c3cc80690f4a 0x11642aa40698f4a)))) (q (q (q (w 0x41602984b281f3 0x42e17381250cd5 0x1a630780690f39 0x1a6c33c814308b9) (w 0x1a43d2411f9896 0x2cdc2c380c480d3 0x1a60348e00818b 0x1a02090cd9912b1)) (q (w 0x32091c35b06c6 0x312065c0cb06a2 0x1a43d240c58c46 0x3ac0fd87ca80d3) (w 0x345f88188824b 0x6ac2e6855f06d6 0x49e29281a50e82 0x13a2094c33f0f69))) (q (q (w 0x1a1403e412b86b6 0x32940ff407d88fa 0x17a098c2ed03ee 0x4de1738bc301d2) (w 0xe1a09fc36b1c55 0x13f40d7403f807e 0x2c9c06b836d025a 0x2354593808281af)) (q (w 0x1dea041c0c301f6 0xaac03487a312d6 0x18543d28e010f4a 0x2043d289810f4a) (w 0xe9c1d1853280d3 0xb7c41a40819666 0x135417c8e428187 0xc8c45240fb85aa))))))))) (q (q (q (q (q (q (q (q (w 0x1e20a1c327044a 0x2d8203cc5910b26 0x53c45180291872 0xa3435880728053) (w 0x4943ed4073834a 0x6600c87dc824b 0x51e31086630661 0x212c16a84d50241)) (q (w 0x4bc3d3879b065e 0x48400c87d28243 0x1e94037879b0022 0x1e6c042879900d2) (w 0x236a00cc7a300d2 0x352037c3f902ae 0x51c3d340d589aa 0x4861af856f065e))) (q (q (w 0x54419080d30909 0xcbc06a84d90a1a 0x4bc09080e307f2 0x1a43ce87a50f36) (w 0x1a42ef40198032 0x1a413087a30032 0x1a60628b368033 0x1e9400c867312cd)) (q (w 0x3161738d228033 0x118401889110195 0x6842b0836b06da 0x135450b87a10a4a) (w 0x32c03b87d48197 0x9ac306848f015e 0x22a203bc019048a 0x23b2065c0af084a)))) (q (q (q (w 0x32c05787d1055e 0x1de122826b00ee 0xfe403883f51685 0x302c404880d1576) (w 0x2bc22483350032 0x59c03c40cb884a 0x182c056814d0292 0x32c292853f0c5a)) (q (w 0x9ec16a84d506a2 0x643068687015e 0x1c203cc79d084a 0x11245a1833516d2) (w 0x1fe41fc84d507ea 0x1e44018807193e 0x1dec2128019015e 0x23ec0ba824504d6))) (q (q (w 0xbb45c540718f36 0x1c6038807680f3 0x1de00c85290222 0x1c440380ed0ff1) (w 0x91413588fb0036 0xfc14240ad80ee 0x1b74520851b0d1e 0x1d41fc80f105da)) (q (w 0x1e8c3d3803f848a 0x9ac05888fb0036 0x32e00c8c9f048a 0xa42248c4f029d) (w 0x23ec0bb80ca8053 0xa2056c0ad00ee 0xb54014c4d5084a 0x1f4c3fd8d9906b2))))) (q (q (q (q (w 0x9ac0578077015a 0x1c203bc019048a 0x1dc00c84310506 0x25c1258d6680e3) (w 0xe421480bf00ca 0xcd451b895f10a2 0x109416a84d50892 0x1c40bb82830f0a)) (q (w 0x1e343c387910f02 0x6c0578077038e 0x6412288fb04d6 0x1d403c40658862) (w 0x12943d180f10026 0x64122826d03aa 0xfe40ee803e80e3 0x15e401fc0b1016e))) (q (q (w 0x1c600c80710f46 0x1e9a03bc1e111e9 0x31ca038c79d00e2 0xaec36781bf0332) (w 0x120407286f30d1a 0x8203cc1d50ebe 0x318c03c40219ace 0x2b612287b704da)) (q (w 0x15dc056803f0f45 0x334205fc01900e2 0x3c402681fd03e2 0x15dc05f881107f2) (w 0x1b72026c01900e2 0xa41ac40218042 0x1fec05680af1b32 0x1c4294804d0fa6)))) (q (q (q (w 0x4c2014c2b50032 0x1dea026c24503fa 0x3b2014c0650052 0x9ac3ef87eb0036) (w 0x196122882911f6 0x3c401f804d008d 0x1dc3f9857907f2 0x212400c8017048a)) (q (w 0xa400c801700ca 0x5c3c2403f8f3a 0x71c3c38783000e 0xa600c8029007e) (w 0x7c4170848d0041 0xc6447d8315039a 0x29b41e9403f8d4e 0x55c17389291202))) (q (q (w 0x12341c5802080cb 0xae415b80651022 0x1960ab86a7007e 0xe82038c70104d5) (w 0x12746c5807787e6 0xecc53680dd194a 0xac403882b71ace 0x2f045e28929105a)) (q (w 0x1ff43ff857905ce 0x19600c824500ca 0x24a4026882d0095 0x1e441fc82e70076) (w 0x1940e3878d0f0e 0x2c6a014c0190052 0xfe403a859b1abe 0x23ec00d85710322)))))) (q (q (q (q (q (w 0x64122826b0162 0x77437a403b8f46 0x15c40c883f900ea 0xec3d18019048a) (w 0x12e00b879a8077 0x15c40fe890919a1 0xec3d340658032 0x6e42e188108077)) (q (w 0x2c424686951c4a 0x17458b8157016e 0x84a01dc2450076 0x6c0588b1b03ae) (w 0x6412288fb04d6 0x15c40c880da80eb 0x642cd8e3f048a 0x9140c886dd035a))) (q (q (w 0x166c71f857107aa 0x73c6bc40bf8032 0x186461d84908197 0xc246cd810b0d0e) (w 0x1d415a80cb017e 0x6440ae8e3f0fda 0xec3fe87ff0b36 0xa42b882450c1a)) (q (w 0xb546cb403b8032 0x5f42be8af109aa 0x1e0437a857b11f6 0x1b1c37085d50026) (w 0x38fc1fc8d5f0dba 0xa74699804080eb 0x1d41738bc1118a 0x38fc00b86dd0d8e)))) (q (q (q (w 0x1e146af85d507aa 0xfe4009859b00ca 0x1e343c38791065e 0x91401485710076) (w 0x144407b40138032 0x146c2708119070e 0xfe413582490c5e 0x8846ed40298d5a)) (q (w 0x353451b81550077 0x1c4c01480b10a36 0x216c37288c5053a 0x1b7437086e30d26) (w 0x17a411085da8053 0xfe42d58a4f0a62 0x19634687090dce 0x1eb203ac1110031))) (q (q (w 0x2c4134801b00ca 0x328c21140d384d6 0x5f436185230bfa 0x8846518a8481ab) (w 0x14c429785db0bfa 0xe1c01e85e90672 0x3540698055146e 0x9a4135801b0162)) (q (w 0xa430e8247104e 0x138c32340d387f2 0x1d406940e58b42 0x34e014861d01ca) (w 0x1a643d6832d0721 0x9ac05882690036 0x28dc2988ddc8037 0x17d4134801b00aa))))) (q (q (q (q (w 0xb4c35784dd09c6 0x6406985a303ce 0xbcc49840d387f2 0x23141c38391022a) (w 0x1bec38482ef06d2 0x3961fc868d0d32 0x1fba076c4d507e9 0x1f443f887c1059a)) (q (w 0x3c4076801681e3 0x15fc29a40ed8032 0xe1c01e811b01da 0x2dc03a80e500aa) (w 0x1794134826f0bf2 0x6ec6af85a11276 0xf61fc80d3037a 0x5f41b487070d85))) (q (q (w 0x24c4045805905e6 0x28da069c3f9023a 0x16aa00fc059003e 0x1c1c37481550076) (w 0x1b0c36586c701a6 0x10c406a817d000a 0x168c1fc80f1002e 0x64136801f0b42)) (q (w 0x88437687108077 0x15f440985db06d2 0xfe40558cef0116 0x296a055c5a10b46) (w 0x34e08c8a37013e 0x1c2c1108a6b0b55 0x324c38987170dd6 0x55406981130142)))) (q (q (q (w 0x168c1fc80650156 0x196136801f0b42 0x28602a8511070d 0xa5c46280650075) (w 0x1bd430e8293052a 0x28401e81dd00ea 0x16aa01dc5a307f2 0x5f41d286c30e0e)) (q (w 0x14c41ce406594a2 0x9b400f8065065a 0xb4c26e84e30bea 0x77403a86f503ce) (w 0x6415186af07f2 0x88200fc03d0076 0x16c28d85db0dd2 0x24c40458d4d074e))) (q (q (w 0x14ac2ed403b87f2 0x26c37585fd0442 0x3b451b83390e26 0x231401d811502aa) (w 0x1bd430e82931b86 0x2ec1fc81dd00ea 0xf400f82630162 0x16aa00fc5a10b46)) (q (w 0x138c5788707074a 0xaec0f386f30dee 0xfe40ee80750dea 0xf400f86af0546) (w 0x7e00987a30032 0xf843ec81270599 0x7c2bc8c0b193e 0x16aa00fc0190026))))))) (q (q (q (q (q (q (w 0xac271870f0746 0x25ac0378b4303be 0x82201dc15707f2 0x1e8a01ecb2909b2) (w 0x6400f84a50076 0x1541c3401f8f4e 0x137400d403b86c6 0x1874123899d1a8e)) (q (w 0x166c6af87bb0052 0x642b883f90076 0x166c3dd8d5f004a 0x1e8c00c857107f2) (w 0x1abc1d3802a8037 0x642cd896b1686 0x1e9c00d87a302ae 0x1dec3ce8013003e))) (q (q (w 0x16ac22b87108027 0x2c00488608037 0x1e6a009c0130032 0x9f200fc0190012) (w 0x2bc625402988ea 0x2d5c07181170057 0xcd4653406588ea 0x15e403283570706)) (q (w 0x29c3b5406f8032 0x1d623a867d03f6 0x1be03783fd0052 0x1e5c35381370f4d) (w 0x293c1b689568117 0x45c02a80590f42 0x312c68c80af023a 0x196037808b00ca)))) (q (q (q (w 0x2da2014c0290f2d 0xa46538075066a 0xa600c85790f2e 0xe2418681131081) (w 0x329c057833512b6 0x4c00c85791896 0x2d5c53a879480df 0x346419a838306ae)) (q (w 0x642bc806f194e 0x359a037c01308ea 0x237c4a7875d154e 0x2bc3d384d90f6e) (w 0x9142638c4b0a2a 0x1b43ca407588ea 0xf9c03a87a11896 0x4c23a802900de))) (q (q (w 0xa6009806502a2 0x2ec25d80ad1051 0x1b63538065854e 0x382037c1fb0f29) (w 0x4a03ac3eb07e6 0x4c036879700de 0x21c3f5406d8052 0x4dc02f82b70572)) (q (w 0xfe24686a7007e 0x1b24291872f0209 0x34d41d1817d0d86 0x179420e83e30876) (w 0x4a40508a4f0492 0x17e05d80190af2 0x17c02a805900e9 0x2ec08b811d126a))))) (q (q (q (q (w 0x13fc036803f0f32 0x19201fc0290026 0x642bc82a7017a 0x5cc1cc405f8026) (w 0x19629282c9075a 0x19e0fd886900cd 0xe6427984cf0a31 0x1941a382c90b22)) (q (w 0x7ec3e380670a4a 0x642bc82a70cfa 0x4c02f879702a2 0x32941f586d280bf) (w 0xdc48581a703c6 0x1edc18682b90042 0x15e41228829017a 0x8600c87790176))) (q (q (w 0xc341888d691045 0x2ec697843b087a 0x860108794806f 0x1494600813f068d) (w 0x188c09c845480cb 0x1940d5854109de 0xcd419e879f0a4a 0xdc3d340658f42)) (q (w 0x13fc050885300ca 0x8405d80190af2 0x1fc2cc8a28806f 0x1e8405d87a70f3e) (w 0x19419e821c80cb 0xdc1f583f30f52 0x13fc3cc80bb0042 0x4c014803f00be)))) (q (q (q (w 0x132c3e840218f36 0x9244d880408053 0x1b440ca851b032e 0xa8c36e86f50d8e) (w 0x45c120805500b2 0x166c00c8579023a 0x90201fc02b006f 0x15e401f80cb0056)) (q (w 0x229a01fc59b0032 0xecc1f583f30552 0x1062bc87bb0d42 0x2ec12080cb006d) (w 0x13fc020803f0f32 0xde2cd80190af2 0x47402a80590e7d 0x13ac180826e807f))) (q (q (w 0x32c015805f8032 0xae2cd80190af2 0x8400980370f35 0x91c42d8648806f) (w 0x2fc012826b0bea 0x186c09540258b36 0x166c1738d9b0a76 0x15442c0855280cb)) (q (w 0x9ac186883480cf 0x19403385f90be2 0x354403f86e10e72 0x1042cd8579004a) (w 0x1e62012c01909fe 0x9405780bb1896 0xac150805e804b 0x642bc80250196)))))) (q (q (q (q (q (w 0x84009879b0b36 0x4e00f87a7006e 0x4c00fc2650031 0x1da009c77b0f46) (w 0x13406e8d8b0c36 0x2ae2010ca6d0766 0x1b3c4ad8097093e 0x66415b824b154e)) (q (w 0xac441680211ace 0x8612288df05ce 0x13a41f984570e79 0x966b58d8f0742) (w 0x5546318c650ff1 0x91402d811d00f2 0x21f40ba87b712b6 0x5541fd803c8057))) (q (q (w 0x390c1d4808c806f 0x1e8433d84d505aa 0xaa020c013007b 0x178c3b8402b9c92) (w 0xbb437a404d8eda 0x63c46f890b18e6 0xac026823d0362 0x256c43e81d502ea)) (q (w 0x178c3ce402b848a 0x1fc2020c0410f2e 0x13600c87fb002e 0x643f080170fbd) (w 0x2b463287ee80bf 0xc243ce8019002e 0x17c05d804d0026 0x20a44a981750056)))) (q (q (q (w 0x104026805f0176 0x55408e402b8026 0xac3ca404180b6 0x13634d80128057) (w 0xb9c5e182b500e1 0x9141b38797009a 0x136009802b04c2 0x1f5421e81a7082d)) (q (w 0x1d9a032c2a7125e 0x39240c781b1047a 0x19e4632806511be 0x256c15a8367048a) (w 0x1e84150887d02ea 0x1360158013009a 0x12ac37e89470879 0x47c3df80bb079a))) (q (q (w 0x1343e087c71bda 0x4c2e5802b09fe 0x203400487f08057 0x1960168018809b) (w 0xae01580678f36 0x1d9a036c6a90f2d 0x293c2f281750bc2 0x45c028805500b2)) (q (w 0x10613d8041023a 0x1be08d84bf0709 0x1d4438b8af3102d 0x6c1f8806f0a36) (w 0x2c42a683351616 0x172c0ab8041016e 0x1094036879d04f6 0x4c3d081a50112))))) (q (q (q (q (w 0x5c3ce401b8056 0x6e3cd80190036 0x1e7a020c11f0025 0x1b633c8799081e) (w 0x2246438679005e 0x1e840208013034a 0x6e3cd802b0036 0x13403283070fed)) (q (w 0x4c015801b0032 0x20b40f781a88037 0xb9c494890114aa 0x234048402b848a) (w 0xf416c814b0a4a 0x27201ec7a10032 0x55c0f687f909aa 0xac3db8a550352))) (q (q (w 0x4c12282e71252 0x43c01540418f2a 0x135404a402b9786 0x1040158a1d0a4a) (w 0x1e8400c8577007a 0x2d52015c0130036 0x319412c81ab156e 0xb6410385250b0e)) (q (w 0x17843b9403d8a2e 0x179400681751146 0x11cc1b68a4f0126 0xe04071850d09b2) (w 0x45c028805500b2 0x10942bb8157023a 0x10600c8e4904f6 0x1fe42928ad30139)))) (q (q (q (w 0x2b4c49184b680a3 0x22429282750062 0x1040578a1b034a 0x22401e84c100a2) (w 0x15dc01581a50d52 0x4c00d87a10032 0xd43fc402b8f36 0x5c01a87ee8063)) (q (w 0x15dc015805f0062 0x4c00d87a10032 0xc608f879a8057 0xbe33c86fd005d) (w 0xc400c85770f3e 0x6c00987a10056 0x13c1ed8dc68057 0x188433287ef16fe))) (q (q (w 0x642bb87a70012 0x6c0158019009a 0x6e00c81110026 0xda015c02d0f35) (w 0x1a42e4402d80b6 0x179c2f783d70982 0x65406440318b0e 0x14c285403581b6)) (q (w 0x844347839115e6 0x2c4c6a780350162 0x14842a481910d4e 0xd600c8571048a) (w 0x29544628d411b5d 0x36c023826b0566 0x347c47d4037848a 0x21041758b1b02ee)))))))) (q (q (q (q (q (w 0xdc05b80b1021e 0x64429080350a92 0x1e7c00c82450ae2 0x8ec00b84310062) (w 0x1e5c3cd879d0cf6 0x6c2a380190026 0x19ec07d40318c7a 0x64009804b0f2a)) (q (w 0xc63ce80310f2e 0x47c15384cf0799 0x6400d857103f6 0x4c1b380130cf2) (w 0x19c3cb80310f36 0x10041c6807e8063 0xe241c2835b0a9e 0x1ce40ca851b003a))) (q (q (w 0x17436e8b1b0e3e 0x29540ea82b71c4a 0xb9c43e895b1252 0x39242b882450322) (w 0x2914692401d8032 0x3694111852118a6 0x1b6466686c70dce 0x349201ac0190dba)) (q (w 0xd201bc1f305d2 0x293c15b8249013e 0x45c00e8e49007e 0x47402c8055126a) (w 0x642b8803702ae 0x2ab40c68a88806b 0x146c08c80f70002 0x636380190ae2)))) (q (q (q (w 0xf63ce869b0f31 0x369415a815b0c02 0xc0028249036a 0x1a5c36386d10002) (w 0x15c400986e10dba 0x600c80310036 0xad454886b50079 0xc4c2f885f30c36)) (q (w 0x7cc350864d0c92 0x172c01a85710b4e 0x64018801b0026 0x172c01a801d0002) (w 0x6c01884df0026 0x2f6c03640018f36 0x34bc21c83350956 0x4c3ce811f0f32))) (q (q (w 0x6c2b8826b0bf6 0x415c879b0032 0x172c00d8031006a 0x123470540018026) (w 0x55c05880b70b86 0xe00c8571006e 0x1bc2b487050691 0x4ec1718d6d1a9a)) (q (w 0x2dc05d859f0ea6 0x15c401b81570162 0x1312002c0190006 0x1a5428d83630172) (w 0x389400ec6dd0e0a 0x2dc05d8005056e 0x15c401b81570162 0xdec52540058032))))) (q (q (q (q (w 0x1b3c0cb8bff0aa6 0x642b88055087e 0xd4024811a806b 0x167c0e682690bf2) (w 0xc00282b90bae 0xdc0ab80b1016e 0x1c2001c0190ae2 0xb9c5e0882d1c16)) (q (w 0x2c405b82450322 0x1a541b184c4800b 0x35b409d85690e0a 0xc5418c86a105c6) (w 0x127c09a40358ae2 0x91c553861d053e 0x88c37386b70db2 0x18d420040378626))) (q (q (w 0xec1c284c50672 0x1c1438f869506c6 0xc4c0f980368077 0x54c08a803b1ada) (w 0x2ec00c8571006a 0x1b8201ac0b1016e 0xc5a00ec571003a 0x15c400e81f30d42)) (q (w 0x1cd4274401d8032 0x186c6bd8a910326 0x169c32686490be2 0x454186803b1c4a) (w 0xd415b801d02a6 0x2dc05d80190ae2 0x48a00ec0030162 0xdec32283ab0942)))) (q (q (q (w 0x2ffc099855306ee 0x1ae408d84b11916 0x1a3c52787310d9e 0x642b88211087e) (w 0xd605880b70176 0x17ec01a836301f1 0x74413485f50bf2 0x175c18c846b039a)) (q (w 0x6ec0de8571000a 0x1e62002c0190572 0x1e6c0098321023e 0xc05d801d000a) (w 0x172c00d80310002 0x90a000c0670026 0x400c8571000e 0x2eea000c77b0036))) (q (q (w 0x36ca001c2b90ec6 0x1fe2002c10304b2 0xf4c494400783f6 0x24408401385ce) (w 0x1364468401b8fe6 0xb9c4948145031e 0x2e00587a6803b 0x243413884090731)) (w 0xc633c813d099e 0x327c01385770fdd 0x6418d80010032 0x6b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1245237),(1,571992890495377453),(2,968380035039068307),(3,1026926830194294880),(4,17114521721),(5,14228111481),(7,14295179351),(8,2040039),(9,314467599985224731469088669740),(10,1967616586453945731687391428812817),(11,968390476238168117),(12,983093),(13,1080933187922559062),(14,69823399074479079516725301),(15,712757),(16,2576145825548475517947670996377653),(17,7969736621752241520786),(18,2292169805758535056484625182531602),(19,1085494518219202713),(20,123709420126272),(21,8456708182),(22,7933045764797969408017),(23,1085494519159070932),(24,1085491219751690414),(26,1026921327401549877),(33,7969961814378463568007),(34,8523364136589280223366),(49,549493036313665555),(50,14429438005),(53,27808467073957205939494936),(57,127005875183766),(61,628946084029563664857626370054),(62,1085491219684401305),(64,31435797993687144685273166),(65,972895729965334681),(66,712789),(70,132506655146159),(71,1040457422433869977),(76,34155475169369098644045873),(81,117110941712436),(82,572013784035090494),(84,122105234316143551899140102),(89,1824004580007124998),(90,129757137567923),(96,3099219650765100589062),(97,860257356004335719),(98,4685936917166730780727),(99,117108257235078),(102,15369281588),(103,1017926779175133331),(104,10268876852),(107,190087290032199336372671585734834399396080757278654608),(108,69825297080375),(111,14295408692),(115,797206957395509303),(117,15101075511),(119,106114483273864),(121,1744948),(122,17115838899642535859787111778115502104),(127,65289927205902523059724340),(131,27203967239144243122667545),(132,6936484734004196188212),(133,4381532826993217730446938014670901),(146,136354542321728),(148,468421095859625989),(157,33851730937318614220554249),(158,1153045214363582679),(160,69521536635570073923379337),(161,120959232516257),(165,1085494519158989007),(180,1085491219684360337),(183,1013428673683046545),(188,1031440875518197812),(191,11611185204),(193,123709488111769),(194,11074052148),(200,4685941425712012869679),(236,468429891147636781),(242,56823350899569048402034740),(261,468429891281559557),(262,123709488275508),(269,1753173),(276,77380144826407523355238468),(277,15101239449),(278,8892344059559652221088),(295,79169199546393),(297,12550823988),(304,1843414),(306,991319),(313,103366039601204),(314,132506655170733),(316,103365100077108),(350,274751466596843564),(357,106115557154868),(365,1548340),(376,27808430162463454560198676),(378,2398355982997856133142),(397,126459139006569),(404,106115624304785),(418,1144014920733589556),(421,8449622214436684669076),(426,1499188),(440,100616321007668),(455,191321466445903),(456,224306412503116),(464,3542202753600629358668),(479,4464566976134622248968),(492,118209782014004),(502,1837530776884428881),(516,132506252320956),(517,1126036810805813300),(535,11946631220),(552,16712081601),(559,100616455241780),(564,10000318516),(581,11007107124),(582,30238717452295),(589,8523368657784918974599),(627,1013430327178879126),(654,12617670708),(689,1204276),(690,9445746395516713041981),(705,12952436760),(725,98531291680774055686422596),(729,869295344940531764),(731,116556286443604),(736,454910295165779973),(742,118209782268051),(747,35738289020960),(751,1753300),(753,38387232154952300551921689),(775,16711950551),(831,136905372737751),(838,216055242866692),(839,218254266122244),(842,222652312633348),(844,224851335888900),(850,59380540940373),(858,3542180232853445001236),(872,3252519),(875,252565763055637102942576877574),(880,222105241501740),(888,432396697558696012),(894,1085494519159038164),(902,3285319),(905,222657145061452),(908,15052948535398095282194),(915,544991085953859592),(919,3318109),(925,15089819488501457166344),(934,29319882602901321105727513),(969,3173222820734921252885),(1046,34088551882759),(1049,314470925601283958557255327788),(1050,572024230469492798),(1053,572017629976780822),(1054,103363288014900),(1056,34088551882774),(1058,1035951621635096640),(1064,8117414136789093621828),(1070,15369781421),(1077,12953559092),(1080,572024229194113079),(1105,127008962683013),(1107,572019281996005438),(1118,2089209),(1119,10805780576),(1122,69825498669118),(1135,571992890495352870),(1149,32989040255012),(1152,571992890495336480),(1154,999917878962200726),(1159,1810638),(1161,3984965149814021595204),(1172,571992890495377446),(1175,1026926273861558336),(1176,62128917282848),(1177,136903627808961),(1185,16711868629),(1196,1153042463839453344),(1198,55531511914516),(1201,554002134774620228),(1205,508960090381361177),(1210,2040049),(1212,2040001),(1232,16712081633),(1238,968374535333134468),(1241,1153045212618424494),(1293,15301812329),(1300,130857387729079),(1322,34088551653395),(1324,572010485097603104),(1334,69822679752751),(1338,118209782145156),(1357,1067410293070004260),(1364,1080990367291875392),(1370,572024229395554336),(1373,468427692124086289),(1374,105011884277854),(1377,468429892288651341),(1391,50583642480708),(1395,17181614132),(1400,1824027674583752780),(1401,1783495277937418316),(1418,55313042229327946379411543),(1427,10268852361),(1442,7969961822626344386713),(1481,1842018978516606982),(1492,14430150809),(1505,571992890495377430),(1536,127008962560183),(1572,132506252320944),(1573,123709488275604),(1577,544996034964398118),(1580,1837521980522930254),(1586,132506655170724),(1593,33539064520742),(1614,139652338819167),(1624,382851053470777349),(1626,544991085618315332),(1629,3763342978061292322820),(1640,508967238012510256),(1663,968374537145335961),(1672,7969961814378463568008),(1682,436884902143983641),(1704,69826370871355),(1718,1819524072808636460),(1739,8707854098071546609758),(1741,572024230267854903),(1751,441397847553171511),(1823,69826370822199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711946 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xf7403980fd06dd 0x45148c01011e 0xd601a87a1006f 0x201dca1b0031) (w 0xd2c067403d8456 0x72424d80c7001a 0x11f44518275084a 0xbc292808d0296)) (q (w 0x166471f402f8002 0x20b40c7807b0abe 0xfe17380031252 0x6c3e481830fb2) (w 0x242928001005e 0x1bf431c401b8032 0x189447d82b51752 0x217463281c902ea))) (q (q (w 0x1ff43e1808d0b0e 0x4292879b0036 0x15e43d0803b006a 0x31c625402f8032) (w 0x423e84250936 0xcf41148030806b 0x11f43e287bf0cf2 0x39a013c001004e)) (q (w 0xe642048c49056a 0x74071836b09ce 0x11f401a80271786 0x7601780650002) (w 0x743cb807d0001 0x10c0228d10803b 0x1e6c00e87a2804f 0xa3a00ec79d0f42)))) (q (q (q (w 0x5bc67f8b4501ae 0x240d281010b9a 0xc6000847d0032 0x742e583090f2a) (w 0x8201ac79b0f42 0x7600e8035005e 0x11f40188171004d 0x20c3cb40218002)) (q (w 0x9e000847d02ca 0x1e6c032879b003a 0xdc00d401d8f3a 0x6e3d0879b003a) (w 0x2401f80210f29 0x2010c5250032 0x84013402f8106 0x1e6c00d85cb003a))) (q (q (w 0x1e743cd80650f42 0x1e6401e879c8037 0x4b200ec01b010a 0x31c3ca8101008a) (w 0x1e6c23c84250936 0x8600c800f0002 0xac007c00f0031 0x30413540278032)) (q (w 0xc6000810d04d2 0x136464e84791209 0xadc00981f90c9a 0xc46f882d0062) (w 0x74000884101c6 0x18f412284310a8e 0xe013802105ce 0x4e3cd8479005d))))) (q (q (q (q (w 0xba001c0030f2d 0x4c000402182c6 0x4001801f02c6 0x7400b85df0007) (w 0xe00c80030a8e 0x3e2ef800f0f35 0x4e0078ba90001 0x4c00c8017001d)) (q (w 0x19e409e8564803b 0x59408580310fce 0x91400087e108fa 0x1ac1c786b4803f) (w 0x1cbc20e80630c36 0x14842e080a90d2a 0x20b400f879301ea 0x9141738bc30322))) (q (q (w 0x6c0098001021a 0x1e54007844d003a 0x113400c802b0f2e 0x15c400c4013801e) (w 0x4e00980030f42 0x6e00780210001 0x3c00c801708f2 0x1e7200bc0130002)) (q (w 0x400d801988fa 0x4e0098017001e 0x4040018141164d 0xe00780010026) (w 0x344200bc01d0f39 0x4c00b8003117e 0x6400e800f0002 0x60078001003a)))) (q (q (q (w 0x3ca001c68715cd 0x4001400f8002 0xc24004860d041a 0x3ac3cb40038002) (w 0x4e00085828013 0x1e6a00bc0010145 0x166c11140199286 0x1bac39d819900ae)) (q (w 0x2bc462c86d10d1e 0x38fc6398ab515e6 0x12bc15e829901b2 0x88a00dc001039e) (w 0x2e4c05983ed0dd6 0x143c27182f1002a 0x73c074801b0a16 0xbd418a8a5514da))) (q (q (w 0x55c173890114b2 0x6e52c8106802b 0xb6c000800f02f1 0x8a00ec001019a) (w 0x7e000848b01a2 0x9e2010c00104e5 0x406f40238002 0xae0008252804f)) (q (w 0xb6a017c00110d5 0x41b840318002 0xde000883c806b 0xaf201dc00103c9) (w 0x4205403d8002 0x1060008344807f 0x122a021c00108d1 0x428e40458002)))))) (q (q (q (q (q (w 0x1260008562808f 0x16ca025c0010419 0x422f404d8002 0x1460008108809f) (w 0x10ba029c00101a1 0x41aa40558002 0x16600080fe80af 0x5fa02dc0010309)) (q (w 0x41ec405d8002 0x600082ca80bf 0x18e30d84950c95 0x1cf43468b931961) (w 0xf141d084e90e66 0x17c42f9861b0aa2 0x192452a88a701d2 0x2a032c59b1076))) (q (q (w 0x2ea43bd400b801e 0x1a62033c7990f36 0x38fc38c854f0416 0x148401e8c731b5e) (w 0x29b452a87a10636 0x349418a81cf118a 0x1e7c17382f501d2 0x178a034c01d02ae)) (q (w 0x1e5403485471436 0x19c3cb87a5003a 0x2d2033c0570f3a 0x15425581751536) (w 0xc419e803b008a 0x19c3bd801d0f3e 0x11400e8a1a808b 0x2b0c38685aa808b)))) (q (q (q (w 0xf2c27486f10e6e 0x18c42888711b36 0x15619e82e70956 0x1b5a00ac0150f29) (w 0xefc6398e3f0a9e 0x4ec01e8727023a 0xc542eb848d14da 0xcf41738a551202)) (q (w 0x11400a879c807b 0x563cb87a500ce 0x138c25785030035 0x5602b80148037) (w 0x10c006805b0045 0x1d9c03081b6808b 0x8940cf8a1b005a 0x16c01581c9001a))) (q (q (w 0xbc023802100ba 0x742128027002e 0x16c002800c802f 0x1e62002c05f00ba) (w 0x1e7400a8013002e 0x4e0098014801b 0x6c19488511579 0x2aec01d87670956)) (q (w 0x1e7c50d802f067a 0x540068013003a 0x140218022801b 0x34017879500be) (w 0x244a002c79d002a 0x1e6a006c3430afa 0x2142002c7a5000a 0x743cf4013867a))))) (q (q (q (q (w 0x10402d89ac802b 0x5e02f8043006a 0x16200cc0190009 0x20d200dc47f00a6) (w 0x262010c6390c32 0xef46688d51118a 0x15ec2be8021121e 0xcf42cd82e70a66)) (q (w 0x1e0c3c6877f0aea 0xea011c5210062 0xcf42b580a50e9a 0x202013c2e70fce) (w 0x82015c5670a42 0x12ac01586a50af6 0x193426e896b0043 0xb9c013859b014a))) (q (q (w 0x124022801b0046 0x6400a80170062 0x143cd89750c7a 0x35b4010895c804f) (w 0x15fc1c887131726 0x14cc26e84e30afa 0x159c1fc833d0a1a 0x55c01387c90f7e)) (q (w 0x5c00a85210046 0x11400d80330c7a 0x1e6c018804912ea 0x443d08019000a) (w 0x4c324401b800a 0x4e2cd89310956 0xbb43708af10a19 0x15fc2be801305d6)))) (q (q (q (w 0x4e29083f90a66 0x14425585031b2d 0x166c299857b0026 0x24bc3de87d90a42) (w 0x6c3eb87cf1552 0x18f400880170062 0x1e6c00c801512ea 0x4e3ce801d000a)) (q (w 0x18640a180c30655 0x19dc017803f12b2 0x540288798802f 0x1e8401780170956) (w 0x114449987a30022 0x163cd8013000a 0x4600282650f49 0x3c2db80c50f9d))) (q (q (w 0x4410d860d09c2 0x1f9a009c005089a 0x113410d800f12ea 0x1efa00bc011000a) (w 0x159c2708013162a 0x183410d85b70fc6 0x1422680170022 0x1fa2008c01d001e)) (q (w 0x14042826512f2 0x163ce800f0022 0x11f40248165003d 0x3e3cd877b000a) (w 0x93a008c04b0009 0x1e64018803d02d2 0x1400780150022 0x4402b87948023))))))) (q (q (q (q (w 0x8b44d940118f2e 0x8ec342816b005e 0x1e8c3cd8011000a 0x1e6c002867f0f4a) (w 0x463d282650f46 0x1e8c00889a10009 0x442e580028023 0x1e6403287a08007)) (q (w 0xb9c00284ff0006 0x20ca009c00f0022 0x3421b8adf004a 0xad40ec8055087a) (w 0x4400284ff0ae6 0x32ec143400d867a 0x32d41c480390226 0x5e19e8a550252))) (q (q (w 0x17442e989631b35 0xc541898219002e 0xc3cc833d001a 0xb9c52a80130a8e) (w 0x4400780150ae6 0xe02b87a50f2a 0x1e6c001860f0009 0x1c07587c48007)) (q (w 0x1e00e84ff0faa 0x1e5400280030011 0x13401b80ee8013 0x13c53a87970002) (w 0x442cd8c528003 0x40c781a5108a 0xa400381250012 0xa43078003000a)))) (q (w 0x12000c0050006 0x6000844d04c2 0x1e9a001c7a50016 0x188bd0002) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h15 h20 h28 h44 h58 h59 h62 h64 h79 h92 h100 h116 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u36 := (R (R (R Z3969 u15 15) u79 79) u100 100)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2711946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4141,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1156 85),Z2035,(R u121 Z2940 121)⟩,⟨Z372,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2261,Z3308⟩,⟨Z548,Z1597,Z2437,Z3613⟩,⟨(R u84 Z921 84),(R u36 Z1837 36),Z2769,Z3925⟩⟩,⟨⟨(R u65 Z63 65),(R Z1203 u20 20),(R u57 Z2080 57),(R u126 (R u121 Z3132 121) 126)⟩,⟨(R Z429 u137 137),(R u85 Z1475 85),(R Z2299 u173 173),Z3357⟩,⟨Z598,Z1642,(R u57 Z2490 57),Z3697⟩,⟨(R u84 Z969 84),(R u37 Z1908 37),Z2814,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z116 65),Z1232,Z2156,Z3226⟩,⟨(R Z481 u14 14),(R u78 Z1529 78),(R u78 Z2362 78),Z3475⟩,⟨(R u78 Z702 78),(R u36 Z1728 36),(R (R Z2591 u116 116) u122 122),Z3769⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1960 37),Z2851,Z4055⟩⟩,⟨⟨(R u84 Z173 84),Z1293,Z2201,(R Z3263 u123 123)⟩,⟨Z505,Z1554,Z2388,Z3524⟩,⟨(R u78 Z814 78),(R u36 Z1774 36),(R (R Z2644 u116 116) u123 123),Z3871⟩,⟨(R u85 Z1107 85),(R u101 Z1998 101),Z2895,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4150,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),Z2051,(R u121 Z2944 121)⟩,⟨Z401,(R (R Z1389 u92 92) u123 123),(R Z2270 u100 100),Z3317⟩,⟨(R Z560 u79 79),Z1606,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩,⟨(R u84 Z925 84),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2791,Z3932⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1215 84),(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨(R u65 Z443 65),(R u85 Z1484 85),Z2325,Z3415⟩,⟨(R Z612 u92 92),(R Z1653 u92 92),Z2541,Z3743⟩,⟨Z980,(R u37 Z1914 37),Z2826,Z4034⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1245 57),(R Z2168 u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z491 78),(R u126 (R u78 Z1536 78) 126),(R u78 Z2368 78),Z3495⟩,⟨(R u78 Z720 78),(R Z1737 u33 33),Z2604,Z3814⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1971 37),(R Z2858 u117 117),Z4061⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2214,(R u126 Z3294 126)⟩,⟨Z520,Z1562,(R Z2404 u15 15),Z3547⟩,⟨(R u78 Z818 78),(R Z1791 u33 33),Z2649,Z3901⟩,⟨(R u85 Z1112 85),(R u36 Z2016 36),(R Z2908 u116 116),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4164,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1171 85),(R Z2058 u100 100),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨Z405,(R Z1393 u123 123),(R Z2275 u100 100),Z3322⟩,⟨Z567,Z1620,Z2468,Z3651⟩,⟨Z954,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u126 Z2796 126),Z3939⟩⟩,⟨⟨Z87,(R u84 Z1220 84),Z2117,(R u126 Z3199 126)⟩,⟨Z462,(R u85 Z1493 85),(R (R Z2352 u14 14) u62 62),Z3428⟩,⟨(R Z617 u92 92),(R Z1657 u92 92),Z2560,Z3749⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u101 Z1934 101),Z2837,Z4041⟩⟩,⟨⟨Z141,(R u121 Z1265 121),Z2183,Z3246⟩,⟨(R u78 Z497 78),(R u78 Z1540 78),(R u126 Z2372 126),Z3501⟩,⟨Z777,Z1758,(R (R Z2615 u59 59) u179 179),Z3821⟩,⟨(R u21 Z1079 21),(R Z1983 u167 167),Z2869,Z4069⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1336 u92 92) u122 122),(R Z2221 u123 123),Z3300⟩,⟨Z532,(R Z1577 u15 15),Z2411,Z3560⟩,⟨Z822,(R (R Z1814 u97 97) u100 100),(R u36 Z2655 36),Z3909⟩,⟨(R u21 Z1131 21),(R u36 Z2022 36),(R u57 Z2923 57),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1191,(R u57 Z2067 57),Z3105⟩,⟨(R u1 Z414 1),(R u21 Z1456 21),(R u37 Z2284 37),Z3327⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2485,Z3666⟩,⟨(R (R Z959 u17 17) u20 20),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2806,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z92 1),(R u84 Z1225 84),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 (R Z3209 u122 122) 126)⟩,⟨Z474,Z1511,Z2356,Z3445⟩,⟨(R u78 Z651 78),(R u36 Z1724 36),(R (R Z2567 u58 58) u178 178),Z3755⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R u101 Z1939 101),Z2841,Z4047⟩⟩,⟨⟨(R u36 Z156 36),(R u121 Z1277 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3258 u123 123)⟩,⟨Z501,(R u126 Z1544 126),Z2382,Z3517⟩,⟨Z797,(R u36 Z1770 36),Z2632,Z3825⟩,⟨(R u21 Z1085 21),(R u101 Z1988 101),(R (R Z2884 u64 64) u184 184),Z4075⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1340 u92 92) u122 122),Z2253,(R u126 Z3304 126)⟩,⟨Z541,Z1584,Z2420,Z3604⟩,⟨Z903,(R u36 Z1824 36),(R u36 Z2664 36),Z3917⟩,⟨(R u21 Z1142 21),(R u36 Z2028 36),(R u57 Z2927 57),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4144,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1157 85),Z2045,(R u121 Z2941 121)⟩,⟨(R Z376 u136 136),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2262,Z3309⟩,⟨Z554,(R Z1600 u79 79),Z2439,Z3635⟩,⟨(R u84 Z922 84),(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R Z2777 u53 53) u62 62),Z3929⟩⟩,⟨⟨(R u65 Z64 65),(R Z1205 u20 20),(R Z2086 u33 33),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u65 Z434 65),(R u85 Z1478 85),(R u101 Z2304 101),Z3385⟩,⟨Z600,Z1646,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3703⟩,⟨(R u84 Z970 84),(R u37 Z1910 37),Z2815,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z117 65),Z1235,(R Z2164 u122 122),Z3227⟩,⟨(R u78 Z486 78),(R u126 Z1530 126),(R u126 (R u78 Z2365 78) 126),Z3488⟩,⟨(R u78 Z709 78),Z1729,(R Z2592 u122 122),Z3773⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),Z2852,Z4056⟩⟩,⟨⟨(R u84 Z175 84),Z1294,Z2203,(R u126 Z3291 126)⟩,⟨Z512,Z1557,Z2390,Z3525⟩,⟨(R u78 Z815 78),(R u36 Z1775 36),(R (R Z2645 u116 116) u123 123),Z3872⟩,⟨(R u85 Z1108 85),(R u101 Z1999 101),Z2901,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4151,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1167 85),Z2052,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z402,(R (R Z1390 u92 92) u123 123),(R Z2271 u100 100),Z3318⟩,⟨(R Z564 u79 79),Z1608,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3645⟩,⟨Z926,(R u37 Z1873 37),Z2792,Z3933⟩⟩,⟨⟨(R u65 Z69 65),Z1216,(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨(R u65 Z446 65),(R u85 Z1487 85),Z2329,Z3424⟩,⟨(R Z614 u92 92),(R Z1654 u92 92),Z2547,Z3745⟩,⟨Z982,(R Z1931 u166 166),(R Z2829 u53 53),Z4035⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1248 57),(R Z2169 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z492 78),Z1537,(R u126 Z2369 126),Z3496⟩,⟨(R u78 Z721 78),Z1755,Z2607,Z3816⟩,⟨Z1076,(R u37 Z1972 37),Z2859,Z4062⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2217 u123 123),Z3296⟩,⟨Z521,Z1566,(R Z2406 u15 15),Z3550⟩,⟨(R u78 Z819 78),Z1808,(R u36 Z2650 36),Z3902⟩,⟨Z1128,(R u36 Z2017 36),Z2909,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4166,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1180,(R Z2059 u100 100),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨Z406,(R u21 Z1449 21),Z2276,Z3323⟩,⟨Z570,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2482,Z3661⟩,⟨Z955,(R u101 Z1889 101),(R u126 Z2797 126),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z88,(R u84 Z1221 84),Z2122,(R u126 (R Z3205 u122 122) 126)⟩,⟨Z463,Z1496,(R (R Z2353 u14 14) u62 62),Z3430⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1658 u92 92),(R (R Z2562 u58 58) u178 178),Z3752⟩,⟨(R (R u84 Z1038 84) u116 116),(R u101 Z1936 101),Z2838,Z4042⟩⟩,⟨⟨(R u36 Z148 36),(R u121 Z1268 121),Z2185,Z3247⟩,⟨(R u78 Z498 78),(R u126 Z1541 126),(R u78 Z2373 78),Z3503⟩,⟨Z794,(R (R Z1760 u97 97) u100 100),(R (R Z2616 u59 59) u179 179),Z3822⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),Z2875,Z4070⟩⟩,⟨⟨Z285,(R (R Z1337 u92 92) u122 122),(R Z2222 u123 123),(R u126 Z3301 126)⟩,⟨(R Z533 u15 15),(R Z1579 u15 15),Z2413,Z3598⟩,⟨Z823,(R u36 Z1819 36),Z2658,Z3910⟩,⟨(R u21 Z1133 21),(R u36 Z2023 36),(R u57 Z2924 57),Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1196,(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨(R u1 Z415 1),(R u21 Z1461 21),(R u37 Z2287 37),Z3328⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1634,Z2486,Z3668⟩,⟨(R (R Z960 u17 17) u20 20),Z1905,Z2811,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z102 1),(R u84 Z1226 84),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u126 (R Z3210 u122 122) 126)⟩,⟨Z475,(R (R Z1524 u14 14) u62 62),(R u126 Z2358 126),Z3449⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1725 36),Z2586,Z3756⟩,⟨(R u21 Z1044 21),(R u101 Z1941 101),Z2842,Z4049⟩⟩,⟨⟨(R u36 Z159 36),(R u121 Z1280 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3259 u123 123)⟩,⟨(R u78 Z502 78),(R u126 (R u78 Z1545 78) 126),Z2383,Z3519⟩,⟨(R (R Z799 u14 14) u15 15),(R u36 Z1771 36),Z2636,Z3854⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),(R (R Z2885 u64 64) u184 184),Z4076⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1341,Z2255,(R u126 Z3305 126)⟩,⟨Z542,Z1586,Z2425,Z3608⟩,⟨(R (R Z904 u17 17) u20 20),(R u36 Z1825 36),Z2753,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u21 Z1143 21),(R u36 Z2029 36),(R u57 Z2928 57),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4145,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1158 85),Z2046,(R u121 Z2942 121)⟩,⟨(R Z377 u136 136),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2265,Z3310⟩,⟨Z558,(R Z1603 u79 79),Z2444,Z3639⟩,⟨(R u84 Z923 84),(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R Z2778 u53 53) u62 62),Z3930⟩⟩,⟨⟨(R u65 Z65 65),(R u84 Z1213 84),(R u121 Z2093 121),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u65 Z437 65),(R u85 Z1481 85),(R u101 Z2313 101),Z3412⟩,⟨Z606,Z1647,(R u121 Z2516 121),Z3706⟩,⟨(R u84 Z971 84),(R u37 Z1911 37),Z2823,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1239 57),(R Z2166 u122 122),Z3231⟩,⟨Z488,(R u78 Z1532 78),Z2366,Z3489⟩,⟨(R u78 Z718 78),Z1730,(R (R Z2593 u116 116) u122 122),Z3774⟩,⟨(R u85 Z1062 85),(R u37 Z1969 37),(R Z2855 u117 117),Z4057⟩⟩,⟨⟨Z178,Z1296,Z2205,(R u126 Z3292 126)⟩,⟨Z515,Z1558,Z2394,Z3545⟩,⟨(R u78 Z816 78),Z1782,(R Z2646 u123 123),Z3895⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),(R Z2906 u116 116),Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4153,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1168 85),Z2053,Z3052⟩,⟨Z403,(R (R Z1391 u92 92) u123 123),(R Z2273 u100 100),Z3319⟩,⟨Z565,Z1609,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3647⟩,⟨(R Z934 u81 81),(R u37 Z1875 37),(R u126 Z2793 126),Z3936⟩⟩,⟨⟨(R u65 Z70 65),Z1217,(R u121 Z2106 121),(R u126 Z3186 126)⟩,⟨(R u65 Z449 65),(R u85 Z1488 85),Z2330,Z3425⟩,⟨(R Z615 u92 92),(R Z1655 u92 92),Z2548,Z3746⟩,⟨(R u84 Z1016 84),(R u101 Z1932 101),(R Z2830 u53 53),Z4039⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1251 57),Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z495,(R u78 Z1538 78),(R u78 Z2370 78),Z3498⟩,⟨(R u78 Z722 78),Z1756,Z2610,Z3817⟩,⟨(R u21 Z1077 21),(R u37 Z1973 37),Z2862,Z4064⟩⟩,⟨⟨(R Z189 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2219 u123 123),Z3298⟩,⟨Z522,Z1571,(R Z2408 u15 15),Z3551⟩,⟨Z820,Z1811,Z2652,Z3903⟩,⟨Z1129,Z2019,(R Z2910 u116 116),Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,(R Z2060 u100 100),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨(R u1 Z408 1),(R u21 Z1452 21),(R u37 Z2278 37),Z3325⟩,⟨Z576,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2483,Z3663⟩,⟨Z956,(R u101 Z1891 101),(R u126 Z2799 126),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z90 1),Z1222,Z2135,(R u126 (R Z3206 u122 122) 126)⟩,⟨Z469,Z1500,(R (R Z2354 u14 14) u62 62),Z3441⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1712,(R (R Z2563 u58 58) u178 178),Z3753⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R u101 Z1937 101),Z2839,Z4043⟩⟩,⟨⟨(R u36 Z150 36),(R u121 Z1271 121),Z2188,Z3252⟩,⟨Z499,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z2374 78) 126),Z3505⟩,⟨Z795,(R (R Z1761 u97 97) u100 100),(R (R Z2618 u59 59) u179 179),Z3823⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),(R (R Z2880 u64 64) u184 184),Z4071⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1338 u92 92) u122 122),Z2250,(R u126 Z3302 126)⟩,⟨(R Z534 u15 15),Z1580,Z2414,Z3602⟩,⟨Z883,(R u36 Z1821 36),(R u36 Z2659 36),Z3911⟩,⟨(R u21 Z1140 21),Z2025,(R u57 Z2925 57),Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1197,(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨(R u1 Z417 1),(R u21 Z1462 21),(R u37 Z2290 37),Z3351⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1640,Z2487,Z3670⟩,⟨(R u84 Z967 84),(R u37 Z1906 37),Z2812,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z103 1),(R u84 Z1227 84),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3211⟩,⟨Z479,(R (R Z1525 u14 14) u62 62),(R u78 Z2359 78),Z3469⟩,⟨(R u78 Z698 78),(R u36 Z1726 36),(R (R Z2588 u116 116) u122 122),Z3757⟩,⟨(R u21 Z1046 21),Z1958,Z2849,Z4050⟩⟩,⟨⟨(R Z162 u20 20),(R Z1282 u81 81),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3260 u123 123)⟩,⟨(R u78 Z503 78),(R u126 (R u78 Z1546 78) 126),Z2385,Z3521⟩,⟨(R (R Z800 u14 14) u15 15),(R u36 Z1772 36),(R (R Z2641 u116 116) u123 123),Z3866⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),Z2888,Z4078⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1355,Z2256,(R u126 Z3306 126)⟩,⟨Z546,Z1588,(R Z2434 u79 79),Z3610⟩,⟨(R (R Z906 u17 17) u20 20),(R u36 Z1831 36),Z2765,Z3923⟩,⟨(R u21 Z1144 21),(R u36 Z2030 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4147,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1159 85),Z2047,(R u121 Z2943 121)⟩,⟨Z400,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2268,Z3315⟩,⟨(R Z559 u79 79),(R Z1605 u79 79),Z2450,Z3642⟩,⟨(R u84 Z924 84),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u126 Z2790 126),Z3931⟩⟩,⟨⟨(R u65 Z67 65),(R u84 Z1214 84),(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨(R u65 Z440 65),(R u85 Z1482 85),(R u101 Z2322 101),Z3413⟩,⟨Z609,Z1652,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3742⟩,⟨(R u84 Z972 84),(R u37 Z1913 37),Z2824,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1242 57),(R Z2167 u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z489,(R u126 Z1533 126),(R u126 Z2367 126),Z3491⟩,⟨(R u78 Z719 78),Z1732,Z2594,Z3810⟩,⟨(R u85 Z1066 85),(R u37 Z1970 37),(R Z2856 u117 117),Z4058⟩⟩,⟨⟨(R u84 Z179 84),Z1305,Z2211,(R u126 Z3293 126)⟩,⟨Z516,Z1560,Z2399,Z3546⟩,⟨(R u78 Z817 78),Z1785,Z2648,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u85 Z1111 85),Z2011,(R Z2907 u116 116),Z4120⟩⟩⟩,⟨⟨⟨⟨Z35,Z4162,Z35,Z35⟩,(R u85 Z1170 85),Z2057,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨Z404,(R (R Z1392 u92 92) u123 123),(R Z2274 u100 100),Z3321⟩,⟨Z566,Z1614,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3649⟩,⟨Z936,(R u37 Z1879 37),(R u126 Z2794 126),Z3937⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1219 84),(R u121 Z2109 121),(R u126 Z3198 126)⟩,⟨Z459,(R u85 Z1490 85),Z2340,Z3427⟩,⟨(R Z616 u92 92),Z1656,Z2551,Z3747⟩,⟨(R (R u84 Z1036 84) u92 92),(R u101 Z1933 101),(R Z2832 u53 53),Z4040⟩⟩,⟨⟨(R u65 Z130 65),(R Z1256 u17 17),Z2181,Z3245⟩,⟨(R u78 Z496 78),(R u126 Z1539 126),(R u126 (R u78 Z2371 78) 126),Z3500⟩,⟨(R u78 Z723 78),Z1757,Z2613,Z3820⟩,⟨(R u21 Z1078 21),(R u37 Z1974 37),Z2863,Z4068⟩⟩,⟨⟨Z247,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2220 u123 123),Z3299⟩,⟨Z528,(R Z1574 u15 15),Z2409,Z3555⟩,⟨Z821,(R (R Z1813 u97 97) u100 100),(R u36 Z2653 36),Z3908⟩,⟨(R u21 Z1130 21),Z2020,(R Z2911 u116 116),Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1190,Z2064,(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨(R u1 Z411 1),(R u21 Z1455 21),(R u37 Z2281 37),Z3326⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2484,Z3665⟩,⟨(R (R Z957 u17 17) u20 20),(R u101 Z1895 101),(R Z2802 u117 117),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z91 1),Z1223,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 (R Z3207 u122 122) 126)⟩,⟨Z473,Z1501,(R (R Z2355 u14 14) u62 62),Z3443⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1723 36),(R (R Z2565 u58 58) u178 178),Z3754⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R u101 Z1938 101),Z2840,Z4046⟩⟩,⟨⟨Z152,(R u121 Z1274 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3257⟩,⟨Z500,(R u78 Z1543 78),(R u126 (R u78 Z2375 78) 126),Z3506⟩,⟨Z796,Z1765,(R (R Z2619 u59 59) u179 179),Z3824⟩,⟨(R u21 Z1083 21),(R u101 Z1987 101),(R (R Z2881 u64 64) u184 184),Z4072⟩⟩,⟨⟨(R u78 Z288 78),(R Z1339 u122 122),Z2252,(R u126 Z3303 126)⟩,⟨(R Z538 u15 15),Z1583,Z2416,Z3603⟩,⟨Z901,(R u36 Z1822 36),(R u36 Z2661 36),Z3914⟩,⟨(R u21 Z1141 21),Z2026,(R u57 Z2926 57),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1202,(R u57 Z2076 57),(R (R Z3129 u53 53) u62 62)⟩,⟨(R u1 Z421 1),(R Z1470 u157 157),(R u37 Z2291 37),Z3352⟩,⟨Z592,Z1641,Z2488,Z3694⟩,⟨(R u84 Z968 84),(R u37 Z1907 37),Z2813,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z104 1),Z1228,Z2152,Z3225⟩,⟨(R Z480 u14 14),Z1527,(R u126 Z2361 126),Z3471⟩,⟨(R u78 Z700 78),(R u36 Z1727 36),(R (R Z2589 u116 116) u122 122),Z3765⟩,⟨(R u21 Z1050 21),(R u37 Z1959 37),Z2850,Z4054⟩⟩,⟨⟨Z172,Z1288,Z2198,(R Z3262 u123 123)⟩,⟨(R u78 Z504 78),Z1553,Z2387,Z3522⟩,⟨(R (R Z801 u14 14) u15 15),(R u36 Z1773 36),(R (R Z2642 u116 116) u123 123),Z3868⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),Z2889,Z4114⟩⟩,⟨⟨Z370,Z1358,Z2259,Z3307⟩,⟨Z547,Z1592,Z2435,Z3612⟩,⟨(R u84 Z920 84),(R u36 Z1834 36),Z2766,Z3924⟩,⟨(R Z1154 u151 151),Z2031,(R u121 Z2939 121),Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
