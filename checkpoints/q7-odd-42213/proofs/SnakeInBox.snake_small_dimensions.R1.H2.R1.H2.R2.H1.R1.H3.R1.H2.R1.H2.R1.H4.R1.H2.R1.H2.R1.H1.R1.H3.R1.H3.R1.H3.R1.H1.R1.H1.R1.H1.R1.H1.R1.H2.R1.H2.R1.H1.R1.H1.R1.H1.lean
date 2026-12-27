import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2599041 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (lf 4228243471) (lf 53331750395977) (lf 139104396091621)) (node (node (lf 110512261177481) (lf 10469228572) (lf 110512261177481) (lf 110512261177481)) (lf 16711688375) (lf 1540278906820018198) (lf 1007699)) (node (node (lf 954862087519248516) (lf 109963242962996) (lf 954862087519248516) (lf 954862087519248516)) (lf 1613893) (lf 105180088500219139439820828) (lf 1148555359906676926)) (node (node (lf 1351717) (lf 14362173526) (lf 1351717) (lf 1351717)) (lf 7969930299079227113608) (lf 141302345490641) (lf 3359007))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (lf 62126769446957) (lf 123709085556937) (lf 62129856897071)) (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (lf 16845889723) (lf 119311441764553) (lf 8523849851)) (node (node (lf 153933104447496) (lf 15436529766) (lf 153933104447496) (lf 153933104447496)) (lf 125907571875973) (lf 121510330736797) (lf 141303956250817)) (node (node (lf 1324083581831888902) (lf 15435915366) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 1053962173398220994) (lf 1876069) (lf 3211569))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (lf 3557187603) (lf 5704933395) (lf 131407143362735)) (node (node (lf 10403094675) (lf 16912449566) (lf 10403094675) (lf 10403094675)) (lf 9298023808194401697964) (lf 6241869907) (lf 1711436586065690716)) (node (node (lf 88521223397525) (lf 139650862661696) (lf 88521223397525) (lf 88521223397525)) (lf 98530627489893313900199942) (lf 69825498701855) (lf 3350935)) (node (node (lf 11879653513) (lf 139654889193596) (lf 11879653513) (lf 11879653513)) (lf 15906480325) (lf 13208337187768711561254) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3441021) (lf 13355901063) (lf 13355901063)) (lf 12148170901) (lf 1531274456545656852) (lf 13577312605488242360368)) (node (node (lf 3557007381) (lf 12886278208) (lf 3557007381) (lf 3557007381)) (lf 140200551833775) (lf 68725987057755) (lf 1720444884832075870)) (node (node (lf 10551960982613777399822) (lf 13422649416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 44535120453641) (lf 1008928926708973774) (lf 3277079)) (node (lf 11879686309) (lf 100949364644900102929432590) (lf 1007723) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 1335429) (lf 1335429)) (lf 11879702671) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 9887797121270329483268) (lf 12215091228) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16711688361) (lf 122610110881991) (lf 679987)) (node (node (lf 2080563207) (lf 131953475846196) (lf 2080563207) (lf 2080563207)) (lf 46734143692805) (lf 139103322218715) (lf 141304359002305)) (node (node (lf 10773348923200854310916) (lf 138552827412566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 972891882211803272) (lf 141302345474209) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3539301) (lf 4630683653) (lf 4630683653)) (lf 132503030849705) (lf 123709085556881) (lf 69826438291503)) (node (node (lf 97317584773257) (lf 12080021534) (lf 97317584773257) (lf 97317584773257)) (lf 139101174472891) (lf 136903762043081) (lf 8523833403)) (node (node (lf 32437673631771) (lf 2031798) (lf 32437673631771) (lf 32437673631771)) (lf 125908377182341) (lf 8265136760400524181660) (lf 9482770506746634698944)) (node (node (lf 127005875314855) (lf 16107044971) (lf 127005875314855) (lf 127005875314855)) (lf 7315529805) (lf 13134568226422340206628) (lf 3506485))) (node (node (node (lf 1543626759) (lf 3457393) (lf 1543626759) (lf 1543626759)) (lf 12282388627) (lf 14698586323) (lf 9372026984762365821102)) (node (node (lf 12013723795) (lf 1490979) (lf 12013723795) (lf 12013723795)) (lf 35738356244511) (lf 8255135771) (lf 139105067180221)) (node (node (lf 103914386137229) (lf 14362001475) (lf 103914386137229) (lf 103914386137229)) (lf 127007486189767) (lf 69825364418639) (lf 3514795)) (node (lf 1433773) (lf 15906480269) (lf 131407143297191) (lf 3342661))) (node (node (node (lf 1140924423) (lf 3359103) (lf 1140924423) (lf 1140924423)) (lf 12819292339) (lf 119311307415701) (lf 132507192107185)) (node (node (lf 5704687637) (lf 14228455508) (lf 5704687637) (lf 5704687637)) (lf 175926223028272) (lf 68725718605853) (lf 141304358985967)) (node (node (lf 123708011454621) (lf 139651399532616) (lf 123708011454621) (lf 123708011454621)) (lf 12101532526851584983048) (lf 1144036915530088654) (lf 3424537)) (node (lf 12684992677) (lf 14027448463) (lf 2056427) (lf 3293515)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 101553901350691461298487368) (lf 130307497500845)) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (lf 4228341811) (lf 118211661586583) (lf 2056371)) (node (node (lf 10256777031044682629126) (lf 12886392896) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 97926090784102505085681668) (lf 139103053766813) (lf 141304358904033)) (node (node (lf 125905424130181) (lf 131956428636256) (lf 125905424130181) (lf 125905424130181)) (lf 1695949) (lf 9445746397716005191840) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (lf 132504104607917) (lf 132505178546321) (lf 140203907735783)) (node (node (lf 7674638256168252850316) (lf 13422362654) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106115557138589) (lf 136904298930377) (lf 17114816731)) (node (node (lf 120407060603027) (lf 109964048269376) (lf 120407060603027) (lf 120407060603027)) (lf 1630279) (lf 53332690034775) (lf 3187075)) (node (node (lf 6715398561535624495238) (lf 16913358972) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5167947789) (lf 129757741859012) (lf 3326271))) (node (node (node (lf 4765048839) (lf 3391859) (lf 4765048839) (lf 4765048839)) (lf 29140480991253) (lf 14698569875) (lf 62129856946225)) (node (node (lf 7748434236364146507923) (lf 14362632278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 69823350956063) (lf 14967070931) (lf 139104127525053)) (node (node (lf 8117414155484147122316) (lf 16107044931) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 127007083520135) (lf 123710025195735) (lf 3293449)) (node (lf 1925295) (lf 6376005711) (lf 130857387475110) (lf 3293511))) (node (node (node (lf 4899086345) (lf 3473791) (lf 4899086345) (lf 4899086345)) (lf 12819292311) (lf 972894631594852500) (lf 132507057660081)) (node (node (lf 117108525670547) (lf 15436415078) (lf 117108525670547) (lf 117108525670547)) (lf 565315) (lf 68725987057741) (lf 141304358756543)) (node (node (lf 123158188531856) (lf 14227955796) (lf 123158188531856) (lf 123158188531856)) (lf 119310502125765) (lf 193520556818524) (lf 3244315)) (node (lf 15906218125) (lf 16040845519) (lf 62129722662957) (lf 3375445)))) (node (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 132505178595529) (lf 9298226494919463764140)) (node (node (lf 9961593105863934074886) (lf 126454307012636) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685107379) (lf 972895731106496662) (lf 137454121795762)) (node (node (lf 117657878806662) (lf 14228570196) (lf 117657878806662) (lf 117657878806662)) (lf 125907840344261) (lf 139103322218701) (lf 141304224751841)) (node (node (lf 8412526040113757855906) (lf 126459138850916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1695939) (lf 1859683) (lf 3260715))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (lf 7084346957107568115856) (lf 8855378520966094717072) (lf 140203907735727)) (node (node (lf 1812127763) (lf 15301640222) (lf 1812127763) (lf 1812127763)) (lf 139100905971885) (lf 1117015867454570696) (lf 2072701)) (node (node (lf 51129237069845) (lf 126456722931776) (lf 51129237069845) (lf 51129237069845)) (lf 47833655336967) (lf 69825498701911) (lf 3260675)) (node (node (lf 11342766217) (lf 138554572243056) (lf 11342766217) (lf 11342766217)) (lf 14832771277) (lf 129757741613220) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (lf 1387137825643986964) (lf 1531274456545771588) (lf 62129454063665)) (node (node (lf 5704425491) (lf 2031779) (lf 5704425491) (lf 5704425491)) (lf 140200686117051) (lf 16846119067) (lf 1139548160517701820)) (node (node (lf 52231030431771) (lf 116561655005256) (lf 52231030431771) (lf 52231030431771)) (lf 7896134315035445444742) (lf 140202833862863) (lf 3211535)) (node (lf 3288703013) (lf 7449731143) (lf 62129454243913) (lf 3424585))) (node (node (node (lf 110512261111943) (lf 11275468816) (lf 110512261111943) (lf 110512261111943)) (lf 12953510069) (lf 52232641470487) (lf 9445818464107209818288)) (node (node (lf 117110136283269) (lf 2031784) (lf 117110136283269) (lf 117110136283269)) (lf 1614019) (lf 51132995575837) (lf 1153061709118554334)) (node (node (lf 1351843) (lf 138552693194836) (lf 1351843) (lf 1351843)) (lf 119311039013061) (lf 123710025212121) (lf 3391773)) (node (lf 3288719375) (lf 53331750412361) (lf 68726792429613) (lf 3490133))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449600047) (lf 62127843418185) (lf 132507057823949)) (node (node (lf 756683911430455428) (lf 10940022812) (lf 756683911430455428) (lf 756683911430455428)) (lf 16711606441) (lf 1540282755446259734) (lf 1007667)) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (lf 46734412161093) (lf 105181121531399715726917660) (lf 141304359002361)) (node (node (lf 29140078338053) (lf 15772336214) (lf 29140078338053) (lf 29140078338053)) (lf 936859236700815496) (lf 123709890961617) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3424613) (lf 2483134469) (lf 2483134469)) (lf 62126769446929) (lf 132505178579145) (lf 69826572574799)) (node (node (lf 44533509398537) (lf 139648446742556) (lf 44533509398537) (lf 44533509398537)) (lf 12550824091) (lf 136903762043093) (lf 8389615707)) (node (node (lf 18790662152) (lf 1491051) (lf 18790662152) (lf 18790662152)) (lf 125908377247941) (lf 139103053717661) (lf 141303956119745)) (node (node (lf 100617059377319) (lf 131956831289446) (lf 100617059377319) (lf 100617059377319)) (lf 1679437) (lf 59930430971941) (lf 3375413))) (node (node (node (lf 1543577607) (lf 3375473) (lf 1543577607) (lf 1543577607)) (lf 12282405043) (lf 6107619411) (lf 140203773255855)) (node (node (lf 12013707411) (lf 17046683678) (lf 12013707411) (lf 12013707411)) (lf 9298023808194401697948) (lf 8255152219) (lf 208915598770268)) (node (node (lf 103914654638235) (lf 13422362691) (lf 103914654638235) (lf 103914654638235)) (lf 98531217785703672605851654) (lf 69825364451415) (lf 3416479)) (node (lf 792726454291169416) (lf 13758931085) (lf 13208364209916567142438) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3473789) (lf 13356032135) (lf 13356032135)) (lf 12685058213) (lf 119311307530437) (lf 13577312604388730732592)) (node (node (lf 5704491029) (lf 1376323) (lf 5704491029) (lf 5704491029)) (lf 864796144299327662) (lf 53332555816989) (lf 1720444884832075838)) (node (node (lf 10551960982613777367054) (lf 131954818023496) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 44535120437257) (lf 1144037465621479638) (lf 3293463)) (node (lf 12685025453) (lf 14027448519) (lf 1941739) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 53331750363153) (lf 132507057627309)) (node (node (lf 9887797121271134789636) (lf 105563585773596) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 105565331554472) (lf 122610110881943) (lf 1666398938913718322)) (node (node (lf 5838725143) (lf 16644472884) (lf 5838725143) (lf 5838725143)) (lf 55530236715013) (lf 123709890977949) (lf 141304358969585)) (node (node (lf 95119098552453) (lf 139652339056726) (lf 95119098552453) (lf 95119098552453)) (lf 647245) (lf 123709622460577) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3359079) (lf 4630814725) (lf 4630814725)) (lf 132503030849681) (lf 132505178579089) (lf 110620845065368920025317422)) (node (node (lf 6493974569610265067656) (lf 1490974) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103916399665309) (lf 123709622493385) (lf 17114833147)) (node (node (lf 50029859676187) (lf 16912924796) (lf 50029859676187) (lf 50029859676187)) (lf 7822338331541218279556) (lf 9298167940976811278492) (lf 9482770504547611443392)) (node (node (lf 127004935774343) (lf 2031723) (lf 127004935774343) (lf 127004935774343)) (lf 5436448781) (lf 13134550210374361710628) (lf 3522869))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (lf 12550824083) (lf 14295916691) (lf 9372022478413690945710)) (node (node (lf 14161207443) (lf 1491107) (lf 14161207443) (lf 14161207443)) (lf 69823350956091) (lf 14967087323) (lf 139105067049149)) (node (node (lf 6936696433977169445004) (lf 14362894422) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 113812943986823) (lf 52232641437727) (lf 3547567)) (node (lf 1532077) (lf 8707854109071898083468) (lf 130857387704518) (lf 3162439))) (node (node (node (lf 4899020807) (lf 3383707) (lf 4899020807) (lf 4899020807)) (lf 12282388647) (lf 121510330671253) (lf 141303419363537)) (node (node (lf 29139004465157) (lf 14362673238) (lf 29139004465157) (lf 29139004465157)) (lf 21475369022) (lf 53332555767885) (lf 141304358985951)) (node (node (lf 123708011454609) (lf 117661971955796) (lf 123708011454609) (lf 123708011454609)) (lf 12101532530700077023240) (lf 1843297) (lf 3473689)) (node (lf 11611185293) (lf 14966972615) (lf 1941613) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (lf 12819226767) (lf 101553310987325458780586000) (lf 139104127393965)) (node (node (lf 918828891648401540) (lf 116558702215196) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228341787) (lf 122609976533143) (lf 1859795)) (node (node (lf 118209782145171) (lf 1491011) (lf 118209782145171) (lf 118209782145171)) (lf 97926681079912863791333380) (lf 123709890928845) (lf 141304358904001)) (node (node (lf 125906229502117) (lf 16644833376) (lf 125906229502117) (lf 125906229502117)) (lf 1679555) (lf 9445746397716005126304) (lf 3162411))) (node (node (node (lf 10000375941) (lf 3506535) (lf 10000375941) (lf 10000375941)) (lf 132503030833297) (lf 132506252353681) (lf 132507192058063)) (node (node (lf 7674638256168252850312) (lf 14227767326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 139101174472877) (lf 9150593986187843240136) (lf 17114816699)) (node (node (lf 102265051635858) (lf 116561118134336) (lf 102265051635858) (lf 102265051635858)) (lf 47834058006599) (lf 69825498701915) (lf 3195139)) (node (node (lf 8486285992611741450374) (lf 17046683755) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7315628109) (lf 129757741858980) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (lf 1387137825643986964) (lf 8043744303020015894674) (lf 62129856716849)) (node (node (lf 1220629) (lf 1925283) (lf 1220629) (lf 1220629)) (lf 69823216705567) (lf 16846151899) (lf 1153060609606910172)) (node (node (lf 8117414157133615890572) (lf 2031683) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 127008023109831) (lf 140202833862875) (lf 3178765)) (node (lf 1925307) (lf 7449747535) (lf 1071983720075411622) (lf 3342663))) (node (node (node (lf 9740205138888510980100) (lf 3506559) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12282290327) (lf 990909030104334484) (lf 1153054011731837136)) (node (node (lf 117110136283283) (lf 1376363) (lf 117110136283283) (lf 117110136283283)) (lf 581699) (lf 53332555702301) (lf 140204578824415)) (node (node (lf 303139) (lf 15772319828) (lf 303139) (lf 303139)) (lf 110514274869385) (lf 1585320401457348688) (lf 3277083)) (node (lf 1433647) (lf 16040714383) (lf 68727060930637) (lf 3391829)))) (node (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (lf 35737416622097) (lf 114912858284177) (lf 1957999)) (node (node (lf 96216999387271) (lf 10469859356) (lf 96216999387271) (lf 96216999387271)) (lf 12685107355) (lf 999917878962077846) (lf 17249018073)) (node (node (lf 1543675913) (lf 14362787926) (lf 1543675913) (lf 1543675913)) (lf 112713432342661) (lf 123709890863261) (lf 141304224751809)) (node (node (lf 8412490009117514285188) (lf 16644866148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1794255) (lf 6913040483) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (lf 8855301943827497320616) (lf 1728595) (lf 132507191861423)) (node (node (lf 5570224147) (lf 15435874334) (lf 5570224147) (lf 5570224147)) (lf 139100905971869) (lf 1117015867454554312) (lf 1711436586065690716)) (node (node (lf 1279038238836817932) (lf 131954281152576) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 56629748359175) (lf 53332690001951) (lf 3293443)) (node (node (lf 11879653541) (lf 139654083887216) (lf 11879653541) (lf 11879653541)) (lf 15906513101) (lf 1892455) (lf 3473729))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (lf 1387137825643986964) (lf 1531274456545771540) (lf 13577312605488510992464)) (node (node (lf 29139004465171) (lf 17046986878) (lf 29139004465171) (lf 29139004465171)) (lf 140200686117047) (lf 9224371956933029675162) (lf 1153060608667254972)) (node (node (lf 52231030431767) (lf 117661166649416) (lf 52231030431767) (lf 52231030431767)) (lf 8486430125394151096454) (lf 140202699612375) (lf 3457297)) (node (lf 7315267629) (lf 5302181903) (lf 62129454227529) (lf 3457353))) (node (node (node (lf 92918464454789) (lf 12214992912) (lf 92918464454789) (lf 92918464454789)) (lf 12282405033) (lf 52232641372183) (lf 1153054011731607728)) (node (node (lf 810733704834072708) (lf 16912810108) (lf 810733704834072708) (lf 810733704834072708)) (lf 1630403) (lf 68725718556701) (lf 1153061709118554302)) (node (node (lf 1368227) (lf 139652204838996) (lf 1368227) (lf 1368227)) (lf 119310502109321) (lf 141302345490653) (lf 3440925)) (node (lf 7449485359) (lf 62127843434569) (lf 110016382146554406048989228) (lf 3539285))))) (node (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 62128917192781) (lf 132507057823917)) (node (node (lf 900812293645844612) (lf 11275567132) (lf 900812293645844612) (lf 900812293645844612)) (lf 16711688373) (lf 122610110882003) (lf 811091)) (node (node (lf 2080563219) (lf 125356405981236) (lf 2080563219) (lf 2080563219)) (lf 55530505183301) (lf 105181121517887267174711324) (lf 141304359002353)) (node (node (lf 55528894341157) (lf 131955757547606) (lf 55528894341157) (lf 55528894341157)) (lf 972888033719779464) (lf 141302345474265) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3457381) (lf 4630618117) (lf 4630618117)) (lf 11216124826914795126800) (lf 114912724066449) (lf 69826572574767)) (node (node (lf 10035389073414974177288) (lf 286750) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 16845856923) (lf 123709622509769) (lf 8389615675)) (node (node (lf 18790645768) (lf 1925302) (lf 18790645768) (lf 18790645768)) (lf 117111747289221) (lf 139103053652125) (lf 141303419248833)) (node (node (lf 127005338443943) (lf 16644882534) (lf 127005338443943) (lf 127005338443943)) (lf 5436448837) (lf 59930162274341) (lf 3391797))) (node (node (node (lf 2617319431) (lf 3408241) (lf 2617319431) (lf 2617319431)) (lf 12148170899) (lf 5839151123) (lf 9372026984762366017742)) (node (node (lf 14161191059) (lf 1376291) (lf 14161191059) (lf 14161191059)) (lf 9298023808193998979228) (lf 6241869851) (lf 141304224768237)) (node (node (lf 88521223348365) (lf 14227767363) (lf 88521223348365) (lf 88521223348365)) (lf 98531217821735768159698950) (lf 52232909938719) (lf 3449251)) (node (lf 385069) (lf 15906611405) (lf 13208364209366475784230) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12148056213) (lf 117112149942421) (lf 141303419363565)) (node (node (lf 3556941829) (lf 1597608) (lf 3556941829) (lf 3556941829)) (lf 1581121) (lf 68725718605909) (lf 1720444884831944766)) (node (node (lf 106113677893777) (lf 16644636744) (lf 106113677893777) (lf 106113677893777)) (lf 12101532530700077023300) (lf 1144037465621479630) (lf 3375385)) (node (lf 11879686285) (lf 14966989007) (lf 1958123) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 62127843385361) (lf 139104127590605)) (node (node (lf 86321394720901) (lf 10469531676) (lf 86321394720901) (lf 86321394720901)) (lf 136352328237236) (lf 119311441649815) (lf 2056419)) (node (node (lf 5838659591) (lf 138550545711156) (lf 5838659591) (lf 5838659591)) (lf 55531042086981) (lf 139103053766869) (lf 141304358969569)) (node (node (lf 125905692598437) (lf 126458870415456) (lf 125905692598437) (lf 125905692598437)) (lf 745551) (lf 9445746397716005191888) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3408231) (lf 10000343173) (lf 10000343173)) (lf 97318390276241) (lf 132506252353737) (lf 110621361578709332567638062)) (node (node (lf 7674566190327676371080) (lf 12885426206) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 139100906021045) (lf 136904298930389) (lf 16980599003)) (node (node (lf 10404369013426366930962) (lf 17047142526) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8412634141899923931268) (lf 9298154428528259072156) (lf 9482761497348356702400)) (node (node (lf 127005875364007) (lf 2031851) (lf 127005875364007) (lf 127005875364007)) (lf 6241755205) (lf 13134568226422339960868) (lf 3244351))) (node (node (node (lf 2617434119) (lf 3506545) (lf 2617434119) (lf 2617434119)) (lf 6863008549520194945170) (lf 14698602707) (lf 1974385)) (node (node (lf 12013756563) (lf 1597603) (lf 12013756563) (lf 12013756563)) (lf 35738356146207) (lf 14832853203) (lf 141304224653533)) (node (node (lf 8117288054694580748428) (lf 15033172035) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 127008023060679) (lf 69825364418591) (lf 3383707)) (node (lf 1925293) (lf 1695823) (lf 130857387704486) (lf 3211591))) (node (node (node (lf 1140924421) (lf 3408255) (lf 1140924421) (lf 1140924421)) (lf 12282388631) (lf 990910679573217476) (lf 141303419347153)) (node (node (lf 46732801187861) (lf 15033761888) (lf 46732801187861) (lf 46732801187861)) (lf 175926223028272) (lf 68725987057749) (lf 141304358887647)) (node (node (lf 105563922071696) (lf 123159530176596) (lf 105563922071696) (lf 105563922071696)) (lf 12101532530700077006856) (lf 53332690051153) (lf 3490073)) (node (lf 15906218149) (lf 16040714439) (lf 68727060930661) (lf 3359055)))) (node (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 101553901283135817486237712) (lf 8855504637150434525356)) (node (node (lf 918828892453732493) (lf 117658213859356) (lf 918828892453732493) (lf 918828892453732493)) (lf 8254873627) (lf 999917878962176198) (lf 1859763)) (node (node (lf 118209782145159) (lf 1597622) (lf 118209782145159) (lf 118209782145159)) (lf 97926681115943859833552900) (lf 139103322218709) (lf 141304358772929)) (node (node (lf 125906229436549) (lf 138553498501216) (lf 125906229436549) (lf 125906229436549)) (lf 1794253) (lf 9445746397715736690848) (lf 3195179))) (node (node (node (lf 11074117765) (lf 3539303) (lf 11074117765) (lf 11074117765)) (lf 132504104607913) (lf 8855446076609906966728) (lf 132507192058031)) (node (node (lf 7674638256168252833928) (lf 14362001438) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139101174472861) (lf 1008925627905638600) (lf 16846119099)) (node (node (lf 119859250946194) (lf 117660629778496) (lf 119859250946194) (lf 119859250946194)) (lf 56630151028807) (lf 53332690034719) (lf 3227907)) (node (node (lf 11342766245) (lf 17047576702) (lf 11342766245) (lf 11342766245)) (lf 7315496973) (lf 125909249589412) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (lf 169328347856932) (lf 1744981) (lf 62129722695729)) (node (node (lf 1946329107) (lf 16107462768) (lf 1946329107) (lf 1946329107)) (lf 69823216607263) (lf 14967070875) (lf 1153060609606910140)) (node (node (lf 34636696870935) (lf 2031811) (lf 34636696870935) (lf 34636696870935)) (lf 127007486173319) (lf 123710025162959) (lf 3244301)) (node (lf 1053944579064430754) (lf 5436465167) (lf 62129454243941) (lf 3375433))) (node (node (node (lf 92918464454791) (lf 3539327) (lf 92918464454791) (lf 92918464454791)) (lf 105015642841239) (lf 990910679573102740) (lf 1153054011731837104)) (node (node (lf 117108525670533) (lf 1925288) (lf 117108525670533) (lf 117108525670533)) (lf 680003) (lf 68725987057693) (lf 140204578824383)) (node (node (lf 319523) (lf 131955623329876) (lf 319523) (lf 319523)) (lf 119311039013063) (lf 193520556818512) (lf 3293467)) (node (lf 3288719399) (lf 8781650092566125265038) (lf 68727060930605) (lf 3424597)))) (node (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (lf 62126769446959) (lf 132506252353743) (lf 69826572574823)) (node (node (lf 113809185431687) (lf 131951865233436) (lf 113809185431687) (lf 113809185431687)) (lf 16845873339) (lf 999917328870719638) (lf 17181909208)) (node (node (lf 153933104447496) (lf 15033876576) (lf 153933104447496) (lf 153933104447496)) (lf 125908377215173) (lf 139103322218653) (lf 141304224686305)) (node (node (lf 8412526037914533249156) (lf 138553766936676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1925327) (lf 15504023779) (lf 3326251))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 5839167571) (lf 140203773452495)) (node (node (lf 82814444134824463330082835) (lf 16107044894) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 139100905906333) (lf 1794139) (lf 208915598884972)) (node (node (lf 1279072873654468628) (lf 16644571200) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 56630687948871) (lf 69825498701903) (lf 3318163)) (node (node (lf 97318121808009) (lf 16913465468) (lf 97318121808009) (lf 97318121808009)) (lf 14027432077) (lf 13208364209916567371846) (lf 3506497))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (lf 169328347742228) (lf 1531270608053633044) (lf 13577312605488510992432)) (node (node (lf 46732801122323) (lf 12080971828) (lf 46732801122323) (lf 46732801122323)) (lf 140200686117039) (lf 1810525) (lf 2089087)) (node (node (lf 10551960965571011592206) (lf 123158724870216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8486466157489704943750) (lf 140202699579599) (lf 3358995)) (node (lf 7315234853) (lf 7449862223) (lf 893035) (lf 3490121))) (node (node (node (lf 110510650499205) (lf 109960827043856) (lf 110510650499205) (lf 110510650499205)) (lf 16711606453) (lf 1540282755446358086) (lf 1153054011597390000)) (node (node (lf 954862087519248530) (lf 17047027838) (lf 954862087519248530) (lf 954862087519248530)) (lf 1728707) (lf 68725718491165) (lf 1153061709118423230)) (node (node (lf 1466531) (lf 123159664394326) (lf 1466531) (lf 1466531)) (lf 119311039013001) (lf 123710025179345) (lf 3490077)) (node (lf 4228243495) (lf 62128917192783) (lf 110016824881924623630434348) (lf 3359063))))) (node (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 53331750395921) (lf 139104396091597)) (node (node (lf 1155085) (lf 98966515908636) (lf 1155085) (lf 1155085)) (lf 16711590057) (lf 119311441748167) (lf 811059)) (node (node (lf 5838659603) (lf 15772057652) (lf 5838659603) (lf 5838659603)) (lf 55531042054213) (lf 123709890978005) (lf 141304359002337)) (node (node (lf 55528894275589) (lf 16644751446) (lf 55528894275589) (lf 55528894275589)) (lf 972891882211819656) (lf 123709890961569) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3506533) (lf 2483200005) (lf 2483200005)) (lf 97318524493969) (lf 132506252353741) (lf 69826438291535)) (node (node (lf 97317584773261) (lf 1376286) (lf 97317584773261) (lf 97317584773261)) (lf 9224227824150620029082) (lf 136904298930391) (lf 8523833435)) (node (node (lf 17044376608787) (lf 16107618416) (lf 17044376608787) (lf 17044376608787)) (lf 125907840311429) (lf 9298167940976811344076) (lf 9482770506747171700928)) (node (node (lf 100616656707719) (lf 139653412798566) (lf 100616656707719) (lf 100616656707719)) (lf 6241787981) (lf 13134568226422340206660) (lf 3424565))) (node (node (node (lf 4764803079) (lf 3441009) (lf 4764803079) (lf 4764803079)) (lf 12550856883) (lf 14430150867) (lf 8855513644349823500462)) (node (node (lf 10403111059) (lf 1376419) (lf 10403111059) (lf 10403111059)) (lf 1564735) (lf 6376087635) (lf 141304224768221)) (node (node (lf 103914654638229) (lf 14228676692) (lf 103914654638229) (lf 103914654638229)) (lf 118211393167559) (lf 69825364451359) (lf 3482023)) (node (lf 10994736881380318609442) (lf 14832738445) (lf 127008828350631) (lf 3293509))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (lf 846776247694688404) (lf 121510599237829) (lf 132507192107217)) (node (node (lf 5704425477) (lf 13423149128) (lf 5704425477) (lf 5704425477)) (lf 175926223028272) (lf 51133398294557) (lf 1720444884026638398)) (node (node (lf 123705863938193) (lf 138551887888456) (lf 123705863938193) (lf 123705863938193)) (lf 12101424440460528091144) (lf 1144037465621446862) (lf 3408153)) (node (lf 15906250925) (lf 16040730831) (lf 1925347) (lf 3260747)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (lf 11745419407) (lf 62128917192721) (lf 139104127590573)) (node (node (lf 112710479126669) (lf 13087506460) (lf 112710479126669) (lf 112710479126669)) (lf 136352328220840) (lf 122609976631495) (lf 2056403)) (node (node (lf 47830836371463) (lf 139650057355316) (lf 47830836371463) (lf 47830836371463)) (lf 55531042021381) (lf 121510733455517) (lf 141304358969537)) (node (node (lf 125906229469349) (lf 15033262176) (lf 125906229469349) (lf 125906229469349)) (lf 12175328519692063703106) (lf 8302034753247350751392) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (lf 132503030833321) (lf 123709085524113) (lf 110621361574202983892762670)) (node (node (lf 7674638247921714299016) (lf 548894) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 139100906021021) (lf 136903762026697) (lf 16980598971)) (node (node (lf 10404369013426501148690) (lf 12885450816) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8412670172895966150788) (lf 1826911) (lf 3162371)) (node (node (lf 127005875298439) (lf 16912449643) (lf 127005875298439) (lf 127005875298439)) (lf 7315497029) (lf 130307497435301) (lf 3277119))) (node (node (node (lf 4764917767) (lf 3539313) (lf 4764917767) (lf 4764917767)) (lf 1482805) (lf 14430134419) (lf 62129856946257)) (node (node (lf 14161240211) (lf 14228414548) (lf 14161240211) (lf 14161240211)) (lf 69823350956079) (lf 16846135515) (lf 141304224653501)) (node (node (lf 8117414157133615939732) (lf 15435874371) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 118210990497927) (lf 69825364353055) (lf 3178761)) (node (lf 1532079) (lf 5436465223) (lf 127008761233574) (lf 3227975))) (node (node (node (lf 4899020805) (lf 3441023) (lf 4899020805) (lf 4899020805)) (lf 12819292327) (lf 990910679573217428) (lf 141303419347121)) (node (node (lf 46732801122309) (lf 15302197348) (lf 46732801122309) (lf 46732801122309)) (lf 21475369008) (lf 53332555767837) (lf 141304358887615)) (node (node (lf 123158188531868) (lf 126458065109076) (lf 123158188531868) (lf 123158188531868)) (lf 114912455614661) (lf 1585320401457348688) (lf 3522841)) (node (lf 15906349229) (lf 13893165199) (lf 62129722662989) (lf 3178833)))) (node (node (node (node (lf 873787397950718084) (lf 3473761) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452239) (lf 123709085573321) (lf 9298240007368015970476)) (node (node (lf 918828892453707908) (lf 123155772080156) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819341499) (lf 999917878962176150) (lf 1728691)) (node (node (lf 100065692762246) (lf 13423263816) (lf 100065692762246) (lf 100065692762246)) (lf 117111747322053) (lf 123709890928797) (lf 141304224751857)) (node (node (lf 6641602578041397330052) (lf 139653010145376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1925325) (lf 9445746396616225063072) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (lf 132503030800529) (lf 8265082710607389065360) (lf 140203907735759)) (node (node (lf 1204243) (lf 15033171998) (lf 1204243) (lf 1204243)) (lf 103915996946589) (lf 1117012018962530504) (lf 9372081034554964132026)) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (lf 56630687899719) (lf 53332690001999) (lf 3252619)) (node (node (lf 11879653543) (lf 16644964464) (lf 11879653543) (lf 11879653543)) (lf 14027432133) (lf 1062975421309026468) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (lf 169328347856916) (lf 51132995510293) (lf 62129722499121)) (node (node (lf 3556941843) (lf 2031651) (lf 3556941843) (lf 3556941843)) (lf 11732696719070832476190) (lf 14698569883) (lf 1153060609606779068)) (node (node (lf 52228882915351) (lf 17046683715) (lf 52228882915351) (lf 52228882915351)) (lf 127008023044231) (lf 140202833862871) (lf 3293453)) (node (lf 1417261) (lf 6375989319) (lf 57731273498697) (lf 3408201))) (node (node (node (lf 110510650499207) (lf 9663922192) (lf 110510650499207) (lf 110510650499207)) (lf 855784546461073558) (lf 1761367) (lf 1085498367919390896)) (node (node (lf 117110136348821) (lf 16107503728) (lf 117110136348821) (lf 117110136348821)) (lf 811075) (lf 68725718556749) (lf 140203773386943)) (node (node (lf 417827) (lf 16644735060) (lf 417827) (lf 417827)) (lf 114912455614601) (lf 193520556802128) (lf 3326235)) (node (lf 4228259887) (lf 1712209) (lf 68726792429645) (lf 3473749)))) (node (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (lf 35737416605713) (lf 123709085573265) (lf 62129856897103)) (node (node (lf 113261375774854) (lf 16644276252) (lf 113261375774854) (lf 113261375774854)) (lf 12819325107) (lf 123709622509781) (lf 2056315)) (node (node (lf 18790662164) (lf 15302312036) (lf 18790662164) (lf 18790662164)) (lf 117111478853765) (lf 139103053717709) (lf 141303956250849)) (node (node (lf 8412526040113556504708) (lf 139653278580836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1794243) (lf 8634112179769926238370) (lf 3178801))) (node (node (node (lf 7231862348606289805445) (lf 3309935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3959857203) (lf 6107603027) (lf 140203773452463)) (node (node (lf 10134659219) (lf 2031646) (lf 10134659219) (lf 10134659219)) (lf 7084401006900703232156) (lf 6376104027) (lf 208915598884956)) (node (node (lf 1279072873654419468) (lf 138551351017536) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 56630687883271) (lf 53332689936415) (lf 3326211)) (node (node (lf 11342749833) (lf 17047683198) (lf 11342749833) (lf 11342749833)) (lf 14832738501) (lf 13208364209916567371814) (lf 3522881))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (lf 12148170917) (lf 12544200348022960848916) (lf 13577312605488510795824)) (node (node (lf 1946329093) (lf 1491112) (lf 1946329093) (lf 1946329093)) (lf 140200551866551) (lf 53332555817045) (lf 69826438225983)) (node (node (lf 10551960982613777399830) (lf 126457259802696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1646665) (lf 9371954918371161194702) (lf 3227927)) (node (lf 7315234829) (lf 7449731087) (lf 909419) (lf 3539273))) (node (node (node (lf 110512261111941) (lf 16644177936) (lf 110512261111941) (lf 110512261111941)) (lf 12953510057) (lf 1540282755446358038) (lf 1007715)) (node (node (lf 954862087049461892) (lf 12215287860) (lf 954862087049461892) (lf 954862087049461892)) (lf 1859779) (lf 105181121531399715726983244) (lf 1153061708313116862)) (node (node (lf 1859747) (lf 126458199326806) (lf 1859747) (lf 1859747)) (lf 972891882211819716) (lf 123710025179297) (lf 3522845)) (node (lf 7449468967) (lf 53331750412305) (lf 110016824868412175078228012) (lf 3408215))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11f24e1c33708f9 0xe3a4e2c33d0a6e 0x15dc2b884050a62 0x1da442a8814938f) (w 0x272e35086e49393 0x7524e6c43d08fd 0x1b9216cc2d905ba 0x217c41042dd8d02)) (q (w 0x16b44e8c845139f 0x1ff424149d38cc6 0x48c4eac7650e9a 0x120a4ecc53b13af) (w 0x3a412b49db8a76 0x277e2ae849493bb 0x1f544f0c86b0ff9 0x279642f885c93c7))) (q (q (w 0x27a635d89e79026 0x17dc27889eb8ae2 0x1cc43c2818893db 0x17324f7c0030e5e) (w 0x187437149f18d2a 0x27d634786f893e7 0x5060a080c10265 0x5340a9829b0269)) (q (w 0x27de4f08764826b 0x1c409189f988fe 0x27f6344847e93f7 0x11bc01d80f1002d) (w 0x1a3c23749ff88da 0x1aac3694a018da6 0x281621e845a9407 0x216c503c86b10d1)))) (q (q (q (w 0x153435f86e51413 0xd1c24d4a0b8d42 0xc7c2384a0d8aaa 0x2112508c0f9141f) (w 0x196c35d8a1393ca 0x285e0708256942b 0x42c4ed4a198d12 0x286e3818a0293b7)) (q (w 0x287638d8719126d 0x28744ca8723127d 0x287e2cd85bc943b 0x204c3bcc85f0ef1) (w 0x1aac38486d69443 0x1ff443587f09447 0x1dea513c47d144b 0x4fc514c7a710aa))) (q (q (w 0x217c3db425384a6 0x28b642c87e29457 0x2042517c6ab0dad 0x28ce4348a3190d6) (w 0x1c0c34e4a358aea 0x28e642a87a6946f 0x15d251dc8130ae5 0x20642ba4a3d9022)) (q (w 0x29063de8a3f8e92 0x290e418884b1005 0x1fca522c6310df5 0x29264098a4790be) (w 0x15da518ca310ff9 0x292e3f987431026 0x20443a688690dcd 0x293e40d8818949b))))) (q (q (q (q (w 0x28ac3d24a518f7a 0x21cc527857294a7 0x132414a812e94ab 0x13261a68498852b) (w 0x1fd252bc6a10dc1 0x117c3bd8a5990aa 0x1ea412c4a5b827e 0x1b8252ec7f90e92)) (q (w 0x298623e8a5f8d02 0x204a531ca350dc9 0xc5c2364a6590be 0x29a635086e294cf) (w 0xbba535c6ab0da9 0x21ac3da4a419482 0x29be3838a2e94db 0x21a43a687b505d9))) (q (q (w 0x29ce435885a94e3 0xb5a53ac31708e9 0x29de341823f0dc2 0x29e64b3870312d1) (w 0x1b6a53dc86b1085 0x1cf43b14a7d8c02 0x29fe3a4877c8ec7 0xe3c3cd880f0fd1)) (q (w 0x18e40ea4a81838e 0x2982542c5e51507 0x5a1edc3db07be 0x1d043ce43df869e) (w 0x214c3af479d838e 0x298630e86e68ebf 0xe82543c52308dd 0xe1a544c50f0a42)))) (q (q (q (w 0x1e92545c385076e 0x255400b4a8d90be 0x181c36d495591b2 0x206c3d44a8f8a4a) (w 0x1172549c7f91523 0x212c3fb4a5d94ba 0x3c423a4a95904a 0x75254bc3170a42)) (q (w 0xb7422e4a9985be 0x1d343a188690fe6 0x21a254dc8111026 0x29c43734a6d94da) (w 0x2a7e5258460953b 0xf7a550c81b0ff1 0x17ac36d43df85f6 0x2a96435882a9547))) (q (q (w 0x136a553c6a70dc9 0x14642c64aa98d5a 0x2ab628883a09557 0x71a557c68908b9) (w 0x29ec4344ab18f36 0x2ace1f6864a94f7 0x136a55ac3c10ce5 0x27ca55bc4510262)) (q (w 0x13d409f4ab994e2 0x150454d85749577 0xd4c1a4895a9537 0x6c40e7824c957b) (w 0x2afe0bd8289050a 0x95c560ca3910c1 0x2b0e07084f50d7e 0x2182544ca8913fd)))))) (q (q (q (q (q (w 0x2b0435f4ac590aa 0x239a564c25d158f 0x246a565c9170506 0x13d435f4acd8352) (w 0x2b3656688ea959f 0x148418b80f508e9 0x112422583a1002e 0x148453a4ad19512)) (q (w 0x2b560d488ea95a7 0x73c26986eb0d6d 0x1ed417541d183a2 0x28ae515885c95af) (w 0x6a44744ad985d6 0x1a64363846e95b7 0x2b7e18e85b495bb 0x1a62570c4490741))) (q (q (w 0x1a2412b4ae38d6a 0xe3c516883a95cb 0x2b9e1678a2d8c56 0xbec1ac84471511) (w 0x2002574c06302f6 0x2bae437880190aa 0xb441764aed88fa 0x2bc642a87d895df)) (q (w 0x2bd61b58af3902a 0x1aac37c4af78aea 0x2bee429873495f3 0x185a57ec0030f2e) (w 0x2bfe2d885b503da 0x2c0615682b903a9 0xe3c0018afb0fc9 0x1b84167862a95f7)))) (q (q (q (w 0x15ba581c6a11396 0x17cc27889e993d2 0x279c35f4b058d02 0xca457f4b078aee) (w 0x2c2e42e86bc9613 0x16a2586c8530fc9 0x14e423e4b0f8cfe 0x1fcc42f87d69623)) (q (w 0x2c5630685b09627 0x1a6258bc60d0b65 0x75458cc24b0d5e 0x16cc193818d002e) (w 0x75258dc60d0b62 0x2ab258ec2af057a 0x83c04f4aad8a4a 0x2c8651986e4963f))) (q (q (w 0x298e168854114c5 0x34239fc7410e7d 0x1ac434c4741848a 0xa240e58729049a) (w 0x113419580070c2e 0x2c8e14383a115fe 0x208422c86850b4d 0x1a62410c7430fe6)) (q (w 0x113435a8b25848e 0x2ca64098570964f 0x2012595c9e110b5 0x9ac14548059036) (w 0x20442b84b2d84be 0x2cc63fe874d165f 0x2cd621e8b3388fa 0x1ab434c4b3789da))))) (q (q (q (q (w 0x13bc076845a9673 0xe8430981d49677 0x1b6c36b86ad0d5e 0x1afa556caad163a) (w 0x29943d24b3d8d42 0x2cfe204857494cb 0xbaa5a0c9e70aed 0x2d162b88b4394a2)) (q (w 0x12241438b351205 0x14bc27683310d3a 0x18c0bd820d0362 0x2d1e5248570966b) (w 0x246c5a4c9db1155 0x2d2e3f8874d0ffa 0x2d2c22d843d1235 0x2d2e07484ed0662))) (q (q (w 0x2d2c5a6c4890d39 0xa2446f4b35966a 0x95a5a7c9111697 0x17b44934b5194ca) (w 0x12242b04b53923e 0x2cd437d86b10d3a 0x2cd62e4856b07d6 0xbaa5aacad90d7d)) (q (w 0x2d6612b8b5794a6 0x24425adc4090aed 0xe825aec4ed16aa 0x19ec33a83e30c16) (w 0x3a447f4b5f85f6 0x6c41448b5c96c3 0x1bfc34f82c7041a 0x18c0bd8b350df2)))) (q (q (q (w 0x1d0c5944b358b92 0x2d8e35f8b5d90ba 0x1bfc37d852f0d3e 0x26125b2c4ed04de) (w 0x19ca5b3c8bd13b6 0x276a5b4c67b03ce 0x2d9459a4b6b9662 0xa241714b358b92)) (q (w 0x1acc106826f0362 0xd641f586f90dfe 0xbec4b5869d095e 0x1bfa5b2c06302f6) (w 0x2d3437c4b6d969a 0xa2417182a1169b 0x2db4106826f0362 0x2d96031817b16ca))) (q (q (w 0x2d4a5b7c4a30d39 0x217435e85eb0b66 0x2dc617587b70e86 0x15825b9cadb1231) (w 0x1bfc37d83eb0d62 0xfac268856096eb 0xa8414f86f90d32 0x9bc0d8828905c6)) (q (w 0x2d9423b8b75041a 0x1724031817b0ad6 0x2da430c429f8b8e 0x19ec4ba4b658ce6) (w 0x6c25bac4af06ea 0xa7a5bbc205036e 0x1acc0ea429f966a 0x2de651586bc966b))))))) (q (q (q (q (q (q (w 0xa0446f4b7b85de 0xf8c33d892696fb 0x2dfe17d8b7506b2 0x1b8435e864f0ae9) (w 0x1d24434885d1032 0x1edc3de874d0e86 0x239a327c6a10f6a 0x1af25c0c8e9095e)) (q (w 0x22940e38b838bea 0xe3c3f4873d0f36 0x2c1416582cf0bbe 0x272c37082f50886) (w 0x1ff4434885d08fa 0x2044409874d0e86 0xd645318575079a 0xbec5c0835f0812))) (q (q (w 0x238429c86a10662 0x1e6e08589d88e7b 0x19cc10c85eb16f5 0xf8c1a489630cf6) (w 0x1d0c58548a58b92 0xbbc33987b70bd6 0x2dd4257821912ea 0xbec452835906ea)) (q (w 0x2d9a452c5c900c6 0x1ed4339874d0ffa 0x27665bd82ef0bd6 0x864582c67b11ed) (w 0xd7c1ac83e313b2 0x1a8439e88e1114a 0x2df4031833105f6 0x1cf62e4869d159a)))) (q (q (q (w 0x23f23eec81b0fb9 0x194435e473d8e7a 0x1d0c434885d0dc2 0xbbc40888130e9a) (w 0x245c204864f0aea 0x2462327c5390d42 0x24443278651895e 0x229629d88c28c9f)) (q (w 0x6dc5bf864f1259 0x2b3439e81a90512 0x193e34e85c900c6 0x2dca39ec74b0edd) (w 0x193e14f864f16de 0x245a3b7c40f0ae9 0x10f4183891b069a 0x11624ecc45b08c2))) (q (q (w 0x38c4434b0b860e 0x6a414388fe96e7 0x2e160d488fe9703 0x11845c3ca5910c1) (w 0x16d42f583010d76 0x1a0422d4b898b66 0x21843fc8b8b8d7e 0x1e9c3d487450e92)) (q (w 0x219455089d88f4f 0x1a845c486bf123e 0x13b42e381b5125a 0xa1c5c280e90352) (w 0x1cdc39a80028ff3 0x1d143fa845a93b3 0x1afc12b88610d12 0x1d9c0924b858f4e))))) (q (q (q (q (w 0xa7c3fc88fc9713 0x28945884b8d8c9e 0x23825c7c43d08b6 0x1a845c24b9196fa) (w 0x193c27680e9171a 0x2e4e26c80d0971b 0x19ea5cac27d11b9 0x9f446f4b9787ee)) (q (w 0x2e345cdc8dd1733 0xa7e14f864f0ff2 0x193e487827d1259 0x1fe629c85411169) (w 0x24125c6c44d15c5 0x2e125cec901060e 0x13b446e8b9f81d2 0x21063ce88409743))) (q (q (w 0x2e8e1fb85eb0ced 0x245a5d2c103023d 0x2e825d3c91f060e 0x2e7c5c086a11732) (w 0x1aea5c0c4ed0d42 0x6a446e43af875e 0x63c46f4ba191fe 0x239c18388ee9753)) (q (w 0xd9a5d5cba70352 0x7525d6c57715e6 0x17b447b4baf834a 0x1eae3a587aa9763) (w 0x239a57ecafd038d 0xa044704bb38512 0x73c13e81b0976b 0x9141ca86990d6e)))) (q (q (q (w 0xf400b832b089e 0x5ec17d85b10b66 0x1c45d64bb780c6 0x239c47b88790812) (w 0x7541078205015e 0x1a645db86b30e16 0x9141cb83b70786 0x5c1958085089e)) (q (w 0xc0401e818f0326 0xcc417d85b10b66 0x23da1cbc06302f6 0x2ede4738bad8812) (w 0x204c47e870b0aee 0x1a7c35d885d0e86 0x5c22782450d32 0x18c0bd82fb032a))) (q (q (w 0x1c2c47e42458bd6 0x6c40e486171773 0x9142da83c104fa 0x5ec1cb85e3050e) (w 0x95a122c6b900c6 0x1e9e34183978f4e 0x23745cfcb9f01d2 0x2e7a5dec4ed1777)) (q (w 0x6a447f8bbf89da 0x171c5c08245177a 0xa7c276834d08aa 0x2ef62048364848b) (w 0x116a5e0c797038d 0x1a0435d4bc3970e 0x239c0d48916978b 0x23f40d4892c978f)))))) (q (q (q (q (q (w 0x2f2e33f85a69793 0x7525e6c7e5071d 0x1b0a155c2b70556 0x212c42442b79456) (w 0xd92515c8171093 0x2f462bb8bcf95e6 0x10241838bd38bb6 0x23dc5ebc8ef17ab)) (q (w 0x13b438588e717b3 0xd34198828711fa 0x24242048bd297b7 0x243c4828b9d0e16) (w 0x2efc5c08bdb1202 0xcc414f84ed048a 0x3a454f4245869a 0x24064ce890d060e))) (q (q (w 0x241618385db06c9 0x2e064ce8703133d 0x2f4e381870b1371 0x2f4c4e087171375) (w 0x2f4c5ea8a7897a7 0x1aac5a64bdb9702 0x2f764b48967169b 0x2f544808b971371)) (q (w 0xa1c0db8b4d133a 0x2db4137820d0362 0x2406031817b0662 0x7540d886af1649) (w 0x19ec5b48205036e 0x3a4327499d82f6 0x26725cbc307153e 0x2f545cb89bb07ee)))) (q (q (q (w 0x26d44cf869d090e 0x2f6c5ee89011382 0x23f2480c0630662 0x26d44518aad034a) (w 0x13bc0bd82fb1382 0x2f6e0e582e2972f 0x2d345efc26f1255 0xd4c2e48b9716da)) (q (w 0x243414388fa972f 0x1c025f0c11f01d2 0x40c24b868f17be 0x1d1c3b5869b17c2) (w 0x19c09247478fb6 0x17243a389c097bf 0x1d1440a85750a5e 0x2f4c20489050fb2))) (q (q (w 0xa1c48747478662 0x1c0c5e44be181d2 0x2e0453c874717c7 0x171c2e48901172e) (w 0x18442d94747869a 0x1acc0da83a103aa 0x9bc37c81b10d62 0x1a745b68489041a)) (q (w 0x2406031817b05f6 0x16cc2da83c11645 0x23ec0d4817b036a 0x26c44e089010e16) (w 0x171c2e4856b05f6 0x2c62480c353069a 0x63400b81d5089e 0x13bc54f49b18322))))) (q (q (q (q (w 0x1a6415181511146 0xcac226803b006e 0xc045f081d50742 0x1b34362860f0c1a) (w 0x26c42d985b50d9e 0x25a420488fd034a 0xbec5e98703136a 0xd342e3806302f6)) (q (w 0x11543a3890106a6 0x29e62048a9e9363 0x180418084ef1376 0x16cc2da88a301d2) (w 0xa1c0da8aad121e 0x2c664da817b034a 0x2c8e3d2885f0ecd 0x2f745a68b1911f9))) (q (q (w 0xbec3a389011362 0xd3422a85c70b92 0x7a40cb474786a6 0xcac1df86db04c6) (w 0x2cb2480c5b1007a 0x273c3eb49b1836a 0x24022d6c5ad1633 0x176c4e94b2d8c1a)) (q (w 0x21e447b8223081e 0x8140178307015e 0x7540cd88ef041e 0x184c30383c90776) (w 0x17a40c0817b0bd6 0x19cc5ec42058d5e 0x274e19884dd0772 0x2d3613181e90331)))) (q (q (q (w 0x2cb410289d30db6 0x1a6435685e90742 0x5ec17d82e51362 0x6c2102c1b508aa) (w 0xa1414081990392 0x66647081b502f6 0x6d422a817b1202 0x6660da81989203)) (q (w 0x26c40cb8007157d 0x1ab434c826b04be 0x7b40cc860d0742 0xbec10289010bc6) (w 0x239c0da806302f6 0x172434e8487036a 0x6661a9834d0b8e 0x239c477890511ed))) (q (q (w 0x15d440a87450fb2 0x97e5578258840b 0x23dc2048a63114d 0x171c34c869f11ce) (w 0x23844d882450e8e 0x66438d8717036a 0x2f5c4734901869a 0x23dc26e833113a7)) (q (w 0xf42d88b4d0db2 0x2404347844f002e 0x171c031817b05f6 0xd340cc8717036a) (w 0x176c2d689049203 0x16b64778409060e 0x1efc331874b109d 0x23dc2d688e68e97)))))))) (q (q (q (q (q (q (q (w 0x1a6422683a10c1a 0x24042f185eb0d8a 0xcc417d81b51362 0x6041a9834d0b8e) (w 0x6660cc87170e36 0x9622d6c541114d 0x18045d5490181d2 0x13bc33a83f7153e)) (q (w 0x222424381b7133a 0x249438b8aad0d3a 0x5ec17d80e9124e 0xd4c0d481a500c6) (w 0x26c62e485c7069a 0x38c3008b9d153d 0x221c33a83f709de 0x2ab424381b7133a))) (q (q (w 0x241c48487170d3a 0x18c0bd82fb1362 0xd4c1a685c70b92 0x2f52443c287034a) (w 0x245c444891f09de 0x1f6e42587da920f 0x3a45b949b18ed6 0x2afe066824c94c7)) (q (w 0x75254dc2d11535 0x183c26d86990546 0x16cc1d086cd0d8a 0x26c408f4b1b9636) (w 0x10240748b2d920a 0x2d3648b88ff123e 0x2d342d985e31635 0xcc417d84970206)))) (q (q (q (w 0x2d361808a9e9637 0x2eac4828b1308b9 0xe840748b17123e 0x245c49288ff0812) (w 0xbec58d843b089a 0x171c031817b0662 0x6940d48353069a 0x241457985749627)) (q (w 0xcc448b891f0812 0x22aa58dc52f069a 0x21f254dc9111536 0x2bc54d8409081e) (w 0x13540a8809f14c6 0xdc21a83a10076 0x1b3c36683010656 0x16cc2da8b170bc6))) (q (q (w 0xa1c34d8b131636 0x15ac17d81b70372 0xd3422a85c700c6 0x6940d4819906a6) (w 0x1d1c443864d0512 0x13bc5a644d5848a 0x298c48388890b6a 0x2494556487d8812)) (q (w 0x1354143891710fa 0xbec0d481a5110e 0xd342e3817b0662 0x118226ac19906a6) (w 0x204c18087430fe6 0x38c4e985770b6a 0x1fce204888509de 0xe8458b85ad0409))))) (q (q (q (q (w 0xbec3268331089a 0x16cc102487d91ea 0x125c34c852f0d8a 0x9cc135869b10fa) (w 0x5ec17d81ad155a 0x1fcc204864d06a6 0xcc447a85c7069a 0x664122874711be)) (q (w 0x1c443c419989aa 0x1d1e4e48576840b 0x239a3f9c60f0b65 0x66626a834d0332) (w 0xee45af81e30db5 0x23dc3098063133a 0x1ab435783a103aa 0x1a6c13586990bd2))) (q (q (w 0x23da309c17b05f6 0x184c24b487d8e2e 0x6b41a985c70b92 0x21f643e869c8c27) (w 0x12343094487890e 0x237c243887d0912 0x1b920ccc4d50332 0x291c3b344878d06)) (q (w 0xa26ac45d091b 0x23ea309c7310e5e 0x66443ec92b0352 0x14e459b4199848a) (w 0x221e0818482848b 0x17ac5a98ba90b65 0x19c34d8388920f 0x1cd4001810d0246)))) (q (q (q (w 0x39c4e387e50e6e 0x245c22d83fd01b2 0x11641fb84090602 0x1d9c40987f50aee) (w 0x217443087430e8a 0x248c4648913087a 0x1c042978b328feb 0x1a7c14381b1041a)) (q (w 0x249c48387f50d76 0x1724031817b11fe 0xcc421e84ed0b8e 0x14ec5b547f58e16) (w 0x271e2f48b34920f 0x193c3fa81a91729 0x1fd6246811e8c9f 0x91432749d388b6))) (q (q (w 0x5dc480464f8662 0x2efc327417782e6 0x66414f8ad50c9f 0x66414f864f1236) (w 0x14bc594464f90fa 0x6a4470487d8e86 0xcc45c78acc9203 0x6a447e4a9b81d2)) (q (w 0x1c0c54d8bc895ab 0xffc4d4838e9537 0x1d3c3f28073081e 0x1cbc39a87310e6e) (w 0x8417883630006 0x11742ba8107021a 0x204408f812502ee 0x1d343b287a30fe2)))))) (q (q (q (q (q (w 0x2f8c29c8b110ffa 0x3a438b8331087a 0x5de54d84df09d6 0x1ee41b1c8550ed1) (w 0xbb4398c11f0e5f 0x5de0bb8acc8fcb 0x237a54dc0d3023d 0x2c6e13e8b13850e)) (q (w 0x66432781771742 0x14e45988b1082ef 0x2cd635586fa9653 0x23fc2778b471675) (w 0x6c455682871112 0x1bec37c820d0a5e 0x10f4588892d0d56 0xcc417d891b124a))) (q (q (w 0xd242e4806302f6 0x193c0bb869d096a 0x1ff42b584550332 0x2d1e0bd8b76966f) (w 0x23f45a6c43d1621 0x9bc59a833111d6 0x5dc2e48b370352 0x2cde3fe81990c9e)) (q (w 0x10f45568b3b1145 0x2cd44c589b5121e 0x5ec0d6827d04de 0x26d62778888921f) (w 0x8342978aad0ae2 0x24b44928b3515f2 0x237a487c17b121e 0x13bc4448aad034a)))) (q (q (q (w 0x246c492843d1652 0x2dae0bd833105f6 0x1b4c21e84dd1651 0x260e2f185e91306) (w 0x240c5b9ca191675 0x221427785710a72 0x6b413e8983155a 0xbec4878b6b0352)) (q (w 0xd242e4817b0662 0x193c0bb869d096a 0x1e8c2b584550332 0x2cdc3a688110fe2) (w 0x66608588aa82ef 0x237a327c4af06b1 0x2102487c1a5035a 0x1b94101862b0596))) (q (q (w 0xf8c58248418dc2 0x5dc17d8b7506b2 0x172403184770d3a 0x2ab61a488e69307) (w 0xd64582c4af11d1 0x15d42048aad166f 0x18c34e82fb1022 0x2cde17d8b36955b)) (q (w 0x3945b5c06f0249 0x1cd43a280030ed2 0x1e5c2ba8737102a 0x237447381c70812) (w 0x75c59b8349118a 0x17a435785df03aa 0x1a6437082cb059e 0x1a0422282dd021a))))) (q (q (q (q (w 0x11f424182f50876 0x2ab43a687fd10d2 0x5dc2e383310a72 0x9ac13e84770d3a) (w 0x23f4031817b0362 0x9bc59a89830e6b 0x18c0bd890f0362 0x238239bc8e10b92)) (q (w 0x6c41378b350e6a 0x1724031817b121e 0x1d343da82ee8e6b 0x267421d8b110ffa) (w 0xf8c47e88f70e8b 0xcc417d8359073a 0x6c41378b3508ee 0x1da610c806302f6))) (q (q (w 0x25cc4bd874512e9 0xcc43b484af06ea 0x2cd434e81770b8e 0x5ec48781b104de) (w 0x1cdc10c85c900c6 0x2dfa1bac8e10e6a 0x2d2239ac69d08ee 0x1d163a687378ffa)) (q (w 0x10243b4c5751022 0x24b429c89170f2f 0xbec1ac83eb15f2 0x1cd432884770662) (w 0x18c1ba81a9036e 0xdd634e81770b92 0x6a4328c1771231 0x1cd4251891a8e6b)))) (q (q (q (w 0x1cd60d4869d06ea 0x23a44c1c4a311d5 0x1a740bb83750e6a 0x1cd61448b7c86eb) (w 0x2b6c328437586ea 0x74c1d0417782ee 0x32428681d3849a 0x11c456e846f077e)) (q (w 0x14340e986988ca3 0xec23686c70a3e 0x125c32880bf002e 0xbec1a984a3088e) (w 0x1fe42e3806302f6 0x111c24b41d38a5e 0x6a413988eb0ca3 0x74c0d489830ff3))) (q (q (w 0xd9a0e9c52f0a72 0x276c45343678602 0x20444c1c74d0ffa 0x239c19884090aea) (w 0x12bc47588f70352 0x5dc0e987170946 0x27fa4cec1a906ea 0x286421d88850a46)) (q (w 0x1d0c3fe87a51622 0x15d440888130e9a 0xcc446e88e70812 0x15d2556c8f705f6) (w 0x23dc20485db179e 0x11b4180832311de 0x17a435686c70742 0xfac2478acb0d32))))))) (q (q (q (q (q (q (w 0xbec55687f911d6 0x171c031817b0662 0xdd40bb81d30e2e 0x123e4ce826b0352) (w 0x1ab43638a670741 0xfdc1c446c78d32 0x204401685750ff3 0x137418b874d08ea)) (q (w 0x2ca41d080170ffa 0x10ec224844b1622 0xcc417d88f50d8e 0x1b1e57086c6955b) (w 0xd341a48aad11d5 0x6a44ce826b091e 0x74c2e3806302f6 0x15d2247c37502ee))) (q (q (w 0x1edc40982ef0ca6 0x286437087a50e86 0x1ff44348b110d02 0x1b1c18b8388933b) (w 0x95c2ba823d07ee 0x26743a687a31022 0x222447f892701c2 0x2b3419882fb1222)) (q (w 0xd341a4892515a2 0x171c031817b05f6 0x1b1e38d81d30e2e 0xbac4cec2d11155) (w 0x20643a487bd155b 0x245c49384090aea 0x1c6c488871703a6 0x5dc14581b90d8e)))) (q (q (q (w 0x1b1e1ba871b091e 0x246c48b8797124d 0x10244c247978662 0x128c2578796959b) (w 0x1c5c0e9848f0d8e 0x95a0e9c17706ea 0x24b2247c7430f4a 0x2b541ba81d30e06)) (q (w 0x2c6c1ba870303a6 0xdd619485b483a7 0x2e8a363c0e50249 0xbbc2ba86bd0432) (w 0x1e5e3da881110b6 0x15c4081852f092d 0x1d0c3b38813023e 0x38427a86bf10ba))) (q (q (w 0x24ac4928a891112 0x18c0bd82fb088e 0x1a844954a898946 0x5dc0e983531512) (w 0xd2459f89169513 0x17ac35e4adb9022 0xd6418e85b115bb 0x18c17d885b15b6)) (q (w 0x1cda56dc1770b8e 0x2b4239bc91b0662 0x5ec17d8359095e 0x2d4c35e4ad180c6) (w 0x1cdc3a6885b15b6 0x74c49586a10c9a 0x1cde544891b0a72 0x1c8448887450f2d))))) (q (q (q (q (w 0x246c29c8737124e 0xcc4544892b0d42 0x2d2239bc1d30b92 0x2a2648d87458662) (w 0x15d456dc53b1155 0x2a243fe874d1022 0x2a2649384091236 0x2b8612b86830d7d)) (q (w 0x2ca63a187a510ba 0xd4c1a48a89122d 0x8f41638b589513 0x112435886990e02) (w 0x2cfe3db82ea966f 0x1e943808743058e 0x38456182570d3e 0x21c057887a9693))) (q (q (w 0x19c051821907ee 0x49417785771576 0x1d9c3db88130efa 0x217443287430e92) (w 0x21f43d2474989ea 0x13d407082571692 0x1afc58f87488efb 0x38427a877d0d06)) (q (w 0xd342518ae88e93 0x1d24444877d95a2 0x1c3c38589111512 0x18c4958925125a) (w 0x1cdc0bb81d30b92 0xd4c5668abc8e6f 0x1db454882568e93 0x230243ec11f0f4b)))) (q (q (q (w 0x28c42ba4a898a76 0x241c4584a918906 0x1d2619887490812 0x22c2483c9b10245) (w 0x42c4534abd8216 0x2ba627a8884959b 0x6a447082810e6d 0xca423a4b498e6e)) (q (w 0x6a40e988fa96a7 0x2ba45b14b758e6e 0x14bc2f4869f0efa 0x9cc13584970d32) (w 0x171c1a984a3088e 0x2dd439b81a902ee 0x17a4568888495d3 0xbec4ff888495a3))) (q (q (w 0x229a4ffc06302f6 0x1edc08f82eb02b6 0x2d8c42e87430ece 0x1a6c4ff84dd0d7e) (w 0x2d245ba869f0d1e 0x27fe0bb87370352 0x31c5bbc1511101 0x16cc00b81eb03d2)) (q (w 0x2eb44484b7f8652 0x14ec0638a9102a2 0x2dfc00b81eb03d2 0xcc417d83290b66) (w 0x2ec44774b7f8206 0x1ca447589c716fe 0x1a3c23985eb0ad6 0x544053814e96ff)))))) (q (q (q (q (q (w 0xa9414e8239110a 0x1c2c33b86b70396 0x1af426e85eb16fe 0x1a7c2f482e50d7e) (w 0x229c4ed88ea814f 0x1adc0e58618829f 0x2dfe2f4870b0cee 0x216c3a687fd029d)) (q (w 0x5a053c331014e 0x1adc19482a501a2 0x1a3c2f4870b16fe 0x1d245b3414f8d22) (w 0x8640a783490662 0x1edc40982ef0aee 0x21743a687430ffa 0x11c426e86bf10b6))) (q (q (w 0x34c053869b08de 0xe6c1f1834913fe 0x1a3c34f8ad10722 0x1724031817b05f6) (w 0x6a40bb81d30b8e 0x2d245ba8737035a 0x260c3da40a795d2 0x23ac38082c705d6)) (q (w 0x53e172856b0e52 0x1d0e1a4870b176d 0x1d26475853911f9 0x204c2bb85710e86) (w 0x2ee40a7474386a6 0x217435f869f0d42 0x1724198874310be 0x2dd41a983eb03a6)))) (q (q (q (w 0x112c12486988e87 0x20ec4348b028e9b 0x1f8c3cb885910d6 0x23f43a4838f0d42) (w 0x193438588e311e6 0x13c427080a7029e 0x16ec5ba874309ea 0xf340e985c90662)) (q (w 0x2c6c46e835307d6 0x29c5a488dc814f 0x1cdc47f40a79636 0x2c6c05381a9029f) (w 0x1cde4808910814f 0x24ac3a1c28311f5 0x74c053829f0f2f 0x1a745b7864e814f))) (q (q (w 0xa0c46e429f85f6 0xd64574864f91fe 0x29c14f8b1b05f6 0x53a3fec06302ee) (w 0x18c053829f1636 0xa0c5cd414f82ee 0x2b82434c14f10bb 0x1d22480c8650f52)) (q (w 0xe2418b83a1166e 0x15c403383f70a5e 0x1db440c81250aee 0x38427a89011036) (w 0xd342e485c705f6 0xa7c5a4814f0506 0x1ff42578063014e 0x1df4442886902ee))))) (q (q (q (q (w 0x5dc053814f0506 0x53e0a7828311ea 0xa7c0a78b751219 0x74c58d8177014e) (w 0x102454840a780c6 0x2ac1de8434829f 0x1c5c33d41778166 0x13bc5258b3a83a7)) (q (w 0x3b41cb43bd887a 0x1df65ab8254872f 0x1a623fec5ed0d75 0x15ba152c2a50546) (w 0x195c17748199462 0xb0614d82c090d3 0xb12452c5391149 0x1972161c2c30396))) (q (q (w 0x23b2162c6e114f6 0xfac34e83590962 0x834486cb6d0dfe 0x18c17d817b0362) (w 0xb1c5b88910841b 0x12c41ac83eb0dfe 0x24ac34e82fb123a 0x1ac435589c716be)) (q (w 0x18c0bd85e90d3e 0x292e258869c93ff 0x27fc37c83eb06b2 0x8340d28289036a) (w 0x17242e380a7168e 0x29c48e806305f6 0x1a74253891c841b 0x2432106c0a7041a)))) (q (q (q (w 0xbec10681a904de 0x83605385c900c6 0x8361068ad5125a 0x171e2da83c10b65) (w 0xe5a398c73105dd 0x6a448e439789f6 0x8345e4870d11da 0xb44372420d814e)) (q (w 0x1a1c2d4490d8a9a 0x28145c386be93ff 0x19d2568c0ed09f6 0x12d256ac67b0776) (w 0x120a574c3530692 0x16f2581c3370a9a 0x2cde2408b1b8d0a 0x281607184fb1409))) (q (q (w 0x1b8259dc40d06d5 0x13ec22d4b498c3a 0x4a40958a8096af 0x4ae42a886e8253) (w 0x4625b3c59d0b9d 0x208a08cc007000a 0x2db635e8ac5958a 0x2dc622685510929)) (q (w 0x44c5bac44f0931 0x2e06089895496ff 0x28964e68a2508b5 0x20aa5c7c10b1181) (w 0x17b42df86bd14e6 0x2f0c35f482b8b36 0x29ce07186a109f6 0x19225cac52d0b19))))))))) (q (q (q (q (q (q (q (q (w 0x7ac0a94b9787da 0x189c3148a80973b 0x2e8e34285c09743 0x211a5d4c59d0b99) (w 0x18744154bab90aa 0x274432e482b8d42 0x2ede33f85bc9763 0x117c5dccb870d81)) (q (w 0x208e42a88229787 0x20ba54aca950b4d 0x212c418412b8256 0x10742aa85949063) (w 0x154428585909793 0x2f562f686bc97a7 0x20925ebc3310ba5 0x2eac3ec48259096))) (q (q (w 0x194624f86508fb3 0xe1a5d5c61b0b95 0x180436a4bd98106 0x2f8602c85ce97bb) (w 0x1bea5f1c0310b69 0x10341b64be58d1a 0x1cfe39f800297cf 0x282a5f4c5570935)) (q (w 0xb8454c4a0b85a2 0x2fae27d86be9533 0x187433087d906d5 0x166c2df4bed881a) (w 0x2fc61a8838697df 0x282a5f9c29d0d31 0x1f043df4bf589f6 0xcdc2cd85c08f7f)))) (q (q (q (w 0x2434575847e97ef 0x2fe63508aeb8a9a 0x29ca5fdc1e10475 0x21544174bfd887a) (w 0x215628a846e905f 0x2ffe30183190b61 0xaa615982a903a9 0x2d5a5d5c3311755)) (q (w 0x10f45124c0181da 0x1e0e3e08782944b 0x271a601c6a11219 0x301637f86fd0c72) (w 0x2c361c78b0d0f89 0xb445384c078626 0x15344e54a719806 0x16e02d8b1e9813))) (q (q (w 0x1ada126c17d0499 0x179432545e98bd2 0x19162f286448c97 0x191a1aec2fb06b9) (w 0xbec1ad46478bca 0x167e17f859e86b7 0x114a1acc2fb06b1 0xbe4197445385fa)) (q (w 0xcae17c832a865f 0x2832196c2f90659 0x5ec0d846b7894a 0x6ce0bd81b28363) (w 0x1852324c5e50c91 0x178c30b46158bc6 0x178e2f186188c2f 0x65a0cdc1790335))))) (q (q (q (q (w 0x5e40ce419782f2 0x67e0bc819e833b 0x2afa30cc5e51565 0x17945cb4a0d8546) (w 0x17fe2ee85fe8bcb 0x17ea2fec5dd0bf9 0x5d40d045fb8bba 0x686178831482eb)) (q (w 0xd02189c2f10625 0xbcc1a2431585e6 0xd0e17983428683 0xc421a2c5df0c59) (w 0x177c317431185e2 0x18ae2ef862a8c5b 0x2fda0c4c1730311 0x42c581462f8bae))) (q (q (w 0x7360e68b5e9567 0xf6a415c5d51055 0x177c5d043db8a92 0x2c0e2ec8bec957f) (w 0xa0b9c17313dd 0x1ccc001473b8e76 0xe39c80028e67 0x71a05ec75d0179)) (q (w 0x1e540e347398f26 0x71e3cc81c68ebb 0xe3a3c9c7e1071d 0x1f9c1c747958fc6) (w 0x1f863f4838e8f33 0xf821c7c7eb071d 0x214434543e18fda 0x1e0643587808d17)))) (q (q (q (w 0xf8205ec86b0179 0x217c34543e190d6 0x1d6e425875a8d17 0x1dfa3b6c81b0ed9) (w 0x215c3e5477f8f82 0x1ce642b87388f83 0x1cca3c9c8570f25 0x21643ae473390b2)) (q (w 0x1e5642c87948ebb 0x1e323c3c8530f0d 0x214c3e2478d90a6 0x1f2e42987ce8f8b) (w 0x71a001c83d0005 0x20f43cc41c7907a 0x1d4640787508f33 0x1dd23abc80f0ead))) (q (q (w 0x203c3e34775901e 0x1f3e40787d08f8f 0x1f8239dc80f0e75 0x1ecc3d847d1901e) (w 0x1dde3d987768f63 0x5a3c8c7b30f21 0xbf400b43998732 0xbe617c801685fb)) (q (w 0x5a17dc2fb002d 0xe4c00b42ff85fe 0xe7e1cf80168727 0x5a3d9c8e5002d) (w 0x252c00b47e1928e 0x1f9e48a80168fc7 0xe8200bc88f002d 0x23341d04015802a)))))) (q (q (q (q (q (w 0x2e00583a08fd3 0x1fa2008c0110741 0x5fc2cf43a191a6 0x1fa60be8a0c8b3f) (w 0x1eca17fc17f05fd 0x233c3f047b3918e 0x1f8e46887e28fc3 0x5a3f3c8cb0fcd)) (q (w 0x17ac2db40179106 0x11c426e86930d86 0xc7c17e47eb88ea 0x11bc23a844b0fdb) (w 0x8fc57e480f8a2a 0xc741c4481b8482 0x544aa483d885a 0x212e4d6800b0022))) (q (q (w 0x13ec1778b290f6d 0x6a42e7485181da 0x215e0f786d690a7 0xf0434788598c2a) (w 0x2804237847510bf 0x854171486b8a2a 0x223e3558af90dfa 0x120c222833913b1)) (q (w 0x15143e848cd88fe 0xb4449648cf8a96 0x216642c86d291a3 0x1564469c41d0b19) (w 0x90409380bc91cb 0x49e31889f0817b 0x18c448ac1a90b99 0xc424a5c59d128f)))) (q (q (q (w 0x10fc57d49ef8f86 0x38c2304a0d8882 0x2bf6204836c95f7 0x2c7e27780e3153d) (w 0x494246c48d08c1 0x2e5e27780e316bf 0x95a5d0c52f0939 0x2abe5468a47155e)) (q (w 0x1bf23d3c7a71709 0x19c05a4b858d56 0x2a9e2998aa697db 0x2fde1fe8405071d) (w 0x1262605c5ef0cb5 0x14d42b84c0d8d1e 0x186c29786f8981f 0x198436f85749823))) (q (q (w 0x17742ef865c8dbf 0x305639e884e9827 0x1b7e40e884f0dbd 0x1d8608880030ec1) (w 0x305e3e888390bfd 0x137c60cc5330ae1 0x307626f8c0e9837 0x307e06c8105023d)) (q (w 0x291c50382dd08b5 0x30862b888131022 0x3062611c55b1095 0xf0c04b4c1989c6) (w 0x309e1a58380984b 0x277a614c3c50dad 0x14344254c2b868e 0x1aac53586d7078a))))) (q (q (q (q (w 0x30be28f8a66985b 0x16f2618c0d50e75 0x2694619c59b0c3a 0x2e1261ac331069a) (w 0x10142bb4c378e12 0x30ee16986e49873 0x22fa5f6cbed0249 0x1af44d74c3d8a82)) (q (w 0x2f524d7c5dd0bc2 0x178435d4c3f8d42 0x310e250846e9883 0x2e02622c6a50d7d) (w 0x7ec3714b81822a 0x34c0924c4783ee 0x1e4c41b85fc9893 0x20de0ed85fd8bba))) (q (q (w 0x1fba315c62b0dc1 0x125220ac4150f26 0x128424b4c4b869a 0x1c1457c4c4d888e) (w 0x31463828b84989f 0x1702620c5dd1881 0x7d45f74c53809e 0xf742de41f583f6)) (q (w 0x13462941fb87ae 0x314e1d2831087af 0x2f3262ac59b0b4d 0x3542824c5787f2) (w 0x1e644ec880b01b2 0x111c6214c59979a 0x17842ef86e09887 0x7dc0fc816298b7)))) (q (q (q (w 0x31761d985a683f3 0x172a62fc12d02bd 0x111c2394c61869a 0x15d41e986e098c7) (w 0xb2c1754c658a7a 0x2f2e5e586bc98cf 0xbe2634c3f906d5 0x310c48b4c6b807a)) (q (w 0xb241754c439232 0x36405d845a98db 0x31be0ed86c28177 0x31c622384a10991) (w 0x222448c80f71885 0x31ce3b6811e9887 0xbb2635c17918d5 0x1aa43714c75859a))) (q (q (w 0x31e631b8af898ef 0xbea517c705145d 0x20e42fd4c7b802a 0x272409145fb8fa2) (w 0x18d40d685cc98fb 0x15d4579836c98ff 0x32063d782d695e7 0x125a641c68d0e01)) (q (w 0x45424c4c859702 0xc5c1c04c87869e 0x156c02a884b0846 0x111c61584950932) (w 0x111c24e4c89869e 0x2bd657a85769917 0xc0439e8c4918c5 0x31262ba8af3103a))))))) (q (q (q (q (q (q (w 0x32361b187b905d5 0x212a647c72f0249 0x1b62648c5250a22 0x1f6c1b64c938d5e) (w 0x281c3724c958ed6 0x326656285a6992f 0x312e25084471895 0x75264dc61b0dc1)) (q (w 0x1abc2e785cb0422 0x1b6c36b86090d1a 0x327e1a68386993b 0x328620c84231095) (w 0x11bc23883bf0659 0x2b6656c8b3c9947 0x2d8a652c6350ba1 0x446354ca78d42))) (q (q (w 0x32ae005832c9953 0x32b62378471077e 0x1be4657c68d0b99 0x172a658c70b0c62) (w 0x18c405386f90d1a 0x2d52658c70b1962 0x2de41754b5589ea 0x14f429987d096f3)) (q (w 0x14f42998bcc9967 0x111c251846e996b 0x32e63858b6e996f 0x29aa65dca510ae1) (w 0xd8c08e4a6b8e06 0x32fe27a8570997b 0x15d2660c3310939 0x33160928cc39392)))) (q (q (q (w 0x331e24e86930b9d 0x2082664c4ed1255 0x169a410c4ed0bda 0xd3c63d4ccb939e) (w 0x1bb42e84c7b868e 0xbea666c34d1896 0xc6c1c44ccf81e6 0xbba668c4250637)) (q (w 0xe1a15bc5f5056e 0x20742bb4cd380ee 0x172c10881b099ab 0x1f46684cd78b9e) (w 0x1dc218838699a3 0x336e1f2838699b3 0xdfa2cfc5e70b3d 0xdfa2f3c3870062))) (q (q (w 0x3cc2384cdd865e 0x15c4524845a99bf 0x1a0c50386e29493 0x338e10a864699c3) (w 0x29aa672cb8515f2 0x1a8455c4c299852 0x339e26785e89573 0x33a61a781150935)) (q (w 0x1b82675c44f05f9 0x2d92676c5711466 0x147c5014cef8c6e 0xb4454e4cf18c0e) (w 0x1c2c34e4cf38a82 0x28ce51989ca99eb 0x31d267bc3e70c91 0x7d4176421b8436))))) (q (q (q (q (w 0xc142fb85a683eb 0x33e61e0832c98eb 0xdb41b2806b0681 0x7ee0fd85748683) (w 0x16f267dc0510629 0x7ec67ec3d3079e 0xd1641d834483f7 0xbcc17883651285)) (q (w 0x340610f82ee99ff 0x1252681c53f0ae9 0x8342e64d058ab6 0x342636e85cb1a0f) (w 0x1841f5849306b1 0x342e29d88a68927 0x15d20cdc31d0335 0x105c2ca4d0d8816))) (q (q (w 0x187435082c49a1f 0x34464f28bd4858b 0x2fd447e4d1390da 0x34561f5835c97eb) (w 0x11d268bc34d16fd 0x18043694d198a2a 0x347642486609a37 0x2f0a68fc5ed1795)) (q (w 0x117a5e1c67f0d0a 0x169c34088271542 0x2c0a5e1cbc30d82 0x15c5f04b03866e) (w 0x3486301867c97c3 0x348e40889e108fd 0x11fa692c9e70ae5 0x32643614d278d02)))) (q (q (q (w 0x348c2b84c998bda 0x34ae3408b629a53 0x18c10885c90365 0x34b63848b348367) (w 0x1eca697c9e11399 0x103c3314d3180b2 0x34d629d8d289a67 0x102429d83371521)) (q (w 0x125c1f5835a9a6f 0x34ee22784991a73 0x34f630f83350b79 0x34fe168854114c1) (w 0x35065b186811a51 0xc4a0cdc31f0335 0x1b0a189c6130f86 0x2d0620787c39682))) (q (q (w 0x16ca5d1cba31385 0x2e826a1c6050326 0x29c2e64ba18876 0x14ec2ba4d458b96) (w 0x35262ce85b29a8f 0x12626a5c59d0b61 0x12a44734d4d888e 0x12bc0cd84749a9f)) (q (w 0x3e407987b28337 0x354e0d78b669aa3 0x120a57dc30715f5 0x148c5114d55866e) (w 0x86432e4d57856a 0x2c8659085709ab3 0x1b826adc59d1a89 0x43439f4d5d8c46)))))) (q (q (q (q (q (w 0x2f341c788cd020e 0xccc1ed83e09abf 0xf6e50389e10c46 0x120c1f0ca430b79) (w 0x35861c885289487 0x358e254834d06fd 0x18745a48a7b0cb5 0x3596180846c94f7)) (q (w 0x11b26b3c44708d9 0x2c0a6b4c4ab063a 0x1c45f34b0380e2 0x27845528b3697cf) (w 0x34be6978764966f 0x19f26b5c5150db5 0x4546a64d6d885a 0x35c618384609adf))) (q (q (w 0x35ce2cd85d50b51 0x138429884431a51 0x2d6c4f386c29aeb 0xbba4f3c4f10be6) (w 0x10b42ca4c6f98de 0x35e62ce86989aef 0x11ba6bdcc730f51 0x47a6bec46d0076)) (q (w 0x35fe07184ef091a 0x95a6c0c0e1023d 0x12942c64d839526 0xc7c23a4d85885a) (w 0x10cc2c94d8781ea 0x172a6c5c71d1b13 0x18c437c4d8d8692 0x36462ac86fe9b1f)))) (q (q (q (w 0x65a6c9c0ed04ad 0xc743f54d9583da 0x365e15a86da8fd7 0x11c26ccc5af08e5) (w 0xd341c24d9b863a 0x367e29186d89b3b 0x181c66ec5e719b9 0x36866b6842d094a)) (q (w 0x183c35582b30da9 0x36963c381889b47 0x20a26d3c41f0b29 0x27dc08f4da98f56) (w 0x125c1f5849893ef 0x36b625184969b57 0x4f26d7c9f70901 0x1ffa514c2571452))) (q (q (w 0x1c0c5c24db18d16 0x36d625688549b67 0x36de23783bf08e1 0x45a6dcc35313bd) (w 0xd345454dbb889e 0x36f628984749517 0x36fe24a8061092d 0x36fa6e0c0e908b9)) (q (w 0x1a726e1c4470946 0x1c7c34e4dc58952 0x16ca6e4c4a71b8f 0xcac2da4dcb8c02) (w 0x169c4e8865a9b9b 0x373e308819693a3 0x370617882f51b81 0xcb26e8c2630b65))))) (q (q (q (q (w 0x48a6e9c6010c0e 0x338c37e4dd580e2 0x12846174dd78df2 0x10641c44c2f888e) (w 0x376e3478dbe9bb3 0x47a6eec4210b1d 0x135617882f509aa 0x16326efc31d08e9)) (q (w 0x112c2374de18aae 0x379631886729bc7 0x185a6f3c2070cf1 0x112c6cd4de983e2) (w 0x37b62ce85b49bd7 0x1b4a6f7c5511551 0xedc1dd846d0d1e 0x88c20686609be3))) (q (q (w 0x37d62268dbe9be7 0x16f441987dd19fd 0x2bc43dc4df78bb2 0x37ee424865e9bf3) (w 0x270c2ec89e319fd 0x33fe17a89430812 0xbdc179861d1bed 0x28d437342f79286)) (q (w 0x37f604780b49bef 0xaec5ee442b8856 0xc741bf4dff8d56 0xe1a700c3470832) (w 0xf941c04e038692 0x381e29d85709c0b 0x359a704c35b0929 0x113424b4d67863a)))) (q (q (q (w 0x383634985b09c17 0x383e2da8d950b61 0x1c143694e118d26 0x11b2709c6ab0c02) (w 0x1c1c5014e158a2a 0x38661ca85649c2f 0xbd4179853b08f9 0x387611e82569c37)) (q (w 0x34263cc55918f1 0xe02068c4510262 0x1074677407d80fa 0x1f82098c7110722) (w 0x25cc008800b002a 0x125c1ab8cea92e7 0x82c3244ceb8936 0x18d4114867499df))) (q (q (w 0xd7270fc6db163a 0xdfc1c483ed00b2 0xec235832e9c43 0x11ae31885d0865f) (w 0x65a711c4ad0d39 0x16c40f48e25807a 0x1b4c34685b31c4f 0x38a638b860114fa)) (q (w 0x16f42e081ff02e9 0x38b62ce88529c57 0x13b4717c6a119d9 0x34f62ec8d3c9c63) (w 0x324e0ea8b1d1925 0x38ce06e80ef0e7d 0x37be284844d1bdd 0x38d620b84210021)))))))) (q (q (q (q (q (q (q (w 0x75271bca991669 0x1b5c36981ef052e 0x30c130824c9c73 0x206e40d825684c3) (w 0x2b3a682c44d1a09 0xfcc3234acf8d42 0xf3c1a14e3b842e 0x38fe27a8b629c7b)) (q (w 0x2bd2646cc8d023d 0x5140574af58812 0xc1c2d541458166 0x390e50382dc9c83) (w 0x11fa5d4c1ad1751 0x64c3f94a5f94be 0x111c2508d9a9c8b 0x39263188b349c8f))) (q (q (w 0xcaa725c59d18c1 0x14e43704e4d8782 0x6946524e4f8d42 0x17341f68358994b) (w 0x394e18e84729ca3 0x173a72ace5110a5 0x231272bc1ab06a2 0x231646488d70506)) (q (w 0x3422464c3bb0b61 0x7c430a48d78c62 0x13ac61c4e598792 0x396e2338d4a9873) (w 0x141272ec2d105d5 0x1a045884e5f874e 0x15d2730cc65079e 0xf41954e6387ee)))) (q (q (q (w 0x399e30486da9ccb 0x39a630384270cf9 0x39ae223849f10a9 0x37a2736c12b1691) (w 0xefc1974de98792 0x36b62238dac865f 0x3922384c7091b45 0x12846b34da38e0a)) (q (w 0x20f6255883c9acf 0x2a2a472c71111c9 0xee46f84a8b8952 0x37fe3828dfe9be3) (w 0x2f2700c4a11c01 0x12ac40740bd81b6 0x30ce2ea8c32901f 0x30a269dc00d1a75))) (q (q (w 0xe740984c298d56 0xe762ee8c168263 0xada60bc4a11911 0x15241ed42b78442) (w 0x322638e8da087b7 0x3f607e80070201 0x4062b1839b0acd 0xf6a2b1c7031851)) (q (w 0x20443f43db87f6 0x1e44aa456791f2 0x2fc5ba4c2991f2 0x137c275838e96eb) (w 0x231406f8c309b43 0x32a600a8ca89863 0x1b6c724ce5902a5 0x39be0c382589cb3))))) (q (q (q (q (w 0x2be2189c8c50625 0x1c446c44e718e0e 0x1824119867c9b13 0x39ce549825c8467) (w 0x39d636984dd08b6 0x165a73bc3c10db5 0xefc7324e79885e 0x368273ec5b31cf7)) (q (w 0x2314585845d1c66 0x111408384809cff 0x36a42d54e81866e 0x10b425b4da984b2) (w 0x47a741c5910b26 0x2e1c5ab4d2f9a5e 0x3a1634186890d7e 0x3a1e20485ed0f85))) (q (q (w 0x166c744c3370b79 0x3a3635586989d17 0x3a3e21684ab0b19 0x11fa748c04502e9) (w 0xcdc2404e93820e 0xc142f785a69d2b 0x3e46674e978d0a 0x333e1b8846e81f3)) (q (w 0x262a07cc0f908e6 0x230a74cc5410a76 0x3a6674c88b50a72 0x1a6274dc63f0ba1) (w 0x13d444f4e9d8dd2 0x28c651884829d3f 0x2be2587cb0f17a9 0x1a046ae4ea18e06)))) (q (q (q (w 0x3a8e24f8e149abb 0x3a9602a80590935 0x1f2753c34d16e1 0x150c370407d863e) (w 0x153452f4ea98d4e 0x151423f4eab8216 0x1f4c1a14ead8216 0x150c2a48a808fa7)) (q (w 0x8fc4ee4eaf918a 0x10a420f800a9d63 0x3ad634984729d67 0x15c275bc10b0245) (w 0x1a7275cc575074e 0x23144204ebb8e2e 0x4a646281289083 0x184a55fc8c5157d))) (q (q (w 0x23140014613918a 0x1cce46287328007 0x1cfa506c8c51419 0x23144ec473f918a) (w 0x1cee462873a93b3 0x1e72558c8c51561 0x23145e0479d918a 0x1ce646287389783)) (q (w 0x71a3aec8c50eb9 0x231446641c7918a 0x1d864628760919b 0x3162540c8c51501) (w 0x23146af4c59918a 0x206e462881a9abf 0x2a02462c8c51c65 0x3c43d94e3387f2)))))) (q (q (q (q (q (w 0x15042438b589d7b 0x1e644054ebf85a2 0x952761ce5f1d83 0x12439f4a5394a6) (w 0x4e406d815f02c2 0x1240b040db81d6 0x374462812d02be 0x1ddc40480db1cbe)) (q (w 0x3ae41e9838f0f26 0x1e042ef85710aea 0x1263de8a4f0f6a 0x272c37382eb12a6) (w 0x150437286a9154e 0x32da06dcebf05a2 0x15c44a4894509ba 0x291c5278e1b1b82))) (q (q (w 0x1edc3de804913c2 0x34c06d82eb0f6a 0x2a9c37286a91d7e 0x150416886e71396) (w 0x36e0748b588093 0x1742096c59d1229 0x4e6638834d04e6 0x21d40b0c7bf05d5)) (q (w 0x19da024c2d10092 0x1d3a372c1ed03c2 0x5d23a7c0730c26 0x24aa3bbcbc10f1a) (w 0x1982462c92d1d42 0x137c52449158812 0x1cfc1c74aa78a62 0xfe419983649c37)))) (q (q (q (w 0x113c08984969cbf 0x3b16300867c9d7f 0xe0273bc3bf1ced 0x35f40168ec78772) (w 0x224a764c3171b6e 0x3b360748ecb81c2 0x2b465688683072d 0x3b3e0f881ef02a5)) (q (w 0x17445d7c17b175d 0x1e4c40485009da3 0x95c01381729da7 0x42c697417384aa) (w 0x7240e782be9dab 0x6ac1ab85ce9daf 0x14dc2988bcc9db3 0x13ec0768ae09db7))) (q (q (w 0x1c02570c9e5151a 0x7c404a4edd9532 0x7c61818e1a812b 0xd0a76fc05906b1) (w 0x27ca1a1cbcd0f96 0x151c55f4ee18d42 0x3822771c6e31396 0x2a02772cdc3088e)) (q (w 0xcdc1b24ee78bea 0x1f4e39f87d29dd3 0x3bae13b8331110d 0x16c2776c03b0655) (w 0xbea712c5b31c4a 0x164a060c03b0182 0x12c41ac4eef8a2e 0x111c7514ef1894e))))) (q (q (q (q (w 0x14542238d7c9d47 0x3bd60748ed49de7 0x278450382dd1385 0xb1c08182769def) (w 0x2e8e19b8ba29df3 0x3bee35184e50d75 0x2e8a77ec23d04a9 0xd6a5d1c9e1154a)) (q (w 0x60412a4eff80c6 0x3c0e3108a809e03 0x23d6492828311e9 0x3a52492c2211501) (w 0x1cec3c74f0593c2 0x344c3714f079c56 0x15ba689c61d0d42 0x3444416456f8a72))) (q (q (w 0x3a45574d118d42 0x169c58c83649e13 0x2c6665d82ee8b4f 0x32ee2f885ef1501) (w 0x2c2a647cc8f05dd 0x2d22585c6bb170e 0x20bc7444aed95da 0x2d24576886f0d0a)) (q (w 0xd6a576c3370c3a 0xc1c22e4e8980ba 0x3c3606b8e1a9e17 0x1b82787c23f04a9) (w 0x2aba313c53d0c4e 0x15da788c0e9060e 0x3176200830518ba 0x1bc03587330f41)))) (q (q (q (w 0xb2c63b47a1844a 0x3c5605d87609e27 0x2fda78bc42f0b1d 0x3c662b8857509c2) (w 0x3c6e083810d0e7d 0x2a0278ec6a50d79 0x1a845a44f1f87fa 0x3c8e11082e89e43)) (q (w 0x3c9633081db0cb5 0x15da793c33913b1 0xe9c3314f2989d6 0x3cb616382ea9e57) (w 0x3cbe16782cb1561 0x3cc630e8bb713e5 0x16fa5a9c0f516a5 0x18745a48f338cfe))) (q (q (w 0x7f410185be9e6b 0x1eac5238b729e6f 0x3be07789d896e7 0x198247ac8f51359) (w 0x2e124d6c3dd07a2 0xf6452b4f398e0e 0x140a79dc54908fa 0x140a3ccc7991016)) (q (w 0x17e435e438d871a 0x3cf678d8da08a07 0x3cfe36c869f0dc1 0x1eca7a0c65b1351) (w 0x61412e4f43832a 0x3a0e3888e829e8b 0x196a7a3c1af0b9d 0x30ea7a4c3cf07b2))))))) (q (q (q (q (q (q (w 0x18943734c3b8d52 0x3d362ce85ca9e97 0x13945e64f4f8c62 0x18042dc4f5189ee) (w 0xb241668bc09ea7 0xe361c5838c9eab 0x116c22e83ad0625 0x1b4636885b68627)) (q (w 0x301457c82971505 0x2f747a9817903d2 0x3caa541c8f50d56 0x26b425f87990766) (w 0x30de16d8c36935b 0x1bf2795c2410e7d 0x18fc7384f5785b6 0x3d6e30781969eb3))) (q (q (w 0x75216cc8f505b1 0x23d458441d591ea 0x2c7647a8b1c9613 0x2bfa155c8f50555) (w 0x23d45b24aff91ea 0x2a6647a8a9896cb 0x2c02154c8f50551 0x23d40054b0191ea)) (q (w 0x4647a80108017 0x327200ac8f50029 0x23d46564c9d91ea 0x32ae47a8caa995b) (w 0x38e263dc8f518f5 0x23d471b4e3991ea 0x387e47a8e1e9c6f 0x324a71ac8f51c69)))) (q (q (q (w 0x23d47594c9391ea 0x32a647a8ca89d67 0x3b4276ec8f51db9 0x23d45d74ed191ea) (w 0x2c00a87e691eb 0x3d760408380975f 0x16ca454c0e91151 0x16e27afc18d0c0a)) (q (w 0x543d94f618c0a 0xf5c7154f638016 0x3d9634182549c57 0x166c2d54f678d7e) (w 0x2a0e3828a829ed3 0x1bfa484c0e91211 0x42c45b4f6b8c36 0x3dbe085811e9edb))) (q (q (w 0x3dc6114822f03a9 0x2a027b9c10b1b01 0xfc42b04f75859a 0x5a7bbcb85166a) (w 0x5e00580150022 0x22027bcc1e90db5 0xeec1c14f7b8216 0x3dfe216867a9efb)) (q (w 0xc4a7c0c80508f9 0x1a5413b4f838056 0x18c411786749f0b 0x3e267aa82ea9f0f) (w 0x2eba7b1c0111ec5 0x42c4614baf8022 0x3e361878e1a9f17 0x3dfa7c7c54d114d))))) (q (q (q (q (w 0x752710c2351c42 0x153445b4f7f854e 0x7c618481f09f23 0x3e4e06c80e70e7d) (w 0x4b27cac6250dc5 0xba27cbce2d0bca 0x189432e42e9988e 0x7f60fe8174988f)) (q (w 0x2ee27ccc3a706c9 0x173a5dccc0109f6 0x17942e64e519ca2 0x3e76071889e9f37) (w 0xfa170c2e11c71 0x28ac3304f9f9bd2 0x3e8e29d88be9f43 0xb4445f4fa59326))) (q (q (w 0x3ea60858bf89f4f 0x153445f4fab917e 0x3ebe1d687989f5b 0x2a020f8c1f108b9) (w 0x6343f94fb183ae 0xa0c13d890a9f67 0x3ede038887e9f6b 0x212a7dcc6350b99)) (q (w 0x10a44254fbb8a16 0x1fd45ab4fbd883e 0x2d5e7ce89d28feb 0x7525dbc61d176d) (w 0xefc1954f9d8c1e 0x3f061ca85689f7f 0x213a7e1c53b1161 0x76432e4fc58f7e)))) (q (q (q (w 0x16cc01d8e4c9f8f 0x10439d4e4d8b6a 0xff419e8a909f93 0x17cc7734fcb8a6e) (w 0x2a5654a84589dcf 0x3ada7e6cfc505d9 0x27ec43f4fcf8e7a 0x3ed4143892893f7)) (q (w 0x325664a81229fa3 0x2bfa7e9c70d0d39 0x1f6c1b54fd58656 0x3ed47e888fe9faf) (w 0x3f6608588be9fa3 0x16e27ddc51b1f75 0x212a7edc6030632 0x14a22acc5530ab2))) (q (q (w 0xc1c54a4fdd8996 0x75447a8fb8952b 0x3f8634686af1fbf 0x61c40d82cf05d1) (w 0x1fec3d5825d1e8a 0x117455787b710da 0x26fc21e8faa85d3 0x311e10e8c469fc7)) (q (w 0x3f96086806b0241 0xd727f3c0e91fa1 0x3fa61c2838907c6 0x24aa7f5cf1b071d) (w 0xc842dc4fed8506 0x3eac4df4fef8322 0x10844254fab937a 0x3fce4fe82569fe3)))))) (q (q (q (q (q (w 0x2ac454689e1119e 0xb343b387650442 0x323408f87310592 0x1c444db88bf0216) (w 0x3a45cf84f71f56 0x3f444de8953087a 0x3fd619c8e1a9f57 0x6441908f9f1fdd)) (q (w 0x3fbe3c481889f3f 0x10f47fbcfa91155 0x1c34141892d1ff3 0x3eae7d58fed1f56) (w 0x3f444de8bbf1325 0x1f5c4824ffb9f56 0x2a2476a88c09ffb 0x278e4f183649183))) (q (q (w 0x2472544c2831ff5 0x3f445df8a891f56 0x3fee29d8ed49f57 0x2a267d58a891255) (w 0x13ec6c98ac10d85 0xb543118a809f57 0x2e0c60486e11876 0x13dc27289e510e6)) (q (w 0x273451287ff100a 0x273635080e90a9a 0x302627b84e51501 0x22fc4e6c10b1399) (w 0x1c9438a89b7137e 0x30ee7e88953127a 0x250449789cd1159 0x1c8c386871f1276)))) (q (q (q (w 0x1c8e5448fd11876 0x265c4c889cd116d 0x253449b870f0e42 0x2a247e887231326) (w 0x1c3c50e89bc8e1f 0x381c45f470f9512 0x116c52388130e47 0x26f4276843d01d2)) (q (w 0x270a497cfd10e1e 0x22b240cc4091032 0x116c52388131c0e 0x13b47e8843d01d2) (w 0x1c3e544870f127e 0xcdc4e1867f07c1 0x103c2bb43e195da 0x24bc144870e927f))) (q (q (w 0x24be213832a8e1f 0x3d524e6cda51ea9 0x88c6474a8993b2 0x252c4d24c3b80e2) (w 0x3c444f0899b1d2a 0x10f408f87670eca 0x3f444948fd901d2 0x1044052494b9fc6)) (q (w 0x21fc02580470116 0x27643a987ef1e8a 0x3d443c98c0702ce 0x14bc2a584811d06) (w 0x95c01589fd0482 0x2abc4f0875b04ba 0x137427b84e5151a 0x274c3b387650ed6))))) (q (q (q (q (w 0x1fd444f88bf023e 0x254c21e847708aa 0x3f64326899301d2 0x12e7f18fd11296) (w 0x2a0412b854b13f9 0xb341108a8d13c2 0x1cc43b387650592 0x22e085811f191a)) (q (w 0x2e7c27b84e5117e 0x26f44a9804b136e 0x2efc7e8893d01d2 0x165a025c9bd1fa2) (w 0x153469740a5884e 0x9fc49444118216 0x1d6e7ab89288ea7 0x12a3fac4230cf9))) (q (q (w 0x252e141804b8ea6 0x252c4968ff91221 0x24841988f4e9b4b 0x35da741ce950902) (w 0x3a0c5d34d778962 0x1d9c3b28f0913c2 0xd7c455810b023e 0x31ca741c0e9087a)) (q (w 0x14bc4fe4c738216 0x2a344f0858d04ae 0x274c3b3876509ba 0x12c42168f4f823e) (w 0x10f445589170216 0x3f444a58e8301d2 0x2442387c04b0e1e 0x1c3c6d24f518506)))) (q (q (q (w 0x22aa387c04b1fda 0x2e7c27b84e50116 0x3f4448980e9124e 0x3fb4387894b1222) (w 0x2efc48e408b8096 0x252c0458fd10e1f 0x22c46089949297 0xa244a58fd101d2)) (q (w 0xcf470d404b8096 0xce473f408b867e 0x196a460ce5f120a 0xc347c6494b8fb2) (w 0x1c1c7d689be932b 0x1a0c1744da58096 0x264a174c241132a 0xc3c79e49959b4a))) (q (q (w 0x369621e845d08b6 0xbba4cacfa31329 0x3b5445f4e1b8442 0x26564ca8fd101d2) (w 0x204c7378f3d0ae1 0x36943fd8a470f56 0x3fec45f4da581d2 0xff45a885749cbf)) (q (w 0x212a6d2c0e91b4a 0x34ca73fc5090a32 0x2c745374d338446 0xb445304f3d8a3a) (w 0x15142a58fae9f1b 0x1d9c523845d1daa 0x22fc085811f13a6 0x12c35c843d026e)))))))))) (q (q (q (q (q (q (w 0x3b567e880e912a6 0x27f429782e11709 0x1aac54689e11b26 0x26fc3b3876509ba) (w 0x42c2088d8116ae 0x10f476a889f117e 0x3a44ca88d90096 0x28d437042e19fa2)) (q (w 0x1a0c174862307fa 0x43421e8aa71b4a 0xba607485391a5e 0x3f440748e5f05c1) (w 0x3e0c12e42e19252 0x26565468a47155e 0x24744fec28305c1 0x2d5e02582e10e32))) (q (q (w 0xb845ab87031149 0xa0c45548a58096 0x27f64fe88aa9b03 0x12c17087171179) (w 0x36967e880e90822 0x291c1ed8dc103e1 0x10242ba88131022 0x29820f8c43d154e)) (q (w 0x1e441a18f3503fa 0x15d475c8bf707fa 0x2a945038813169a 0x7f63f88a4713c2) (w 0x8409289950ecd 0xba40fe845d0626 0x36940f8843d154e 0x3a46978107021a)))) (q (q (q (w 0x7c67e88b57114a 0x7c41798a271b81 0x7c64528fd1087a 0x1c0c0f88f8b1a5d) (w 0x229407482e10096 0x12c38d8f511fa2 0x2c7464e41f185c2 0x100c3cc41fd994a)) (q (w 0xf6e30e83e085d3 0xf8621e89f71d29 0x1e4614184111155 0x22967f3841113f9) (w 0x27de2848519175d 0x2e1431e8f591c72 0x247446289210d56 0xa0c35c892d1196))) (q (q (w 0x42c1f049fd8a5e 0x27f46c083e181d2 0x12c17081f1114a 0x3a0c493404b9fa2) (w 0x3602452c283125a 0xb847e8804b1dea 0x289e25a869c8097 0x15ac1af847708aa)) (q (w 0x12e0f882e10096 0xa0c48e8a4b122d 0x2d3658e86d6954f 0x3a45538ffb1b01) (w 0x7c41708fd10096 0x196c51585748097 0x5e46e588d483e3 0x2d5e64d8d4491ab))))) (q (q (q (q (w 0x164a64dc2891ea1 0xb6264ec3eb07c6 0xfc45c247098e12 0x2e42697c6ab0df6) (w 0x18cc2e84da59936 0x3a0e3048a989cbf 0x3b5648e84b1122d 0x65a79acffb114d)) (q (w 0x3d6c2da4f5183d2 0x176c4db4f5b8b62 0x6542da4f839336 0x17c2e74f8b8642) (w 0x34b631f8d2c9f5f 0x37b27e8c63f0b99 0x2ea27f1c3210322 0x3e6c2e74fed8416))) (q (q (w 0x26ac17088f89f37 0x3466b4ff99b4a 0xacc16c8d2c9fff 0x1d4c47c42a98552) (w 0xb664d582e08567 0xc4a696c42d1d89 0x3d8a189cdc10482 0x2c8c12e50018c0e)) (q (w 0x397e1a48e5ea007 0x3f427c3c6091f0d 0x2c527e8c1d511ea 0x144436b4b158632) (w 0x18cc1d081d4a00b 0x1ab43578d450c6a 0x401e30386090d1a 0x74a804c60903a9)))) (q (q (q (w 0x78c33a500b8456 0x18cc6c6500d8c12 0xaf431c8e369b1b 0x29b4243500f963a) (w 0x40460f0867c890f 0xde671285b306f2 0x1a7473e859d1a96 0x16c273ec59d1a96)) (q (w 0x40442d9437986f2 0x7842d950119c4a 0x3a479a41e19c4a 0x405620888a6a027) (w 0x292a809d01311b9 0x404c47650178e2e 0x404e47c88e7202e 0x1a343578c7f03a9))) (q (q (w 0x16cc73b8e64a02f 0x1c5c5ee868d0b62 0xfcc0564e778c02 0xcac01b80310016) (w 0x78c11c81810b72 0x3b5c339867d1cea 0x14742c1858714c6 0x11dc51385190a12)) (q (w 0x18047fc82e5087a 0x39dc36587170d3a 0x229a11cce2908aa 0x39d639e86cb9ede) (w 0xc1c074845d0ff6 0x23ba80cc8dd087a 0xd7c46e90190472 0x2c7211cc8f92026)))))) (w 0x2d5a809ce370c7e 0x17425abc68d0d3e 0x18fc71b501984de 0x2037)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(36,572010483352510495),(37,761166618121920597),(45,13825794191),(62,65289853509024612403519621),(69,2150190460839210870385628521054212),(74,1067465272343003277),(82,77380144799410672119685280),(83,1121523314164293729),(93,1531274456545288211),(94,124824616379946375282081811),(96,7342691439533838475398),(104,8080475631340185878675),(109,382841706615578674),(119,119989023840511190087385094),(124,544758000333999643855835906182),(126,116560313417877),(128,139653010940118),(140,14362534021),(147,1148550411634237606),(148,2150128559605231334346751075393563),(149,3137895),(150,1071983720276615337),(152,9408974517204422500559),(154,66498963579883003948712076),(156,8781690628811464974519),(160,102265387180181),(162,62870636581021727692275848),(167,34155733495849772466618390),(176,29058670654),(185,762601289780493551067883257862),(186,161631296610310),(187,4868332964281059952614886513688712),(196,1315106069726666756),(203,810742502202318980),(204,12214525975),(205,616560638343416474999018791060),(206,1026919682362613892),(207,1026919682631049348),(208,11953940565911115702276),(216,819750800968704134),(217,131404995559591),(227,1806001728584532012),(230,77380144857956366622785709),(232,1157563659545469103),(233,9335174030111373131952),(234,102266259734690),(240,8707894651362471190696),(248,34156213174255431157792848),(250,886461786031288140784655122479),(252,10551960975468025602070),(253,108211847831768195333365839),(254,5192923329041010049393837890355357),(258,92368641007625),(262,1121523314164293758),(269,1441187618040832017),(281,9445872508950126370961),(284,9335137967774550909013),(290,4686035998007800537158),(294,837769598330101906),(297,27807249431208058754859020),(303,102770058244436240212721684),(304,102266796662933),(330,1270082716897075218),(335,9445854479158320095366),(338,124258908332187),(340,9408979015304142626978),(341,851279847053607069),(345,2031809),(347,563012082002829357),(352,9298023808193998979227),(353,1135012671898681500),(354,314474553079800153585719427120),(364,136350783955029),(366,1720444882952806462),(368,1116985623434682453),(372,168798831488399070400004514319924462108700),(379,7379269648765816537155),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(392,11953868503918762827780),(393,56494218272293882079840806851290644484),(394,12027664488512367419398),(397,7969930301278451204229),(405,954875284611965060),(406,1026932878649892996),(407,125359158239381),(416,6653437518339196800118881595760708),(417,2150187984958800258232302042628102),(418,14462814868921438027822),(428,963883583378350214),(429,1035941177416278150),(430,1035945575865442438),(433,3449113),(435,12101951365465422479368),(442,1031448573777313925),(444,5192893616968836165804704277102760),(454,12839492374438441771036),(455,15053020595190753755202),(457,923326993851793540),(459,562996686222671901),(460,932334193106534532),(462,307042076661112988414421516332),(463,986377388634980484),(464,119860593524899),(471,14020088513049064480837),(478,3579060210201847570461),(491,13208337187768711176199),(493,314470925970277392874654548041),(495,7933005284632488460420),(496,3800421139085892427807),(520,572004987136368660),(522,2271892346101135253292025345753104),(533,72845344589573134576918664),(553,981902380739747986),(565,1148550411634393254),(579,1445725305683034163),(582,1265562078530797588),(583,229251731570708),(585,122608969900183),(612,8523368657784919367830),(618,46733740654612),(641,1711436586065633325),(684,1148554259522642124),(689,1148557009912176828),(691,136352931848208),(695,12987079838376689066064),(719,15436906723),(723,267426484283635819374929559620),(726,92367500353631),(739,125909249663140),(753,1135037413527748780),(754,1144046262788087982),(755,972891882211819653),(756,1144052860663316666),(765,2271899778577775274351287710793772),(766,307042983687519092713074475052),(767,13429788191944442740780),(777,1751936540138848260),(778,1080994217999302828),(779,1135039063399170220),(780,1144045712428294318),(787,14093884496543895789647),(789,7748786679091591283086777245089838),(790,13503584176538181550126),(791,13208332683068834390054),(802,1144046262788341966),(803,1080995317645164718),(804,1144046262788145326),(805,1144045712428351662),(807,16711581748),(808,1013431976379195542),(837,1878068121400131634),(859,1013428127551529110),(867,153935184723973),(869,153942902890516),(872,76473007717346079250292900),(879,1069618581506773910340428619824),(882,1085498366040055973),(900,9408979014204631015586),(903,1008906380478423093),(913,1585403414786572375),(919,2629913),(920,35737349308436),(921,1769950938648330244),(922,2040001),(923,127006479278144),(924,1751958533056086060),(925,1823994134176776196),(926,3547417),(927,1842008532686258180),(928,7748447747163028619411),(929,138555176706172),(930,1540340486182281303),(931,154487894016080),(932,1144031964371361887),(933,11843318661460032880688),(934,1126024165952250003),(935,21763099804354644795244548),(936,3318025),(937,16644579497),(939,3318029),(941,9445881521099868192961),(942,1769972931565568044),(943,3252503),(944,25994340227052891329839108),(945,3318039),(948,6715051743677017358406),(950,3514649),(951,1585329197751713809),(954,3318043),(955,3910970977696532979718),(956,3416349),(958,292768064196722724),(959,3547421),(960,3383583),(961,3547423),(963,3252517),(966,3252519),(968,9187239726869209849876),(969,14352044320389790793794),(970,14499618272979467206722),(971,16913473660),(972,2515281263158786803703400460992540),(973,436896997308620808),(974,1842030525603495980),(976,2271810634803806764752605657825289),(978,154484940881940),(979,563000536660877332),(981,3547445),(984,3350847),(985,92368775725188),(991,3547457),(992,3187015),(993,563009333559525456),(994,3252549),(995,3318085),(997,3252551),(999,3318087),(1000,14942340130748496445506),(1001,252563344724350999821138575364),(1004,3023177),(1005,3481929),(1006,3514697),(1008,954843394345042004),(1009,963850593599782998),(1010,292768063860949012),(1011,100065357119620),(1012,100067639189659),(1013,940903648830014763518668210301),(1014,64383085325809946853523590),(1017,1139536614974136484),(1018,9445818463005617758384),(1020,972888033585070161),(1022,14020088513050473963612),(1024,3449175),(1026,3514711),(1031,76472860084835697019748486),(1036,279805582297442758076450619465),(1037,6247244621162274576897000062631940),(1040,1032479775865302696979031826500),(1041,3449189),(1042,3481957),(1045,4686036006804967432230),(1047,3449191),(1048,3481959),(1051,307042983687519092713074475057),(1054,8892362091552025682056),(1056,63473212966840620113051787592276123692),(1060,3481969),(1061,136354073264332),(1064,4612068860133399461917),(1065,1040455772025577641),(1066,9335065929974743187604),(1067,9445872513899875238061),(1068,77380587633869427754893516),(1070,16711606324),(1071,633901773527709959895014596805),(1076,1441214010481057857),(1077,633901773527669425848832401556),(1086,29140413759508),(1091,1540314091997552710),(1095,77380661434346623454363830),(1106,616545221329082052549928362037),(1108,98961750999061),(1120,2084439384639613044599095503946857232960101047869771366453),(1122,9187550527476676411516),(1124,1031448573509214404),(1126,983027757818548728225922727940),(1127,122407650373614628820762655),(1128,1144014365272825887),(1129,77380144799411771899838671),(1130,1139536614974054512),(1131,1148554810352263394),(1138,9408924968811891458255),(1146,1040433780048076967),(1152,1927609366165757972),(1154,99136086627470547662479430),(1155,22078996488),(1156,1080962874132307989),(1158,14093884496542821785631),(1159,15503581351),(1162,111225344864159682557190192),(1170,18777495598732707710884520403124232238),(1175,72846082621492610465308804),(1183,1585329197751697425),(1187,9408924972110828724393),(1189,12138466567739165966416),(1194,136349240836228),(1209,981901280825409620),(1217,1860079011591020614),(1226,69288037731723697356598497701156503558),(1230,100064081485887),(1238,500916249433730844350698202408922258997276),(1239,25503432811),(1240,2695449),(1242,819740900598718549),(1249,12618036868861838114889),(1250,12618036870511105556559),(1251,1148555905367113890),(1252,2892057),(1253,1720444885033271358),(1254,262473513872351464558487134212),(1255,3416421),(1256,279807698323500494243930701892),(1257,414377900465373204),(1258,1265563178176659478),(1259,423386198426435592),(1260,1787965337157812228),(1261,1540284404713701407),(1262,169330495365170),(1263,9408812373322977894598),(1264,3383639),(1265,12654934852911363571780),(1266,3416445),(1267,563012082338472009),(1268,37783433354953239219109968),(1269,4612235516962065334364),(1270,4612235513113774637133),(1271,14315051745353585434628),(1272,130857387319462),(1273,14093884496544566927422),(1274,1153061708313116883),(1275,1139534415615606966),(1276,1265563178176757782),(1277,74958713901786436414808086),(1278,633901773859445052364112527455),(1279,13134568226422339821604),(1280,77380587570808037050065044),(1281,1153061709319864540),(1282,1531292598621872157),(1283,3383679),(1284,3137917),(1285,4686035995259021303839),(1286,262468981064678267941168398340),(1287,7969952822025367224453),(1288,7969952822025367494789),(1289,3121521),(1290,309521886228302930912586989648),(1291,169328347856925),(1292,169330361147421),(1293,1148557009912430812),(1294,1157562001754161216),(1295,13208364209916567396422),(1296,2892061),(1297,1148557007965921468),(1298,3468402264857574031380),(1299,9445854485206171025608),(1300,3394439627832545198100),(1301,3023201),(1302,2271904730338006202848682145497134),(1303,1148557009375428796),(1304,1589822351347335190),(1305,1589840495839526974),(1306,210562987049040),(1307,140204713124056),(1308,3449141),(1309,1873550777609060432),(1310,226505905651792),(1311,235851754487888),(1312,436900846270685232),(1313,272378244514564324466885181462),(1314,9445881521099398504638),(1315,3416405),(1316,3579091739247865643028),(1317,140754200305865),(1318,1589840494832894014),(1319,3514721),(1320,2892097),(1321,176475173437476),(1322,1724931989905834064),(1323,1720444885033402462),(1324,3449173),(1325,27808430166961556428062732),(1326,25692699239112873404039188),(1327,115465033918161135642271766),(1328,14093884491596093440062),(1329,98966516178965),(1330,2892085),(1331,8117540287063797637321),(1332,1720444885033402430),(1333,1148557009912430780),(1334,3137857),(1335,1148557008301686972),(1336,4686035992508765700127),(1337,572025877857714205),(1338,8117540287063462060180),(1339,7748667831708851914846762539794462),(1340,34155733486841473700233236),(1341,314473646385435442613838397520),(1342,9445872508951536042172),(1343,3514653),(1344,262470492037476332793191841836),(1345,9408979020804116955332),(1346,9408924976506190790818),(1347,9335025395928627650708),(1348,2150098845719631791801134055735300),(1349,9187518998432538239112),(1350,3416373),(1351,9445872508949925167261),(1352,3579091736498750930966),(1353,2793781),(1354,267426484283635825972804730953),(1355,7969952819276588228755),(1356,1148522920622260386),(1357,18791702550),(1358,4685968442362645954608),(1359,3579082728199984545812),(1360,3514709),(1361,1153060607593250925),(1362,3383655),(1363,1153058405146689608),(1364,9335052421375286984858),(1365,77380587521269540660576461),(1366,175934075297857),(1367,1878047778421514260),(1368,1819512527466643500),(1369,12618144960200697258015),(1370,9445818464105330745541),(1371,9224371956933029240979),(1372,38388006967746290789105712),(1373,10478313637148706897932),(1374,109957001838615),(1375,314470321470415540720478142508),(1376,3121461),(1377,4612235510911798231069),(1378,3121509),(1379,169882936098908),(1380,4612235508163019046932),(1381,16711745608),(1382,11275001879),(1383,1711437685778554909),(1384,562997787881807901),(1385,7969952819276588228756),(1386,1153054011731583152),(1387,27649384510),(1388,572025878327337022),(1389,100062068465751),(1390,208923115102330),(1391,1031448573777617060),(1392,1878069769794920477),(1393,1017933926403367090),(1394,169330361147412),(1395,172882053839387668386208036979474164097087),(1396,8523404687681584226503),(1397,38387896170176713347817494),(1398,314473646385417427664969064521),(1399,1441221704109391903),(1400,3449161),(1401,31435650401713008532815880),(1402,34155991763780352061521928),(1403,31435650401713008532832264),(1404,1153061709319880926),(1405,12544240884268099248157),(1406,99136086640987943144554504),(1407,9298240002969432588484),(1408,1139514621721690274),(1409,38387564200843729929895953),(1410,1121515617717125204),(1411,563017030140919888),(1412,76171182104325592368906373),(1413,309521886043794948981476966473),(1414,11990861078954968186946),(1415,940942028867029695485772079140),(1416,12618144956902162448454),(1417,16711598261),(1418,1139536614974398665),(1419,1139536614974398628),(1420,436900847075991600),(1421,13208364209916567248966),(1422,1139514621251829917),(1423,436895898468384797),(1424,4686022487209388245054),(1425,2531609),(1426,1126024165750956215),(1427,1017933926738911415),(1428,1878069770264682516),(1429,3121495),(1430,279804977391748032151549034516),(1431,226505905651804),(1432,188572754493532),(1433,3579091739247999860806),(1434,1153061709319880894),(1435,124825649627337670324174870),(1436,1139534965237235890),(1437,99136086640974748803276808),(1438,208915733127260),(1439,27917819966),(1440,4612194984565418983441),(1441,23689961534),(1442,436900847075991614),(1443,100067437764742),(1444,14093884496544566927454),(1445,16711688374),(1446,77380587633858429014261917),(1447,16711598144),(1448,194067359481876),(1449,8449599696438547423365),(1450,4612235510912603635741),(1451,115461677160245397711233118),(1452,292768064196722708),(1453,1585329197751697481),(1454,209463475421276),(1455,414377899525832712),(1456,100067638419477),(1457,563017030140936284),(1458,77380550699847784177729740),(1459,127008962560166),(1460,1153054011731607725),(1461,153936526999557),(1462,196271215165548),(1463,140754200223957),(1464,1013430327178879174),(1465,15976758422209103831069),(1466,972895730300788883),(1467,66497856748212035271245852),(1468,563017030878896190),(1469,563017030878896176),(1470,16711688360),(1471,972895730301067411),(1472,1117010917370028164),(1473,1711436586065731629),(1474,1153061709319749822),(1475,3121493),(1476,27917451272),(1477,14021056788618216644628),(1478,1017933926738911410),(1479,138546787311639),(1480,16711483456),(1481,75868175800576053846638739),(1482,42540407589477549259031706479166587036),(1483,436895897662758920),(1484,16711590056),(1485,16711483444),(1486,66497856833789775383339156),(1487,68725651447861),(1488,968382781602914387),(1489,124825428261900238379884582),(1490,18791718932),(1491,1026930678417760325),(1492,1071983720276615343),(1493,127008760520775),(1494,1080956276055875657),(1495,119860593524918),(1496,13171484235866900856880),(1497,136902621012040),(1498,136901479956544),(1499,108203546882508916916019270),(1500,37783433354946641343717405),(1501,810740300292784213),(1502,99136086640987943144570948),(1503,68725986992181),(1504,1783483730447679532),(1505,7707625167042290613445145177653268),(1506,1711436585126035539),(1507,127007016149064),(1508,77380144799408473029337248),(1509,114861087508179586827198532),(1510,14610298737421724516418),(1511,13023869734385554604100),(1512,31435650392705809278091332),(1513,77379554476576516559077533),(1514,1711436586065731685),(1515,1071983720075149383),(1516,534852968530387162199607001220),(1517,864796144030826669),(1518,9445872513900143747260),(1519,18791604244),(1520,127008760733831),(1521,1031448570488758405),(1522,1153061708313157822),(1523,12101573076290862874641),(1524,9408852906269715513494),(1525,1711436586065502237),(1526,84632482011280210482266132),(1527,13208364209916567396390),(1528,8523368653936024158343),(1529,1017928977191755954),(1530,628924319453474872402668412957),(1531,123314603042287727034376258),(1532,38388006850641155605127190),(1533,8855301943827497287845),(1534,572025877991956509),(1535,1085493419445952713),(1536,12544348966810663952413),(1537,14093884498192089227295),(1538,77380661380303427791585442),(1539,2150183033198643116711202311913476),(1540,2535563671855448907461402672087084),(1541,111225344864159682825683021),(1542,1130522268155822230),(1543,1585320401323122719),(1544,1153061709117513823),(1545,1657386792460812336),(1546,3023129),(1547,77078171670978891817230471),(1548,1585336894333083677),(1549,1585336894333083733),(1550,1585320401255964703),(1551,153937332396051),(1552,38386973864503724162400276),(1553,9408956492909435797708),(1554,887303695062114436),(1555,65289669037080275546341511),(1556,1117003218305491076),(1557,9408812373322977894601),(1558,77380661434360918514974908),(1559,1139528917520589001),(1560,1823994134915096582),(1561,13208440776058035019846),(1562,7261716721353962852079567725461605),(1563,1148557008100139191),(1564,1585329197751640141),(1565,508946894429519889),(1566,136347965464671),(1567,1711437685778686053),(1568,208915598762076),(1569,66498852998510943337512988),(1570,208915598639163),(1571,111225861386506744799698991),(1572,4462662491399397460933783316930568),(1573,1040453574143418569),(1574,999917329072070806),(1575,1148557009375576286),(1576,1148557009375445182),(1577,11953868506667541897220),(1578,13134568226422474448964),(1579,980480551227314684194674253890),(1580,20605184100368234123130393486312914948),(1581,210015244607582),(1582,881519697280694527872081698889),(1583,47525620721578902731620967330032566290),(1584,1071983720075550921),(1585,990910129817288852),(1586,14094897809210108289103),(1587,175930383802427),(1588,99135754568059523376398344),(1589,108312969494662),(1590,175926223003679),(1591,14020966716625669070893),(1592,1040449725718405270),(1593,235851082883092),(1594,107599010100150317097787465),(1595,1720444884026376251),(1596,9445881522748665897167),(1597,65894390187793823386845316),(1598,23689609224),(1599,1085494518957400239),(1600,14757962747159198941214),(1601,1148548762098712766),(1602,74961592143371466979074180),(1603,7969961829224622252167),(1604,5132046385739881891808669817422000),(1605,999917329072046230),(1606,35738288832532),(1607,35737349292040),(1608,1139547059999326365),(1609,76473265944715673285705885),(1610,3837283095438514372616),(1611,1860056473280430142),(1612,37783101295547713229389892),(1613,16711491648),(1614,9445746396615621009568),(1615,8523368657784785150088),(1616,1117025213370474697),(1617,68916741670855888258367620),(1618,1085494517078286505),(1619,572025878663118940),(1620,981897982156251301),(1621,8412697195593711812805),(1622,564566552341255224669725327508),(1623,138004683088038),(1624,9408961006405741690977),(1625,122408425186410819356295234),(1626,119688342092277903713206338),(1627,1121517267924459668),(1628,1148554810352132309),(1629,2292182188181463838263381710028846),(1630,231448674205704),(1631,1585335794821480477),(1632,999917328870326343),(1633,154487894032464),(1634,436900846270316552),(1635,8523395679381877997718),(1636,1135007168165814357),(1637,15385071003414905503812),(1638,77682892790167242064601254),(1639,66498779337646440900501652),(1640,972890232943943813),(1641,7969930299079226695815),(1642,237501021913168),(1643,8523413684433464918150),(1644,8892303531561723240583),(1645,8228220748206916026504),(1646,68916741666351189388239046),(1647,7969952822025031950483),(1648,1860056472474861619),(1649,1080995317645164735),(1650,77380661434356521609445582),(1651,1144052860663341242),(1652,8191327264457543311495),(1653,69823657410009289765077124),(1654,4686022494356415168604),(1655,1144046262788145329),(1656,9445881522748665798861),(1657,4685968444011913281567),(1658,140204444623064),(1659,1144046262788169902),(1660,1067478469435760772),(1661,12027664488512367419431),(1662,13208337187768711651407),(1663,60450460408816211336028227),(1664,175926222888977),(1665,1585320400517718047),(1666,1148538315999994054),(1667,9187550532427432124542),(1668,1148554810150936802),(1669,92365487071319),(1670,1585320401457192977),(1671,77379554490087314904653984),(1672,1616862093603905637),(1673,4686036006804967432254),(1674,1035950524204638342),(1675,8523368657784315240595),(1676,9335065929974743072916),(1677,9445872513900143747292),(1678,15680241429891131244592),(1679,114861087508182335606267972),(1680,9445818459157528420528),(1681,1589822351347433494),(1682,1715924790651093072),(1683,1540298698834763798),(1684,3579091739247999860758),(1685,563003286044246099),(1686,77380587593330983593124016),(1687,1153061709319626942),(1688,896308694622478468),(1689,111225344855152483302383633),(1690,3579082729299630088214),(1691,34155954870289455863029782),(1692,569517707998579934010404946054),(1693,8486475169636828758163),(1694,13208377720165357969481),(1695,115457101755155197662339103),(1696,4612122919274464075798),(1697,1085493419445756077),(1698,1121527164602957921),(1699,1585320400987488287),(1700,129757876101284),(1701,129757876101316),(1702,972895731307823254),(1703,1121515618656649288),(1704,959366237707739270),(1705,1040457421293019271),(1706,12618036868861838041110),(1707,1148557007496159389),(1708,13577600837514064396392),(1709,1121527164602982497),(1710,14093884491595489370191),(1711,56826646987983072070380302455825514500),(1712,8265136760400524206236),(1713,9187518998432739565764),(1714,990910679573217349),(1715,1031445275377049801),(1716,8449622216635707965641),(1717,9445872506202488479932),(1718,9445818463006959935664),(1719,7969961830873688367239),(1720,12544240884268099248148),(1721,13134590746619634556964),(1722,563003285842878486),(1723,77380440019376194692128928),(1724,1126026915805282482),(1725,20736819220),(1726,990910679573217413),(1727,436895897662758934),(1728,16711491614),(1729,187470289715220),(1730,77380144799411771899830473),(1731,8117540287063193264261),(1732,77077913344508114605703313),(1733,76473450434700800018350225),(1734,1085494518957596873),(1735,9445881521099398504670),(1736,9445881514501254799550),(1737,1387155418031472669),(1738,1067452079008948356),(1739,9445872506202152771741),(1740,71637304411861567680061588),(1741,8449581680390569533588),(1742,8523368657784315347080),(1743,9335178530960543547549),(1744,123314344747336099095494722),(1745,1148557009375518910),(1746,2039872),(1747,77379554490087314904318097),(1748,257522057164172478927826354196),(1749,972895731106570390),(1750,1121518367436087446),(1751,391858252255772692),(1752,1544801748974714930),(1753,1148557009912316094),(1754,9335174021313602404500),(1755,972894631594926228),(1756,9408879927867479834831),(1757,968389930576437382),(1758,8302007727800557535380),(1759,999917878962176135),(1760,186922681524277),(1761,1121518367436087431),(1762,140754200223945),(1763,136905372737752),(1764,136905372737751),(1765,1139543212245663908),(1766,69219342056134121580953732),(1767,71637304344289428509073540),(1768,1062975421308969141),(1769,9335137999112780685444),(1770,153936527015953),(1771,77380661420845722727334094),(1772,8892303534860459868296),(1773,1130525566757953671),(1774,68010268698602297154412704),(1775,8449599696438547783828),(1776,77380661308244735987212496),(1777,990910679572709523),(1778,9445881516151260635344),(1779,77380144857966262831538351),(1780,138554573168781),(1781,8449581680389965119635),(1782,127008962543780),(1783,1139534415481462938),(1784,9445872495206566863053),(1785,111225344864159680946511889),(1786,999919528296767623),(1787,4685968444013859700798),(1788,2695489),(1789,15680241429891399680048),(1790,62871706577752443885592712),(1791,9408979020804116619421),(1792,8892362086054467592393),(1793,8523368653936427344008),(1794,67405584369311056089612424),(1795,1585320401323089951),(1796,569519521424225367597751271558),(1797,999919528296767638),(1798,129757741736132),(1799,8449626707038980866180),(1800,8449559153044570308740),(1801,1148557009375502556),(1802,9335065929974743187652),(1803,1148557009039925468),(1804,1144037465621381325),(1805,175929444278317),(1806,169336803598356),(1807,5192923329041194566386265514852509),(1808,348489191385925354324619846342153684394153),(1809,140754200305877),(1810,8707894651362471149736),(1811,71335072983966311997833381),(1812,76473745654667421699965096),(1813,108209708009455645025157143),(1814,1040457421293019305),(1815,4686036005155297280092),(1816,4686036005155297280085),(1817,17614238560735380151456110419145769004),(1818,1013429776953188487),(1819,77380661434355418943291554),(1820,77380587633858430155210914),(1821,131957436235919),(1822,12027736547755672788998),(1823,563017030140936221),(1824,107598235323386772274618404),(1825,1860056471401291838),(1826,1139536614974202029),(1827,1031442526463664276),(1828,594282856124500891624589729940),(1829,1071983720276877513),(1830,8449626715836416032917),(1831,14093884498193632993367),(1832,8523413693230765883526),(1833,8449599694789079015572),(1834,571996610354761197641585180806),(1835,1040455772226789511),(1836,5192923328738667914020240177209492),(1837,8707903660213745164501),(1838,175930383802399),(1839,1085494517682479270),(1840,945892588104301574292467490895),(1841,193528073035870),(1842,954875284611965093),(1843,9445872508950931800237),(1844,9445872508951267483824),(1845,1139534415213011092),(1846,13245334269153927553118),(1847,11363649242107861958661),(1848,1148557009174143198),(1849,187470289600532),(1850,238055542415380),(1851,76473745654667421163258044),(1852,77379554481080115246923921),(1853,995412079304810661),(1854,42540346781867051281195152295970898088),(1855,1139547060267884750),(1856,1540287703248609299),(1857,77078356138431722064109730),(1858,4612100396325772959764),(1859,4612194980717128286281),(1860,1035941177416278159),(1861,108202919607636520111628361),(1862,1148557008368713906),(1863,77380144799411771899814089),(1864,161631296610313),(1865,1540282755446358035),(1866,12618036865013211799574),(1867,107598567378292547061915721),(1868,139652338819167),(1869,1148544911861473446),(1870,9482775003198496850098),(1871,1116978477884252253),(1872,1148557009912447198),(1873,1139534415213011140),(1874,999917878961578119),(1875,8523409192380991725769),(1876,1720444884026613847),(1877,14094852773213029195807),(1878,1540281106178916383),(1879,2576128491667288936085707345477676),(1880,169330495414325),(1881,1013429776952729733),(1882,1022438075987951764),(1883,153937466613768),(1884,193520556818509),(1885,139104932995288),(1886,7859069666459330330756),(1887,999917878961954963),(1888,12876304794493026664514),(1889,20605184100368234344513846969725632540),(1890,9445872508951535943856),(1891,66801121450496542247518344),(1892,65289853518034010883276933),(1893,954848888547090453),(1894,116558701961237),(1895,8744747577974843482260),(1896,8781690619463803961513),(1897,2150173130585465956269840052797468),(1898,1121515616441466952),(1899,864795044384989340),(1900,1040455773166313607),(1901,119687567288493311217205314),(1902,77078245444448234050519202),(1903,963883583378350217),(1904,14093884498193834369086),(1905,519972560685230346670207241320874834755615),(1906,616563660990074482535658275016),(1907,2535581007852476998544656895000622),(1908,99135754595085519656919108),(1909,846811137941312940441556729943),(1910,954875284611965077),(1911,77379554490085665703985309),(1912,9187491977934352736390),(1913,9335065929974877429893),(1914,423386199433322527),(1915,124826276812127629019258942),(1916,824256599484260375),(1917,1711436585126027349),(1918,169336803598372),(1919,1035941177416278183),(1920,169335864074290),(1921,18777597050402363529304283675741339692),(1922,15237474523479968129046),(1923,7261360160768925103073702306693124),(1924,229253879201845),(1925,12544240880419607224340),(1926,2150158270771006118239077111218180),(1927,169328750534692),(1928,1878056575655551029),(1929,1720444884026400827),(1930,6896247072203837819573774380482564),(1931,68010268698602296885641361),(1932,1010265462141191375150966882370),(1933,1842020080779714564),(1934,208915598770235),(1935,18777495616067495222851165422361100332),(1936,14093884498193834369118),(1937,1441214007528112173),(1938,13577312605488242360365),(1939,119989097659022580941733892),(1940,1585320400853270605),(1941,15089733919010300411908),(1942,21476401217),(1943,14905541226988472623148),(1944,945894393560867997995703517246),(1945,13208422760010325221414),(1946,756658069551357972),(1947,13208337187768711503919),(1948,1148557008301703358),(1949,115465033918169381509677135),(1950,9408979012004332454045),(1951,945862663279975253389777682526),(1952,111230030337156604477898832),(1953,8449424029661579591814),(1954,1387164214124453908),(1955,1040455772025577607),(1956,13577312604388730724423),(1957,14093884491595489198127),(1958,130857387729094),(1959,42539859942131093882787773411338928148),(1960,851279296895164548),(1961,1139543212245418148),(1962,14610298723676822274079),(1963,9445881521098123124919),(1964,9408979015306290380975),(1965,76473007717332334281031812),(1966,65289669010057028514947217),(1967,1085493419445690537),(1968,1085493417432424612),(1969,119860593524904),(1970,169333045501988),(1971,14020912673430140526628),(1972,13134550211474074664996),(1973,1153061707239112815),(1974,123151745474583),(1975,153937466613780),(1976,1085469776657326242),(1977,1261055727976570909),(1978,17614096554156082120668585983861948447),(1979,77380661434347724711051454),(1980,9445872506202152607909),(1981,85767745667095),(1982,8744680039376146169992),(1983,619027450555899340452879679642),(1984,1932095923027591238),(1985,1117024664284897353),(1986,1022421581300023446),(1987,77380661434357071431966889),(1988,14611262516537202147359),(1989,1031448572972146821),(1990,115457101755155197461012511),(1991,92367500337239),(1992,1008876141962584151),(1993,1842018981268070406),(1994,14093884496544566591535),(1995,76775645023141753464930473),(1996,99135754550044025355288644),(1997,9372026980363782176934),(1998,9335119980315284979874),(1999,623994323798522638502382862469),(2000,13023910283276955811888),(2001,136345952182359),(2002,136354475008087),(2003,136347965202495),(2004,4686035992509906690079),(2005,4612172453919945277469),(2006,136347965448279),(2007,1040455772025315463),(2008,428359293447726618612752400430),(2009,1139536614974136489),(2010,12282306612),(2011,136349106118665),(2012,1085494518957334694),(2013,1117016417478754461),(2014,1117016417277452433),(2015,995412079304810628),(2016,1144036915261587661),(2017,900773258164101192),(2018,3023169),(2019,111225344864161882049978405),(2020,1824032070549258244),(2021,4169428084752130891798),(2022,202864257908784),(2023,238050106138632),(2024,77077544414110445611589794),(2025,140204444491992),(2026,623994323798635252136325742724),(2027,15680200880999730036744),(2028,16643710999),(2029,1085493418036633764),(2030,8265145769249046364316),(2031,72846304045459243500118178),(2032,76473819441644812828483746),(2033,1040457421494231173),(2034,1261055729318658055),(2035,11342094357),(2036,69521204585161854402232454),(2037,262470492369526738817313333252),(2038,1040457420286337199),(2039,1819509227992162308),(2040,9150598490336890831049),(2041,103374521194786396806758420),(2042,17614096576439607659686152916426702852),(2043,6715186868708268720193),(2044,5839167552),(2045,436896998315253780),(2046,125732454658992389506015302),(2047,8523413684433464918163),(2048,9335137999113988718760),(2049,154484940767252),(2050,9445872513898667016349),(2051,76473819477679111768170593),(2052,9335137999111840972962),(2053,76473745654672368696942737),(2054,9445872508952139767981),(2055,633902378470253106081599602845),(2056,633898146602641133520477913256),(2057,5192928284427944510138990426603677),(2058,756674562225774612),(2059,76473819441644813566705826),(2060,1071983718196306103),(2061,633902378470208066786254225570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2599041,get4 s2599041 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2599041 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cd2809c2bd2025 0x2ec46b9501d8c8e 0x407e80a88fc9763 0x239c79a8a4b11d9) (w 0x82411d4f3581d2 0x407a11dc0b5015a 0x3cd679a870301d2 0x197a7cec6af1f39)) (q (w 0x1494369501f8bd6 0x356c49050218c1a 0x2372811c61b0c3a 0x115c4f14f359e6a) (w 0x10f440c83371386 0x351c45349e38812 0x176c18388c0a04b 0x204c5238409087a))) (q (q (w 0x4012460c81515e2 0x18f431f8f63163a 0x23044778d5b2042 0x238c46388f3204a) (w 0x10241de88850d56 0x187c11f8a809183 0x196c12b81f30442 0x21242f58b1d0cc6)) (q (w 0x200c36986d70f56 0x137427584df100e 0x20644e185d913c6 0x23cc21e88c111e2) (w 0x221435588e3118e 0x342c7fc8409077a 0x21621dec8f711fa 0x3e7436d48198776)))) (q (q (q (w 0x4072460cb1d0dae 0x137471c49e39a5e 0x401614b82be9f3b 0x274c6d98f591f39) (w 0x229c77a810b0a5e 0x23b435588c7087a 0x23c41f088a69eb3 0xef647e83bd1eb2)) (q (w 0xef21f0c8190da5 0xcac7ad43bd81d2 0x183c7bc87f29033 0x3a480a83bc9eb3) (w 0x3de602488a6877b 0x1c6438188fd11da 0x3cd446e8ff9077a 0x18fc5d442398472))) (q (q (w 0x3c0e30f8f02877b 0x1494212808f0795 0x2d6279ac60d0632 0x8e447c4487890e) (w 0x33c26b84529f3b 0x91c59282a709af 0x309601b8c249ff3 0x3a9a04ac3c90129)) (q (w 0x127c7794ea7894a 0x31e63838c789de7 0x39a274bc5db1d2d 0x5fc46a4e698e3a) (w 0x35de38f8d7691ab 0x2832696c71d1a59 0x110c7564a0d85ea 0x3b962518ee49d5b))))) (q (q (q (q (w 0x3e7a3e9c2f30fa5 0x1c148074f9f80fe 0x3a1627d8e84a01f 0xd0a603c2f1180d) (w 0x1774773434385e6 0x32ee2ee8cba9dcf 0x3c0a045c2f30115 0x34b46444f038bbe)) (q (w 0x2bb62ec8aec9913 0x2ec21edc5d907b5 0x316c4204bb18baa 0x26b660989ac9083) (w 0x1042609c5d71d15 0x42c69a441181c6 0x8e613e82389a5b 0x237a745c7191495))) (q (q (w 0x107c7b142398472 0x24747fd88aaa02b 0x15ac5534ffb8506 0x8e47fd8719154f) (w 0x1b6c35790089ff7 0xe0a804cb1d0dae 0x176c452501d8696 0x27dc70948a58096)) (q (w 0x27f477a49f798f2 0x27dc49385d91b02 0x12d42b588a5123e 0x248c381804b0d3a) (w 0x11dc22a88ff125a 0x8e47fd828306be 0x27de0388124914b 0xa1c11c87911149)))) (q (q (q (w 0x3f4c47e47918472 0x27f62a68f8c914b 0xb663c882d91f39 0x22fa63cc69104ed) (w 0x1e4447c4f9d9ede 0x108420b800a9ff7 0x40a613d8928a04f 0xb667fd879105b2)) (q (w 0x1b9a243c48705d5 0x38c44247919756 0x8e611c88f89757 0x3fee09180670705) (w 0x40ae2ce863d1a11 0x2baa816c29705c5 0x3f9c16c4aeb8216 0x185464942398472))) (q (q (w 0x3f9e10e879c85b3 0x403436a502f8442 0x368c3188a990c12 0xcaa806c6ab0e0a) (w 0x35221b7c36f076e 0x11f2713c59d1c4e 0x1e46168854d0f22 0x1c146d18f871531)) (q (w 0x3dc40e68fd09f0f 0x3e1c0bf8946a063 0x9dc16386e6928f 0x173c2e886950c36) (w 0x2c4423f83310206 0x1b9e29c89e1140e 0x2354300851d1c3d 0x173246ac71d0c9a)))))) (q (q (q (q (q (w 0x5ec0bf88db0c62 0x5400582fe91b7 0x12bc34e4f878022 0x40d638b88f8a067) (w 0x27e2582cb050d39 0x23e281bcf6f0216 0x40d4582c239160a 0x289e5138976a073)) (q (w 0x9dc19889e1110d 0x1a542e882c70f46 0x18d40d6848704ae 0x221e291900918fe) (w 0x40ee3d58a191109 0xb743708c6515cd 0x207443a8eb918b6 0x2c441b0857495cf))) (q (q (w 0x1e8c3d489e1149e 0x1cec2438f2f1e8a 0x1bc47188f311de 0x47c0928107021a) (w 0x7644204c658a72 0x95c12e82ef0d06 0x281c3de8b110666 0x1d943b68a8d13c2)) (q (w 0x19342dd8c650ece 0x2372632c8dd0a72 0x2b9a443c539110e 0x2372573c2f50d02) (w 0x110c4438ae72076 0x239c5138c650d12 0x14e42b585bb08ee 0x193411c900d11fa)))) (q (q (q (w 0x388c47c4887a06a 0x289e11c88e911da 0x1c5c632c71d1325 0x231c81c8887144e) (w 0x47a443c2e50516 0x35ec12c49f993f2 0x27e2513c241020e 0x229a4fcc445020e)) (q (w 0x275408f4d7b85a2 0x40e6086804713ab 0x3d1412e81871035 0x8847548a80a077) (w 0x15d417783fd0ca6 0x281c52787b71d72 0x40ec3d187a9151a 0x40e424382cb059e))) (q (q (w 0x1d2447e88f311c6 0x11f281cc8f708ee 0x1f3c3e88e3d0982 0x1304086847e9c7b) (w 0x121a71ec7d11c7a 0xff471e903d9e5e 0x3d142b88eb90aea 0x1cf454689e1103a)) (q (w 0x40e409287670eca 0x23bc47e874911ee 0x11dc38188e311e6 0x237447c835f0b76) (w 0xbaa582c887160a 0x39d440e4e3d9e5e 0x239c47b8409204a 0x388a443c887160a))))) (q (q (q (q (w 0x40964768b058e32 0x221c81cc8f911d2 0x18041bc48878472 0x40fe2ce8ebb0e2e) (w 0x7b436680390335 0x2b7c81985b11eb6 0x396c25a419b863a 0x396e75d86011c52)) (q (w 0x38a472d8e231cf9 0x2c9272dc7170c02 0x1a0c12b4e7d8892 0x20443d58a070dc2) (w 0x23f43a48575103a 0x147c7b14f5b88ee 0x39f47b150418a1a 0x1b4c7ac860d03aa))) (q (q (w 0xef481587032082 0x23dc2048f5b0d56 0x35144738e5b0c36 0x23a446f90390336) (w 0x8e423b88f9118e 0x66e46e88870b3a 0x221e48c82811265 0x2a1a72dcfa10ae9)) (q (w 0x2d6a73ec0f10896 0xa0449b4f5b89ba 0x221c7118fa1923a 0x47a443c6b9143a) (w 0x410e2ba8a1d9392 0x2e42822c53b0216 0x148c6cb419b8336 0x411e3ab8ab09b2f)))) (q (q (q (w 0x11d2511c2a91445 0xca41ba90498072 0x66e0cd88f8a097 0x215e35588571405) (w 0x15d2826c73f17ed 0xf643e94e619cc2 0x39e62558e788fa7 0x16da827c59d15bd)) (q (w 0x22fa828c60d0646 0xa0c7d150538506 0x414e0859052a0ab 0x874640c1c71901) (w 0x143428f884aa0af 0x1a2481b88bea0b3 0x4154141905b84ae 0x417610381d4a0ab))) (q (q (w 0x3e7282ad0550335 0x41543d4876d0506 0xa0c4c950558336 0x242a82ac19b20aa) (w 0x41560cd90550506 0x38e4286851f175d 0x1ae44628b850c7a 0x231649686ab1196)) (q (w 0x368a803d0070dad 0x102426e89271c72 0x1aac29785750ae2 0x2316465892d118a) (w 0x15d4221840915cd 0x2b9e40e853908fe 0x23140d287451d35 0x278440e8ae7125a))))))) (q (q (q (q (q (q (w 0x66408f87650e7a 0x24642dd9033122e 0x40ea3a2c9110472 0x27847f948c5843a) (w 0x47c3b38765151a 0x14e47f9c19915cf 0x24743a28703125a 0x66c82a892911fe)) (q (w 0x1d9c546905a8e8b 0x6a472a48ff823e 0x415672e89be9cab 0x14bc47f4947928e) (w 0x26fc16386ab0dfa 0x1db43de8e5d191a 0x24f482988bf1ede 0x121a47fc2831216))) (q (q (w 0x3f5c3b5505385a2 0x3f5e4fb8071081a 0x3dbc81b8e430ec9 0x26fc45f82d10a9a) (w 0xa0c49e88ff0e0e 0x24a4582891891ff 0x66c11c874511fe 0x23fe14489288e8b)) (q (w 0x66e0cd874504fe 0x148c286851f002d 0x47c77c82ea802f 0x390e1108f2e8e8b) (w 0x70a3a2ce1d0e89 0x3be60f68e1d83ce 0x416e2ce819106e9 0x186c2e889f11dd5)))) (q (q (q (w 0x1a0416e86e1058e 0x281c4f085390dce 0xbfc17d885285bb 0x3cf442b901a8dcf) (w 0xbba775c5150e0e 0x2f32721c2eb1c86 0x11fc46684431d2e 0x3a5e39d8e42919b)) (q (w 0x349e486854d1a4d 0x416c6b4844b0dcd 0x9da79ece2d06a2 0xe2282fca99048e) (w 0x3c44aa5061885e 0x9740ec82eea0c7 0x419e7b988bea0cb 0xcb2834c5231699))) (q (q (w 0xedc1f184391d66 0x69480488888873 0x39a2759c17b0352 0xd64655800f1ee2) (w 0x17342e784730c66 0x1a3434786af0d5a 0xf9c2e9506b8a2a 0xedc21c88f51956)) (q (w 0x11cc72c8593057a 0xabc346868f0d5a 0x14542c98e5907c2 0x32ae00883588873) (w 0x41b64448ed71f2d 0x173c2e683ed1955 0x1ab423988f50646 0x32ae2ce868f0d5e))))) (q (q (q (q (w 0x28026efc4ab1bbd 0x148c543847510be 0x214c1b8847290bf 0x3f02500c68d0d1e) (w 0x48a7e0c8590722 0x174a7dbc7651f6e 0x349c30d83310e6e 0x27845038eab0906)) (q (w 0x1a3421c81671f6e 0x10e6085886b0956 0x11cc0b3843b13f5 0x21641f083c10b26) (w 0x42c28a84390da6 0xfc41f585d287c3 0x3f0434686ad0ad2 0x396415e82af11ea))) (q (q (w 0xf844b244398afe 0x12ac44f88bf0872 0x34c23b85a110d6 0xf8628a80e10dba) (w 0x41b479e8cab0dad 0x16747ac88891106 0x35a465544398a2a 0x366239bc5150d1e)) (q (w 0x2f8400881c30892 0x3e5c72a83ed0416 0x24a42ce8e2d025a 0x408415788f51bbe) (w 0x10e439b86d70da6 0xf844cd859d1eb2 0x38436e80d308ee 0x21521f0c5150336)))) (q (q (q (w 0x10e6347906b0956 0x120c30d83311da1 0x42c4f08a071d56 0x1ed472e893c8e6f) (w 0xaf415788bf0e6e 0x11dc28a84390dae 0xf84759889f11aa 0x66c07080d30a2a)) (q (w 0x22121f0cfad1326 0x59c6c5443981c2 0x4400a82f88e6f 0x220e19483230742) (w 0x25da1f0c3e1051d 0xf861f088d58472 0x22fa4fdc1a905b9 0x1f4422186a715d6))) (q (q (w 0x3ae42ba8e4307fa 0x26dc4fd87b51022 0x24a44d58953127a 0x251c45f4aeb8a72) (w 0xa344fd87b5127a 0xf8614783e115d6 0x35c072810d1d2d 0xdac1828ff4928f)) (q (w 0x1a4c429436d86da 0x12ac4078a8706a2 0x27844e788cc95d7 0x275a466c7b50f6e) (w 0x349a655c06b0672 0x390c3da89e1140e 0x22fc0858cab0e76 0x26dc57589651f5a)))))) (q (q (q (q (q (w 0x254c46c889f127a 0x38406989291356 0x1cac0cd80d701ca 0x235447c83e10dba) (w 0x1b6246ac3e118ca 0x1734575cb1d0cca 0x319634786931f72 0xdc46528aeb0ba1)) (q (w 0x11cc54384b91402 0x236444f852318ca 0x24a42b584770352 0x15ac39580e101a6) (w 0x23e411c89770dba 0xf860cd83e111aa 0xf8246ac27f11f1 0x32aa1f0c90b0566))) (q (q (w 0x27ec44b4a01821a 0x349c45b4aeb9112 0x27845828239110e 0xce474b4887940e) (w 0x12bc5e38339919a 0xf6423785d1123e 0x10ec198861b2046 0x297c4898911124e)) (q (w 0x27ec62d847f0906 0x278414488870a72 0x42c6c04887940e 0x35c07280d3110e) (w 0x2336141891c910f 0x1fb423a49fb960a 0x1042578a871cfa 0x390c204873b122e)))) (q (q (q (w 0x222448889270aea 0xa0c48988cb1246 0x1ed440889fb0a72 0x39407080d3110e) (w 0xf84144819b01ae 0x2bac29c8b2e8fdb 0x221e26e8523112e 0xf8c1968005053d)) (q (w 0x181c30081d31d6a 0x18d414fc2291f72 0x22248048e1f03fa 0xa0c2578eb31196) (w 0x221c3f68ebb0e2e 0x66c07080d3160a 0xa0c48c47ed87c2 0x1fb61f082390fda))) (q (q (w 0x221e3f6902507c1 0x23dc473833911dd 0x394179853911c2 0x297c1ec8c5b01ae) (w 0x278429c8483140e 0x12bc54388848673 0x10ec30d8d5b0672 0x384069847f14be)) (q (w 0x2b3450389e10a72 0x11241d082fa8673 0xd4418f83170896 0xe1c1c4846f0692) (w 0xfdc47389fb895e 0x15d40338bad09ba 0x1d9406981230ae2 0x2bae19c85391022))))) (q (q (q (q (w 0x251e4b08943128d 0x173c5f0817b05f9 0xc41b986930896 0x12bc4fd846f08ea) (w 0x24c4204894693f7 0xfdc4fd88bd0812 0x42c2b8857509ba 0xce43da881115d6)) (q (w 0xf840cd853901a6 0x221219cc8870fda 0x2d5c0bd81ad20d2 0x14e40708a0705ba) (w 0x7cc439862a85bb 0x4024402883b0d4e 0x2214241873318b2 0xfe447188f3118e))) (q (q (w 0x38435c83611956 0x193429c80d701ca 0x3ae409188e709ba 0x14e42dd85710aea) (w 0xb743b28811159a 0x3aec38b84af0516 0x66c1f088870672 0xa0449342dd8fda)) (q (w 0xf845be82dc8673 0x1fb411c88e90fda 0x7f40d2829e85bb 0x18d475d84af1c3e) (w 0x7f638b85232012 0x148c15a90071b2d 0x193c1f0429f8e2e 0x3bac4df42b585ba)))) (q (q (q (w 0x8847aa42dd91b2 0x227c16e899286c3 0x24a40cd80e1056a 0x21aa16ec23912ee) (w 0xf8628a84ab1bbe 0x148c2558ddf10bd 0x215c80d90688c57 0x26fa31ac6ab0a46)) (q (w 0x403c54747ed856a 0x217e070889e9077 0x42c29d8d231a8d 0x10ec4db8409117e) (w 0x11dc1af84b9150e 0xb7442f80d30ad6 0x3be430a42dd8336 0xc5c74d8b1d1b3e))) (q (q (w 0x11cc5438e5306e2 0x2a1c1bd85230d56 0x9da1bdc52308e6 0xd4417d86ef0232) (w 0x1a4c22588530b9a 0x18d40d4837b0d2e 0x34c23b88f911b2 0x66c42f82dd12ca)) (q (w 0x8e44bb89290fda 0x1c1431a892885bb 0xad446c89bf113e 0x25dc16e819b01c2) (w 0xa0c47e42dd8472 0x1fb615a82dd06f7 0x7f614f81fd0515 0xa7e4a0828911f9)))))))) (q (q (q (q (q (q (q (w 0x1fb615a87ed1259 0xa0c21c88c70c69 0x330c09144398e06 0xe441ca856090a7) (w 0x21ae0078e5090bf 0x18fc145906911ea 0x355c819859d1ab6 0x148c36b82af10ae)) (q (w 0x7f2443c6ab0e06 0x217c443885911b6 0x1b5c157888f123a 0x10e444485231aae) (w 0x2c143f686ab0e06 0x38415a80d308ee 0x23a20cdc2dd0336 0x8e416e82b58506))) (q (q (w 0x8e40cd89190336 0x66c327890b0337 0xdc01880ac85bb 0x1fb6221847e8873) (w 0x315a42cc3fd0fa1 0x217e75c85751832 0x42443c22310f1 0x366a46dc3b707ce)) (q (w 0x251e300831d1c1a 0x27ee286844908d9 0x2a1a575c0230311 0x2a3450c4b2f8876) (w 0x3847b990370ece 0x2cbe0698b2e96af 0x2b9a5d6c6011c4d 0xa647464c1981c2)))) (q (q (q (w 0x384c42b859f057e 0x259262bc50d0892 0x1a6262cc87f00e2 0x5fc1d08c658892) (w 0x315c7bb417d82fa 0x410471c4c579b46 0xa2c8078ed718ae 0x33c40be856b08ee)) (q (w 0x40b462b4ca58d56 0x1c67c4cab9dae 0x330e130824d08e6 0x3b7c0a481470155) (w 0x1a642cf8ed103fa 0x84c21b84491986 0x223c59a867b0ac2 0x384c50186390452))) (q (q (w 0x148c80482bd055e 0x329414190331956 0x33c40be856b08ee 0x2a643f341498d56) (w 0x3ddc00a800b0022 0x29ac36b86090a1a 0x15ac23b817d0292 0x19e20a4ccf10d56)) (q (w 0x19ea0bec60903c6 0x403a0fec2e3040e 0xafc0fe8283118e 0xf94697829702fa) (w 0x5260a486371d42 0x18e436b906918ad 0x1aac7bb8b350a1a 0x7f60e48bda82fb))))) (q (q (q (q (w 0x4417e80fb08e5 0x220c1d080150016 0x1a2458842078c1a 0xafe8018124857b) (w 0xdaa171c4670b61 0x1ab468d4437920e 0x352c31984671106 0x158675d86011ab6)) (q (w 0x1632304c5531b1d 0x3ea483c4ab082e 0x1a346e84b11817e 0x180468d8a7d1c52) (w 0x315e1d082fc97b7 0x23dc47385d911e1 0x32ae31c900a994b 0x1004661c4f30aed))) (q (q (w 0x2bb434083da9a47 0x2bb62028cc287b7 0x367a661cec10a09 0x3982693c5231c92) (w 0xd0a6adca0713c2 0x13e23e847f009e 0xd0e212841b1ec5 0xcdc3428e2b0905)) (q (w 0x138c5fb4d819386 0x3aa26c5c5750ae2 0x189c5e64d978c3a 0x360434084430f1a) (w 0x316c55289e11386 0x304c4d04c5b940e 0x177c7a04d818bbe 0x7fc1a245df8bba)))) (q (q (q (w 0x3604609862f0f2a 0xd9401081a083ff 0x106c701434586d6 0x39406b873e8c5f) (w 0xe0e18e83828f2b 0x16c2609ca4f1cc5 0x10d46c0c3bb076e 0x368e00582fc9b33)) (q (w 0xdfa3a2c0e10e89 0x27e26e8c38900b2 0x108c0054e0d81ae 0xa41b44e1f8832) (w 0x43419f84829c53 0x39662228e929c93 0x398619b8e811e0d 0x2cda731c1671e2d))) (q (q (w 0xf6a749c10d067e 0x6fc1c44e979f22 0x1ccc6188b6a9d67 0x40ea3c7c78b0f1e) (w 0x18c1ac4ed1821a 0x395a775c5cb0b9a 0x2dac39d4e578d26 0xf0436c4b6b9862)) (q (w 0x3be65b58ab09863 0x24ea783c2650385 0x14e449c893107b6 0x23dc1ed88fc9e2f) (w 0x11dc47688f10e92 0x2e465c888f89e7b 0x5240be8e8314d5 0x2a94730414988ee)))))) (q (q (q (q (q (w 0x1ac037881113c2 0xcdc57b857502fb 0x23dc2048d0b1cc3 0x237c2cd85d70292) (w 0x23e447788e3118e 0x23b45c888f105ca 0x89439c879e8293 0xbbc0c282cb059e)) (q (w 0x1b4c2f585a905d6 0x19f431d9000844b 0x8cc0ea822b03a6 0x89435786ad118e) (w 0x204440f857109ba 0x102c62d88790f6a 0x175c73083f70802 0x238c3a488fd0b36))) (q (q (w 0x23e447888f311de 0x23b479e864d08ee 0x3cf20a4cb910292 0x52481a88f90e06) (w 0x40e20a4c8dd11ce 0x5260a482390ad6 0x5260a48b9911f1 0x23e40a48b9905b9)) (q (w 0x74e7bc88fc8293 0x8962ed83071041 0x8ae2ab84a50929 0x177a119c34d0b9d) (w 0x17422efc9a90812 0x23ca3a4ccc70dee 0x2086491879f8506 0x40ca5ccc4a71fa5)))) (q (q (q (w 0x4e662581390dda 0x1af23cfc79f1355 0xb445bc4c5b9412 0x2b96572845a998f) (w 0x47a2b0c7170ac1 0x1e7c4914d0b81d2 0x3a0e59586bc8f3f 0xe44211864b0dc9)) (q (w 0x2fdc2b9464b8392 0x14fc2b94f3d8f3a 0xed61da80889e83 0x6c27acc4f51d0d) (w 0x3dce2e685cb00c6 0x30060768d831801 0x4ca6c1c70719c9 0x1b5c063829b0286))) (q (q (w 0x50e7e2865e8267 0x382a7bbc2730b99 0x14242c886ad0266 0x1efc72e41339bde) (w 0x4cc34e89869bdf 0xa6c0a041338472 0x1ab4224885509b6 0x1a744bb41418a12)) (q (w 0x164435686d70282 0x2652099c1330a12 0x2220a0c6890482 0x18c13b429ba08e) (w 0x3e462a98f56932b 0x125246ac28111a9 0x3ec42a4f97868e 0x3ede223849f1de6))))) (q (q (q (q (w 0x38927e0c30718a9 0x23aa7e2c5b303d6 0x12947cb4ff58472 0x179c17e4f978aaa) (w 0xd1c7cb8ce91d7e 0x40062aa84a5082e 0x343a801c20511cd 0x23a2687c4a50aaa)) (q (w 0x1a4c24a4ff59fea 0xf8c008835aa00f 0x369e2aa8da6a017 0x237a80dc5510265) (w 0xc742dc48ff91fe 0x3ba62ec8ee8a047 0x41640d58e1d0c2d 0x136a70ec3591dbe))) (q (q (w 0xa641518c2d0dda 0x70c0f386171fa2 0xc8c46c85af1c3a 0x49c02c8357063a) (w 0x220c22486b10d32 0x49e2ce81ab0b9a 0x6347e882471251 0x1a6446c81270b66)) (q (w 0x220c224859d0d62 0x33ac23384da824f 0xd6406480cd0ab6 0x1ac434c812712aa) (w 0x167446c88830892 0x172a066c31d20b6 0xbe2093c63d06a6 0x47a151c1150226)))) (q (q (q (w 0x3ce2616c123003a 0x1aac3954e1d8aae 0x36da36dc6db0db2 0x845064edf8d2e) (w 0x494230845b0086 0x11c2e04f39823e 0xbec17e84948b83 0x246c11c8918a05b)) (q (w 0x302e2028c0aa06b 0x1ed281bc53907b5 0xcdc0a74c97992e 0x2cdc6088482829f) (w 0x131c0ff4b3793c2 0x27845528c751d2a 0x1d9c3b283d1139e 0x16ec4eb8123086e))) (q (q (w 0x7fe19b85d70b36 0x6043418add0b71 0x3a52263c25d04ae 0x1d9454689e11432) (w 0x2b76070811f0ece 0x30460bd817f0b9d 0x21aa63ac6011a91 0x3e62435c17f02f6)) (q (w 0x195c1a24f99875a 0xecc76950398bda 0x41ae2ab8e70a08f 0x169423a84dd0d85) (w 0xcd41b245a58602 0x146c6ee436599fa 0x37606e80ee9bbb 0x2b3a077c44108b5))))))) (q (q (q (q (q (q (w 0xd6c24e506d9582 0x5fc0bc85c6a0df 0x171e7e6891482ff 0x2448ac2830fcd) (w 0x3cba7e6c013001e 0x244aa50719966 0x28ea839c00f0026 0x28ee20484ed044a)) (q (w 0x33ee2df8cfb0b79 0x2a344e789ff1cdd 0x3f3483949ff830e 0x3c00480130f66) (w 0x19462ab8650801f 0x2d9c2e68fd30bc9 0x154428385909f9b 0x115e22b86c2a0e7))) (q (q (w 0x1eca83ac22305dd 0x32741ac427b84f6 0x41de3818b6e993b 0xe643d989151095) (w 0x2456007839f0726 0x3d7283cc26d0d31 0x39c39d4f5d885e 0x84432440d981b2)) (q (w 0x11c283dc5cf0b96 0x1f2c67d507d8946 0x127c236507f979a 0x420e083874ea103) (w 0x3d965c181851ec9 0x2e72842c4af08d9 0x2e7676785b703d2 0x89620482251ff9)))) (q (q (q (w 0x11e634284791cc1 0x36fa730c5551b7d 0x40c42e54ffd8aa2 0x18c434686b10d66) (w 0x1202818c7111b1e 0x1ac463250878d02 0x413c170897698cb 0x3342da42e19356)) (q (w 0x26fc39880e912ee 0xd540e1821914e2 0x26f472a81a900b2 0x167448582dd051a) (w 0x40a44c3893d0216 0x33647c898705c2 0x2bfa170c7070265 0x19fc54a48c99192))) (q (q (w 0xefc6184a958d02 0x2a5435d4c318d1a 0x395606b87328d77 0x7d62cd8f3703e9) (w 0x38d400a800b1229 0xd2466e4f378842 0x2a344f28f66a053 0x422627885769ecf)) (q (w 0xc740ce508b8802 0x4122846c46d1afa 0xc747085049807a 0x41240ce908d211f) (w 0x2d41f480aa833b 0xfa67b388128157 0x180c2d8504996b6 0x423e8478d9aa11b))))) (q (q (q (q (w 0x424629b83f91521 0x9545eac68317a9 0x20a441287ab10c6 0x1b0a849c5ed1ae6) (w 0x41f284ac5ed10ce 0xe483e5097888e 0x24b283ec447007a 0x23f44df90998506)) (q (w 0x427651f8826a137 0x126a84fd09911f9 0xfac4414e059c0a 0x111c67584990996) (w 0x172c1f88494a143 0xfb41f8849aa147 0x1ac0268122a14b 0x3ebe7d78cd6809b))) (q (q (w 0x429e290850f0015 0x972052c5130149 0x112c66f50a981c2 0x534160815299bf) (w 0x6861d281a08583 0x382a174c3fb05d1 0x1c7c2c650ab8aa2 0x143c23750ad883a)) (q (w 0x112c079846ea15f 0x1a0c3448bb8a163 0x20745b988129773 0x42ce2548eba96e7) (w 0x3d3285ac1d904b9 0xbea683c59d1a0e 0x1fd285bc0390186 0xe6c29547f58c16)))) (q (q (q (w 0x14e465350b98722 0x31ec1a3800a994f 0xe441f3902898f7 0x2a7285dc5cb20f6) (w 0x36f285ecdf70cb2 0xb4456c4dbd8646 0x2a5654a8b0aa17f 0xe22585cd111865)) (q (w 0x42747e050c18772 0x41fa84ec5d50812 0x40ca83fcc3903f6 0x1d1c4fb50c38e2e) (w 0x15046fb47478816 0x431e00280faa18b 0x2c0a651cb111945 0xb4455c4b038446))) (q (q (w 0xcee19d8368a193 0x3152512c5391449 0x43362f690cb8baa 0xa925f2cbe51a89) (w 0x18c64e50cf89ae 0x292c2ce8f4d0b9a 0x34862118d209e9b 0x30c24b84d30d31)) (q (w 0x32434c50d1817e 0x11c426790a10193 0x167422390d108de 0x434e3018d4aa143) (w 0x28742bb50d59106 0x34146fa835a943b 0x13602681749beb 0x435e037806b13b1)))))) (q (q (q (q (q (w 0x277a86cc19115bd 0x193c48550db93ea 0xf9c1f190da9217 0xb44519857287c7) (w 0x111c24a4a338a82 0x271454050dd8946 0x24fc5289074a1bf 0x438e3498afea1c3)) (q (w 0x1b5a872cd9b063a 0x15d2873c6d90cca 0xcc42de50e98a82 0x16f621d8685092a) (w 0xd342ce82110b9d 0x1dda322c6450c92 0x155c6c150eb80a2 0x41fe60d907e9b07))) (q (q (w 0x313a70cc3911c31 0x1262627c6370aba 0xd2c1c150ed86ae 0x3c423950ef80f2) (w 0x2a02878c31d0896 0x1a9454050f38a6a 0x34442ea8a1ea1eb 0x386670c832ca1ef)) (q (w 0x370c6d680bf05f5 0x348634dada1ba 0x11b406084da9b87 0x431e3588dd68183) (w 0x2ada87cc32918c5 0xf5454050fb8d62 0x33c63828cf087ab 0x1bf471c821515f1)))) (q (q (q (w 0x36b465b4af98d56 0x38e622384a31afa 0x340a87ec1670b1d 0x1c1457c50ff87f2) (w 0x2a165428edca203 0x2f32109c213013d 0x1a8471f5103a1ae 0x273c4f28bcaa20b)) (q (w 0x176c32d8845220f 0x85432451098bda 0xc7c1518c70a217 0x443e2ce8fb2a21b) (w 0x444601b83c30655 0x4ae7c6812b1865 0x104c18a87c10fdd 0xb1402883cf0446))) (q (q (w 0x34442df90f714f6 0x1a842cd861d0baa 0xdcc6f640518bda 0x16740dc81bf0b9e) (w 0x3cbc1d987d0858b 0x1b8c35e86bf0a92 0x281c4338ea914ae 0xc5635087a30f56)) (q (w 0x3dc2209c0e51ca9 0x16fe33d86f90d66 0x41723e0c5391ab5 0x2fa20f1c29703c6) (w 0x1fbe2ab84951b76 0x225253dd0030241 0x841884d5b81c2 0x11f43428e2a8623))))) (q (q (q (q (w 0x36ee55289e10906 0x2a2608281091511 0x38ae082810913b1 0x1ce616682c90e71) (w 0x39560b385171cf1 0x117434486851b51 0x39e61a88f469b53 0x1732571c45115c5)) (q (w 0x3fe41378a992216 0x1d0613987409ee3 0x6b45d4821504ed 0xd645ff8f70a007) (w 0x9dc1f68297002a 0x34121859d0b9e 0x112c34781cb0026 0xa5e22880cb089e))) (q (q (w 0x363630b8d8d0029 0x16d42d983c10656 0x16747fc82ad04c6 0x112c34781cb000e) (w 0x1732131c451089e 0x1674131826f052e 0x545ff835884c7 0x9dc1f685e50226)) (q (w 0x1ad400685cf0b9a 0x98c34c89c70542 0x73c009859d0486 0xf046c642978396) (w 0x99472685b50b66 0x1ad414b874101e6 0x98c34c82a50d5e 0x3ce121859d0396)))) (q (q (q (w 0x98e0d4827d11f1 0x1bd42d986052215 0x9dc34c81d504ca 0x90c05f80c52006) (w 0x173c1f680f30026 0xa5e2ce82630b9a 0x64c2d981ef04cd 0x2c5435680148d5f)) (q (w 0x26fc12289868e83 0x36364de89771326 0x2bfc1b783710b1a 0x339c1ca84d301f2) (w 0x1a643a087270bd2 0x9f408980cb06b2 0xef47dc900304f2 0xfb414b86af03aa))) (q (q (w 0x98c2e785cd0662 0x1c006801301e6 0x2fca065c2430b3a 0xe6c13381d508a6) (w 0x16cc1ac8e4d0c0a 0x3ce00281951f16 0x405c8738fbf0b61 0x400c3248b010c02)) (q (w 0x173c2e6806106aa 0x39141218e79035e 0x8e43f140f98b3a 0x3e606580f90fc2) (w 0x39348018b0104cd 0x3e40ca8f8b0232 0x3e600782430b3a 0x23844538bf51109))))))))) (q (q (q (q (q (q (q (q (w 0x98e07c8d8c8233 0x22cc45b8e311185 0x261c5c7847b0216 0x25ea14bc26301f2) (w 0x38c449b436f8232 0x11ee5fc854d1266 0xdbc23d81191165 0xa7434c843b137a)) (q (w 0x99c4c381d50556 0x6547c58e4d0d5e 0x6b40d782970f66 0xcc42e78e2d1822) (w 0x32c121859d04c6 0x75208cc27901f2 0x1abc1338617055a 0x16d42d98e4d064e))) (q (q (w 0xbec0ca8f8b01e6 0x172c5d4817b035e 0x32c121859d0b9a 0x135c5808f7e81e7) (w 0x3a34355863f1532 0x90c2ce8e4501f2 0x39e419540f981e6 0x2bfc2d9819518d6)) (q (w 0x1a6422983950c2e 0x32c121859d138e 0x5ee079863101f2 0xec7268e7905f1) (w 0x16740c986af0b6a 0x1632131c0cb0486 0xcac2d886650cce 0x114c26884cd072a)))) (q (q (q (w 0x12dc08c82a10d32 0x1842f2827d04ee 0x167473c81af0b9e 0x3cc30d80cb0486) (w 0xa5e37387b284f3 0x5ec0ea80cb04f2 0x13342c6427984c6 0x199c34c800b09a2)) (q (w 0x185c14e86330cca 0xc9c1338119096e 0x16d42d98e4d04fa 0x5ec13c81951f16) (w 0x186c121859d03aa 0x3e613180f901e6 0x18417d8f8b06b1 0x6b432090030b9e))) (q (q (w 0x32c121859d01f2 0x9f446c40f381e6 0x423400840f381e6 0xa8434c84491106) (w 0x17241ac806104ee 0x31fc6a181d50486 0x18cc079800f0b3a 0x16d41ba82f881f3)) (q (w 0x65471687b28233 0x3e42e781af0232 0x3cc007859d0196 0xbec0ca811881f3) (w 0x16742e685cb035e 0x5ee079800f0196 0x46608c81951229 0x64c35784650b69))))) (q (q (q (q (w 0x179437a8a990d32 0x173c030900304ee 0x90c2ce8119035e 0x5ec079800f0196) (w 0x39e47c5829681e7 0x3c0bd80f301f2 0x462079c0cb0b3a 0x9ea07cc59d0196)) (q (w 0x3e606580f90012 0x185a08cc3571e8d 0x16cc00582ad0c66 0xec635832704ce) (w 0x16d20bdc59d05f2 0x7545c6817b1e86 0x172c60881ad04c6 0x32c12185cf1c5a))) (q (q (w 0x1674079811901f2 0x3ee4364861682f7 0x11340ea8699035a 0xc9c133800b171a) (w 0x6542da85b31c9a 0x32c121826305f6 0xd342ce811901f2 0x32e079817b06a6)) (q (w 0x240bc817f1b99 0x3e40bd834d0196 0x262ce80f30232 0x22fa065c44d1671) (w 0x300c47e40cd819a 0x17a41cd864881e7 0x22c4601896881f3 0x1b620bdc96712b6)))) (q (q (q (w 0x884640417f8a3e 0x31940084193843a 0xd8417541958c7a 0x1b62121d0d705de) (w 0x1b42131c6d50b0a 0x2be436a83bf1ea2 0x183435586f70dde 0x41447a8817e84cf)) (q (w 0x99c2e9835708a6 0x3a3413b8a99221e 0x1aac0d780090b3a 0x5fc25942678c1a) (w 0x18346a4417f84c6 0x1aac2b1817e84c7 0x3d440f48fd082ff 0xd5c1a8826302fe))) (q (q (w 0x2d9c30680090b3a 0x440d78267048e 0x5fc03085ce82ff 0x9da0bfc1af0b3a) (w 0x2452131c6990dea 0x3b474242679aa6 0x220c2d84279872e 0x75425b861104f7)) (q (w 0x1bec12382810c7e 0xb6c38a8c7904ee 0x417c0ea42978b3a 0xa866f683bd031a) (w 0x2425b8883051e 0xd5c1a88061052e 0x221214bc1af0022 0x237447488fb072e)))))) (q (q (q (q (q (w 0x15fc2bc8fc5026a 0x9a40ea86fd0c22 0x98c11e8691048e 0x342422980ff077a) (w 0xa5c256870d0506 0x440d780090b3a 0x1841ab800f02fe 0x352a0bfc91504ce)) (q (w 0x220c134cded1b2a 0x5fc25c84b50506 0x99c1a883570012 0x8e44c3417f922a) (w 0x24134426792ee 0x23740748a5c84d3 0x25f214bc8e9087a 0x25ac4818989177e))) (q (q (w 0x16cc11e8181052e 0x34247e987031d3a 0x114c2ce828f0d3a 0xa5e1e083010012) (w 0x9a2155c2dd11d5 0xd5c0bf8011052e 0x3a44744269922a 0x9a414088f8852f)) (q (w 0x11b42908dc284d3 0x352a156c6971dbe 0xab413b8a990c22 0x3c00482691106) (w 0x1840bf8011035e 0x220c1504269922a 0x16cc0c68fd086df 0xa8413183c1048e)))) (q (q (q (w 0xdbc229812d0b3a 0x3c1ab806104d2 0x4b648a8011035e 0x11c4236850f1b85) (w 0x373c6f642698892 0xa862ce888304f6 0xdbe1e483c31a95 0xdd62f281cf0bd1)) (q (w 0xe5e28385131ec5 0x119618b84230711 0x1b0c0fb83a91501 0x31bc62282ef05d6) (w 0x11ee07081248753 0x12ce1c883950abd 0x18046a58e7b18e9 0x1a343598fd08973))) (q (q (w 0x16160b38d8889a3 0x15c42ba84e11c65 0x1c1c57c45c99d72 0x1b262cc8bd68d5f) (w 0x80e4e5820314ad 0x212a368ce7308b9 0x6c236ac5070a26 0x77c1da420f841e)) (q (w 0xb862a982e083bf 0x1cda1dac179216d 0x1ac47c846d98a3a 0x1bd62268ffc8dcf) (w 0x6721f1c55d07c5 0xd4c851419d895e 0x1d062ae90da8e6f 0x40a23f0c59d1f99))))) (q (q (q (q (w 0xccc84847e38722 0x237606b8a2691b3 0x40e2481c3a71d85 0xbd423c46558caa) (w 0xea662083a885eb 0x27a23cc0f114e9 0x24de05a80ad0412 0x289e6f48ecf0581)) (q (w 0x434a52bc5dd0d79 0x1ac43044a5d8632 0x2ee460046098e22 0x34612480d09673) (w 0x2d925c7ca991809 0x12fc35f4ab5956a 0x155c3574ba98d46 0x2f5e5368e5c9773))) (q (q (w 0x10047944bf39806 0x24430583ca97eb 0x182e0ec85a88123 0x2fe6006811320dd) (w 0x216003800d0109 0x16d23fec6a10ff9 0x155c6df4c018642 0x304638e8d6a980b)) (q (w 0x247a620c0f11bc5 0x2c2e495892d1616 0x319620f85550b1d 0x31d6490828311e1) (w 0x376c24a842106b5 0x339e34783910b1a 0x6441948eb50b69 0x35ae58e8d9e9a87)))) (q (q (q (w 0x6861b581a106d1 0x16521b4c3e30b29 0xcea6c4c5910772 0xd945e68a0d21ae) (w 0x3c2a19dc43f0882 0xefc66e443f887a 0xd6483d4a0d86fe 0x1c1ca84529b1b)) (q (w 0x36563498e1115fe 0x35a26cfcddd18f5 0x26f26e6c4490a0e 0x18c45f24dcf8f2e) (w 0x6341604ddb8e16 0x289c6a585b32222 0xa1c3274a278b3a 0xc647be85b08c9f))) (q (q (w 0x378e76d8d8a9bbb 0x4222716c34b070d 0x14dc298838f17ee 0x14e41014e339e32) (w 0x39163888e8e8407 0x334a3c9c79313dd 0xccc63449ef86a2 0x334e192847498d3)) (q (w 0x1ff2206c40d086d 0x1fc18d4e73970e 0xb442a08b208637 0x38440178ade9643) (w 0x293c3e04e7b8d26 0x381a742c7b50f7a 0x2f42518c53b1462 0x2cca5e8c3f9066a))))))) (q (q (q (q (q (q (w 0x10da761c5310886 0x1cfc86b8a010ada 0x140c4204ecf9e36 0x1d261a687489083) (w 0x2c9276fc4f50aed 0x2bfa78cc1d5138e 0x1cb2794c5b1078a 0x4247c94f438d56)) (q (w 0x2f3486b81250246 0x15d27a3cc1f071e 0x43fc7a34f7187f2 0x28c27a3cc1d17ea) (w 0x42c2414f7d8662 0x28b62708a2c9eff 0x31827c8cbad14f9 0x3d7c7ef4f93a00e))) (q (q (w 0x431a7dcc59d0d6a 0x12946cf4fbf8736 0x3a261f78e889b3f 0x38821d0c3a118f5) (w 0xeb41d74e21885a 0x1bd47308010875f 0xa601487929f9b 0x1bf27fec49f20e5)) (q (w 0x12947c950078d62 0x1c745554f93869a 0x11cc257832c9557 0x3e542fd432d88de) (w 0x272c37183dd1502 0x2a0410e85fa87bb 0x405e04680ae8dc7 0xe12611c55d1845)))) (q (q (q (w 0x43b448a5029a21a 0x2d265db8b48a073 0x3efa5dbcf3b009d 0x3c448a50518ab6) (w 0x3d4507505d81ea 0x19a633481e0941f 0x308282fc6311a0d 0x41b48544c218a82)) (q (w 0x156c55b83dea0db 0x156c705506f8d62 0x2b1e27d8ac69c17 0xdfa53ac51314e9) (w 0x44c48a50738696 0x155c5c75089822a 0x242c5318ecaa123 0x8c611887f494c7))) (q (q (w 0x6ce0d781b317b1 0xdfa5ecc1c90bc5 0x45408982a305f6 0x5417c837e9d97) (w 0x3b2c8558c7b0022 0x31ea765c4a52002 0x12940898b7f2156 0x42de2a88d84a147)) (q (w 0x2a0253ac4ab14e9 0x77412e50c79e3a 0x436e29a838ea1a7 0x224e27684f51125) (w 0x22aa873c5111ec5 0x1eb416b50eda08a 0xbbc78e90d703ee 0x276c727812505d6))))) (q (q (q (q (w 0x281c3b687b710ce 0x1ea454687ab13c2 0xcc446e825d0f46 0xa240da891116ce) (w 0xe430d81971216 0x17ac0f6818104ca 0x24746a58ded1a8a 0x12b423489171236)) (q (w 0x167406984af16de 0x39423d6c69b1226 0xe40da80ff001a 0x2efc48e84b11c9a) (w 0x242c3d689190b3a 0xfb41b88358a1ef 0x347b985b119ae 0x65c07f81c903da))) (q (q (w 0x3fa7b9c59d0072 0x393401d83711ffe 0x167487b8f731bda 0x3dce23b8b130f5a) (w 0x9947ffcbbf1215 0x12a42538e4d123a 0x1eb448c8f731236 0x331c45547ad8b3a)) (q (w 0x17ac49686a11c9b 0x3ecc495818d0b66 0x3dce14489110b3a 0x102423784dd0f85) (w 0x11246bc891704c2 0x2ebc5df891915be 0x40ac68486e9123a 0x17ac1e08f731fa6)))) (q (q (q (w 0x37b42d9892b124e 0x72c0c68fb31ebe 0xa1c485869d0b3a 0x16cc19186169ebf) (w 0x21ea7b9c59d1bda 0x30ec6e1805d028a 0x38e448b80d306b2 0xeec1e2838908ea)) (q (w 0x249c46585af0c2e 0x242c4958bbf1232 0x412426e84da828b 0xc742248917054a) (w 0x2d9c0a285b104f6 0x6040da81bf0376 0x24ac5df89191ee6 0x3f4468486ed123a))) (q (q (w 0x3f4c51b902b09a2 0x242c34e88cb0b3a 0x3d7c1448911050e 0xc5448d4145924e) (w 0x7444338e391706 0x98412e8d790f56 0x141c224846f01a6 0x249c49188cb1226)) (q (w 0x17940e7861b0302 0x6d45b3859d0b9a 0xa1c485869d0e52 0x24ac35082891222) (w 0x9720e8c145125a 0x34c130c6bd1582 0x2ebc13d8dbd0bd6 0x24ac39486a103a2)))))) (q (q (q (q (q (w 0xa24143890b0d3a 0xfb40c08145125a 0x16740da85cd16ce 0x9ec1e2820683a3) (w 0x24548508e7d175e 0x74416e891b1db2 0x6d45b385cd07da 0x416c14388cb0b3a)) (q (w 0x2454061869883a3 0x246c76c8447196e 0x3dcc36286cd05ba 0x167482d81d10b66) (w 0x30e7af82870d3a 0x19142278cdb0929 0xcac48a82c5069a 0x42920e8c59d1db2))) (q (q (w 0x1fa40658baf022e 0x102458f888902a2 0xec7f18037122e 0x3b646a281d1000e) (w 0x40d436786cd123a 0xc041e086170e32 0x1a742ce8ded0b66 0x24640a289271ebe)) (q (w 0x21ea01bc2870186 0x2ab201dc0af1876 0x60412e8a8d0f6e 0x30c48c8b61006e) (w 0xa1c4858145125a 0x246a01bc2891222 0x1e8c1ab8a071c9e 0x8f412582550fce)))) (q (q (q (w 0x3ee42248b670d32 0x9ec82d8181036a 0x199431989190b66 0x24746a28bbf0c36) (w 0x1c7c7ef892d1256 0x3d7c01b870b0e2e 0x232c2ce82871216 0x65c7b940378d3a)) (q (w 0xde01b88de8187 0x246c0a2cb1305b9 0x32a0e8c0370946 0x17945d781cf049a) (w 0x1c0028cd715d2 0x81e81a859d1032 0x183432481c91c49 0x81e2ce82070722))) (q (q (w 0x158c5d785111fb9 0x1c2451182a9170a 0x92e38d88cb2056 0x92c10384b91f21) (w 0x15ac38d8289050a 0xdc0e8859d1a8a 0x3f8425c8d1a840f 0xc0458f424ba21e)) (q (w 0x23040da88891bda 0x232c1a986410b9e 0x40d448c859d1a8a 0x2aa42448b66850b) (w 0x113414c87e911ea 0x1b4c3068baf0196 0x443c01b859d0dae 0x2c5c0df803a8533))))) (q (q (q (q (w 0x33bc5d7821706de 0xa6435586ad0c92 0x35142b582851b32 0x24644888b610b3a) (w 0xa2c12589270812 0x232c0e88207206a 0xf345d7403b922e 0x222479c85110a4a)) (q (w 0x2dcc181873d148e 0x2d6c54f881d1026 0x249c204803b09ba 0x248c465828b0496) (w 0x2464485820716c2 0xdc34d891703a2 0x12e45ed403b9626 0x12bc254903483a3))) (q (q (w 0x12b42539034840f 0xdc103803b123a 0x92e01e892e8077 0x13744448167144d) (w 0x30ec3d3827910f6 0x1eb44858b611222 0x24ac49382870512 0x24642588ed50076)) (q (w 0x237c01b891d095a 0x24b47fb891084f3 0x237c13c88d70512 0x129c48c891b087a) (w 0xdc2ce891d095a 0x3ffa13cc03b1256 0xec4958285850e 0xbba14cc91904f2)))) (q (q (q (w 0x39478641438286 0x14ec82288d91402 0x1f0c27088ab0332 0x244c493840913ce) (w 0x17ac495890b1246 0x1a8462d8e4e8553 0x17ac15488d7125a 0xaf412a42a99256)) (q (w 0x21d443787ab1002 0x14bc3b442bd9c9e 0x249c152840909b6 0x24b482f8fd109a2) (w 0xcc41f68011057a 0x6340da8b671ca2 0x119c19184630302 0x242c15485b10b66))) (q (q (w 0x128c48b891b050e 0xdc4658299095e 0x351430d803b1256 0xde46f859d04f2) (w 0xee2b0903f03a1 0x2dda0dac4a91a2d 0x3a644598e3f08ce 0x31e08980bf018e)) (q (w 0x11a42318b930e99 0x124063832b1952 0xf463583b70d42 0x19f47138fc52136) (w 0x18cc46b85b306f2 0x2414186691216 0x52063c59d1a8a 0x2e3425a41d195c6)))))))) (q (q (q (q (q (q (q (w 0xbe419483210016 0x181430181d503a2 0x18cc63f856b018e 0x242c5df859d1a8a) (w 0xaf444a40c78012 0x3f140c0909b02a2 0x2d542f585b31c4e 0x35e434f84d916f2)) (q (w 0x11a423384631106 0x9dc25a8331058e 0x39e408c8d5300c2 0x186c2b580c7035e) (w 0x3514141863311ae 0x1a6c004890b0b3a 0x281c727896a818f 0x1af434c885b0892))) (q (q (w 0x7543508b8d0d6a 0x17ac302909b0016 0x31c6a58e0f211a 0x18cc63f88d70c36) (w 0x2efc2ce8d450506 0x22d2063c0091216 0x426c08c82bd0092 0x16c42d98c6b0302)) (q (w 0x7545b386050662 0x31c124824704d6 0x351463f88d70c36 0x3c004890b0b3a) (w 0xf3c2fd40c78e86 0x293c4d786bd0aea 0xbcc27084f113ca 0xaf4653886d10e6)))) (q (q (q (w 0x7463508e4f0a72 0x35e424b84d30bd1 0xa8c6358249089e 0x426c0e888eb0232) (w 0x60401e81cb03ae 0x16c42d98e2502f2 0x31c141869d0cca 0x168432688d70e86)) (q (w 0x351430d80091216 0xca447440c78b3a 0x3afc3a6896a82f3 0x167408c88ea83a3) (w 0xca41e28d4a84f3 0xa662ce904b1612 0x9e448a82a591d2 0x1ba4376828303a2))) (q (q (w 0x1a74394859d1a8a 0x2efc172856b018e 0xa920e8c0091216 0x242c5df80c70506) (w 0x2efc47442a58012 0x2415ec90b0553 0x95c06b8172858b 0x5cc4c187a282e7)) (q (w 0x5ce11e85a111c6 0x354c030833104ee 0x75c48a8041035e 0xa9416280c30e9a) (w 0x24485828303a2 0x16746a286e90dde 0x15ac063869d0e52 0xa6448a41d185ca))))) (q (q (q (q (w 0x23ea152c59d0e9a 0x520e8c28303a2 0x3e4358902b0542 0x72c0e4859d0e9a) (w 0x652150c0090186 0x17940bf839502e6 0x354c1aa82790662 0x75c15089150082)) (q (w 0xa0c25a80c30392 0x35142b580091216 0x30e0e880c70b3a 0x5ce35884511af1) (w 0x37b43088283032d 0x5cc00a83191a96 0x5ce12480092056 0x1b0a0bfc6171c49))) (q (q (w 0x7bc0a8889316ba 0x15c20cac5eb1bd2 0x54444981ef87d2 0x16cc7e2818103d2) (w 0x149c74c817f032a 0x33c6ca80c50632 0x7442578dcf0b3a 0x242c2b580c70506)) (q (w 0xe440bf40cf8012 0x17a41ba81cb20f6 0x351400480cf0d32 0x31c14182490b3a) (w 0x41ec1b88afe819f 0x5cc067839b072a 0x16740618e79122a 0x1272061c1d1018e)))) (q (q (q (w 0x192413186f3014e 0x400c34c8fd50722 0x422448a8249089e 0x30c25484a30232) (w 0x744063859d1a8a 0x121434d86fc814f 0xef478c89c71532 0x2efc4ba40c38b3a)) (q (w 0x1a844bd40cf9372 0x221c47d8bbf16f6 0x33bc10b80af019e 0x351425180c30c92) (w 0x36641b781d1001e 0x31c2ce856b0722 0xbc6a586110bd6 0x29c1938ded0322))) (q (q (w 0x294a067c0091216 0x23ec5bd82ef0d06 0x6440c085eb110e 0x352c004890b1bda) (w 0x64447b80a7064e 0x29c06383271bda 0x5cc02d80ae82e7 0xd642e781ad17f6)) (q (w 0x37b40c8802f019e 0xe441b783271b32 0x31c172856b0b3a 0x10d202dc0a7000a) (w 0x2efc0bc40cf87ce 0x16c57f828311f6 0x242c05380c70b3a 0xef478c405b8012)))))) (q (q (q (q (q (w 0x3f8c15e8dce818f 0x744053805b095e 0x12a46ce405b8012 0xc84600802f1fea) (w 0x3fd2053c59d00b6 0x16c0538915036a 0x29e141859d1cf2 0x23f445382d12189)) (q (w 0x5cc20488e682e7 0xa0c2ce8d450c36 0x183c0f48a6a82e7 0x5cc51b80c30fe6) (w 0x167405382831fea 0x23da053c05b001e 0x9cc85241738506 0xdc053817282f3))) (q (q (w 0x5ce14188ea814f 0x1b343a6904b1229 0x19240e48e250d8a 0x2dbc08c84470e6e) (w 0x167400482830946 0x16c16e8172832b 0x41dc0ca41738012 0x16746a280a702e6)) (q (w 0xea053c03700b6 0x16c05387170506 0x39da01dc0370012 0x16e0048283175a) (w 0x31ac124844f1af1 0x2382053c59d0232 0xa0401d81738506 0x8145e3403b806e)))) (q (q (q (w 0xe440028d8c832b 0x37b457f81ed032e 0x23b20dac59d1a96 0x2b0435e41d1894e) (w 0x85e350826083d3 0x1e5c47488fd01d2 0x41f40c085eb1216 0x246a581ed032e)) (q (w 0x129c80d42619bda 0x2c47682638e32 0x352c0f681970c1a 0x9e61a98ded0012) (w 0x83434b849104ed 0x1b741de8f191532 0x3c2ce827904c2 0x8366a58ded03da))) (q (q (w 0x1a7437682730935 0x16742e585cf0186 0x41ec0e881788187 0x8342e785cb0186) (w 0x16746a58ded03da 0x7240bf40c3801e 0x2c74e80cb0bca 0x9cc5b383530922)) (q (w 0x242ce869d04da 0xc9c0e88f772112 0x5e6061859d2112 0x83606590ab0e51) (w 0x23b2130c3270015 0x38940e585e90e32 0xcac22783c10d32 0x8344418261122a))))) (q (q (q (q (w 0xa0408c869d04d6 0x31840bc80c30012 0x172c1a98d090b9a 0x1792106c1d10b3a) (w 0x29c0e48c0d0dd2 0x242ce85b31c4a 0x7242f240a78d3a 0x1c647e9817f20f6)) (q (w 0x429405383c111da 0x5e410681d10d3a 0xec004859d0186 0x1a0c24740a7806e) (w 0x2212061cb7b0f6e 0x59c48588e91672 0x1c7ea81b30162 0xa9434c843b08a6))) (q (q (w 0x354c135839b07e6 0x1f843248cf701f2 0x7240e581e70bca 0x1c643cb8de902fe) (w 0x17ac34e80090b3a 0x25f416e872882f3 0x5e61e0817883a3 0x8364858a63057d)) (q (w 0x6cc03380b102ce 0xfcc1528fd5070e 0x33dc07c8d530722 0x72c2f287e10c92) (w 0x3f140c0803d0392 0x5e40f085b31c4a 0x1a742ce81d10e32 0x1af201ec0090502)))) (q (q (q (w 0x95c2f581798d06 0x6043d588650b66 0x117436887fb1542 0x23b20d9c0e9087a) (w 0xf634e803d0e1a 0x114c1c480c70369 0x2bfc14c83950776 0xbc003800f0b3a)) (q (w 0x246a581ed032e 0x1c644be41d19bda 0x2fcc45941e185ba 0x3bd213cc1b304db) (w 0x24cc45682998a9a 0x242c2ce831d04f2 0x1c7ea42798602 0x17a434c82a508a6))) (q (q (w 0xe441cd817f0396 0x1e5c475827906b2 0x342468381af04d6 0x74401e85cd0b96) (w 0x242ce869d03c2 0x9ac34c403d8502 0x1c0e584530bd2 0xe441cd832b02fe)) (q (w 0x12b42588ef1036a 0x17340d785cb0012 0x6be01e88ed0b3a 0x35e20e8c3ed1de1) (w 0x1c07c845304d6 0xe6c0bf8fd50396 0x173c83d81ad0722 0x12c425680090b3a))))))) (q (q (q (q (w 0x38941e0817e81f3 0x6d407c85e50392 0x23b4004859d0962 0x4b207cc03d035e) (w 0x340028fd5072a 0x1674684902b03a2 0x401a0bfc4b1095a 0x2c7ea41ad8aa6)) (q (w 0x242c0d988e8835f 0x271c30885b10602 0x1c34256800f0dfa 0x6040ca820c8367) (w 0x2b40a683c10b66 0x1c04280c51c22 0x1a6404f84d708a6 0x15f42bc86f30afe))) (q (q (w 0x6b40d7836f0366 0x173c6a9826b04de 0x12b4258870d02fe 0x40ac68483bd11da) (w 0x29c01e859d01f2 0xdc004803b0f2e 0x29c15580a711d6 0x16a01ec0370012)) (q (w 0x3aec5ed903f05c6 0x242ce87170c02 0x21625688ec80b7 0x281c3c880e912f5) (w 0x1a2435e885b13c2 0x29e12a825d0d06 0x29c3d18a0701e5 0x3ce3508cc6814f)))) (w 0x53c0a71316 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(4,127008962437301),(5,119860593524869),(7,163),(8,119860593524871),(10,119860593524883),(11,1139532216055480348),(20,2150158272584468679683760567369749),(27,136904701681846),(29,136904701681761),(30,1121528264114610344),(36,572010483352510495),(37,761166618121920597),(38,1324212226974138407),(39,56826647007791321735487001621160362056),(40,172884213875438210139559112320511715639361),(45,76473745654668521815597224),(62,65289853509024612403519621),(66,1121515618522431584),(69,262474421489161483201370275844),(72,72845898136035275568423069),(74,130302598054029),(82,77380144799408472895103136),(83,2832509098675455927631687399364376937177055263),(85,7637744768020833730696),(93,1531274456545288211),(94,124824616379946375282081811),(96,340319257460493890709275695937201821098118),(97,97020909196516916099153940),(99,631419243951253399769156255906),(100,1126024165750661267),(101,1139534965237276850),(102,74961924243311038412882084),(103,8855513638850856059080),(104,8080498149338322731155),(108,1824004582758588422),(109,382841706615578674),(110,14647097636781151133702),(119,1531274456545263635),(121,572025879401078815),(126,116560313417877),(128,139653010940118),(140,1040455773166428295),(147,1148544913740849359),(148,2150128559605231334346751075393563),(149,314470925933374897526839713823),(150,5172586446448372684998147017162884),(152,9408974517204422500559),(153,9445872500154973249752),(154,66498963579883003948712076),(156,77078208519431042962628791),(160,8458012418422933938065183636357126),(161,4169459615996366561328),(162,1139547610426032215),(164,9335079439123485098071),(167,34155954870293305093595158),(176,29058670654),(185,136902084059200),(186,161631296610310),(187,4868332964281059952614886513688712),(188,208915598770227),(189,115461787854211297900560449),(190,874017103607259134218629300233),(196,1315106069726666756),(201,311995045965322454789477769246),(203,810742502202318980),(204,12214525975),(205,1139537711398051893),(206,75263749797780331957649573),(207,1026919682631049348),(208,6653432566578965862610439078215684),(216,819750800968704134),(227,1806001728584532012),(230,77380144857956366622785709),(233,1144006670838931509),(234,102266259734690),(239,1207024624592855044),(241,105016045478050),(244,169882936098924),(247,4612122919274463797284),(248,34156213174255431157792848),(250,108210667240147478123126831),(252,10551960975468025602070),(253,108211847831768195333365839),(254,105565935550637),(255,20937876512142583823452369077993127944),(257,14093884498192760496175),(258,92368641007625),(259,1139547609486663862),(263,819747502366515334),(265,113262516625542),(267,4686036004052832387092),(269,1441187618040832017),(274,37783101282034714451451974),(277,9408852905719624179910),(280,9445818445962919026861),(281,1040455773166575782),(284,16979255381),(285,4868293345967529398097962876371080),(289,6490650879656640773300993952727049),(290,4686035998007800537158),(293,72846082621492610465308837),(294,837769598330101906),(297,27807249431208058754859020),(303,102770058244436240212721684),(304,1031444175261311109),(305,1139547610023682263),(307,139104865665236),(308,8080646798915438805127),(310,7821991513130841833537),(317,8707894651365021622478),(322,1121489224337203285),(330,1270082716897075218),(331,116559507267605),(332,572004987136548895),(333,262466260059102798556430442500),(335,139654687866944),(337,7932987261437885997188),(340,954855488368681013),(342,65289853495511063534657671),(345,2031809),(346,136903426236500),(347,563012082002829357),(351,29139474219016),(352,5111711971772587458231506138464396),(353,1135012671898681500),(364,5132043909859618804046894355202205),(366,139103724535895),(368,1148557008301678808),(372,20605326109423714648438051064108302364),(378,257522661590274382982602629143),(379,7379269648765816537155),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(392,11953868503918762827785),(393,56494218272293882079840806851290644484),(394,6267579042081335271672296522653740),(397,7969930301278451474565),(405,954875284611965060),(406,616563056453364185377967079556),(407,125359158239381),(412,136905305366640),(413,32704756601788517444756623521200286780203114971140),(416,6653437518339196800118881595760708),(417,981899631222128785),(418,6653432566578965862614287772098630),(428,963883583378350214),(429,1035941177416278150),(430,1035945575865442438),(432,119687825583426245512011807),(433,3449113),(434,886464203882927368394676707396),(435,12101951365465422479368),(436,633902377437149884406499500192),(438,29961965646353279914391515904291907012083186728964),(445,139654688333950),(449,8449568166842304348296),(454,12839492374438441771036),(455,15053020595190753755202),(457,923326993851793540),(459,1013431426489106600),(460,932334193106534532),(462,307042076661112988414421516332),(463,986377388634980484),(464,8043748803320638677191),(468,7708107968795103873711117114556481),(471,1711436586065436741),(474,896314743211597958),(478,1148544913941913775),(490,2150158271677700482952799449350159),(491,13208337187768711176199),(493,4685981958111276752969),(494,34894767858756870265132534910787480476180216758316),(495,7933005284632488460420),(496,77380587588825184137191572),(497,9445881502405955821775),(518,34155991655681862953738248),(520,572004987136368669),(521,1769950940997263366),(522,2271892346101135253292025345753104),(533,72845344589573134576918664),(539,3837283095438648590344),(540,7674732831760427630725),(543,12544240881519320178708),(553,981902380739747986),(555,14020088505352013258773),(562,8892303538159263228040),(565,1148550411634393254),(572,66498890031623881197068435),(573,153935184896008),(579,4685896368825488023572),(582,1265562078530797588),(585,122608969900183),(601,1144037465621446861),(611,114859317089171251877290004),(612,8523368657784919367830),(618,46733740654612),(641,1711436586065633325),(684,1148554259522642124),(689,1148557009912176828),(691,136352931848208),(695,12987079838376689066064),(706,77077913344508114605678737),(719,15436906723),(722,940899719710127775770143662117),(723,267426484283635819374929559620),(726,92367500353631),(734,886432171481282662989499785299),(735,633902378027517755657307889826),(736,108202698242201282962071559),(739,279807698175895001061485166640),(740,58488567378209363114513462012817031212),(751,13577884560991651110985),(753,1135037413527748780),(755,972891882211819653),(765,2271899778577775274351287710793772),(766,307042983687519092713074475052),(767,13429788191944442740780),(772,1148550411634614491),(773,107598382910851810972803117),(777,1751936540138848260),(778,1080994217999302828),(780,1144045712428294318),(787,14093884496543895789647),(789,633901773527655908451873431700),(790,13503584176538181550126),(791,8523368653386268418184),(794,633902378470208083279465431197),(802,76775645059170552631640265),(803,1080995317645164718),(805,76775681912113108325081253),(807,16711491636),(808,1148541614467752086),(810,54504919637412299927791182603600052273),(837,1878068121400131634),(855,9408979012007554154658),(859,1013428127551529110),(861,940872212773717115899065573449),(867,153935184723973),(868,1071983716048068679),(869,153942902890516),(872,3136315825087020564500),(874,1117016417478811854),(876,9335137992517186986129),(877,626472622134718654160500687036),(879,1069618581506773910340428619824),(881,148380726276937133354443399985792811409452),(882,1085498366040055973),(883,9445881507354026451127),(890,1013430327178879111),(903,1008906380478423093),(913,1585403414786572375),(919,2629913),(920,35737349308436),(921,1769950938648330244),(922,2040001),(924,14352044306644888551455),(925,1823994134176776196),(926,3547417),(927,1842008532686258180),(928,77380661366789332052598982),(930,792374722761754633654877200413),(931,436899746288926737),(932,77077544364579097322766486),(933,11843318661460032880688),(934,1126024165952250003),(935,21763099804354644795244548),(936,3318025),(937,16644579497),(939,3318029),(941,9445881521099868192961),(942,1769972931565568044),(943,3252503),(944,25994340227052891329839108),(945,3318039),(950,3514649),(951,1585329197751713809),(954,3318043),(955,3910970977696532979718),(956,3416349),(958,292768064196722724),(959,3547421),(960,3383583),(961,3547423),(963,3252517),(966,3252519),(967,89168609702059237611552774),(969,2150158272584468679683760567369732),(970,1842008535035191302),(971,16913473660),(972,2515281263158786803703400460992540),(973,436896997308620808),(974,1842030525603495980),(975,107),(976,2271810634803806764752605657825289),(978,154484940881940),(979,563000536660877332),(981,3547445),(984,3350847),(985,92368775725188),(991,3547457),(992,15238595941778422685775),(993,563009333559525456),(994,3252549),(995,3318085),(997,3252551),(999,3318087),(1000,14942340130748496445506),(1001,33551454954395203388096516),(1004,3023177),(1005,3481929),(1006,3514697),(1009,69823878770936528099729609),(1010,292768063860949012),(1012,100067639189659),(1013,940903648830014763518668210301),(1014,1540282755714834454),(1015,77077323008161509486805126),(1018,9445818445962918887597),(1020,972888033585070161),(1022,14020097521898996146268),(1024,3449175),(1026,3514711),(1031,76472860084835697019748486),(1037,6247244621162274576897000062631940),(1040,2039915),(1041,3449189),(1042,3481957),(1045,4686036006804967432230),(1047,3449191),(1048,3481959),(1051,307042983687519092713074475057),(1053,633902378470253114877692625053),(1054,8892362091552025682056),(1056,520014597561169297225952848242525243818049),(1060,3481969),(1061,136354073264332),(1064,4612068860133399461917),(1065,436900846270332936),(1066,9335065929974743187604),(1067,1153061709319733421),(1068,1002765587886708778216215642178),(1070,16711606324),(1071,8032705751221024315005589015511069),(1076,1441214010481057857),(1077,127007955943587),(1086,29140413759508),(1089,1031444175731146949),(1091,756683909819277361),(1095,77380661434346623454363830),(1106,1121520016770269310),(1108,98961750999061),(1120,77380587539282836839481501),(1122,51177570012478289886263346371250782214),(1124,9298240002969432629444),(1126,136904231428192),(1127,122407650373614628820762655),(1128,1144014365272825887),(1129,77380144799411771899838671),(1130,1581239),(1131,1148554810352263394),(1132,436896997912944662),(1133,1076480171736342663),(1134,47832312872979),(1138,9408924968811891458255),(1151,1581238),(1152,1927609366165757972),(1153,2515281262251981731508037960089628),(1154,99136086627470547662479430),(1155,77379554490089514330611913),(1156,1080962874132307989),(1157,1474612),(1158,14093884496542821785631),(1159,15503581351),(1162,9798992004),(1170,18777495598732707710884520403124232238),(1179,62871743399174749788635270),(1183,1585329197751697425),(1187,76473450452711899523522708),(1189,12138466567739165966416),(1194,136349240836228),(1209,981901280825409620),(1226,7342659925882862485639),(1230,100064081485887),(1238,61147003104702867452716371966354128924),(1240,2695449),(1242,819740900598718549),(1249,12618036868861838114889),(1250,12618036870511105556559),(1251,1148555905367113890),(1252,2892057),(1253,1720444885033271358),(1254,262473513872351464558487134212),(1255,3416421),(1256,279807698323500494243930701892),(1257,414377900465373204),(1258,423386198426435604),(1259,423386198426435592),(1260,1787965337157812228),(1261,1540284404713701407),(1262,169330495365170),(1263,9408812373322977894598),(1264,3383639),(1265,77380661434356521609183406),(1266,3416445),(1267,563012082338472009),(1268,37783433354953239219109968),(1269,4612235516962065334364),(1270,4612235513113774637133),(1271,8523368653936024232071),(1272,130857387319462),(1273,14093884496544566927422),(1274,1153061708313116883),(1275,153936526999569),(1276,51682885140499),(1277,1139531116745236676),(1278,115457101755155196991250463),(1279,126034501659974902866935813),(1280,51682885574663),(1281,1153061709319864540),(1282,1531292598621872157),(1283,3383679),(1284,3137917),(1285,4686035995259021303839),(1286,68916926151808524284928198),(1287,7969952822025367298181),(1288,7969952822025367494789),(1289,3121521),(1290,309521886228302930912586989648),(1291,169328347856925),(1292,169330361147421),(1293,1148557009912430812),(1294,436899746758705172),(1295,13208364209916567396422),(1296,2892061),(1298,38386973855493776128262164),(1300,3394439627832545198100),(1301,3023201),(1302,170159794904020160678759362092146545410094),(1303,1148557009375428796),(1304,3579082729298824781846),(1305,38388006895682650443882527),(1306,210562987049040),(1307,140204713124056),(1308,3449141),(1309,37783101282034715055530057),(1310,226505905651792),(1311,235851754487888),(1312,436900846270685232),(1313,272378244514564324466885181462),(1314,9445881521099398504638),(1315,3416405),(1316,3579091739247865643028),(1317,140754200305865),(1318,1589840494832894014),(1319,3514721),(1320,2892097),(1322,1724931989905834064),(1323,208915598884971),(1324,3449173),(1325,27808430166961556428062732),(1326,1085494519158907081),(1327,115465033918161135642271766),(1328,14093884491596093440062),(1329,116560313417749),(1330,2892085),(1331,8117540287063797637321),(1332,1720444885033402430),(1333,1148557009912430780),(1334,3137857),(1335,1148557008301686972),(1336,4686035992508765700127),(1337,572025877857714205),(1338,1013427027905683604),(1339,7748667831708851914846762539794462),(1340,34155733486841473700233236),(1341,10331077493571463594004),(1342,9445872508951536042172),(1343,3514653),(1344,262470492037476332793191841836),(1345,9408979020804116955332),(1346,631424986791600399434116333730),(1347,9335025395928627650708),(1348,262463238002884740210099412996),(1349,9187518998432538239112),(1350,3416373),(1351,9445872508949925167261),(1352,3579091736498750930966),(1353,2793781),(1354,309517654655852345189689081929),(1355,7969952819276588228755),(1356,1148522920622260386),(1357,18791702550),(1358,4685968442362645954608),(1359,3579082728199984545812),(1360,3514709),(1361,1153060607593250925),(1362,3383655),(1363,1153058408905384008),(1364,9335052421375286984858),(1365,76473450434700799750308045),(1367,1878047778421514260),(1368,1819512527466643500),(1369,12618144960200697258015),(1370,77380550699847784177729733),(1371,9224371956933029240979),(1372,38388006967746290789105712),(1373,10478313637148706897932),(1374,109957001838615),(1375,314470321470415540720478142508),(1376,3121461),(1377,4612235510911798231069),(1378,3121509),(1379,1391681012522197021),(1380,4612235508163019046932),(1381,16711745608),(1382,11275001879),(1383,1711437685778554909),(1384,562997787881807901),(1385,7969952819276588228756),(1386,1153054011731583152),(1387,27649384510),(1388,572025878327337022),(1389,100062068465751),(1390,3800421132487480287254),(1391,1031448573777617060),(1392,1878069769794920477),(1394,12545173129390964776980),(1395,423386197285584916),(1397,1315106069726666765),(1398,1585329197751574557),(1399,1441221704109391903),(1400,3449161),(1401,31435650401713008532815880),(1402,34155991763780352061521928),(1403,31435650401713008532832264),(1404,9445881522747390787746),(1405,12544240884268099248157),(1406,99136086640987943144554504),(1407,9298240002969432588484),(1408,1139514621721690274),(1409,38387564200843729930035217),(1410,139104932864213),(1411,563017030140919888),(1413,76776087731462880390602822),(1414,11990861078954968186946),(1415,940942028867029695485772079140),(1416,810733704968315012),(1417,16711598261),(1418,1139536614974398665),(1419,1139536614974398628),(1420,436900847075991600),(1421,13208364209916567248966),(1422,1139514621251829917),(1423,436895898468384797),(1424,4686022487209253806111),(1425,2531609),(1426,1126024165750956215),(1427,1017933926738911415),(1428,1878069770264682516),(1429,3121495),(1430,279804977391748032151549034516),(1431,9335025395925070274581),(1432,188572754493532),(1433,3579091739247999860806),(1434,1153061709319880894),(1435,8377269068686498840691419730460694),(1437,99136086640974748803276808),(1438,208915733127260),(1439,27917819966),(1440,4612194984565418983441),(1441,23689961534),(1442,436900847075991614),(1443,100067437764742),(1444,945894393560867997995703713862),(1445,16711688374),(1446,77380587633858429014261917),(1447,16711598144),(1448,194067359481876),(1449,8449599696438547423365),(1450,4612235510912603635741),(1451,423386197285658653),(1452,292768064196722708),(1453,1585329197751697481),(1455,414377899525832712),(1456,100067638419477),(1457,563017030140936284),(1458,77380550699847784177729740),(1459,127008962560166),(1460,1153054011731607725),(1461,122414069741461539915972614),(1462,196271215165548),(1463,140754200223957),(1464,1013430327178879174),(1465,1589824000480419869),(1466,972895730300788883),(1468,563017030878896190),(1469,563017030878896176),(1470,16711688360),(1471,972895730301067411),(1472,1117010917370028164),(1473,1711436586065731629),(1475,3121493),(1476,27917451272),(1477,14021056788618216644628),(1479,77380661380303427321823394),(1480,1376320),(1482,42540407589477549259031706479166587036),(1483,436895897662758920),(1484,140204444491991),(1485,16711483444),(1486,567044850418962585529831628948),(1487,68725651447861),(1488,968382781602914387),(1489,124825428261900238379884582),(1490,18791718932),(1491,1026930678417760325),(1492,208915598663771),(1493,92369446412309),(1495,119860593524918),(1496,34156213174254881670037540),(1497,136902621012040),(1498,136901479956544),(1499,4259907860301326860611455432983783175604502600),(1500,9408979012007419895970),(1501,810740300292784213),(1502,99136086640987943144570948),(1503,68725986992181),(1504,1783483730447679532),(1505,7707625167042290613445145177653268),(1506,1711436585126035539),(1508,77380144799408473029337248),(1509,114861087508179586827198532),(1510,14610298737421724516418),(1511,13023869734385554604100),(1512,31435871776159289402007620),(1513,77379554476576516559077533),(1514,1711436585461653555),(1515,210565000077343),(1516,1135037413527748783),(1517,77380587629366377950445736),(1518,9445872513900143747260),(1519,18791604244),(1520,127008760733831),(1521,1031448570488758405),(1522,77380661416341023655182433),(1523,12101573076290862874641),(1524,9408852906269715513494),(1525,1711436586065502237),(1526,84632482011280210482266132),(1527,13208364209916567396390),(1528,8523368653936024158343),(1529,572025877991792671),(1530,1585320400853246025),(1531,123314603042287727034376258),(1532,569519521387309359252769267859),(1534,572025877991956509),(1535,1085493419445952713),(1537,14093884498192089227295),(1538,9408852906269715611783),(1539,262473514794756239832910438404),(1540,2535563671855448907461402672087084),(1541,111225344864159682825822285),(1543,1585320401323122719),(1544,9335137998564702724284),(1545,235859270705246),(1546,3023129),(1547,77078171670978891817230471),(1548,423386197285642262),(1549,1585336894333083733),(1550,1585320401255964703),(1551,153937332396051),(1552,38386973855492675073204244),(1553,1148554259388358860),(1554,108313439338637),(1555,65289669037080275546341511),(1556,1117003218305491076),(1557,9408812373322977894601),(1558,18790662149),(1559,1139528917520589001),(1560,1139535514053419196),(1561,13208440776058035019846),(1562,7261716721353962852079567725461605),(1563,1148557008100139191),(1564,1585329197751640141),(1566,136347965464671),(1567,1711437685778686053),(1568,990910679572783251),(1569,66498852998510943337512988),(1570,208915598639163),(1571,111225861386506744799698991),(1572,4462662491399397460933783316930568),(1573,1040453574143418569),(1574,999917329072070806),(1575,1148557009375387855),(1576,1148557009375445182),(1577,11953868506667541897220),(1578,13134568226422474448964),(1579,65894242622850078675615876),(1580,136352864796681),(1582,881519697280694527872081698889),(1583,47525620721578902731620967330032566290),(1584,1071983720075550921),(1585,990910129817288852),(1586,68010194893611054184792209),(1587,175930383802427),(1588,99135754568063921825587208),(1590,175926223003679),(1591,14020966716625669070893),(1592,1040449725718405270),(1593,235851082883092),(1594,16711991398),(1595,1720444884026376251),(1596,1130507972356915350),(1597,8043748802220925706402),(1598,23689609224),(1599,1085494518957400239),(1600,38085074311363110877102110),(1601,1148548762098712766),(1602,74961592143371466979074180),(1603,7969961829224622252167),(1604,626470505961037424157638836400),(1605,999917329072046230),(1606,35738288832532),(1607,35737349292040),(1608,1139547059999326365),(1609,76473265944715673285705885),(1610,3837283095438514372616),(1611,1445725307562344510),(1612,37783101295547713229389892),(1613,16711491648),(1614,633893310308999296356407574662),(1615,8523368657784785150088),(1616,1117025213370474697),(1617,4624924244112600568747583270477956),(1618,1080990367829262441),(1619,572025878663102551),(1621,77078356174462719247114385),(1622,564566552341255224669725327508),(1623,138004683088038),(1624,9408961006405741690977),(1625,122408425186410819356295234),(1626,119688342092277903713206338),(1627,1121517267924459668),(1628,1148554810352132309),(1629,279807395833728110513388732462),(1630,231448674205704),(1631,1585335794821480477),(1632,999917328870326343),(1633,2515281262251981731506388558430236),(1634,436900846270316552),(1635,4686036011753105006623),(1636,1135007168165814357),(1637,15385071003414905503812),(1638,77682892790167242064601254),(1639,66498779337646440900501652),(1640,972890232943943813),(1641,8117540287063461625989),(1642,237501021913168),(1643,8523413684433464918150),(1644,8892303531561723240583),(1646,68916741666351189388239046),(1647,972894630655205523),(1648,1860056472474861619),(1649,1080995317645164735),(1650,77380661434356521609445582),(1651,5192918373956085552022920585994445),(1652,8191327264457543311495),(1653,69823657410009289765077124),(1654,4686022494356415168604),(1656,1148557009375371469),(1657,4685968444011913281567),(1658,140204444623064),(1660,1067478469435760772),(1661,7261909808262209505806627541467208),(1662,13208337187768711651407),(1663,60450460408816211336028227),(1664,175926222888977),(1665,1585320400517718047),(1666,1148538315999994054),(1667,1121527164602982526),(1668,1148554810150936802),(1669,153937332576278),(1670,1585320401457192977),(1671,9445746393866841956512),(1672,1616862093603905637),(1673,4686036006804967432254),(1674,1035950524204638342),(1676,9335065929974743072916),(1677,9445872513900143747292),(1678,15680241429891131244592),(1679,114861087508182335606267972),(1680,9445818459157327061168),(1681,1585320400316342301),(1682,1715924790651093072),(1683,5132068672287477158941551637012628),(1684,3579091739247999860758),(1685,563003286044246099),(1686,436899747228958751),(1687,1153061709319626942),(1688,896308694622478468),(1689,111225344855152483302383633),(1690,3579082729299630088214),(1691,34155954870289455863029782),(1692,569517707998579934010404946054),(1693,8486475169636828758163),(1694,13208377720165357969481),(1695,115457101755155197662339103),(1696,4612122919274464075798),(1697,8449599694786327117957),(1698,1121527164602957921),(1699,1585320400987488287),(1700,129757876101284),(1701,129757876101316),(1702,972895731307823254),(1703,1121515618656649288),(1704,959366237707739270),(1706,12618036868861838041110),(1707,1148557007496159389),(1708,13577600837514064396392),(1709,963856087936049173),(1710,14093884491595489370191),(1711,56826646987983072070380302455825514500),(1712,8265136760400524206236),(1713,9187518998432739565764),(1714,990910679573217349),(1715,1031445275377049801),(1716,8449622216635707965641),(1717,76473782525628771802038429),(1718,9445818463006959935664),(1719,7969961830873688367239),(1720,12544240884268099248148),(1721,13134590746619634556964),(1722,563003285842878486),(1723,9187564039927510933664),(1724,1126026915805282482),(1725,92367500091455),(1726,990910679573217413),(1727,436895897662758934),(1728,125909249695949),(1729,77078356133924276428005582),(1730,77380144799411771899830473),(1731,8117540287063193264261),(1732,9445746397715736666272),(1733,1010265461698437987236542169117),(1735,9445881521099398504670),(1736,9445881514501254799550),(1737,1387155418031472669),(1739,14093884491596093415511),(1741,8449581680390569533588),(1743,4564091872093458728512109260570781),(1744,123314344747336099095494722),(1745,65894242622850079749456006),(1746,2039872),(1747,77379554463065167384281233),(1748,841830662511993713534555160596),(1749,972895731106570390),(1750,75263823593770421912248452),(1751,391858252255772692),(1752,1544801748974714930),(1753,1148557009912316094),(1754,9335174021313602404500),(1755,972894631594926228),(1756,9408879927867479834831),(1757,124832438029156795909070918),(1758,8449622214436684669076),(1759,999917878962176135),(1760,186922681524277),(1761,98966516703367),(1762,140754200223945),(1763,136905372737752),(1764,136905372737751),(1765,1139543212245663908),(1766,1031448024424554697),(1767,2064508),(1768,972891882211803271),(1769,9335137999112780685444),(1770,153936527015953),(1771,77380661420845722727334094),(1772,8892303534860459868296),(1773,9408961006405741428833),(1774,8449626711988192723080),(1775,8449622216635707891860),(1776,77380661308244735987212496),(1777,67798660490777699302040510613112242205),(1778,9445881516151260635344),(1779,77380144857966262831538351),(1780,138554573168781),(1781,8449581680389965119635),(1782,127008962543780),(1783,238052790771743),(1784,9445872495206566863053),(1785,111225344864159680946511889),(1786,631418941461512557183219908808),(1787,4685968444013859700798),(1788,2695489),(1789,15680241429891399680048),(1790,62871706577752443885592712),(1791,9408979020804116619421),(1792,8892362086054467592393),(1793,8523368653936427344008),(1794,534855084371945943980223676552),(1795,1585320401323089951),(1796,569519521424225367597751271558),(1797,1148538315999994006),(1798,51682885410835),(1800,8449559153044570308740),(1801,1148557009375502556),(1802,9335065929974743187652),(1803,1148557009039925468),(1804,76775202269755489650253956),(1805,175929444278317),(1806,1148557008301646014),(1807,1085487370991116421),(1808,42540184495352216104079567238062416041),(1809,140754200305877),(1812,99135754459968181027012613),(1813,1787965338030366724),(1814,7969930302377962832007),(1815,4686036005155297280092),(1816,4686036005155297280085),(1817,1010265462141191375150966825026),(1818,1013429776953188487),(1819,77380661434355418943291554),(1820,9187478468785342161058),(1821,131957436235919),(1822,14906410433264178700332),(1823,563017030140936221),(1824,107598235323386772274618404),(1825,14906410433264648798273),(1826,77077913344508114606137545),(1827,1031442526463664276),(1828,1540287703718486023),(1829,1071983720276877513),(1830,6715186868710617743425),(1831,14093884498193632993367),(1833,8449599694789079015572),(1834,9445746392766927315089),(1835,1040447525889581191),(1836,188022797295635),(1837,34156213156237184156172336),(1838,175930383802399),(1839,1085494517682479270),(1840,8302007728900404797575),(1841,68010268698602296885616785),(1842,954875284611965093),(1843,9445872508950931800237),(1844,1139543211977056432),(1845,1139534415213011092),(1846,13245334269153927553118),(1847,11363649242107861958661),(1848,1148557009174143198),(1849,12581251484149651120220),(1850,238055542415380),(1851,76473745654667421163258044),(1853,567040921078029975302104744073),(1854,1139529467276009619),(1855,1139547060267884750),(1856,1540287703248609299),(1857,188574633771116),(1858,1445725305884565583),(1859,4612194980717128286281),(1860,126457260597391),(1861,139104932864201),(1862,1148557008368713906),(1863,77380144799411771899814089),(1864,161631296610313),(1865,15237506058024617959431),(1866,12618036865013211799574),(1867,67704531880377345194516553),(1868,139652338819167),(1869,1148544911861473446),(1871,1116978477884252253),(1872,1148557009912447198),(1873,1139534415213011140),(1874,999917878961578119),(1875,1040455223679312073),(1876,1720444884026613847),(1877,14094852773213029195807),(1878,188022595969055),(1879,2576128491667288936085707345477676),(1880,169330495414325),(1881,7969930299079092674725),(1882,1022438075987951764),(1883,153937466613768),(1884,193520556818509),(1885,139104932995288),(1886,7859069666459330330756),(1887,999917878961954963),(1888,12876304794493026664514),(1889,436899747497435206),(1890,9445872508951535943856),(1891,66801121450496542247518344),(1892,65289853518034010883276933),(1893,557138005115989789523104252036),(1894,116558701961237),(1895,556767917331556939934404165357797678137348),(1896,6247244631741629967198959685525524),(1897,2150173130585465956269840052797468),(1898,1121515616441466952),(1899,864795044384989340),(1901,119687567288493311217205314),(1902,77078245444448234050519202),(1903,1585335794821365789),(1904,14093884498193834369086),(1905,519972560685230346670207241320874834755615),(1906,75264118773201901591314632),(1907,309519165997544756919495245870),(1908,99136086636478846428848196),(1909,8781690634858846077128),(1910,954875284611965077),(1911,77379554490085665703985309),(1912,9187491977934352736390),(1913,1139534415213011077),(1914,423386199433322527),(1915,124826276812127629019258942),(1916,46525129968649237780416849359472312326),(1917,1711436585126027349),(1918,169336803598372),(1919,1035941177416278183),(1920,169335864074290),(1921,279808000370424893023302664236),(1922,15237474523479968129046),(1923,6678514081137148731528),(1924,229253879201845),(1925,12544240880419607224340),(1927,169328750534692),(1928,1878056575655551029),(1929,1720444884026400827),(1930,6896247072203837819573774380482564),(1931,594280739471172763566899650624),(1932,77077359874610465344946338),(1933,1842020080779714564),(1934,208915598770235),(1935,18777495616067495222851165422361100332),(1936,14093884498193834369118),(1937,1441214007528112173),(1938,13577312605488242360365),(1939,119989097659022580941733892),(1940,9298240002969432727748),(1941,15089733919010300411908),(1942,21476401217),(1943,14905541226988472623148),(1944,945894393560867997995703517246),(1945,13208422760010325221414),(1946,9335083938325132976273),(1947,1013429776953229513),(1948,841883855432555732500256227348),(1949,115465033918169381509677135),(1950,479136350120297425260986009463997570859052),(1951,945862663279975253389777682526),(1952,12986944727638283509791),(1953,77682892880257378365997248),(1954,1387164214124453908),(1955,871594416375427377095636434975),(1956,13577312604388730724423),(1957,14093884491595489198127),(1958,5192913424614001442187910292619424),(1959,42539859942131093882787773411338928148),(1960,851279296895164548),(1961,1139543212245418148),(1962,14610298723676822274079),(1963,9445881521098123124919),(1964,4612194980717128130589),(1965,1585388572453380169),(1966,68010047252095123510861969),(1968,1085493417432424612),(1969,119860593524904),(1970,114859316620751259287593005),(1971,1878069770264682532),(1972,13134550211474074664996),(1973,1153061707239112815),(1974,123151745474583),(1975,153937466613780),(1976,1585320401457242185),(1978,17614096554156082120668585983861948447),(1980,756674562896699445),(1981,85767745667095),(1982,7342241041083630084118),(1983,1540282755446259743),(1984,1932095923027591238),(1985,1117024664284897353),(1986,1022421581300023446),(1987,124809201172684),(1988,14611262516537202147359),(1989,1031448572972146821),(1990,115457101755155197461012511),(1991,92367500337239),(1993,8781690634309627207881),(1994,14093884496544566591535),(1995,1013428127752904905),(1996,12101532537847171063878),(1997,9372026980363782176934),(1998,153948271599636),(1999,76171182104311845520310405),(2000,136904230830144),(2001,136345952182359),(2002,136354475008087),(2003,136347965202495),(2004,4686035992509906690079),(2005,4612172453919945277469),(2006,136347965448279),(2007,8523413684433464918167),(2008,428359293447726618612752400430),(2010,12282306612),(2011,76472860093849494552281234),(2013,1117016417478754461),(2014,1117016417277452433),(2015,9445881515601102094555),(2016,107598382910852910686052425),(2017,900773258164101192),(2019,111225344864161882049978405),(2020,1824032070549258244),(2021,4169428084752130891798),(2022,8302007728900404772999),(2023,238050106138632),(2025,140204444491992),(2027,4169432575156477394961),(2028,16643710999),(2029,1085493418036633764),(2030,8265145769249046364316),(2034,1261055729318658055),(2035,123616834497173789994262572),(2036,69521204585161854402232454),(2037,262470492369526738817313333252),(2038,1040457420286337199),(2039,1819509227992162308),(2040,9150598490336890831049),(2041,819706815066841108),(2042,139102583947432),(2044,619038331847659695132846284983),(2045,10331113540514049720342),(2046,9445746396066402181280),(2048,8302003220902126739618),(2050,7084410015749225414812),(2051,1153061707239350462),(2052,77380587593326032367927453),(2053,8486484173537817460935),(2054,9408979020804250853538),(2055,77078356138405333248000157),(2056,633898146602641133520477913256),(2057,633902378470208070085325897885),(2058,8302016732800721682577),(2059,62870636581019528467644549),(2060,1071983718196306103),(2061,9445872500154771898583),(2062,7674777890300112208007),(2063,13577871053491706396720),(2064,9445872513899338244253),(2065,1062975420436652196),(2066,1139547609217957984),(2067,1013429776953188485),(2068,4685771473528129174804678913048712),(2070,67103352950414751847989380),(2071,15089945617330784911409),(2072,77077913371531361771659426),(2073,140754200207561),(2074,139102583947446),(2075,4685981958111478079561),(2076,69823436044574056038678660),(2077,762603104460553606615871422470),(2078,1000293939048493144323872096276),(2080,1139532216055480488),(2081,436900846270332948),(2082,436896997979709460),(2083,2211045119104011747347490360803356),(2084,37783101264017566357430308),(2085,8449626720235536687237),(2086,2292174757820739162940198124306436),(2087,1040457422299799716),(2088,9445881515601102069975),(2089,4685896368824883863572),(2090,1441291535378817055),(2091,2555863416547921549635401885777950),(2092,1139547059999383758),(2094,117108525670534),(2096,8302007721202883371144),(2097,9150544413602230616196),(2098,11807303351597028188180),(2099,1261144240944488477),(2100,77380587633854580723564701),(2101,1148557009174143191),(2102,4686035998005518434333),(2103,5172559208745083154613084496306308),(2104,2576128492272046993798201755557932),(2105,7969930302377963323527),(2106,175929444278289),(2107,1148557009912258773),(2108,1126024165750923415),(2111,267919558568477607174841064820129082938210620164079682),(2112,8302025743299115630788),(2113,215423329935483040475379712004),(2114,9187469457737461080260),(2115,1540298698364862486),(2116,118209782145156),(2117,1585335794821341257),(2119,567041827846181653771925487748),(2120,633902378027459205012183679138),(2121,4612194981816908029988),(2122,1945623766084919388),(2123,1121514519011033236),(2124,139654688219262),(2125,2080894),(2126,279807093676109733194074071113),(2127,17047691390),(2129,68010010372119423368839315),(2130,1076479072627450006),(2131,995412629462950021),(2132,169328347742237),(2133,1013430327178879126),(2134,75264524615086170844102863),(2135,8080646798916378140820),(2136,990910679572979859),(2137,1139547611097391305),(2138,1387137825576951828),(2139,77380144799410672321093833),(2140,1135030266232430748),(2141,5152326320370260086189277071352006),(2142,314470926191647330608160972862),(2143,572025878327336991),(2144,8154433770812566175880),(2145,1139547611097374921),(2147,63140865368411048762361011645593272364),(2148,38388006967746290788991007),(2149,13134590746619634556996),(2150,13134644792563942072388),(2151,1017931177758515355),(2152,68312389455026564260602003),(2153,1387168612170965012),(2154,72846304058987637320040653),(2155,1787969188669833225),(2156,8449626716386238996613),(2157,1010191112170186327141122588703),(2158,1121518367436087494),(2159,3813571725788089097428966604677465285943738412),(2160,508960090381361169),(2161,9298240002968425955524),(2162,623994323798590216689807859860),(2163,9335047910078071242909),(2164,1585336894332993567),(2165,3911029531088892821543),(2166,819708464334503956),(2167,69218862422775455957721223),(2168,8449599694788474675347),(2169,17614238573113873849913672600012554271),(2170,2535605765745977991584529250631724),(2172,8449599695888791535749),(2173,9408839397670124757139),(2174,68010268698602297355378833),(2175,1585320400450560031),(2176,9408979020803647176866),(2177,262470492037476336642019180553),(2178,572025878663118877),(2179,15385147566807795408964),(2180,37783101322569309785497668),(2181,1144046262788145343),(2182,69823399142073764716929186),(2184,116561655931021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2599041 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230c45988a9042d 0x29e470890b014e 0x29a07cc6b51ff1 0x17ac0c088ed094e) (w 0xa040048d4b1bda 0x16c3cb859d11ae 0x92c80840a7810a 0x199c7a6414d8b66)) (q (w 0x1c7c25385830b16 0x2c13780f882ff 0x327416183f10b9e 0x167416085931e9a) (w 0x25ea07cc0050012 0x5ea0cac96b04da 0x1d9c4368125040a 0x5ee0ca80e9155e))) (q (q (w 0x250445682991269 0xb0c0b3817b1266 0x1044445417b9216 0x2dec49988ad126a) (w 0x18cc683867b0432 0x65634f86b504c2 0x9bc1cd8ef116cd 0x6546bc82a708a6)) (q (w 0x235c07c817b02a2 0x17ac888830100b6 0x1400382471dda 0x433c0bf86030656) (w 0x1c7c0a6860503aa 0x12c44358c7f0012 0x35e207cc59d094e 0x52a0a8c6b5099a)))) (q (q (q (w 0x114c2968b25053a 0x433c07c858702a2 0x3bb41958247000e 0x534302860303aa) (w 0x129c38f911110d6 0x167463f80090962 0x21405388ed00b6 0x1e02d87970502)) (q (w 0xf40038dc711d9 0xdc141803b006e 0x265988482800f 0x22aa01bc1a51d35) (w 0xee21e84ed1a5a 0x2e0c78e82031561 0x204c40889e5140e 0x1a8446c85750fa2))) (q (q (w 0x138427884090a72 0x12bc48b840913d2 0x247c2f689231226 0x24ac3508927000e) (w 0xa0c496891d0a72 0x13b45b08a24807b 0x24ac48e803d1232 0xf6141892d050e)) (q (w 0x2d842768e731ae1 0x128c2548919122e 0x247c496803d1236 0x24ac48e8927000e) (w 0x1aea01ec2870506 0x2d842ed8d71170e 0x16e2f684a9122e 0x2162f685db1529))))) (q (q (q (q (w 0xee02d803b1235 0x24642578e87122d 0xee003891f0076 0x1cc4646821d05ad) (w 0x3c9c767405ba08a 0x3c72053c0e501ae 0x16c07cc76713ca 0xe3c3d880a7023e)) (q (w 0xa2448888d9179a 0x246c48b85db0812 0x13c448c84a3095e 0x1b7401d84ed09c2) (w 0x244c143890b007a 0x1c48f85ed1246 0xa0c493891d1256 0x27fc3eb8afc8077))) (q (q (w 0x176c037830b01ca 0x16e0cc891a807b 0x29e14181990075 0x28ec04283311741) (w 0x128c48c84ed044a 0x1c48f80a71236 0xa0c493891d1256 0x16a053c03b0206)) (q (w 0xec05389170952 0xa1c16e403b8506 0x52e6598e42814f 0x1f5c1438f091215) (w 0x247c1838331120a 0x1eda0a6c409000e 0x2a7c275814b1e12 0x1cea0a8c3070812)))) (q (q (q (w 0x291c7218f0b0882 0x204c035806f0f7e 0x5442ba8af3103a 0x54618384090bb6) (w 0x1c0c35580371699 0x2a7c26e8151125a 0x248c489890b16c2 0x2c7c44482891222)) (q (w 0x1024003891f060e 0x246401bc14d050e 0x245c053891b0946 0x3c48e803b040e) (w 0x12a01dc283124e 0x3b5448c891b0bb6 0xec2b584ad094e 0x249c003891f1246))) (q (q (w 0xa1448e403b8506 0x15d20a6c2831256 0x390c61c8c1b10b2 0x1db439e87bd103a) (w 0x1254081852f023e 0x2d8485d86930992 0x40d44968287069a 0x244c003814d146e)) (q (w 0x244401d89271246 0x11541418289123a 0x14bc21d8494829b 0x89451d80850662) (w 0x246c01b892b09da 0x53448b85db0096 0x1c48f8923001e 0xa0c48e803b124e)))))) (q (q (q (q (q (w 0x204c2cc8cca806f 0x11b42ba8d090602 0x38e4223852f0dda 0x34c87640858d3a) (w 0x246c204814d88de 0x34c768811e82f7 0x87423a873d0f56 0x196c0a18301109e)) (q (w 0x1a4c6a2861b2212 0x1374042891b02f6 0x24ac39485ed1d0e 0x1a744918913001e) (w 0xa1c48582891222 0x176c01b89190076 0x249c2048007123e 0x3862042c283123a))) (q (q (w 0xd7c71c846d1afa 0x2e920bdc447000e 0x36ac070817f8e7a 0x2d6c5d78889103a) (w 0x137428f85230a1a 0x29c48d844702f6 0x249c0078085146e 0x2464143890b123a)) (q (w 0x21601d8283006e 0x103c1c3808110f5 0x12445540a787ee 0x28dc0cac92d02f7) (w 0x242c1448911123a 0x696141803b050e 0x6e46828a8b175d 0x33341a684471856)))) (q (q (q (w 0x395c0a641ad8d3a 0x22246c38c41122a 0x29c3e184dd09ea 0x5362978ff2814f) (w 0x137419787f90f85 0x1ac4069814d0182 0x9740c38f1a829b 0x38439e87ab023e)) (q (w 0x1f0c444886717ee 0x11bc26e850f0d86 0x248c48984bd029a 0x11b20a6c91f0bda) (w 0x5345d783172182 0x21ec26e8b40829b 0x5341b9808108da 0x50a0a6c91f0bda))) (q (q (w 0x186c1fb887b0446 0x35145d7831b19a2 0x1a4c225844905fa 0x29c1a88349029a) (w 0x1ca42f681ad1236 0x21448b81a51256 0x246434e82871216 0x247c007891d006e)) (q (w 0x244401d8927000e 0x117201bc2830512 0x40ea042cb61174e 0x17b472640a79fca) (w 0x1c64496892b0d42 0x1c48f869d1fa6 0xa24488803b124e 0x245201bc0370506))))) (q (q (q (q (w 0x165a01dcd871882 0x14c44f5414d8852 0xdc46f41a58d46 0x20944328bca835b) (w 0x10fc0d7c7f71542 0xdc47041b3860e 0x23ac2ed81b2836b 0x17b425884a711ce)) (q (w 0x1a040f482568367 0x6bc78541d18d12 0x6be2f685db060e 0x21940bcc17904ad) (w 0x7863fd8aa10f56 0x1ea44538c7311d5 0x1a0c47e82571732 0x3a42f686bd187e))) (q (q (w 0x83607486ca83d3 0x179c5bf82ff2175 0x834475834d1732 0x41d443c842f13de) (w 0x7a443387bf0e7a 0x6cc0e881af11ce 0x6ce2f6845501d2 0x229a0f4c4ad1fa5)) (q (w 0x7a447e86a1198e 0x23bc2f681b311d2 0x1c01b81ad176a 0x29a0d9c1ad10ba) (w 0x129c34e40a7843a 0x1e5c38c80371fea 0x6cc3cb8b050366 0x40e20d9c03711ee)))) (q (q (q (w 0x40645f2420da112 0x89601b88f6842f 0x415a125cc6906d9 0x3adc7878c3f1eca) (w 0x1eac4f282ef05d6 0x1f7c3eb87bf0e7a 0x10242ed88dd0496 0x3a1c27085ed007a)) (q (w 0x30fc78e905684c3 0x279417782eb1d6e 0x1f7c3eb87bf0e7a 0x1e9408e426d8bda) (w 0x92c083824101ae 0x176c130818504da 0x13842f6803d0812 0x3f9c719424b9d0e))) (q (q (w 0x212440e8f1d0cc6 0x1d9c3b5873d13ca 0x435c46c8bcc84c3 0xbba08dc0d70236) (w 0x20743df87ab014e 0xf408f8f1b1c66 0x2a347a2403d8bda 0x46c01e876704c2)) (q (w 0x3a1c4f384e10496 0x10240cd88fb0bda 0x238447388eb0bb6 0x1c47988e311de) (w 0x242c1408225006e 0x320201ec1ad04fa 0x219c10e873d1ede 0x8fc5bc86bd16f6))))))) (q (q (q (q (q (q (w 0x17b412b8f450d06 0x3d8c1a18e02814f 0x1d3c020803b0a1e 0x19c471835f10f2) (w 0x1cfc5278e328077 0xec83a80690f7a 0x35c070888515a6 0x238c47980d301ca)) (q (w 0x40ba01dcbbf11d2 0x219c71982ef1e3a 0x2a343d58a4f0f6e 0x3e4091424b8f52) (w 0x320207ccf1b0f3a 0x1cf44f28eb71e3a 0x3e4719881d1026 0xbbc175821d0442))) (q (q (w 0x48c78d8e3281f3 0x1ee43de8363149e 0x29c072803b01f2 0x12bc39486dd0496) (w 0x2efc2f688e92066 0x2384475819b11f6 0x1c47988e311de 0xa0411281b3006e)) (q (w 0xf40d6827d1216 0xf639f8e328077 0x42ea053c523196d 0x1be207cc4a9069a) (w 0x43a2125c55d0c7a 0x229c39e83f7103a 0x40c8448d0b0bce 0x239c254834d0992)))) (q (q (q (w 0x3d8a130c8e302a2 0x158c36b85110496 0x23f4381824ba026 0x3c346869304c2) (w 0x1c0c355824a84db 0x3e40a888e68497 0x23a4136824b11fa 0x3c00388e311de)) (q (w 0x9f44858225006e 0x92e01d879f035a 0x6d60d682810369 0x242c01b82970495) (w 0x92e0da81ad04fa 0x239a136c5eb14d5 0x13bc5b98b5b1b8a 0xdc38188e9110a))) (q (q (w 0x92c01d890b044a 0x239a13cc1ad04fa 0x9840a8869301f2 0x238c47788e911fa) (w 0x6d41258a6304f2 0x242c1128037000e 0xec3cf81ad04fa 0x242c01b81d281f3)) (q (w 0xdc47081ad04fa 0x280a0a8c1ad0502 0x41046be846d19f2 0x54438190331b72) (w 0x1c07c84a3088e 0x221207cc03b006e 0x443407888e71eb2 0x32dc6be846d041a))))) (q (q (q (q (w 0x54622384a3001e 0x293c5ad813911cd 0x54426e86c310ca 0x23ec5df85ed11d2) (w 0x89401b800711de 0x3e401d827d1216 0x3d6c4734139835a 0x21948198151149e)) (q (w 0x2efc2f686bd11d2 0x23bc47e88fb0d42 0xec07c81390e52 0x1c13e82811216) (w 0x8940d981ad006e 0x3e61fb85e68077 0x17b44e789e5161d 0x6cc01d88ec8273))) (q (q (w 0xa0c4764037806e 0x168c368403b923a 0x21414581e10096 0x247c491890b16c2) (w 0x1b2a025cba7087a 0x23bc4738f110ece 0x1c15a80e911d6 0x1c7c13e890b1c46)) (q (w 0x292c14180370076 0x21601b803b0e3e 0x2120a8d053114d 0x21601b803b1b92) (w 0xdc0d6c71f1495 0x12c3cb41b38076 0x372448c891b206a 0xdc38f8e231696)))) (q (q (q (w 0x21400381b30076 0x1722025c0851626 0xb3c165903b14ca 0x3a141754085890e) (w 0x1cfc39d838f1e5e 0x27b404280e501ae 0x138429c8a010d42 0x27b45164085994e)) (q (w 0x393c10187c10ae2 0x216c50386a10a72 0x2142818865149e 0x15d41fb8de4810b) (w 0x2de43de85eb149e 0x376c29782c705d6 0x2144968cb10e16 0x244c01b864d0b76))) (q (q (w 0x12c003891f1246 0x244446f82871216 0x3dc46af41b39696 0x13c40c389e1149e) (w 0x2d143be87b50f7a 0x376c29782c705d6 0x1a84351892d1962 0x244c01b81b30d06)) (q (w 0x12c003891f1246 0x244446f82871216 0x38fc44441b39696 0x6520f0c0f1036b) (w 0x6cc48d84a319ea 0xa1c4858bbf1232 0xdc46f8b4b1222 0x108c5d741b38096)))))) (q (q (q (q (q (w 0x6e446f42038832 0x327c18b8baf1cbe 0xdc25482031ac6 0x242a112c91b122e) (w 0x23440248b551886 0x312c11284cb1156 0x1cd4488804b08aa 0x12a467a892d0d42)) (q (w 0xdc0d989171236 0x22ac1fb8a32844b 0x13b41a6839519ba 0x1f8c2b2424b9232) (w 0x15ac003824b0406 0x24b439a89110096 0x245c48d84a919ea 0x89611280370366))) (q (q (w 0x8cc10181b9193d 0x1254349844d1f5e 0x12a41a682250936 0x6cc48b80371236) (w 0x2ebc18b8918844b 0xe1c1988349048a 0x3cec42042338712 0x2a844f08a0710ca)) (q (w 0x13b421e84590fe2 0x83a125c5390d42 0x397c1fa81b900ae 0x246418b8baf0c66) (w 0x16ec1bf83010496 0x80c1198007123e 0x24441128cb1125a 0x6cc48b864d0e6a)))) (q (q (q (w 0x2cca107c0370096 0x11c423a843b09ba 0x78417d42618a72 0x91448c8261005a) (w 0x83c198805906e6 0x14e435088cb0466 0x12c1128cb1125a 0xdc0d989170406)) (q (w 0x41c08687d283c3 0x92c694830f1c62 0x2464276843d048a 0x1cd44888917095e) (w 0x281c5db420f8a72 0xfdc2b7881113c2 0x92c198830d19ba 0x2464276843d048a))) (q (q (w 0x14e448b891f1246 0xe1c33585d0848b 0xd4414580790356 0x3104196839f01ee) (w 0x232c003850f141e 0xdc81983950e6a 0x6ae0da8449122e 0x78425e8395048a)) (q (w 0x24b43508539041e 0x1c48f85bb1962 0x19340d987351222 0x6d6112804b006e) (w 0x6d429781ab0095 0x1c2c49686a1095e 0xdc0d989172066 0x6c45ec86768357))))) (q (q (q (q (w 0x8cc02b81b9168e 0x157c10186331cbe 0x1c2c49684b30356 0x15ac0039033095e) (w 0x6cc48b86b90096 0x6d41128477006e 0x2efc589890a80af 0x15e02b89190096)) (q (w 0x51602b81451255 0x32c20d5c1951221 0x242c5a581ab0ab6 0x246c02588df050e) (w 0x2b520d5c037028a 0x12242e88baf036e 0x237c65886310aba 0x3aec0a287171236))) (q (q (w 0xdc02580571256 0xa1c48581950356 0x12c5a5891111be 0x74a0a2c28300af) (w 0x238402588c7201a 0x9f44858281028a 0x25ca0d5c03700ae 0x23ea0d8c5110a4a)) (q (w 0x23aa0d5c1450356 0x128c15441b3828a 0x1a740a2804b0366 0x15c13e890b0356) (w 0x40cc04288e68367 0x238c47788e911c2 0x193400385bb11e6 0x6cc5df86a1028a)))) (q (q (q (w 0x9f448582810356 0x1e01b804b00ae 0x2a42042c145114d 0x85c5b4833107ee) (w 0x15c3188ddb1532 0x6cc085853b006e 0x51447e804b010a 0x15a003c007001e)) (q (w 0xdc003872102e6 0x5ce13e8bba810b 0x6ae13e8f791215 0x51404280570096) (w 0xbac53689ca8097 0x12c1bd8056810b 0x1e01b80070e16 0x3a42f681d1035d))) (q (q (w 0x12e29887ec806f 0x15e22384a308d9 0x51600590a719a5 0xe1a0d7c2231481) (w 0x6ce1c285d111b6 0x36420dacb83218d 0x5448a41b78c7a 0x14640dcc00b0022)) (q (w 0x78622490ae83a7 0x17b488385a50271 0x2f845f8413993ca 0x83e2928a1a8407) (w 0x23a210bc5250269 0x2be2112c8e7060e 0x409c2f342338e06 0x105c71a8da2848b)))))))) (q (q (q (q (q (q (q (w 0x2c62b424b8842 0x15402f81b28017 0x6ce2f68b7880bf 0x2cc05681e5012d) (w 0x2b60b3814c812f 0x2b45e98da70371 0x10a487e414d82ce 0x2e008800a83cb)) (q (w 0x3b9a130cd4f11d5 0x1efc79642798c46 0xa06526857084fb 0x39ba142c4cb0371) (w 0x39403786c71646 0x143428f81b8850f 0x48c06b90d68513 0x3a43b389f68517))) (q (q (w 0xa6686b8122852f 0x2a9a150c283122d 0xf9c5ca42a58e1a 0x3efc6eb86f90722) (w 0x3c845048c3e854f 0xad682988bc8557 0x2794883845704ad 0x3d2450f42bd951a)) (q (w 0x3bec27b8c091e06 0x17542f686c31e3a 0x198c1d38f028583 0x1a845bd42c38cba) (w 0xa961529098858b 0x82c0e485e31ad9 0x10b466e8b650c32 0x1f3c0ec8f2e85af)))) (q (q (q (w 0x33ec7708d730cba 0x33f450388231092 0x285442d886110c6 0x1874688859b0ffa) (w 0xb7635085d50bda 0xaf2099c7190265 0xaf62f689e517aa 0x3b82171ce5d1179)) (q (w 0xbce1688e5d14da 0x1c49082f99156 0xa0c0d682a5124e 0x1a720d6c2a10f2e) (w 0x12c40d682a58e32 0x21ea0d6cc9b0542 0x92a150c92720ea 0x37346b483890896))) (q (q (w 0x38d4716430f863a 0x3acc7ed431b8372 0x22ea193c4230632 0xc048654329800e) (w 0x17c40c28bb08657 0x1a0c5a8432d8442 0xd5645288ec865f 0x2b342408e75100d)) (q (w 0x1c4788337087a 0xdb4074885c86db 0x5242918bda86db 0x27f43cb88f71fea) (w 0x2acc40288731806 0x239c00388f108ee 0x3d8c28d80ac86df 0x2b62538da717a6))))) (q (q (q (q (w 0x164421085511ec5 0xdc668784a50b2e 0x1ab428680c108dd 0x229c5eb8d3e8183) (w 0x1c64476871b11c2 0x1c478871711ee 0xdce47d870311fa 0xdd643a88351e61)) (q (w 0x11b2158c2b11215 0xdee1cb83799106 0xe5e00385531f7d 0x239a1ddc8d511bd) (w 0x17cc1a243cf87b6 0x1a0467643e98bda 0x1484250847887eb 0x10d634784708823))) (q (q (w 0x16a221fcea70489 0x3ce2220c5f11f8e 0x2ea41d4444d81d2 0x114607a8ebc8753) (w 0x23c4229c00711f1 0xe248258d3088af 0x11b4225869306fe 0x12c447c4459863a)) (q (w 0x119e19b8dba88c7 0x36dc7648b750f65 0x132c1a14479888e 0x1f62578d7d00fa) (w 0x11e423680551d8d 0x30ac7b18d4d062e 0x128468284470942 0xb444438a9c8687)))) (q (q (q (w 0x238484488a700fa 0x14bc2508d4d088e 0x23f430e83bb21ba 0x23e400388f10686) (w 0x242a03ec33111be 0x36ac7b140f781ee 0x59c05644799c16 0x12062aa90ac815b)) (q (w 0x3d8c242c4271555 0x1bea247c557189e 0x2e6a248c6391bce 0x1c2c5b782a98552) (w 0x12d619188ee8967 0x272a25ccb21114d 0x229c168854117ae 0x23ec25988fd0993))) (q (q (w 0x5ca259cb7d11c2 0x23ea0b9c8df09da 0x1a8425c44cd8552 0x42d410e881a8973) (w 0x1ac3df87ab05de 0x15d4662881d00de 0x239c77284090a5e 0x238400388f311c6)) (q (w 0x281c53b44d196fa 0x1ebc351885b1586 0x71c0948a810d86 0xa4c10e86570ca6) (w 0xff415b82eb05de 0x646d6852f0ae6 0x87455887570112 0xbac83a82ef0526)))))) (q (q (q (q (q (w 0x2aec09e8b290f6e 0xadc4428a7f149e 0x15c26e85211202 0x23cc47184d1062e) (w 0x34c1d18391118e 0x238425184471b6e 0x23dc2668b9b16fa 0x2b4a044c8fb0966)) (q (w 0x175c47744b3895e 0x11cc2b68323086e 0x2f3421d86bf21ae 0x236474a8483210e) (w 0xcdc1d188f311c6 0xc8c26344d19d02 0x1d9c0c38a8d11de 0x435c07286c7057e))) (q (q (w 0x238c1c78bcd1e36 0x12d2263c3a311e6 0x10ec17a84730bae 0x134426389c507f2) (w 0x12cc4738e810a42 0x3b0a17ac00711e2 0x435c36344b589c2 0xe3c5e68f1b09a3)) (q (w 0x135e29b8f7089a7 0x135c5e684d30531 0x219c432873d149e 0x23cc4718e8105ea) (w 0x239c19b84b50746 0xbd600388f10966 0x134e08f811b0245 0x135c2698107098d)))) (q (q (q (w 0x278439e89e51022 0x12d417a88070ffe 0x238c25988e7066e 0x1c47883a311e6) (w 0x3b6c00d89d885eb 0x32fc55d810d020e 0x204c53f811f024a 0x38459489010ece)) (q (w 0x7dc86f44b389ea 0xbac1778689047e 0x1ef412b906509c2 0x1db45468b2913c2) (w 0x1b2c263c7670eca 0x12cc44282f501a6 0x1c47888f311c6 0x23ac5be88e10746))) (q (q (w 0x22604488fb1736 0x13320b9c17311f5 0x132447040898112 0x56479e42f596fa) (w 0xbbc09e8221059a 0x29fc47b82eb18da 0x240467a87b71026 0x14ac26e84bd1652)) (q (w 0x242c07a8d7d110a 0x2fc08a8d510f66 0x34c2b588f311c6 0x237c5be844711c2) (w 0x22417a88fd114e 0x11e447d817311d2 0x23a422382f511fa 0x45604488fb02e6))))) (q (q (q (q (w 0x14ec46f8ae710b9 0x229c06988eb0216 0x131c2788b2882e7 0x128c15442f58ece) (w 0x45647d8173022a 0x5ce20285f30f85 0x1ac470580c90f65 0xd0c2cf8f63069e)) (q (w 0x111c7238c2b063e 0xe6c2ad8df48193 0xd0e2048bce8553 0x1c47b8ca516b6) (w 0xcc42518cf511ce 0xaa47b1844713be 0x3241808cb709ba 0x45426684a3212e))) (q (q (w 0x23ea044c0070112 0x13745be88e10972 0x23f408a84cd196e 0x15ac08040898112) (w 0x11e66958b328193 0x46e573811b13ad 0x2d8a25cc4c70249 0x3d52263c6a309c2)) (q (w 0x2d1458c81ef03b2 0x10f469a810f01ba 0x347a06ec4ed0f4e 0x23dc18088ef0baa) (w 0x67467a84750fd6 0x239c4e789e5095e 0x22c241811b0ffe 0x23cc47184dd09e2)))) (q (q (q (w 0x131c127800711e2 0x43e57380e501ae 0x42c0878d2b1a59 0x23cc29d80dd11d2) (w 0x238402488fd11c6 0x3764538b9b16fa 0x431a087cef715ad 0xbbc0fa88630442)) (q (w 0x31543db882d104a 0x46e2ea85ed0272 0x4e62fb84070f85 0x45404480dd11d5) (w 0x432445340dd91f6 0x1a0c5ac411591e2 0x384832419d96aa 0x1fec4338b8a83b3))) (q (q (w 0xa4c0aa8c80880f 0xbbc175811f043a 0x4f439e87bf056e 0x93c12644c98efe) (w 0x3ee12780fa849b 0x242a07fc24f01fd 0x63c485426584ca 0xa3e127828e831f)) (q (w 0x65a146c24f0519 0x93c0cf4197849e 0xaee15d890a833f 0x2eea15cc2b91215) (w 0x93c3f444cd849e 0x135e580890a89a7 0x242a26cca111215 0x37fc48544db9aa2))))))) (q (q (q (q (q (q (w 0x147e1278e108a07 0x3b5a07ec24f01f9 0x93c4844527849e 0x15867c5890a8abf) (w 0x40120cdc24f0335 0x93c5884565849e 0x15e61278fb68adf 0x3d422bed0b11215)) (q (w 0x337c485457f849e 0x162e1278ca28b07 0x9a2156c24f0559 0x93c6e14269849e) (w 0x16661278e7a8b27 0x242a127c24f211d 0x7c12f45a39e0e 0x395c17e425f8042))) (q (q (w 0x1c4b745a58896 0x1f447f745af92ee 0x143c29081b88b97 0x17963df814a8bc7) (w 0x1bfa2f3c0810c5d 0x1ada2f4c7011e86 0x9c670e8d8304e2 0xd7c0d680071fea)) (q (w 0x17de3868a4a8be3 0x41ac31e8e7f1771 0x1fbc752831a8c23 0xfb41c8901b0aae) (w 0x41ac38384a51b06 0x99c3088d832002 0x26f438383e1001e 0x438c6cd431b8bee)))) (q (q (q (w 0xc6c35c90e487c3 0xe222fbca750956 0xe0204bc0970872 0x179c1f789a50656) (w 0x25e4cd89b7012e 0x23e404b907510fd 0x219c43087bf1046 0x163c26e86d50d86)) (q (w 0x266c2f68a750956 0x11ba04bc93d136e 0xc7c36a832b8b4a 0x12ac1c4862f11f2) (w 0x212c224846e87df 0x12ac53a84398daa 0x13f4274811a8b4b 0x432c41288630d86))) (q (q (w 0x27d4238411b8bda 0x11d41c0858907da 0x16941e6811b0602 0x25c0b683ef134a) (w 0x254c4d584ab001e 0x266c53a8559136e 0xc6c49e889f0bee 0x2860508566812f)) (q (w 0x13743418a170af9 0x2a344f286c30d7a 0x1e44aa90750f6e 0x28443f88f900fe) (w 0x227c4cd85ed0956 0x105c21c411b927a 0x29d4255811b012e 0x25e18d89b70bee))))) (q (q (q (q (w 0x273c865832b1349 0x17b483a88f90f6e 0x24f423a83011b0e 0x12ac28b8e6310fe) (w 0x3c04b8a750ab2 0xc6c4db85f71336 0x212c3738928812f 0x1b0208dc71514ea)) (q (w 0x2694865882510c6 0xb6c7ab81b70d3e 0x13742f683011252 0x15644cd811b120e) (w 0x1d6a08dc71514ea 0x1c544db811b086a 0x25c53a85590956 0x7a404bc5f70636))) (q (q (w 0x47459487668237 0x2bc13b80670206 0x338c323820b0422 0x23820dbcecd1c76) (w 0xb1c47b88ef0366 0xd7c0d681b70dfe 0xa9c34f869110ba 0xf1c1c884dd000e)) (q (w 0x1ae41cb852d0842 0x3cda0d9c4b10e1a 0x6cc0b641b7882e 0xe5c0db858d0b2a) (w 0x23a20d9c70d0962 0x155c45388eb1dea 0x6b442e81b30a5e 0x30c83a41ad86be)))) (q (q (q (w 0x2b0416040c38446 0x424c0c2868304ae 0x175415e8845105a 0x47474885c08367) (w 0x40ec5e083d70f1a 0x1af443387ab1d62 0x17b4177821d0366 0x424c0c2859b01d2)) (q (w 0xaf441687670f6e 0x3fc42cb41b38baa 0x343c2528fbb17a6 0x127c223837883d3) (w 0x2fc6df902c8423 0x155c2238ef310aa 0x25a153c49f0ca2 0x30147228955017e))) (q (q (w 0x25e22385570ca2 0x5ca15ec1852125 0xee442542c189e2 0x349456742db8996) (w 0x361c831431b89ea 0x111c16d846c8657 0xb6e2508385068e 0xde662a8ac51785)) (q (w 0xfbe22384a11855 0x5e206ac0d513f1 0x261a0bcca8d13ca 0x105e297855716ae) (w 0x259408e80bd21ad 0x261c3288c4b0206 0x8847aa84171ede 0xbac177876703a2)))))) (q (q (q (q (q (w 0x178407081790f6e 0x1a844df89530f46 0x219c36184f51326 0x3eac4bb8a170f56) (w 0x1c4452240bd8d06 0xbac16380bd136e 0x1a7c07081790f6e 0x219c36184f51326)) (q (w 0x26fc3418a170f56 0x3dbc4c340bd8d42 0x1a7c38886fd0aae 0x345418b8f5c83a3) (w 0x105e25585570ab2 0xcc1c0809706b9 0x191c05781c9184a 0x164c20b87011c76))) (q (q (w 0x12ac08d842f0ace 0x2a041e68d3d12ca 0x23e483a822110fe 0x2f44d281d1136e) (w 0xb1c4168767026e 0xbac17781f70432 0x1a7c07081790f6e 0x1a94351867f0bc2)) (q (w 0x26fc4a984fd09ba 0x1b0c27a89930d42 0x25dc50b87ab10ce 0xce45f86831f56) (w 0xdfc2c9802d05f5 0xc3c6ef844b0496 0x25e6e68d69063a 0x111c18b90851279)))) (q (q (q (w 0x72682988be817b 0x421406981d1937e 0x155c18b8a75017a 0x15f475f90a30a5e) (w 0x235422384a50026 0x12942238a668027 0x111c2528d7c817b 0x12942238c87122a)) (q (w 0xe8424c40138026 0x3e5c7e681172156 0x2f40098447094a 0x1adc85580148027) (w 0x4c05e84a5017e 0x4e22384a508de 0x6e200ac6a11dc5 0x144c28384471f2e))) (q (q (w 0x76c30540138026 0x1ac42ad86f8817b 0x3bcc6e98ea28497 0x373a187c0131822) (w 0x42ac44143a18472 0x111c24f8ea31b56 0x1086003893c882f 0x2b921b4c55706d1)) (q (w 0x165a21cca8d148e 0x24a283cbc91cfe 0xa0c48d4035806a 0x63c2dc409391d6) (w 0x15f670f83888a5b 0x78e59a81e30ce9 0x2ca22cbc3b90a55 0x106c61345a589ea))))) (q (q (q (q (w 0x3e1c300827a8b83 0x14e488245e78a56 0x40cc4df89bd113e 0x17de333866d0df2) (w 0x17de2fb81bf2045 0x264a305c093130d 0x10b430585f7119a 0xb4041856f0936)) (q (w 0x132c28684cf1b36 0x10c420c85e70892 0xe141bf83b9085a 0x27ec2f345f7863a) (w 0x182e700831d185e 0x8c401c8235032d 0x3882118cfdb1a42 0xb404142358e4a))) (q (q (w 0x16542cc816b1b36 0x10b418e8d15046a 0x19ea0b5c725107a 0x366a054c5950152) (w 0xc7403f802d0b32 0x16660de8196846b 0x227c4df8c3d0635 0x2dbc12589bd1326)) (q (w 0x16e41fb86670cda 0xb401c857d0712 0x92e0098e47063a 0xbec6d68ebf1251) (w 0x92e723800f0496 0xc6e7ed818120d9 0x472118c7130461 0x4f40ce815582aa)))) (q (q (q (w 0x1ea43bd893d0eda 0x22fc8548a390462 0x137418d909b19ea 0x3f6c0c08e4701a6) (w 0x165c1c480670a56 0xc74009860b0996 0x192c19381968463 0x264a18dcfdb19ea)) (q (w 0xc6c4de889f0462 0x165c7ed8389005e 0x182c12584cb0a56 0x17dc18e8013069a) (w 0xe4452e835c8463 0x219c2f586c28497 0x42a40de87ab0cee 0x8d41f686e5032e))) (q (q (w 0xc747f4835d06ee 0x227c11885f709ba 0x35e20cbc9bd0302 0x11242678d9b076a) (w 0x65c1a486d50bce 0x65e11885f70496 0x3fa437285990ced 0x66c650803907da)) (q (w 0x27ec4a3860120b2 0x261c2fb831d032e 0x16fc4df40398462 0x17ac10c866f058a) (w 0x21b448688be832f 0x1c445948033137e 0x20a0dec0e109ba 0x6f433d80a9032e))))))))) (q (q (q (q (q (q (q (q (w 0x42e41f6816b127a 0x26f42f58377046a 0x16e47f48d1506ba 0x261c01c904f1ea6) (w 0x17dc18e800f113e 0x1c7c81940398462 0x180438b86728153 0xddc1f680a92172)) (q (w 0xe40038fe906ba 0xe618e85f70462 0x1e45ff883d0a55 0x366c4a3824f0d26) (w 0xe4002859304d2 0x412c07d4039863a 0x11b423a86930896 0x4201cc31d0072))) (q (q (w 0xbf45ff80791bb2 0x310434984490a3e 0xc74007846d16a6 0x106487740a98072) (w 0x112c005851f05fa 0x41ca0b5c31d001e 0x20a008c0110832 0xdfc56f8431037e)) (q (w 0x3c417d82ff070a 0x44007816b1b36 0xe405485210a1e 0x8d42be4083863a) (w 0xe4054850f0106 0x15841cc4039863a 0x784349800b0022 0x3c07b8ad31b36)))) (q (q (q (w 0x20e18e80390b06 0xdfc236842d0bcd 0xbec1c9839905fa 0xc7401c8583001e) (w 0x108c6e840838106 0x1a4c26c40118022 0x4404140a98ac2 0x4601c80a9063a)) (q (w 0x1a7433682650b71 0x14b433885a28107 0x20c02c806311f2 0x3c054839f1ba2) (w 0x442248d9b0b06 0x23b2041c31d0072 0xfdc092873d19aa 0x20c1c2806700f2))) (q (q (w 0x13746cd80d31b9a 0xe7c6e8844908da 0x160c00780a90022 0x179a008c31d0072) (w 0x2a01cc5230a1a 0x4072005c44b0892 0x2652041c39900f2 0xfc401c406180c2)) (q (w 0x2a0c3828e130ce6 0x12ac18e860119e2 0x11240b540398022 0x219452787228153) (w 0x3ed447c40f78d86 0x44257816b9252 0xcc439e8ffa832f 0x6f62b88009103a))))) (q (q (q (q (w 0x15c440e87ab2151 0x227c01c89bf0a72 0x416429181810832 0x12ac4c9831d1ea6) (w 0x4425084af130e 0x3da01cc4dd032e 0x264c18e85b90bd6 0x137425089870956)) (q (w 0x442578039137a 0x6047d181ee83c3 0x137401c89bd03c2 0x12bc4c384ab1326) (w 0xe60cb80110942 0x12840f0cfa3130d 0x4425584af1326 0x8c67ec8ae683df))) (q (q (w 0x4364147423581a6 0x394c75a8bff0152 0x261c18e81ef046a 0x65c25780390942) (w 0x12bc3a940398022 0x12bc47c80390022 0x3c46f540118022 0x1de03b85c08073)) (q (w 0x2a64f08a0714bd 0x261c29d810b0379 0x137418e80f11c8e 0x381a0cbc5171326) (w 0x391c4c3810b18fa 0x6f628b899309ba 0x6f40f7c0f51851 0x41120cbc067032e)))) (q (q (q (w 0x43c40f74235881e 0xd456f424b832e 0x92c75a8135173a 0x28418e819721e2) (w 0xd645f839b0722 0x7bc18e81bd08e9 0x22fc01a837d0072 0x3c40f7403580ce)) (q (w 0x1e42bf82b08143 0xbc1e4895502a6 0x3ad40058adf0b62 0x178c878831d1ca6) (w 0x178c87881ef006a 0x43842b34035806a 0x3ad209ac93d09ba 0x264c09a90f103de))) (q (q (w 0x444db831d0956 0xe45078c28826b 0x2bfa09ac693026a 0x30a487885210a46) (w 0xc7409a8adf005e 0x14ec429402f8022 0x19c72389870216 0x444db840f117e)) (q (w 0x5a44c9816510fe 0xbe050802f006a 0x38445f82350acd 0x444db802f113e) (w 0x36ac142403582d6 0x359c81183c5189a 0x2fc0df84a1088e 0x391c01688f91852)))))) (q (q (q (q (q (w 0x30a201ac035130e 0x34641f0402d805a 0x12ac18e802d1b7a 0xb601a89930022) (w 0x384480876d08f5 0x26f423684dd00ce 0xbc44f844b1c2a 0x12ac18e802d0b06)) (q (w 0x3ca2016c0351326 0x38ba017c9a50b3a 0xe2201ac5390c3a 0x264c2558dcd036e) (w 0x165a050c02d063a 0x45a09ac3811a0a 0x3efc05f872d04fe 0xe2416d8597189a))) (q (q (w 0x391c250834f069a 0x15ac0168011063a 0x5cc25940bf8142 0x128405f8134822f) (w 0xc7447c8117130e 0x26ac4a98011136e 0x2842b5816b005a 0x2fe09b84dd137a)) (q (w 0x2d8c263821d21e9 0x24f415b8fa31632 0x5cc4d589530ea6 0x28400889b7137a) (w 0xf341f7898711f2 0x137405f889f0bc6 0x45e1a38384817f 0x269401a89870942)))) (q (q (q (w 0x26dc18e8aff0b3a 0x13744de80a1005a 0x442f180bf137e 0x30f479040358a42) (w 0x2b3c42d8a07005e 0x2fc4df8035113e 0x28400889b7063a 0x1a04599402f937a)) (q (w 0xcc44de8fa313d6 0x3d46a188f8806b 0x13d444f90f1122a 0x37742f58351006a) (w 0xc742ce8aff0b62 0x261c4de8011005a 0xd6050802f1ace 0x27845528b1b08f9))) (q (q (w 0x2fe29b861f067a 0x1db45278c2d0079 0x3d47cf88f8807b 0x43c4008804112aa) (w 0x748264135805e 0x42c3cd89d51522 0x2f14696401d8a76 0xf20a9c4f10be6)) (q (w 0x2201ec8051c92 0x26f419f81351d3e 0x14ec0858035134a 0x359c4c380a1117e) (w 0xfdc1c14135805e 0x276419880e5208a 0x54c5e68135003a 0x26ac4a9803d10ca))))) (q (q (q (q (w 0x35d429d816b005a 0x26f445f810b1f96 0x359c4c38011136e 0xd44d280a1005e) (w 0x22fc29d816b1c1a 0xbc6b389870142 0xbe07289d4803b 0xcc41c183f72085)) (q (w 0x284072802d005e 0x4f2017cfd902d6 0x97201ac5711442 0x1de4546813b0046) (w 0x2847d1802e826b 0xd1c2b78e04805f 0x359c25090590a46 0x6401789871c8e))) (q (q (w 0x740b5802d063a 0x128408b9058805f 0x74016831d1ace 0xcc47d18008822f) (w 0x54c016838282a7 0x28408b898709ba 0x54c1fb8a1c82a7 0x1374291889f01c2)) (q (w 0x54e00e816b0142 0x3ae44398ea91985 0x11fc6948811100a 0x3f2c29c861d0152) (w 0x3c86c808282cb 0x3cd40dc88f9063a 0x1dbc2ba887f07ee 0x7400889b70142)))) (q (q (q (w 0x240c75a84bd1022 0x381c6a38fcb01a6 0x22fc085853b1ede 0x115409b852321e2) (w 0x1ae44d58953063a 0x269400889b70142 0x45c4c3801d0336 0x20e0b588110eca)) (q (w 0x49483a810d2105 0x20c44f80e1023e 0x5ac4a9835f127a 0x26dc08b8987005e) (w 0x20e3b287b50022 0x5a66c58f1b023d 0x24a461b89bf0a72 0x5ac4d5895301c2))) (q (q (w 0x45c4c3802f003a 0x1d9400889b70142 0x5920b9c0831022 0xff448184431fb2) (w 0x26fc29c85710aea 0x20c0b9889f1aae 0x26ac4a984551022 0x444db80a10d72)) (q (w 0x740b5819b134a 0x2a2041c117130e 0x172a054c5390c3a 0x2a3440e825d15da) (w 0x1cc43b3873d0442 0x41120b9c0e1023e 0x10ec2028e5301a6 0x276c72c847f0116))))))) (q (q (q (q (q (q (w 0x54c02588bf0a76 0x26dc050802f1356 0x740cd89a50022 0x20c4f08117130e) (w 0x45c4c38fd902d6 0x45c7ec89868107 0x227c2918e5282a7 0x47c0b9843b01a6)) (q (w 0x1cf40a98fcb08fe 0x16845fb8575103a 0x1cfc00889b71356 0x39244a9802f1cb2) (w 0x14bc00e819b134a 0x28408b89870106 0x22fa0a9c16b127a 0x27840a981739d5a))) (q (q (w 0x419a0a9c117130e 0x227c6c5881d0e7a 0x1cfc0a980c91aae 0x254c4f08e491cb2) (w 0x26dc050802f1356 0x5ac0cd89a50022 0x14bc08b8987003a 0x3840b440c98106)) (q (w 0x12f40dc4153913e 0x115409b8f351986 0xe0c1f581530d72 0xbc01689ab12a6) (w 0x15c43b2801d02d6 0xfdc3b7887f1d72 0x324408857507fa 0x20c2978117130e)))) (q (q (q (w 0x760508011136e 0x23b4016c0dd11f1 0x20e7968db2805f 0x23840418e5d11f9) (w 0x20e45388f916fa 0x2862a3854f1da5 0x32647c84a31d75 0x2df4470804909b5)) (q (w 0x29547c6411791f2 0x137447b840902a7 0x150408b8cb70192 0x2df4470800711e2) (w 0x32647388a711f2 0x136c3d9856f1a75 0x1c6da8ef308a2 0x5a647c84a3088e))) (q (q (w 0x3240cbd07711f9 0x32647c816911da 0x23ba0b4d07711f1 0x150408b812b1b36) (w 0x23b403e816911fa 0x324861801311ee 0x2df4470800711e2 0x229c47c84a3088e)) (q (w 0xc7403b90408193 0x33cc47788871ace 0x23f403e861d0256 0x4c0b488f711da) (w 0x238400388f12186 0x36fc29788a716fa 0x111c47c84a30192 0x1f62048df680ef))))) (q (q (q (q (w 0x187403b82d111ce 0x14bc00388f111ee 0x111c25180c91b7e 0x229c47c8b7d11c2) (w 0x98c730837a80ef 0x128c223807711da 0x237a03bc0c911f2 0x23bc09583311ade)) (q (w 0x1c47888f700ee 0x14bc4538b7d11c2 0x23e425180c91b7e 0x23e42518ebb088e) (w 0xd5203bc8f9032e 0x23e403b80890946 0x238485f88a68193 0x38e426e80c911f6))) (q (q (w 0x1dc47c8b7d118e 0x229c1688084822f 0x2df447081170a5e 0x23e4064807711f6) (w 0x32617988a680ef 0x1eac18a88671705 0x81421b41178d42 0x239c652841f066e)) (q (w 0xfdc6f881b71ec6 0x23c438c81330b1a 0x42c47c84ad000e 0x4ce453807711d6) (w 0x5a643c82050819 0x59c4428add1735 0x239c652833702d2 0x42c47c800711e2)))) (q (q (q (w 0x5a647b807711d6 0x1634179870d11f9 0x238400388f1085e 0x16320cbc8fb16fa) (w 0x1c347df81bd836e 0x65c4438a7111fa 0x23dc09988fb02d2 0x23ac5be88e1000e)) (q (w 0x229c47c84ad00ee 0x5b41b783548267 0x1c7c747858d0866 0x23ac5be88e10266) (w 0x23e4256856b00ee 0x2fcc4754133914e 0x2df447088fb00ee 0x1c6438688fd11f2))) (q (q (w 0x23e425681330b22 0x12b44524133914e 0x238403b88eb17e6 0x145447d88f916fa) (w 0x381a099c8a70266 0x23ac453808314a2 0x231c57c84dd00ee 0x4cc47680dd0e06)) (q (w 0x6ac46f408391f2 0x23f447c8b7d11c2 0x20e09988ed0106 0x402099d0c30291) (w 0x1a7447c41018e06 0x12bc04180770202 0x23e4812856b11f2 0x42c0a790248203)))))) (q (q (q (q (q (w 0x23c4041852f114e 0x40447388f9000e 0x19ca080c07711d6 0x2f6c82083e507e2) (w 0x23dc38b80830c02 0x23dc09988f90202 0x23e403b88eb0202 0x37471188ec8203)) (q (w 0x1162099c10111f2 0x4cc2bd8581095a 0x23e408080dd11da 0xaac47b41498106) (w 0x4cc38688fd0e3e 0x20c29780dd11da 0x1c478810111f6 0x5241e7416991f2))) (q (q (w 0x23f447b816911de 0x23b4099870d0e3e 0x20c297810101ba 0x1c478807711d6) (w 0x324470407791f2 0x229c4438aee8107 0x3e3445340c982ce 0x229a099ca070203)) (q (w 0x40443a87bf1cba 0x2f6a0a4c3bb11c2 0x22447641698e2e 0x292c47340899b92) (w 0x23b421e871f1386 0x5a404480dd11d6 0x1dc474880111f2 0x272a0cbc14911ee)))) (q (q (q (w 0x65c43788fb1af6 0x65c0b488f8832f 0xaea0a4c14911ee 0x1b8479f868313ba) (w 0x5260a48b90832f 0x15742ad860d1ec5 0x3741198ff51436 0x23f403b88c711f2)) (q (w 0x3d8a0dfc1490357 0x16341f18dd719ce 0x155c6e484a720a2 0x8d62dd88f903df) (w 0x8d4125c70d11f1 0x6fc476814911fa 0x93e07489f6846b 0x292c473836d11bd))) (q (q (w 0x23ac47c82658e1a 0x23f40df88ed046a 0x52603b88e90292 0x428a0dfc2cf1e95) (w 0xdfc3d98cd70632 0x12940db82450406 0xd342ce88c71d4e 0x5260a484568407)) (q (w 0x229a11ac3fb0cb5 0x1bd41ad42698a9e 0xa16253827f96e2 0x1c6413190150b19) (w 0x3b9c54088fb0746 0x21e40ed88a70a8e 0x23cc6f986610cb6 0x23b4253852f11c6))))) (q (q (q (q (w 0x2382147cb7d11c2 0x1efc158cb7d05d6 0x2df44708d7b109e 0x229c17988fa85b7) (w 0xa3c1fb858d0e32 0x129c470826905b6 0x16b447688f916fa 0x18742ec81490a5e)) (q (w 0x23e2134c45311e2 0x31dc43a87bf0562 0x229a147c8f10c3a 0xe72147c28f05a6) (w 0xb6c10e8c471572 0x16844718b7d11c2 0x23e40e2845311e2 0x151c47885d90806))) (q (q (w 0x9a445382d50a9e 0xac60a48453051e 0xb6c169c21d0cc1 0xac447c8b7d11c2) (w 0x176430e828f04d2 0x222134c45311e2 0x339c805408982d2 0x5a634784950b1a)) (q (w 0x9a447b808911f1 0x20e5be808284d3 0x23dc22988f106e6 0x11dc130869d0112) (w 0x6ac044c8f904d2 0x114c38681ee8357 0x6ac476808911fa 0x994475408991f2)))) (q (q (q (w 0x23e406e88ed11d2 0x6ae03b80891fea 0x23dc43c82230229 0x1c2588d771cc6) (w 0x23f208acb7d11c2 0x22447581ab1f1e 0xda47b140898292 0x1c38690511b12)) (q (w 0x30546f94149894e 0x40c43c8a7b0357 0x402c7b1849b1b4e 0x32944738b7d11c2) (w 0x23c40a488fd0c3a 0x36242ca88f7000e 0xe6c14241ef894e 0x2a942de4265800e))) (q (q (w 0x1a845f58a7310b6 0x9940f7871911f6 0x129c0a488fd0c3a 0x1dc47488f1110a) (w 0x5260038ca511ee 0xe845fe84c9080d 0x23cc47b814911d6 0x23a45be88e1110a)) (q (w 0x2b445cd414980ee 0x37240f7c8eb0742 0x1dc4748bab0292 0x526442808909ba) (w 0x221403b81ef11d1 0xb4456c88fa83df 0x155445388fd03a6 0x137426581ef0aae)))))))) (q (q (q (q (q (w 0x74e5be88e10112 0x237c42e8439167d 0x238403b88e901c6 0x2df447082d116fa) (w 0x162434e41ef914e 0x2240e981490b0e 0x44c24e414991f2 0x3ea445341d3889e)) (q (w 0x1dc1b688e884d3 0x239c47c88eb11be 0xa3e5cd88f8850b 0x137403b88e9099a) (w 0x2240a4851d11f6 0x23b435c802c8293 0x28ac5ad42b18292 0x32942f5861b0cb6))) (q (q (w 0x23e40038a6b1d42 0x3d8c47b855d0812 0x144429285030576 0x23b4473808909ba) (w 0xe8447588fb0292 0xaee03b88e90562 0xae4033816f0475 0xf1c1dc8563024a)) (q (w 0x414440e85290e7a 0x21e4003864d16b6 0x1dc4748bab0e8e 0xeec476870309ba) (w 0x135c31c81e282df 0x5bc47b8bdd0c02 0x239c04488c70e06 0x23ac47d86ab0292)))) (q (q (q (w 0x1dc47482b10742 0x31420b7c8f90576 0xbac47b823b858e 0x15dc3db852f0812) (w 0x3b45b984390ae2 0xeec470807711d2 0x196c58e826c8573 0x3a84652861b042a)) (q (w 0x212447c80071b66 0x23dc2048f5b102e 0x14947b1855d189e 0x5bc15c88850a22) (w 0x23b404484dd118e 0x23ac47d88e70292 0x1dc47482b10742 0x2df47bc88e082df))) (q (q (w 0x23f40a488ed11f2 0x3ce20a4c28f02de 0xa020b7c461074a 0x187404484dd0b5a) (w 0x1dc7fa90b311ee 0x1c478814901ba 0xea2044cd7b11f2 0x98434e421587a2)) (q (w 0x23e406e87030472 0x1dc474808911fa 0x2265c8814906be 0x2df4470826906a9) (w 0xe8421e846311f2 0x23b40a4807711d2 0x129415242398112 0xd5404188fa84d3))))) (q (q (q (w 0x23e46e4826911ee 0x23ac10188f1094a 0x52404488ed0472 0x2a3c2488b1c8107) (w 0x372044c4230c0e 0x80e47c8149a166 0x80c4768dc911f1 0x31ec31b87408407)) (q (w 0x142c63d8a0c8473 0x20c03b88c70a36 0x92c2c64269894a 0x9a62ab84a504d2) (w 0x6dc753824b1f7d 0x92e101855704d2 0xd7c23b8261146d 0x23e412588ed01ba))) (q (q (w 0x15c42f288348497 0x166c30e8c3920fe 0x110454042618baa 0x3c4c299853d1816) (w 0x281c080884903ea 0x204440b87bf154a 0x166c47188f3103a 0x187404188ef0baa)) (w 0x15b41698a808203 0x2698a7a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805979735667294212),(3,2040039),(4,3579091739247999762454),(5,117112150016204),(7,163),(8,132506520821961),(9,123709488275657),(10,63473212974265539158703144723340951583),(11,1139532216055480348),(14,136354811519177),(20,2150158272584468679683760567369749),(22,16912810081),(23,16913268904),(25,74958013056127568376668189),(26,3579091739244107087892),(27,4612194980716322824245),(28,8449581680389965193363),(29,16711942240),(30,583945313115939302248051153675748200595474),(36,572010483352510495),(37,1540284404982276118),(38,1324212226974138407),(39,56826647007791321735487001621160362056),(40,172884213875438210139559112320511715639361),(43,1121517267924459716),(45,14362787863),(47,69823509836049005923197063),(48,896320791733747847),(59,1745064),(62,38387564232374426289119294),(65,1876136),(66,572025878461554750),(68,5192928284428645720613068586893469),(69,262474421489161483201370275844),(72,72845898136035275568423069),(73,16711860310),(74,130302598054029),(75,4645228938752800979829304706957365),(80,21103644606216729521894477578664927260),(82,77380144799408472895103136),(83,9335174015816043831444),(84,124826276857168573766492182),(85,7637744768020833730696),(86,77380439947313099471822993),(93,1531274456545288211),(94,13134550210374361554989),(95,124825760307802113252712527),(96,5131999341297973902823682334802054),(97,37783101313542317509083153),(99,631419243951253399769156255906),(100,792349633418827873453119250497),(101,1139534965237276850),(102,74961924243311038412882084),(103,8855513638850856059080),(104,8080498149338322731155),(106,51682885214227),(108,1824004582758588422),(109,382841706615578674),(110,138555176583265),(119,1531274456545263635),(121,572025879401078815),(123,9150148069893497126999),(124,972888033719263313),(125,702643465285042229),(126,116558702747701),(127,954845044417790005),(128,881520001873449774801249640513),(135,38387195225429859092668478),(138,41376785460678203949111839882690420861),(139,6267579042081445970161584059203649),(140,1040455773166428295),(141,9408920465211794202772),(147,1148544913740849359),(148,2150128559605231334346751075393563),(149,314470925933374897526839713823),(150,5172586446448372684998147017162884),(152,9408974517204422500559),(153,124827789553238510693761089),(154,15384823264198680281093),(156,4612140935322240917521),(160,8458012418422933938065183636357126),(161,4169459615996366561328),(162,65894427121817113412665477),(164,9187564034428543238241),(165,6490685544094578573011241157541953),(166,77379554481080116186423441),(167,34155954870293305093595158),(168,6198678017600494411796),(169,2576145825246059586599376894042143),(170,10330460425098115579912),(176,29058670654),(178,1416266118938182985890287479975477913032294422),(180,42540387319448252842171766540045312200),(181,2031668),(183,841883855432555732500457570324),(185,188033132093527),(186,161631296610310),(187,4868332964281059952614886513688712),(188,1878069771338424340),(189,819724957679886389),(190,874017103607259134218629300233),(191,29059375124),(196,1315106069726666756),(199,125905424130100),(201,311995045965322454789477769246),(202,1144014367420325941),(203,63476884407356652264681572502118056021),(204,12214525975),(205,139103723774005),(206,37782510824075525559132180),(207,1026915284114505781),(208,6653432566578965862610439078215684),(210,4612172460519632625751),(213,84931208287541496396652561),(214,347129391349068911783400943867083537743997),(215,4169401061504629350417),(216,9335047913376740253780),(217,2535581006945672002912686948491317),(218,517249969381994382514134057650763080417326),(219,123709689569481),(220,14631420108),(222,77379554490089514666229961),(223,14093884491595489222703),(227,1806001728584532012),(228,9150157069394022670356),(230,77380144857956366622785709),(232,9372062933833449119764),(233,999917328065290387),(234,102266259734690),(236,11807303351597028188189),(239,1207024624592855044),(240,136353803935839),(241,633902378470253133023191474338),(242,68010268698602297154052241),(244,77380403053824954267336861),(247,1121488674715566109),(248,34156213174255431157792848),(250,108210667240147478123126831),(252,10551960975468025602070),(253,108211847831768195333365839),(254,105565935550637),(255,20937876512142583823452369077993127944),(257,132505581199528),(258,92368641007625),(259,1139547609486663862),(262,69823436044574058253271172),(263,9408979025202633089181),(264,69219305198682468769243342),(265,113262516625542),(266,940931148534572090232270241857),(267,626463553899457148871869874316),(269,1441187618040832017),(274,954873083440439365),(277,9408852905719624179910),(280,1116944390473293844),(281,9408979025201693687970),(282,111225344864161882050256969),(284,42540468476319232471564049845004607650),(285,1148557009375445055),(289,6490650879656640773300993952727049),(290,8302016736648811298949),(293,1148536115969720477),(294,837769598262722613),(295,1261054629807300625),(297,27807249431208058754859020),(303,102770058244427991660699653),(304,32154452272425215103597171842533252008812671942721),(305,1139547610023682263),(306,1121520016971981000),(307,139104865665236),(308,2255928479160136203067266650506206944778497282638321500204),(312,631425893449107672498221686967),(316,2576175538829833561149505236582446),(317,8707894651365021622478),(318,29059702849),(319,69521536649081426923864264),(322,14362935464),(323,454903698096013317),(324,139103053717710),(325,119996218102232283177205781),(326,136352328237109),(327,1376308),(330,1270082716897075218),(331,1873544179129688081),(332,14647975842557651501074),(333,262466260059102798556430442500),(335,139654687866944),(336,1441283834368884801),(337,7932987261437885997188),(338,139104932864216),(339,9408979012007084335266),(340,9408875425917187055816),(341,4686036006804967432286),(342,65289853495511063467188277),(345,2031809),(346,72540235154327312382992404),(347,563012082002829357),(350,4612194981816908029997),(351,29139474219016),(352,68727060832333),(353,500914421643819640010615308132436888911916),(354,572025879401078832),(363,348491351827671134406264150578969995477193),(364,5132043909859618804046894355202205),(365,202876606808191),(366,21104030014092485154350853618531893313),(368,1148557008301678808),(369,1441283830677635137),(372,20605326109423714648438051064108302364),(377,4686036006804967137311),(378,46691668915620048241965111134101348372),(379,7379269648765816537155),(380,6715186868710013722689),(382,950348591616016516),(391,9335137992516717682876),(392,11953868503918762827785),(393,56494218272293882079840806851290644484),(404,16710942750),(405,614084758375580238029186572422),(406,34156213151735781605679149),(407,194072057126932),(412,136905305366640),(413,32704756601788517444756623521200286780203114971140),(416,6653437518339196800118881595760708),(417,106691873013579375486484548),(418,6653432566578965862614287772098630),(428,963883583378350214),(429,1035941177416278150),(432,119687825583426245512011807),(433,3449113),(434,886464203882927368394676707396),(435,12101951365465422479368),(440,77379554481079565491175584),(442,130568674500338612504674366),(444,2535568626940816239306472935686164),(454,12839492374438441771036),(455,15053020595190753755202),(459,9445881520549575532763),(464,8322211925),(471,1711436586065436741),(477,1581224),(478,1148544913941913775),(490,2150158271677700482952799449350159),(491,13208337187768711176199),(493,4685981958111276752969),(494,34894767858756870265132534910787480476180216758316),(495,7933005284632488460420),(497,9445881502405955821775),(500,54504919637412299927881258994663759942),(503,1148536116775346377),(506,4685968444013859799123),(520,7933059331129169125523),(521,1769950940997263366),(522,2271892346101135253292025345753104),(523,9335083949321189236886),(528,15503720512),(533,72845344589573134576918664),(538,1130522268021588116),(539,3837283095438648590344),(540,1878051627853062164),(543,69823768090473734640025733),(544,911231467481445198121057140781),(550,841883855432555732500256227381),(555,1376358),(561,123709622395048),(562,8892303538159263228040),(563,124832438029156795909070921),(565,1148550411634393254),(572,4612122919274464075846),(576,75264524615085071064031439),(578,9335137992517187469517),(579,4685896368825488023572),(582,1265562078530797588),(583,631425893485978638799280464040),(585,122608969900183),(602,563003285842878534),(604,170158797820741757707687475590031625846792),(611,68725987065947),(612,8782595357054174513948396852846612),(616,119996218102232283177172997),(617,100067571884085),(618,46733740654612),(643,5192923331156999191128809966010528),(659,864795044049289269),(684,1148554259522642124),(687,1080925488924762133),(690,7084410015748688412725),(691,136352931848208),(695,702644564997996597),(700,76472860093849492941586485),(706,77077913344508114605678737),(709,4624924244112600568734388795244597),(713,85771907293237),(719,15436906723),(722,15385147560757058314260),(723,267426484283635819374929559620),(727,14227914836),(739,279807698175895001061485166640),(740,58488567378209363114513462012817031212),(751,13577884560991651110985),(753,121510330744989),(754,8782597829307217330917280552861761),(756,631424382291869182459486142654),(760,631425893781194101821065994423),(765,2271899778577775274351287710793772),(766,307042983687519092713074475052),(767,13429788191944442740780),(772,1148550411634614491),(777,1751936540138848260),(778,1080994217999302828),(787,14093884496543895789647),(789,633901773527655908451873431700),(790,13503584176538181550126),(794,633902378470208083279465431197),(802,76775645059170552631640265),(803,1080995317645164718),(807,16711491636),(808,1148541614467752086),(810,54504919637412299927791182603600052273),(837,1878068121400131634),(855,9408979012007554154658),(859,1013428127551529110),(867,153935184723973),(868,1071983716048068679),(874,1117016417478811854),(876,9335137992517186986129),(877,626472622134718654160500687036),(879,1069618581506773910340428619824),(881,148380726276937133354443399985792811409452),(903,1008906380478423093),(919,2629913),(920,35737349308436),(921,1769950938648330244),(922,2040001),(924,14352044306644888551455),(925,1823994134176776196),(926,3547417),(927,1842008532686258180),(930,792374722761754633654877200413),(932,77077544364579097322766486),(933,11843318661460032880688),(934,1126024165952250003),(935,21763099804354644795244548),(936,3318025),(939,3318029),(942,1769972931565568044),(943,3252503),(944,25994340227052891329839108),(945,3318039),(950,3514649),(954,3318043),(955,3910970977696532979718),(959,3547421),(960,3383583),(961,3547423),(963,3252517),(967,89168609702059237611552774),(969,2150158272584468679683760567369732),(970,1842008535035191302),(971,16913473660),(972,2515281263158786803703400460992540),(973,436896997308620808),(974,1842030525603495980),(975,107),(976,2271810634803806764752605657825289),(979,563000536660877332),(981,3547445),(991,3547457),(993,563009333559525456),(994,3252549),(995,3318085),(997,3252551),(1000,14942340130748496445506),(1004,3023177),(1005,3481929),(1006,3514697),(1010,292768063860949012),(1018,9445818445962918887597),(1022,14020097521898996146268),(1031,76472860084835697019748486),(1037,6247244621162274576897000062631940),(1040,2039915),(1042,3481957),(1045,4686036006804967432230),(1047,3449191),(1048,3481959),(1051,307042983687519092713074475057),(1053,633902378470253114877692625053),(1060,3481969),(1061,136354073264332),(1064,4612068860133399461917),(1067,1153061709319733421),(1070,16711606324),(1071,8032705751221024315005589015511069),(1076,1441214010481057857),(1086,29140413759508),(1089,1031444175731146949),(1091,756683909819277361),(1095,77380661434346623454363830),(1120,77380587539282836839481501),(1122,51177570012478289886263346371250782214),(1124,9298240002969432629444),(1127,122407650373614628820762655),(1129,77380144799411771899838671),(1132,436896997912944662),(1138,9408924968811891458255),(1151,1581238),(1152,1927609366165757972),(1153,2515281262251981731508037960089628),(1159,15503581351),(1162,9798992004),(1170,18777495598732707710884520403124232238),(1179,62871743399174749788635270),(1183,1585329197751697425),(1189,12138466567739165966416),(1230,100064081485887),(1238,61147003104702867452716371966354128924),(1240,2695449),(1242,819740900598718549),(1249,12618036868861838114889),(1251,1148555905367113890),(1252,2892057),(1254,262473513872351464558487134212),(1255,3416421),(1256,279807698323500494243930701892),(1257,414377900465373204),(1258,423386198426435604),(1259,423386198426435592),(1260,1787965337157812228),(1261,1540284404713701407),(1263,9408812373322977894598),(1264,3383639),(1265,77380661434356521609183406),(1266,3416445),(1267,563012082338472009),(1272,130857387319462),(1273,14093884496544566927422),(1276,51682885140499),(1279,126034501659974902866935813),(1280,51682885574663),(1282,1531292598621872157),(1283,3383679),(1285,4686035995259021303839),(1286,68916926151808524284928198),(1289,3121521),(1291,169328347856925),(1292,169330361147421),(1293,1148557009912430812),(1294,436899746758705172),(1300,3394439627832545198100),(1303,1148557009375428796),(1304,3579082729298824781846),(1306,210562987049040),(1307,140204713124056),(1310,226505905651792),(1311,235851754487888),(1313,272378244514564324466885181462),(1315,3416405),(1316,3579091739247865643028),(1319,3514721),(1323,208915598884971),(1324,3449173),(1325,27808430166961556428062732),(1328,14093884491596093440062),(1332,1720444885033402430),(1335,1148557008301686972),(1338,1013427027905683604),(1340,34155733486841473700233236),(1342,9445872508951536042172),(1343,3514653),(1344,262470492037476332793191841836),(1346,631424986791600399434116333730),(1347,9335025395928627650708),(1348,262463238002884740210099412996),(1350,3416373),(1351,9445872508949925167261),(1352,3579091736498750930966),(1353,2793781),(1355,7969952819276588228755),(1356,1148522920622260386),(1357,18791702550),(1358,4685968442362645954608),(1359,3579082728199984545812),(1360,3514709),(1361,1153060607593250925),(1362,3383655),(1364,9335052421375286984858),(1367,1878047778421514260),(1368,1819512527466643500),(1370,77380550699847784177729733),(1371,9224371956933029240979),(1373,10478313637148706897932),(1374,109957001838615),(1375,314470321470415540720478142508),(1379,1391681012522197021),(1380,4612235508163019046932),(1381,16711745608),(1382,11275001879),(1385,7969952819276588228756),(1389,100062068465751),(1390,3800421132487480287254),(1392,1878069769794920477),(1395,423386197285584916),(1397,1315106069726666765),(1398,1585329197751574557),(1399,1441221704109391903),(1400,3449161),(1402,34155991763780352061521928),(1403,31435650401713008532832264),(1404,9445881522747390787746),(1405,12544240884268099248157),(1409,38387564200843729930035217),(1410,139104932864213),(1411,563017030140919888),(1413,76776087731462880390602822),(1414,11990861078954968186946),(1418,1139536614974398665),(1419,1139536614974398628),(1422,1139514621251829917),(1427,1017933926738911415),(1428,1878069770264682516),(1429,3121495),(1430,279804977391748032151549034516),(1431,9335025395925070274581),(1434,1153061709319880894),(1435,8377269068686498840691419730460694),(1437,99136086640974748803276808),(1438,208915733127260),(1439,27917819966),(1441,23689961534),(1444,945894393560867997995703713862),(1447,16711598144),(1451,423386197285658653),(1452,292768064196722708),(1453,1585329197751697481),(1455,414377899525832712),(1459,127008962560166),(1461,122414069741461539915972614),(1462,196271215165548),(1463,140754200223957),(1464,1013430327178879174),(1465,1589824000480419869),(1468,563017030878896190),(1469,563017030878896176),(1470,16711688360),(1472,1117010917370028164),(1473,1711436586065731629),(1476,27917451272),(1479,77380661380303427321823394),(1480,1376320),(1483,436895897662758920),(1484,140204444491991),(1485,16711483444),(1487,68725651447861),(1489,124825428261900238379884582),(1491,1026930678417760325),(1492,208915598663771),(1493,92369446412309),(1495,119860593524918),(1497,136902621012040),(1500,9408979012007419895970),(1502,99136086640987943144570948),(1503,68725986992181),(1504,1783483730447679532),(1508,77380144799408473029337248),(1510,14610298737421724516418),(1512,31435871776159289402007620),(1519,18791604244),(1521,1031448570488758405),(1523,12101573076290862874641),(1524,9408852906269715513494),(1526,84632482011280210482266132),(1527,13208364209916567396390),(1529,572025877991792671),(1530,1585320400853246025),(1531,123314603042287727034376258),(1532,569519521387309359252769267859),(1534,572025877991956509),(1538,9408852906269715611783),(1539,262473514794756239832910438404),(1541,111225344864159682825822285),(1543,1585320401323122719),(1545,235859270705246),(1547,77078171670978891817230471),(1548,423386197285642262),(1549,1585336894333083733),(1550,1585320401255964703),(1551,153937332396051),(1552,38386973855492675073204244),(1553,1148554259388358860),(1556,1117003218305491076),(1557,9408812373322977894601),(1558,18790662149),(1559,1139528917520589001),(1560,1139535514053419196),(1561,13208440776058035019846),(1562,7261716721353962852079567725461605),(1564,1585329197751640141),(1566,136347965464671),(1568,990910679572783251),(1570,208915598639163),(1572,4462662491399397460933783316930568),(1574,999917329072070806),(1575,1148557009375387855),(1576,1148557009375445182),(1577,11953868506667541897220),(1578,13134568226422474448964),(1580,136352864796681),(1582,881519697280694527872081698889),(1583,47525620721578902731620967330032566290),(1584,1071983720075550921),(1585,990910129817288852),(1586,68010194893611054184792209),(1587,175930383802427),(1590,175926223003679),(1591,14020966716625669070893),(1592,1040449725718405270),(1594,16711991398),(1596,1130507972356915350),(1597,8043748802220925706402),(1600,38085074311363110877102110),(1601,1148548762098712766),(1602,74961592143371466979074180),(1603,7969961829224622252167),(1604,626470505961037424157638836400),(1605,999917329072046230),(1606,35738288832532),(1607,35737349292040),(1608,1139547059999326365),(1609,76473265944715673285705885),(1610,3837283095438514372616),(1611,1445725307562344510),(1612,37783101295547713229389892),(1619,572025878663102551),(1621,77078356174462719247114385),(1622,564566552341255224669725327508),(1623,138004683088038),(1625,122408425186410819356295234),(1626,119688342092277903713206338),(1627,1121517267924459668),(1628,1148554810352132309),(1629,279807395833728110513388732462),(1630,231448674205704),(1631,1585335794821480477),(1632,999917328870326343),(1633,2515281262251981731506388558430236),(1634,436900846270316552),(1636,1135007168165814357),(1639,66498779337646440900501652),(1644,8892303531561723240583),(1648,1860056472474861619),(1650,77380661434356521609445582),(1652,8191327264457543311495),(1653,69823657410009289765077124),(1654,4686022494356415168604),(1656,1148557009375371469),(1658,140204444623064),(1663,60450460408816211336028227),(1664,175926222888977),(1665,1585320400517718047),(1666,1148538315999994054),(1669,153937332576278),(1670,1585320401457192977),(1673,4686036006804967432254),(1677,9445872513900143747292),(1678,15680241429891131244592),(1681,1585320400316342301),(1683,5132068672287477158941551637012628),(1684,3579091739247999860758),(1687,1153061709319626942),(1689,111225344855152483302383633),(1691,34155954870289455863029782),(1692,569517707998579934010404946054),(1694,13208377720165357969481),(1696,4612122919274464075798),(1700,129757876101284),(1702,972895731307823254),(1706,12618036868861838041110),(1708,13577600837514064396392),(1709,963856087936049173),(1710,14093884491595489370191),(1712,8265136760400524206236),(1714,990910679573217349),(1715,1031445275377049801),(1717,76473782525628771802038429),(1718,9445818463006959935664),(1719,7969961830873688367239),(1720,12544240884268099248148),(1721,13134590746619634556964),(1722,563003285842878486),(1724,1126026915805282482),(1726,990910679573217413),(1727,436895897662758934),(1728,125909249695949),(1730,77380144799411771899830473),(1731,8117540287063193264261),(1735,9445881521099398504670),(1737,1387155418031472669),(1739,14093884491596093415511),(1743,4564091872093458728512109260570781),(1744,123314344747336099095494722),(1746,2039872),(1748,841830662511993713534555160596),(1749,972895731106570390),(1751,391858252255772692),(1752,1544801748974714930),(1757,124832438029156795909070918),(1758,8449622214436684669076),(1760,186922681524277),(1762,140754200223945),(1764,136905372737751),(1765,1139543212245663908),(1767,2064508),(1770,153936527015953),(1771,77380661420845722727334094),(1776,77380661308244735987212496),(1777,67798660490777699302040510613112242205),(1780,138554573168781),(1783,238052790771743),(1788,2695489),(1789,15680241429891399680048),(1790,62871706577752443885592712),(1796,569519521424225367597751271558),(1803,1148557009039925468),(1805,175929444278317),(1806,1148557008301646014),(1807,1085487370991116421),(1809,140754200305877),(1812,99135754459968181027012613),(1813,1787965338030366724),(1817,1010265462141191375150966825026),(1819,77380661434355418943291554),(1820,9187478468785342161058),(1821,131957436235919),(1822,14906410433264178700332),(1823,563017030140936221),(1824,107598235323386772274618404),(1825,14906410433264648798273),(1826,77077913344508114606137545),(1829,1071983720276877513),(1834,9445746392766927315089),(1836,188022797295635),(1837,34156213156237184156172336),(1838,175930383802399),(1841,68010268698602296885616785),(1842,954875284611965093),(1843,9445872508950931800237),(1844,1139543211977056432),(1845,1139534415213011092),(1846,13245334269153927553118),(1848,1148557009174143198),(1851,76473745654667421163258044),(1854,1139529467276009619),(1855,1139547060267884750),(1856,1540287703248609299),(1857,188574633771116),(1859,4612194980717128286281),(1860,126457260597391),(1861,139104932864201),(1862,1148557008368713906),(1863,77380144799411771899814089),(1865,15237506058024617959431),(1867,67704531880377345194516553),(1868,139652338819167),(1872,1148557009912447198),(1875,1040455223679312073),(1877,14094852773213029195807),(1878,188022595969055),(1879,2576128491667288936085707345477676),(1880,169330495414325),(1882,1022438075987951764),(1883,153937466613768),(1884,193520556818509),(1887,999917878961954963),(1888,12876304794493026664514),(1890,9445872508951535943856),(1893,557138005115989789523104252036),(1894,116558701961237),(1897,2150173130585465956269840052797468),(1898,1121515616441466952),(1901,119687567288493311217205314),(1902,77078245444448234050519202),(1903,1585335794821365789),(1907,309519165997544756919495245870),(1908,99136086636478846428848196),(1909,8781690634858846077128),(1911,77379554490085665703985309),(1913,1139534415213011077),(1914,423386199433322527),(1915,124826276812127629019258942),(1916,46525129968649237780416849359472312326),(1917,1711436585126027349),(1918,169336803598372),(1919,1035941177416278183),(1920,169335864074290),(1921,279808000370424893023302664236),(1922,15237474523479968129046),(1924,229253879201845),(1925,12544240880419607224340),(1928,1878056575655551029),(1929,1720444884026400827),(1930,6896247072203837819573774380482564),(1931,594280739471172763566899650624),(1932,77077359874610465344946338),(1933,1842020080779714564),(1934,208915598770235),(1935,18777495616067495222851165422361100332),(1936,14093884498193834369118),(1937,1441214007528112173),(1938,13577312605488242360365),(1941,15089733919010300411908),(1942,21476401217),(1943,14905541226988472623148),(1945,13208422760010325221414),(1948,841883855432555732500256227348),(1952,12986944727638283509791),(1954,1387164214124453908),(1955,871594416375427377095636434975),(1959,42539859942131093882787773411338928148),(1961,1139543212245418148),(1962,14610298723676822274079),(1965,1585388572453380169),(1968,1085493417432424612),(1969,119860593524904),(1971,1878069770264682532),(1972,13134550211474074664996),(1973,1153061707239112815),(1974,123151745474583),(1975,153937466613780),(1978,17614096554156082120668585983861948447),(1981,85767745667095),(1982,7342241041083630084118),(1983,1540282755446259743),(1984,1932095923027591238),(1985,1117024664284897353),(1986,1022421581300023446),(1988,14611262516537202147359),(1993,8781690634309627207881),(1994,14093884496544566591535),(1996,12101532537847171063878),(1997,9372026980363782176934),(1998,153948271599636),(2000,136904230830144),(2001,136345952182359),(2002,136354475008087),(2003,136347965202495),(2006,136347965448279),(2008,428359293447726618612752400430),(2010,12282306612),(2013,1117016417478754461),(2014,1117016417277452433),(2016,107598382910852910686052425),(2017,900773258164101192),(2020,1824032070549258244),(2021,4169428084752130891798),(2023,238050106138632),(2025,140204444491992),(2027,4169432575156477394961),(2028,16643710999),(2029,1085493418036633764),(2030,8265145769249046364316),(2036,69521204585161854402232454),(2037,262470492369526738817313333252),(2038,1040457420286337199),(2042,139102583947432),(2046,9445746396066402181280),(2048,8302003220902126739618),(2051,1153061707239350462),(2052,77380587593326032367927453),(2055,77078356138405333248000157),(2059,62870636581019528467644549),(2061,9445872500154771898583),(2063,13577871053491706396720),(2064,9445872513899338244253),(2068,4685771473528129174804678913048712),(2071,15089945617330784911409),(2072,77077913371531361771659426),(2073,140754200207561),(2074,139102583947446),(2075,4685981958111478079561),(2077,762603104460553606615871422470),(2078,1000293939048493144323872096276),(2083,2211045119104011747347490360803356),(2084,37783101264017566357430308),(2088,9445881515601102069975),(2089,4685896368824883863572),(2090,1441291535378817055),(2094,117108525670534),(2096,8302007721202883371144),(2098,11807303351597028188180),(2100,77380587633854580723564701),(2101,1148557009174143191),(2103,5172559208745083154613084496306308),(2104,2576128492272046993798201755557932),(2106,175929444278289),(2108,1126024165750923415),(2111,267919558568477607174841064820129082938210620164079682),(2112,8302025743299115630788),(2114,9187469457737461080260),(2116,118209782145156),(2117,1585335794821341257),(2120,633902378027459205012183679138),(2121,4612194981816908029988),(2122,1945623766084919388),(2126,279807093676109733194074071113),(2127,17047691390),(2130,1076479072627450006),(2131,995412629462950021),(2133,1013430327178879126),(2139,77380144799410672321093833),(2142,314470926191647330608160972862),(2143,572025878327336991),(2150,13134644792563942072388),(2152,68312389455026564260602003),(2153,1387168612170965012),(2154,72846304058987637320040653),(2155,1787969188669833225),(2157,1010191112170186327141122588703),(2158,1121518367436087494),(2163,9335047910078071242909),(2165,3911029531088892821543),(2169,17614238573113873849913672600012554271),(2172,8449599695888791535749),(2173,9408839397670124757139),(2175,1585320400450560031),(2176,9408979020803647176866),(2177,262470492037476336642019180553),(2179,15385147566807795408964),(2180,37783101322569309785497668),(2181,1144046262788145343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2599041 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a40df8f1f0ae9 0x210c43884411e26 0x41fc1308aa51062 0x273c0808c1b1872) (w 0x1dc47488e311e6 0x20c47785d50b36 0x20b483f41018c3a 0x175430e81011026)) (q (w 0x23e400388f10b36 0x20c47788e311e6 0x80c47b835f08ee 0x1dc474824b11fa) (w 0x14422b41019722 0x11dc04188ef0a5e 0x175422b405191ee 0x6fe47b808311de))) (q (q (w 0x1c47882db0585 0x398c44388f911c6 0x3bec78e84f700a2 0x1dc47487fd1706) (w 0x40447684a506be 0x17b40df83bb11c2 0x80c47b808311de 0x14612588fd0d42)) (q (w 0x23c4790852f0229 0x281c06488f9000e 0x144433885b0f7e 0x404476820311ee) (w 0x23f447d83bb11c2 0xb7422b40518496 0x23cc47d805109ba 0xd7c23b808311de)))) (q (q (q (w 0x92c47e820311ee 0x4ca028c3bb11c2 0x3242c687b50a5e 0x98c4788371036e) (w 0x23f447b80070e32 0xeec47084a50496 0x23b4028851d0406 0xba2028c8f90202)) (q (w 0xdc47d40c98812 0x239c47484a7054a 0x14404188ef00ee 0x3d1a080c28f11f2) (w 0x229c78887671026 0x23cc147810111da 0x14447388e911c6 0x40604188ef00ee))) (q (q (w 0x4565178a8f21cd 0x156c7b18607041d 0x454157900f111e 0x231c38580dd189e) (w 0x23e41dd810111ee 0x4ce5fa833a822b 0x209c55080e91b51 0x1c478859b0b56)) (q (w 0x1dc474808311de 0x175c03b82251736 0x144473808311de 0x80e47c800711e2) (w 0x7ec60d8bf50bf9 0x238c7888813105a 0x175c2cd807711d2 0x23c435c808311de))))) (q (q (q (q (w 0x11720fdc8fd000e 0x2a8452780e90266 0x3f0440f8827154a 0xa3c0c3818503f6) (w 0x89447188f30406 0x404016807711d2 0x20c47785d70b36 0x1c478805111ce)) (q (w 0xa3a016c11511f2 0x23a401687d71e22 0x23bc03b805111ce 0x175c22b402d8106) (w 0x456473808311de 0x239c4748f11052d 0x2e6c04188ef00ee 0x23dc38f80ad10f2))) (q (q (w 0x14401688ed0202 0x28c177402d91f2 0x1c7c09882d680a3 0x154c2c640a3800e) (w 0x10b41ca850b05ae 0x1dc0518f62815b 0x33d42b440a38106 0x28c1c8851b0b1a)) (q (w 0x20c231842d015a 0x23e438f80071fea 0xa12051c02d00ee 0x6cc5cd40ad805a) (w 0x20c47788e311e6 0x238400388f10742 0x1dc47488f916fa 0x28c47b802d11d6)))) (q (q (q (w 0xb47fa802f015a 0x3b442e402d80ee 0xb4442807711d2 0xbc56689d2805f) (w 0x13ec21e88f911be 0x221403b88e90742 0x6b447e402f805a 0x23bc47984fb05ba)) (q (w 0x221403b88e90106 0x1c478802f005a 0xd7c47b8b7d11c2 0x2b629781508147) (w 0xb443da8ce116b1 0x217430e88a71cba 0x28c47d85f111fa 0x2eac47b800711e2))) (q (q (w 0x2384016807711d2 0x8ca051c8df16fa 0x1c0c8288ce51ac2 0x14bc2a088fd000e) (w 0x23ac0168077118e 0x28c47680dd005e 0x2dcc42e4101914e 0x1dc47484ef0ae2)) (q (w 0x237c080802d110a 0x23a2051c0a311da 0x40601680771756 0xde2099c4ef14f1) (w 0xa9447d84fb0bda 0x40409988ed094e 0x6fc05188e7044a 0x23a404188ef11ee)))))) (q (q (q (q (q (w 0x23ac016888500ee 0x28e00388f1005e 0x1a243408ac71b25 0x4ce4808aa108be) (w 0x221447488fb1736 0x23bc03b8225005a 0x7bc47e41518106 0xb44428151091e)) (q (w 0xbc4758265094e 0x20dc17741518146 0x1f6c3de8fc106ca 0x1dac3b689cf154a) (w 0x166c09287670eca 0x16340568b9a835b 0x238c0d682050866 0x239c3268b7d11c2))) (q (q (w 0x45404188ef044a 0x1c7c27c84e709ba 0x13ec47d848f11fa 0x221403b88e902a2) (w 0x99425380a3005a 0x1c478802f11d6 0xb403b88e91756 0x17f460e88a6815b)) (q (w 0x204c7e08e4103ba 0x1fdc5238401104a 0x2f440808d71153e 0x23b406e84ef0d72) (w 0x239c1128115015a 0x221403b88e911c6 0x1c478859b005a 0x28c326808311de)))) (q (q (q (w 0x1de2548cf4805b 0xb40a48dc911d9 0xb601788eb0146 0x155c38382e10379) (w 0xb447c402f894a 0x25946aa8986805b 0x28e2a8884a8107 0x3c2c03784f90675)) (q (w 0x1f74550812515f6 0x207c413873d154a 0xc1c2cd85d71052 0x149c36b40ad81c6) (w 0x30ca06ec6ab13c6 0x3ed401640e39cda 0x281c79989f28203 0xb208ac61d154a))) (q (q (w 0x12947314149831a 0x172487f90f282a3 0x6a60d4802c831b 0x6b62ab90310059) (w 0x24620dec5d71f81 0x26d448c41bf9992 0x7ee1a6822a83df 0xb2101c2830059)) (q (w 0xfd452442058c9e 0x896074887c841f 0xe02076c0ed0265 0x63c01641339c3e) (w 0x8ae00e899a831f 0x204a125ce971319 0x30463d42618b4a 0x3061a78447185e))))) (q (q (q (q (w 0x98e4df807d136d 0x2692134c4f5160d 0x69c016426d8bb2 0x267c86689a6834f) (w 0x6e2140c9c11376 0x85a141c55b0aba 0x14445d74217872a 0x148c0d842858a4a)) (q (w 0xa3e3888de08363 0x131a0e1c1c30059 0x5c23942979752 0xe5a00bc0d301c2) (w 0x28141d042b18e1a 0xaee2f08a568573 0x43520a2c0f50289 0x146c0f242c38722))) (q (q (w 0xb4e5fe83a083cb 0x2fe216ac0071bad 0x1c4484842d7889e 0xb760098c8885b7) (w 0x17ea062c0c521a1 0xbc43c942e18bba 0xa6178802885d3 0x9e2178c0070bd1)) (q (w 0x3ac09a42798c4a 0x4d627081a481d7 0x78a0d2c40f035d 0x17cc32a41af8e0a) (w 0x76e0ed86e283c7 0x25a073c0e704bd 0x1c06640978956 0x8b6116802c819b)))) (q (q (q (w 0xb2117c22f0059 0x8dc016418b8316 0x7060e0802c846f 0xb2114c2290059) (w 0x2040164227844e 0x1ee03d802c8103 0xb203ac0750059 0x68c016407980f2)) (q (w 0x6460c8802c8347 0xb203fc07f0059 0x17741ee402d8376 0x5961d081648377) (w 0xdfa12fc4e1181d 0x435a17dc4a5036e 0x6a42e742ff820a 0xc666808e3c862b))) (q (q (w 0xc6e40388751d55 0x394090801f04b1 0x9660d481c28243 0x1cea189c6890625) (w 0x296a06cc0d901de 0x8400d82530d12 0x14f46d0401f803e 0x752077c5770aea)) (q (w 0x2d22129c22f0452 0x3d02193c8731066 0xf5c08e433b87fa 0x20b40fb903b00d6) (w 0x5e45bc8b7b0ece 0x47612b86830b36 0x25944c383371efd 0x28e2aa80a28693))))))) (q (q (q (q (q (q (w 0x12845438c870655 0xf521a8c4470a46 0x30743f2857503f2 0x1c1441d416382c6) (w 0x58c1fe8f7483f3 0x30743b287810aea 0x58e08f873d103a 0x111c19280f508e5)) (q (w 0xe446488977064b 0xd76253848086ab 0xd9630183230b71 0xaca1b4c4472101) (w 0x3bf4030436d895a 0x4b44df910b022e 0x3bac1ac861b001a 0xdb42108929062a))) (q (q (w 0x6040c8818f137a 0x26dc2d885b50c1a 0xe541c882c30b3a 0xc8c1b489871356) (w 0x12b425589530a26 0x1ea43b68f9c86df 0x9ec75a80d304ba 0xd943018181031e)) (q (w 0xdbc13689b706cb 0xe541c8898712ca 0x12ac289832306d2 0x316459d436f895a) (w 0x2ac21b8c96510fe 0xe441b24373919e 0xc8c1b48987072a 0x3be21b2c4ad0a26)))) (q (q (q (w 0x434110821d0526 0x47c09d82ef05d6 0x29fc3db889f1d02 0x2a3404789e10eda) (w 0x97443f87a30f52 0xcdc4a989ab1fae 0x37e483a4087810e 0x227c047887f06e2)) (q (w 0x6040c7808701c2 0x2b72043c965066e 0x23c44f816b1fb2 0x3ad40698fd710fe) (w 0xcdc1b780870b6e 0x12ac4b28987134a 0xda41b289b7127a 0x12b41b685130646))) (q (q (w 0x31647ec8436810f 0x4ee4b283f71f7a 0xcdc09d80870795 0xda44c38965134a) (w 0x12b41b785130646 0x3aba043c3950956 0x320209dc3db18ce 0x285c080416b86e6)) (q (w 0x5ac7bf418f8522 0x4ec494818f1902 0xbbc1758221043a 0x216c3df87ab13c2) (w 0xcdc4a989ab10ce 0x26f209dc93d113e 0x1f641a2416b9e3a 0x3c0c1fd87c70cb6))))) (q (q (q (q (w 0x8740b58a811562 0x26ac2d082ef0442 0x8d20b5c93d12a6 0x37c0d0418f8c3e) (w 0x2f343e290d7024a 0xd8c4248e81031e 0x1ee43dd89e115e2 0x26ac2d0816b0f6a)) (q (w 0x13a444f833712a6 0x26f444f813b0d86 0x4ee35186bc81bf 0x4ec42d89e102e5) (w 0x4ee2568369130e 0x435c0928e290341 0x3a040c78bcd0f8a 0x1cf44f08af11092))) (q (q (w 0x219c42d886110c6 0xfec1a2416b866e 0x435c39f8bcd0f92 0x1b0a0b9c06f00d6) (w 0xdac1fd81a19da6 0x26ac22a856b02e6 0x5ce09b896512a6 0x11542b5818f0341)) (q (w 0x68609b89531356 0x27845788e8102e5 0x5ac0d08843108e 0x168422a80df0276) (w 0x261c19b89531356 0x26f4255896506d2 0x21c2f5860d095a 0x26dc4d2836f0746)))) (q (q (q (w 0x144c19184ad06ca 0x88c162408786da 0x2bc096887f137e 0xd6402c805d001a) (w 0x16741ca8391062a 0x26f4494802d136e 0x17ac3068de90322 0xe4413d8d810b6a)) (q (w 0x144c1b4859d0956 0x12b404383950586 0x14c05840878646 0xacc49e4053816a) (w 0x21e256808701bf 0x183458b81491925 0x4ee8538d86825b 0x4ec682850f20dd))) (q (q (w 0x1e448a416b87de 0xec4c9407980fe 0x4a6094813c82e7 0x40a20d0cd391a99) (w 0x35f42b74235869a 0x2bc0f5819e8523 0x8dc02e80630386 0x176002843119b2)) (q (w 0x29c73e80f51229 0x68622381a0833f 0x15602a80591a99 0x249208bc61d022d) (w 0x323439884f7059a 0x1e9c2a58545047e 0x42c77a822501d2 0xb3c3148a6883d7)))))) (q (q (q (q (q (w 0x17e40c285a8844b 0x2be20c2c5f916da 0x70a161c55b0a22 0x12ec24d418b8316) (w 0x19ea1a2c35b1916 0x6e21acc63707c6 0x39921adc5190a12 0x94c2d88dcb1cd2)) (q (w 0x29f468d829d0d1a 0x234a14ec601001e 0x399c5c743658aaa 0xdae129867886d3) (w 0xdb6302822f0cf9 0xdbe2ab8c051c11 0x2f247fe80a50371 0x5242d940a5893e))) (q (q (w 0x273417543718c1e 0x2a241754373a0ca 0xde62ef896086ef 0xbbc1bdd02f071d) (w 0xdfe1fc8f4086fb 0x2cc047809d0371 0x107c0dc405380a6 0x34f2029c0530852)) (q (w 0x1bc544409d8d0a 0x59c43b43818442 0xe4e30381b88707 0xd6c57c43958586) (w 0xe5e30d870086b7 0x313c16180890371 0x340a044c6ab0e0a 0x86c5e042c387fa)))) (q (q (q (w 0x307c0848e2b0e9e 0x14441b4421b81ce 0x7e480781b90ab6 0x86a0fcc705189e) (w 0x3a48328eb11b82 0xe1c2858d9e8437 0x10bc0408e6302ce 0x6e21b4c4a5001e)) (q (w 0x3c28d850b0472 0x155c3888d85094a 0x113c02f82fc8473 0xd340fd8be9048a) (w 0x196a02fc4a51d4e 0x1c1c1ad41fb872e 0x186c36442458aae 0xbf66058f9918ba))) (q (q (w 0x9121adc60d1c2d 0x1f421cbd06b214a 0x2ac460e8bf521fe 0x1c1476243998592) (w 0x636164818c873b 0x1e821cfc3cd1501 0x1ec48a43a580e2 0x30424a407b80ea)) (q (w 0x3c2238c2f0506 0x2a6c21a40c18942 0x12846268dd70206 0xfbc82881b9062e) (w 0x42246608f988753 0x115409b80f51986 0x405a1dac79f088e 0x1ec84485eb1ab2))))) (q (q (q (q (w 0x190c0e9849d1ad6 0x1aac007844707da 0x82c05743bb8c36 0x6e4323807b011e) (w 0x82e71d83bb05ae 0x6e216bcc6d06f9 0x313c880837d8a1a 0x183413d43bb99e2)) (q (w 0x134c554827b8372 0x167435582891af2 0xd5c1248914878b 0x6a4844849d04ee) (w 0xf7c54b8c7a86af 0xfbc250813b02d6 0x3d487c43c7801e 0x91c77f82768793))) (q (q (w 0x3c76e8a850c6e 0x31e40d189c68797 0xd620d1c00f0796 0x18dc37c86b304a6) (w 0x127c009844706de 0x6b21acc00f0e22 0xa9a0d6c359001e 0x220c63142a7801e)) (q (w 0x29fc19d812886b3 0x2ca448082cd1026 0x11aa094c4f5033a 0x6442dc433b8352) (w 0xf2e11f8b5886df 0x14fc66282ff02c5 0x137c10e837b1782 0x3d1a0b1c40909d6)))) (q (q (q (w 0x1ee43de8363149e 0xbb4791816285ff 0xf2c101895305fe 0x80c45f416381d2) (w 0xbfc8328398879f 0x1d9c54682cd01d2 0x342c26a873d103a 0x419454442ff81d2)) (q (w 0x1bc4a987bf0f56 0x15d46628203103a 0xf3c0b182ff02b6 0x26da0b1c40901d2) (w 0x58e0b182ff8406 0xa0c810909d123d 0x1aac49085eb0a5e 0x1c50d82330e06))) (q (q (w 0x58c494892d124e 0x373c007879f09ba 0x188c03e416389da 0xbdc4a7407d8a7a) (w 0x3bc52783268733 0xdec3ce853d066a 0x396a077c4090442 0x187407786df0bca)) (q (w 0x3be16782cb0812 0xf560b18049079d 0x342a1eec0491179 0x1cf43d58a470436) (w 0x331440e88130f7e 0x4921efc0e90aea 0x2a34523836301ce 0x1f943db87b91c56)))))))) (q (q (q (q (q (q (q (w 0xf2c5e6837b05d6 0xff41ef43e181d2 0x1e7c1e783e10a7e 0x96a1f5c20312a6) (w 0x2a3481d81410306 0x1cc43db81091c56 0x2f341bd8a8105de 0x1cc20a0c0e907fa)) (q (w 0xf7c29f815b06f6 0xb2416681838282 0x137c07483eb079e 0x80c4a9879f09d6) (w 0x34743dd43cf87aa 0x14f42b6814b06f6 0xbfe1e782fe87ab 0x24841bd861d0b8d))) (q (q (w 0x24a400389130f3e 0x248203ec07d0796 0x3bc49483cf800e 0x13ac48980e900fa) (w 0xbfc0b1879f09be 0x28da03ec2ff124e 0x24a448b892d0952 0x22fc29f83de81df)) (q (w 0xbfc077416387fa 0xf5424343df80fa 0xf5627584df0796 0x17ac3d58a07032d) (w 0x15d40f8881d1022 0x65e30e853d07fa 0x974015c02b180d 0xcb43db8a8d155e)))) (q (q (q (w 0x65c3e88a811c86 0x18741ea82cb059e 0x137c26e879f1242 0x1c074891309d6) (w 0x1f417f83df1252 0x286a03ec2ff124e 0x3c38b8c4f072a 0x2a941eb8110832f)) (q (w 0x32343da86870482 0x32d43af82eb16b2 0xbfe3cf84870a82 0xe563df87ab20c9) (w 0x3a4496899d05fd 0x65c48984771242 0x24a417fc0070406 0xf5626e84eb00fa))) (q (q (w 0x266c18081811ea5 0x3a47888aaf04ba 0xbac3db83d7951a 0xfae02488be87bf) (w 0x2abc12e8f450055 0x137c5408b3f151a 0x26fa015c3cb09d6 0xfc60fc83ed87d6)) (q (w 0x13ac26e82ff07aa 0x24b203ec00f00fa 0x24a20cbc203032e 0x6e217fc00f07e2) (w 0xef409681d5164e 0x3c2ce812706e2 0x13744df8929025b 0x1f44b2826d1f06))))) (q (q (q (q (w 0x98a1eac2ff136e 0x186c7d386dd187a 0x1cac460890f0b9a 0xb9426e83d50dba) (w 0x9b47c1859d0ad6 0xbfc4db807d12ca 0x58c0154263801e 0x26dc4a989ab01d2)) (q (w 0x58e131835f05fe 0x13ac26f82c90305 0x26ac0b188bf01d2 0xd7c17f89b712a6) (w 0xc4c12b416384c6 0x1d247c2418381d2 0x26941a681a9062a 0x39c02181830baa))) (q (q (w 0x2a345238363024a 0x1f943db87b90206 0x60e074835f05da 0x24a40c182cd117d) (w 0x26dc03e8163043a 0x197a0b1c26305fe 0x18944248b1d1546 0xac1bd87bb03e6)) (q (w 0xf2c29e856d0296 0x13ac26f84dd090e 0x1cac0748fa7001e 0x15ac1728163137e) (w 0xbfc4db89531356 0x6e20b1c26306be 0x19d4346863b1b02 0x5ec0cb41838cfa)))) (q (q (q (w 0x1764490417b8406 0x1c4938197922e 0x1f40b1817b0406 0x17fc6fd426389ba) (w 0xdec41c87bb038a 0x15b4659814b0056 0x137c1e590bd0a7a 0x175430e899d09d6)) (q (w 0x24b43cf892101d2 0x12a44898a37124e 0x1ae4131835f0406 0x1f40b1817b000e) (w 0x33c4611402b89ba 0x312203ec00f2202 0x259443f8c590816 0x1f603e83ec82c7))) (q (q (w 0x5ee26e802b12ee 0x1efc1758e1b0e71 0x202445f82c3103a 0x4dc35c8cc30a0a) (w 0x5ec4db89531356 0xa8c64541c58056 0xed41988c6321f2 0x3c1c584dd1f32)) (q (w 0x98c0b087de84c7 0x3044b289530d72 0x1c020b0c3a31846 0xcc430d8c8b04ea) (w 0x166c2d389d11d1a 0x1aac223899b0b3e 0x21340fd4275934a 0x98c0b087dd058e)))))) (q (q (q (q (q (w 0x1aac4db89530d72 0x308c1d980c112ca 0x293c17e41618746 0x1ef44e78af11092) (w 0x7ee3db87b90f76 0x1404f901702e1 0x349c30a803103ce 0x3d458e8d6b18c6)) (q (w 0xd5c31e80cf0c7e 0x7ec17582c70e02 0x5844cd82750352 0x111c2b582e509ba) (w 0xecc4948c230d56 0x10240e283a3075a 0x26fc06089b712ca 0x3c015897702f6))) (q (q (w 0x3e0c096826c8063 0x259426e89290062 0xac4bb89bf0182 0x70a018c17b136e) (w 0x6040328d6b0412 0x31547b483310bd6 0x95a032c00f177a 0x9ac0328301002e)) (q (w 0x3a3403d8915047a 0x1aac4cd859f0e9a 0x5e4d289b712ca 0x89c04d807502ed) (w 0x1b6c6b5905d028e 0x422400b860d06b2 0x15ac172839106aa 0x25dc06086ab088e)))) (q (q (q (w 0xf9c1054017801e 0x3cb438040658182 0x5c61181b900ca 0x1eac3df86ab1252) (w 0x2bc440989cf103a 0x15d440b8849102a 0x58c4db89650812 0x15d200bc9770182)) (q (w 0x122410640659686 0x9dc34a82490ba6 0x6a41ab90890dda 0x6e431e82f0813f) (w 0x18d404f83551846 0x5c03282c71252 0x1024223856b05ca 0x25dc4df80c112ca))) (q (q (w 0x9ea00bc00f136e 0x3e0c136859d024e 0xc425e84bf002e 0x13744df80c112ca) (w 0x5ec4db802b12ee 0x2dbc48c401787d6 0x5c01587170406 0x207413e8b348063)) (q (w 0x10240f885750c36 0x3714381897512b2 0x8cc38185eb0a5e 0x196007897b1436) (w 0x5c04fc2031231 0x80c49340cf8056 0x10241a18574825b 0x20740bf8d4c82c3))))) (q (q (q (q (w 0x10240b085750662 0x128c101891702c3 0xb620b8c3010a5e 0x32c12681cb039e) (w 0x167c1c383e50372 0x30bc6b38203069e 0x34c02a812d02e2 0x128c65b819f1882)) (q (w 0x1c0678e3900ae 0x3c26e80170062 0x25a46b3899e819f 0x5c64d385d90baa) (w 0x72c0e786151ad5 0x6e435680cb049a 0xd3c2cf838707ca 0x4b40cb8c2f1ace))) (q (q (w 0x67c620820300aa 0x33c04f8e390946 0xac00b80070062 0x47a00bc00f09ba) (w 0x1cf41ca82eb1512 0x22fc40e806f0f7e 0x26ac2978575198a 0x28fa015c0e112a6)) (q (w 0x95c43e87a902b6 0x1d12018c0e116b2 0x32e3df873d0f56 0x1cc41a0830b1c55) (w 0x43fc5e6837b0f96 0x6a406587df103a 0x8fc746859f0b76 0x26ac4cd8031047a)))) (q (q (q (w 0x24a4070840912a6 0x1eac1b9825c8063 0x331440e806f0f7e 0x323a065c0e10aea) (w 0x90411f90d706f6 0xb241bd40cf979a 0x1eda0bbcc8d0e62 0x38ac0ab82eb01d6)) (q (w 0x14fc5e6817702b6 0x26ac01885a10196 0x22fc070840912a6 0x2594223889f08ee) (w 0x1f44db89bf0182 0xf12018c97707d6 0x111c0158127018e 0x3c2ce89b70812))) (q (q (w 0x3e0c2ce837107da 0x227c250896504da 0x8ac4b240c7936e 0x32e4d2826d0baa) (w 0x33ac4b284090055 0x11bc065856f18e2 0x1f44db80c71afa 0x138c4bb84470062)) (q (w 0x137444f84ef09e6 0xe4a015c00f002e 0x313c50d82330ab6 0x80c0f74031801e) (w 0x31e101888880fb 0x1f600b807d0055 0x359c0dc859f0189 0x3ec0d08dab185e))))))) (q (q (q (q (q (q (w 0x35f4223856f0b26 0x1f422384a3196e 0x137400b802b000e 0x24460987bc802f) (w 0x3c1638a9905d6 0x1bc437b836a8057 0x2ad203ec00f05be 0x2463a686f30dd6)) (q (w 0x3165ac8a8910f9 0x2f347aa8b4321fd 0x75c06280d713b2 0x8f412381d5050e) (w 0x69c05782770136 0x24448a804100ea 0x175c0b1823700fa 0xedc1e1899b0b3e))) (q (q (w 0x26ac63183590782 0x14bc4b289a512a6 0x3c2ae855b1846 0x49487f910280eb) (w 0x1ea4082876d149e 0x9dc11e825710fa 0x3c40158915034e 0xc9403a80d308d2)) (q (w 0x26ac2978c230916 0xae45f896512a6 0x38aa03ac28b1919 0x2f3403a810509a2) (w 0x1ef41b18a4f21fe 0x3ec203ac2eb0f72 0x322c1a281a3079a 0x6141cf884a80fb)))) (q (q (q (w 0x1f483c869f0d62 0x266c2cf859b0bae 0x1407a90f9064a 0x269422389531356) (w 0x1eac780409192ca 0x8f40c6881d0386 0x16403081d7045e 0x322c03e80630346)) (q (w 0xb3416480911702 0x22fc0158075058e 0x13c44a989ab0ad6 0x259444f897709c2) (w 0x5c4de84ed09ea 0x58a015c92909ba 0xedc057899b0bae 0xab412983c30646))) (q (q (w 0x3a2402a8061048e 0x5145c08d4d0342 0x26942978c230aba 0x15600782a912ca) (w 0xb1c02a8d7d1909 0x24a445f802b00ea 0x13c44a989ab12ca 0x25dc223889f09c2)) (q (w 0x26f427684f5137e 0x212a015c4dd002e 0x30ac0b5832b15a6 0x3c22384a1182e) (w 0x320c249827680ab 0x6a423585cd13e2 0x26ac03a82c71252 0x22fc318896512a6))))) (q (q (q (q (w 0x13744df80550056 0x13b44bb84e109e2 0x5c4de84f5113e 0x1f140f1402b87d6) (w 0xdec7aa8335031e 0x2bc442482ef0442 0x207440a88170f7e 0x3dac0a140558592)) (q (w 0x15d4773837b0a5e 0x32c02a40598586 0x25dc4a989ab134a 0x9c06b8fc880c3) (w 0x95412b8325122a 0x512013c23d0492 0x9c13b8b810916 0x9e4a98c230ab6))) (q (q (w 0x401c1ab83251095 0xf3403081a9004e 0xbbc110837b1562 0x16440e87bf0f56) (w 0xb1c16682c91252 0x26ac0248075137e 0x26dc204844712a6 0x9e45f897712ca)) (q (w 0xf1c6a68b811251 0x22fc2508049137e 0x1cb401384a11b0e 0x13844bb889f0056) (w 0x26f427684f509e2 0x5c2b582e509ba 0x247c2ea8160804f 0x80c4938921122e)))) (q (q (q (w 0x1c154855d1106 0xae180852f0946 0x26ec0b8816112d1 0x14bc25180070056) (w 0x34c02b83011c72 0x582015c00f196e 0x22f445d88b10bb2 0x128c003802b0092)) (q (w 0x15c1808e390a5e 0xae0078cb701a6 0x40cc18b82830e51 0x38e402b802b00b3) (w 0x3c172856b09ba 0x1d402a85748057 0xbba02ac5d90812 0xdec77380618e96))) (q (q (w 0x1d429f82cd0592 0x1562ec840900aa 0x9c01584ed013d 0x9c00b8797002e) (w 0x18e65c909e8057 0x5c0318203037d 0x22aa00bc0270056 0x5c015c0490406)) (q (w 0x3c0444017804e 0xb341648140804f 0xea031c3fd07c2 0x27c251807d854a) (w 0x414c45c4089802e 0x1c7c85b82648123 0x2be6e4803a8137 0x22ea048c52f0121)))))) (q (q (q (q (q (w 0x24415a82ab20a6 0x1eac08e40918a5e 0x25a414085ed1052 0x5c44cf89b312ae) (w 0x220c04889a71376 0x4c2aa85510aae 0x32dc18080d302e6 0x1e5c0038e3900ae)) (q (w 0xbcc4594057801e 0xf8c0b482d48123 0xac42ab858d036e 0x2444bd80c58e1a) (w 0x16bc4ba896d094e 0x1e5c057800700ae 0x15e00b84dd0112 0xea044c1ab049d))) (q (q (w 0x129c1524091802e 0x325c17540af8122 0x17d450381ba81d7 0x267407540f58f6a) (w 0x1634297892d0d42 0x6e41018427051e 0x129c1ae871f0136 0x2a3486980148137)) (q (w 0xf2c3da87b7140e 0x22f416880f31cba 0xbe200ac9510abe 0x5600a811d8406) (w 0x39741e585ed01e9 0x22ec07482d101e6 0x1a8400a894f1346 0x31200ac09b000e)))) (q (q (q (w 0x5484f84a7000e 0x139427b80910136 0x137402b80af0f2e 0x153c0678b58802b) (w 0x29202bc2d120a6 0x39ac187871d028e 0x3ac1d980a08123 0x26ac45f82d101e6)) (q (w 0x24a204dc6a112a6 0x111c7798e7d041a 0x544c98977093e 0x4ac4cd40a1802e) (w 0x22fc20b852f0662 0x111c8448c851ade 0xa9c4df8ef3093e 0x269449480a5936e))) (q (q (w 0x39f404889150142 0x264c4bb849f1de6 0x26a050c015002e 0x2844de8017026e) (w 0x4174237409b802a 0x26c4df80a1980a 0x13744bb8447093e 0x26e00a80171326)) (q (w 0x2a3c15782531cd1 0x1c7480d83651096 0x2f7c21540af801e 0x1b640b382370146) (w 0x316074824f10fe 0x259406283d70ecd 0x2fb207ac0af094a 0x2a7443a82190e7a))))) (q (q (q (q (w 0x163c047852f14c2 0x319413f8fbd1096 0x1764044887f02ce 0x259407485bb0c3a) (w 0x3a42978486824f 0x2f8c0e1412b85a2 0x3e6c48a8fed0322 0x4660d4859d0232)) (q (w 0x42ac19881031659 0x163c0dc83f716e2 0x2f9a0a0c16703ca 0x5020a1c24f1362) (w 0x50c43f816718ca 0x4644cd8f83060e 0x49c4d2812b1d7e 0x1b7407489651252))) (q (q (w 0x3d44db88bf05a2 0x137400b89930136 0x59c6fe4127802a 0x864111856710fe) (w 0x15440518a9d036e 0xecc32f41418a5e 0x153c4248799074e 0x2bbc54e87bb097e)) (q (w 0x5040a8887f0446 0x254c4d5899309ba 0x30c20a1c2d1026e 0x3184051890f163a) (w 0x3a9c7c985d105f6 0x186c30e89a5069a 0x1ae445f81270286 0x264c04d80f5136e)))) (q (q (q (w 0x3c00a84dd002e 0x3a429781c88147 0x50e34089f2824f 0x2ac029808d1229) (w 0x21244d6405382ce 0xb445778a9d0f76 0x14e03d8052811b 0xcc4092873d06e9)) (q (w 0x2ae05b81d321ae 0x14c05a808f0371 0x2d603d81671f7a 0x210c39e804d0229) (w 0x1e641d9865b109e 0x2ac05a84bd0192 0x2f04405878b071a 0x88410e81c70eba))) (q (q (w 0xf2c494808d0432 0x21fc09388bf05a2 0x2694136861d0112 0x3a409b89531356) (w 0x26c07a89b70d72 0x28c252896509ba 0x13600a80171326 0x464113822d05b1)) (q (w 0x212c1a981d300a6 0x1407f4053801e 0xe4403d8217126e 0x84c0584005811e) (w 0x92449b82770382 0x23c002800d0226 0x6a47de80530722 0x38ac08f400582ce))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c3eb89ff0e7a 0x1f341c683411976 0x71c3ae8bc11016 0x360648221043a) (w 0x345778f110f6d 0x4644cd8f83060e 0x11dc25e86ad156e 0x1ae436e89531356)) (q (w 0x4dc09585bb12ca 0x26dc07482d10796 0x129402688bf1252 0x5c4c980f50146) (w 0x3600a809b09ba 0x88c127872f15dd 0x24a4006800510fe 0x259402688bf0256))) (q (q (w 0x3d44db80a3094a 0x115400b899309ba 0x1636e80150136 0x26947888f9312c9) (w 0x186c0ee8abf05c2 0x281c5468a6904ba 0x14bc2a787b50f6e 0xb440798e5d0796)) (q (w 0x264c32688bf03a2 0x1b740748953002e 0x26f404d84f709ca 0x29a2006c015000a) (w 0xf2c3da8279140e 0x22fc16880f31cba 0x26f4272800d136e 0x26c0748953000a)))) (q (q (q (w 0xc047b04005802a 0xafc784899b0302 0x1d9c49482db1e22 0x259443f8c59049e) (w 0x155c07482390b0a 0x2ee44df400d801e 0x137400b8993000a 0x492026c00f002a)) (q (w 0xbac177811f0702 0x3232029c7b70ece 0x1e1430987390212 0x17d418482410312) (w 0x5e4784825704ba 0x259401b8053151a 0xde07489531356 0x266c2f5832106dd))) (q (q (w 0x21fc48a81b30186 0x54467489a51d7e 0x24a401b805f094a 0x344db804d137a) (w 0x144df8557117e 0x264c26e809b01d2 0x544a989ab002e 0x155c0e84005801e)) (q (w 0x3644f80e10a5e 0x121480d83650371 0x40c65e40378e3a 0x22fc72e84970f72) (w 0x5c4c9800d01c2 0x227c27d8977088e 0xe3a026c015000a 0xb442a78b591e56))))) (q (q (q (q (w 0x1bc03588bf03a2 0x6b44b289bf009a 0x13a427e89770026 0x26ac01b89bd09f6) (w 0x3444f80e112a6 0x5400b8993000a 0x1edc72e407b89ba 0xf7a044c9bd07ae)) (q (w 0x2244df8e1d058e 0x259427d89bd117e 0x1ec24f84a512ee 0x5c4c98005113e) (w 0xa44237407b802a 0x3d1408c899a8113 0x3e544f98a81134a 0x13e406d8eb10d06))) (q (q (w 0x2a3475f857912ee 0x24a425f854f140e 0x397482987b50f6e 0x254c4d588bf05a2) (w 0x14006889f01c2 0x26dc36e80171326 0x435a046c01500f6 0x25945e68b590482)) (q (w 0x5b4217854f05a2 0x16442c681d1117e 0x1c9c27484fd009a 0x26ac172808d137a) (w 0x3444f80e112a6 0x137400b8993000a 0x13600a807b0dba 0x139c27c8057117d)))) (q (q (q (w 0x127c252897712ca 0x3844a989ab009a 0x5c4c98005113e 0x13600a807b136e) (w 0x194202bc00f0d5d 0x25dc223849f0112 0x26fc02b89bd09f6 0x264c26e800d009a)) (q (w 0x54002889f002e 0x6e430482a8800b 0xa3c472842d084e 0x5e0028da4802b) (w 0x1ab468d86010305 0x1400b80de809b 0x5e424901e800b 0x1ee1fc8a350c4d))) (q (q (w 0x24a2044c0d118f5 0x1554108408d990a 0xf24046408f8aa2 0x2e5a046c49f088e) (w 0x62a04dc30900de 0xd1c09940a380fe 0x4ec03f831f0736 0x1bc1bb88be8157)) (q (w 0x1cf450e8395024a 0x10245ad881d0f7e 0x264c49e8965136e 0x2c600289ab12a6) (w 0x1ac0918109117d 0x22fc70d8f54816b 0x35c05a89d905d6 0x1efc39e80b101ca)))))) (q (q (q (q (q (w 0x25944db8b5b103a 0x26ac4a98993127a 0x132484a40b1800a 0x1244df80c1137a) (w 0x1400e899b117e 0x2d607089b71356 0x7c3fd87ab1035 0x1134110821d0086)) (q (w 0xff4177811f024a 0x30e42bb87b70ece 0x2d44bb8b730872 0x254c4d5800501c2) (w 0xea44df40b5936e 0x15c411a852f0296 0x1efc39e8a4f0ace 0x219c4328405081e))) (q (q (w 0x266c2f686c30f86 0x7425089bd0e5a 0x254c4d5800506a2 0x3c4c9893d136e) (w 0x30e46598570816f 0x1cf43de881d1c86 0x204c49f40c18eda 0x405d8073148e)) (q (w 0x10c3a887630222 0x291c0738f1480e7 0x1cc72187b7151a 0x3040928d0b0086) (w 0xb44610407381d2 0x1ce07480730177 0x30e42bb8c1d00c5 0x342c10d812480c7)))) (q (q (q (w 0x1efc39e87ab148e 0x18e031881d1026 0x2dc4bb80e9117e 0x2c41af80b5113e) (w 0x26ac00289b71252 0x264c159893d12a6 0x15c469190708163 0x1ef440e81d905d6)) (q (w 0x1d9c3b6873d151a 0x90405c8a28816b 0x494021806f0ec2 0x38402480b5023e) (w 0x15c429783ba816b 0x1cf42d2881d137a 0x2de00780050ece 0x15c4691837f21b5))) (q (q (w 0x1efc1ca83768173 0x41439f80b9103a 0x494021806f117e 0x2d44df80b7023e) (w 0x254c4d5800508ee 0x8ea05cc93d01c2 0x15c41ef89bf0a5e 0x26ac0028477016a)) (q (w 0x2efc4de8b7312a6 0x24f444f80b912ee 0x259405889930566 0x15c410a8576816b) (w 0x1cf44f287bd103a 0x24f205cc7670eda 0x22fa060c99307d6 0x204c175857102b6))))) (q (q (q (q (w 0x2e4594811f0f6e 0xa62061c00512a6 0x97c03a8bcd02b6 0x2e42b8908b06fe) (w 0xe94544812280eb 0xbac1778c6f059a 0x207440987bf13ca 0x39406b88bf00ea)) (q (w 0x7e44de80b90186 0x26ac00280c1137e 0x19344c9893d12a6 0x2d4007892912ca) (w 0x308a03ac2b30162 0x40c0338c4d08ca 0x26fc05b811f024a 0x38449e84a107d6))) (q (q (w 0x1eac1ca881a816b 0x1fec0fb8043003e 0xbac1778d0b024a 0x1edc3b383d102de) (w 0x2dcc21c85710aee 0x26ac00280b512ee 0x7e070893d12a6 0x126407884110111)) (q (w 0x24a46438b81122a 0x227c22384a10156 0x22fa044c00f003e 0x26f401389bf0176) (w 0x2244bb80e9177e 0x7c44f893d000a 0xacc4c980b100ea 0x1adc85581b8803f)))) (q (q (q (w 0x3c58e4027894a 0x2260078a9880eb 0x31ea055c00f101d 0x3c71b40b1801e) (w 0x2de0079008816b 0x41a205dc00f201d 0x3c80040c1801e 0x3260078af88187)) (q (w 0x3c62068c00f171d 0x3c76540e7801e 0x3ce00782da81e3 0x6ba04bc00f012d) (w 0x3c11940f5801e 0x17e007805e81ff 0xe5a082c00f0489 0x15bc20b400f801e))) (q (q (w 0x362084ce6b1de6 0x88410e881b1526 0x10e43db8e4305de 0x161c11680b281b3) (w 0x3c1f9808907ce 0x39c470e810500ae 0x36462c89bf0aae 0x40c033806b00de)) (q (w 0x10e43b3811f024a 0x14494810912ee 0x259400f89531356 0x37c44f80e1136e) (w 0x1bc0aa8294801f 0x2b2401981df0002 0x1d5c3ba878715d6 0x8741498ab11782))))))) (q (q (q (q (q (q (w 0x4fc83a82ef05d6 0x1db453f87b7027a 0x26f44808b29056e 0x26ac00285a1001e) (w 0x227c07089b712ca 0x3424b400181be 0x111c24f8ef30b16 0x3e06f801f12ee)) (q (w 0x2d7c035806f01b1 0x26ac002800f060e 0x227c070896512a6 0xb9a059c99b01be) (w 0x1edc3d5806b118a 0xc1c78887fb16be 0x387400782c715f6 0x26ac00280b3137e))) (q (q (w 0x3844b2801f12a6 0x2ce4cd80df113e 0x40ec45f806b02a9 0x219c10e813d0f56) (w 0x2dec3b68a7f16f2 0x17b448080330d86 0x44cd80b3137a 0x26ac002889f01c2)) (q (w 0x26dc4b280df12a6 0xce047808c8003 0x23600f851d12ee 0x1421c8053117d) (w 0x3a406f89531356 0x281c0a1845a8167 0x4163b38765148e 0x404680b3136d)))) (q (q (q (w 0x2944d2408d92ca 0x39f482e8929041a 0x111c24f8e6b1de6 0x1fea052c0df003e) (w 0xc1c23088bf1bde 0x14052897701d2 0x266c000896501be 0x155c02b408d811a)) (q (w 0x7c28e808d137e 0x2e7c4bb40578002 0x7c28b8032811b 0x53405087268067) (w 0x219c3df907510fe 0xcc4cd85ed0d86 0x234223849f0a2e 0x26dc0008057137a))) (q (q (w 0x37c172801f000a 0x145404780368003 0x8dc43f4033893e 0x1d9c20e824f0cfa) (w 0x25dc14e83d71cfe 0x7c38e86010066 0x22fa019c00112ca 0x37c0028037a17e)) (q (w 0x26fc2ab81ac80af 0x23402bc01f00ae 0x40028033137a 0x77c2eb8c548067) (w 0x435c12c8755134a 0x8dc49482410302 0x1c46c9825d027e 0x20940338c5900de))))) (q (q (q (q (w 0x1fdc5af87ab0efe 0x254c57d83070ff6 0x26f2047c0e112ca 0x23c4bb800f00ae) (w 0x1444f80331336 0x1234062400f8002 0x2444bb80e9060e 0x26fa02bc01f000a)) (q (w 0x127c28b8015006e 0x23406f801f000a 0xcc4cd8057137a 0x25940028001001e) (w 0x16e421780948003 0xc840c8803f0712 0x1a4c642400f80fe 0x2e04013800d162a))) (q (q (w 0x7c00084a501be 0x4c07e84a5001e 0x2a02006c01f0002 0x3e547a2845f061a) (w 0x1a245038a8d148e 0x1edc2a3854f0d06 0x414c1e580db0f6a 0x22fc07482d11cba)) (q (w 0x25dc4a989ab000a 0x37c00f80010026 0x24a4006899b136e 0x26fc02f8270801b) (w 0x7c0008929001a 0x39a405882dc801b 0xce252871d2036 0x141c019823702d9)))) (q (q (q (w 0xb94006871d085a 0x7c00084a501be 0x941d8829a801b 0xbac09e813f0526) (w 0x88c10e87b714fe 0x21440768ae11202 0x26f44d589b7056e 0x6047ed80f0804b)) (q (w 0x143508ac91252 0x10b4009897701d2 0x24a2019c01f0002 0x26fc388836d01e6) (w 0x3f4252800f0066 0x34012842d137a 0x4c4bb80e9113e 0x400280df003e))) (q (q (w 0xce01b89bc801f 0xde00280df001a 0x245401382730145 0x3cc75f822f0fea) (w 0x54506834f1252 0xdc4df85570e22 0x34012842d001e 0x129406f8005113e)) (q (w 0x4009897701d2 0xb94146400d803e 0x1eec1fb8016801f 0x64417683890b72) (w 0x2454111807f0642 0x398c6748ebf10fe 0x392c4d2861d0282 0xb4400780c30c8a)))))) (q (q (q (q (q (w 0x26fc25289b7117e 0x7c006851d005e 0x37a00ac0df0002 0x30d407c400f801e) (w 0x5e30e85d50cc2 0x5c4d2834d087d 0x1ed43dd8aa51092 0x21fc48a822305da)) (q (w 0x12947318ce91d7e 0xd340d485d0802f 0x50430d861d134a 0x544cd800f002e) (w 0xbc4df88bf05a2 0x7c00080df0a3a 0xda2007c9b7001a 0x59c0f487270aae))) (q (q (w 0x2ca43db907510fe 0x144db800f137a 0x25dc07480df05ca 0x3400f80010026) (w 0x129428e80ae801f 0x3c006801f0002 0x3c11c89bf0066 0x406f8005001a)) (q (w 0x15040a94001803e 0x22b42a0820e801b 0x3a400389390c3a 0x128c39a89331276) (w 0x3e14f84a71f42 0x116c79c814b1ab9 0x1cf45238a070f3e 0x207440988110f7e)))) (q (q (q (w 0xe6454f85770606 0x3445940158812 0x25bc4ba89590812 0x42518007000a) (w 0x1c0748014801b 0x250c4b08072802b 0x341ee8477002a 0x362006c001000a)) (q (w 0xb44082812500d6 0x26344c7894d116e 0x128c4b680e9000e 0x1bc5af4015894e) (w 0x25b407480150612 0x25744c884a70946 0x42538005001a 0x116c04e844c801b))) (q (q (w 0x1cf45238aa50606 0x20744098811153e 0x25ec5ad80e90812 0x265c4d989bb12d2) (w 0x14007800d134e 0x425384a3000e 0x2d6c21c8812801b 0x1400ac09f001f)) (q (w 0x4251812d0002 0x1efc7968d2e802f 0x2d6c032881d0362 0x1b7438187351266) (w 0x25d4003896f0bb2 0x34f40ed82ee803f 0x279c58382970cfe 0x3a1c39a89330d86))))) (q (q (q (q (w 0x1efc4f28aa5188a 0x2d6c40e88131022 0x25c44a2800712de 0x964bc840901d2) (w 0x3b340748975003e 0x42518005002e 0x1cd4000400d801a 0x24c403188b0802f)) (q (w 0x25844a18005002e 0x128c4ac80e912c6 0xea006c00d0002 0x36000800d094e) (w 0x2ef200fc00718e9 0x36ac19882891aca 0x20540818af11a9a 0x111c2048b5b143a))) (q (q (w 0x9e0008005013e 0xbe44480a71231 0xba013c5d9004d 0x9c06980e10406) (w 0x9e000800d003e 0x9c007c0e9001d 0x9e000812d000a 0x401387290d39)) (q (w 0x5e00b856b001a 0x2d6c4098b291255 0x2ef419889de805f 0x11c418088830067) (w 0x2054578802f01a6 0x24842ec844716b6 0x27a01bc0070406 0xaa40028037001e)))) (q (q (q (w 0x4003800d002e 0x80c017400f804e 0x17642ed8998805f 0x32b41808032806f) (w 0x2bc401780d308e2 0xaa42238b5b102a 0x92017c007006e 0x3c017801501d2)) (q (w 0x5c0068001000a 0x3e000812d004e 0x3e0078acb0001 0x1f200ac7350e51) (w 0x5e000800d001e 0x2484496811d1221 0x1e5c00387350406 0x219c3df82e2804b))) (q (q (w 0x26ec39a893b167a 0x5ca012c797004a 0x3c00b80251fa6 0x360008005001a) (w 0x3e07484391711 0x246200ac01516dd 0xac48e401780e6 0xd7c000820301de)) (q (w 0x5c48e4025801a 0x541018913125a 0xd7c23b879f004a 0x14000800d1b4a) (w 0x5e0409060802b 0xc0400b820310f5 0x3a412b868908be 0x219c3d587bf20ea)))))))) (q (q (q (q (q (w 0x1e5c59e886114b2 0x4c84f809f054a 0x12a40028da5002a 0x4096800d0002) (w 0x437402c846c8027 0x28dc5cc83c70bc6 0x111c1f787350952 0x12a451b8796802b)) (q (w 0x5642028572804b 0x8741498c810252 0x204c53f82ef027a 0x6742d289010f6e) (w 0x54489888901c2 0xadc3cf86dd0406 0x945df809f004a 0x146d28b990076))) (q (q (w 0x4b4000800d0026 0x3694000400d8002 0x80c0ca891c8027 0x1c3c49540159b92) (w 0x5400040259232 0x159200ac013001a 0xb42dc402783fa 0x3f741dc83bf073a)) (q (w 0x18e403a802718a2 0xc473b860101ea 0x80c65c856b05ca 0x32e42b58203004a) (w 0x1d540ef813e804f 0x1c40de8e2b0efe 0x26c0568d7f0ff6 0x22245d38d71001e)))) (q (q (q (w 0x247c48b88ab050a 0x248448c80e90f3e 0x313c01882031226 0x15ac012400f800e) (w 0x32e4013800f0406 0x40068013002a 0x129c67a4005800a 0x3400a80050076)) (q (w 0x1dc00a40058002 0x6000800d000a 0xecc1d3894b1f31 0xecc1d689d0800b) (w 0x2742006ccc31206 0x13fa007c3ad074e 0x12fc2a480139d82 0x40dc19b83db000a))) (q (q (w 0xe844d5895312ca 0x3a002c61d130e 0x14e4009400f8766 0x40f2009c3a1097e) (w 0x3c00687d101c2 0x2fbc0fa8776801b 0x1efc345882f047e 0x21d4436886f067e)) (q (w 0x1a9c2608d9701c6 0xcb41d08013001a 0x3630e859b001e 0x38c19386811f01) (w 0x266c006833d0a92 0x26940658005003a 0x254c4de819b04ce 0x26fc00089871356))))) (q (w 0x3840678a16800b 0x4e5f988be801f 0x140008987137e 0xc6a002c9b701be) (w 0x26fc30e88bf1bde 0x44c3819b134a 0x5606f89b7137a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761333),(1,1805979735667294212),(2,1144050660900839477),(3,2040039),(4,3579091739247999762454),(5,117112150016204),(6,11602052046341595040710504151654642619933237190709),(7,419246653542194919694588432402089177948189),(8,132506520821961),(9,1116962534965567553),(10,1144050660901093429),(11,1013428676904648849),(14,136354811519177),(15,2039910),(20,262470492258846274375459053589),(26,3579091739244107087892),(28,8449581680389965193363),(29,16711942240),(30,583945313115939302248051153675748200595474),(36,572010483352510495),(37,1540284404982276118),(38,633901773933556344464889741487),(39,56826647007791321735487001621160362056),(40,1441196415341699081),(41,1030000268750879044677725839380),(42,11419241678048235381214009975542681168300674031647),(45,14362787863),(46,596756015677170069455684821045),(48,4169450606598088564784),(60,13490077833),(61,38387896242242555669504073),(63,13490004101),(64,13490069641),(65,103372308125991632708026390),(66,572025878461554750),(67,1031448024290336973),(68,140200551833772),(69,262474421489161483201370275844),(73,16711860310),(75,69219305198679719050182709),(79,16711843924),(84,124826276857168573766492182),(85,9335065928324669931654),(90,9445881522748464226476),(91,9445872508950931685533),(92,10367633172710677823553),(93,9408979020801432281245),(94,13134550210374361554989),(95,124825760307802113252712527),(96,9445872513898264248477),(99,16711385116),(100,1153061709319749852),(101,1117019165720191081),(102,8523427204029581099172),(104,9445881516150320717996),(106,51682885214227),(110,42540468506036443022952400717771669557),(111,2031680),(115,9408857406568660320428),(117,572024229194113086),(123,9150148069893497126999),(125,702643465285042229),(127,1148557009912316124),(128,1499188),(135,38387195225429859092668478),(139,6267579042081445952145536282280001),(141,9408920465211794202772),(144,11364455386441161293829),(150,16712073328),(152,9408974517204422500559),(154,563009333559517271),(156,4612140935322240917521),(164,15369347237),(167,34155954870293305093595158),(178,172884047721946165269810483394343495499798),(186,161631296610310),(187,18777495598732707710884520401312071700),(188,1878069771338424340),(190,874017103607259134218629300233),(196,1315106069726666756),(201,311995045965322454789477769246),(204,12214525975),(205,139103723774005),(210,508960090515578897),(212,15503646887),(218,517249969381994382514134057650763080417326),(225,96768164659336),(230,77380144857956366622785709),(240,136353803935839),(245,2535581006945081635034288777240607),(248,34156213174255431157792848),(250,108210667240147478123126831),(255,20937876512142583823452369077993127944),(257,2039991),(258,2039860),(259,1139547609486663862),(274,14093884498193162969135),(276,16174686383),(279,16174686381),(280,1116944390473293844),(283,16174686353),(289,6490650879656640773300993952727049),(293,69521499341205480950915145),(304,13023964319322235707412),(307,139104865665236),(308,563017030140821533),(336,1441283834368884801),(347,563012082002829357),(348,186922815889437),(349,25502392427),(350,4612194981816908029997),(352,68727060832333),(353,1585329197751590943),(354,572025879401078832),(361,69824827531293),(363,6490650879657268016648745269075999),(372,262470492258846274375459053572),(377,4686036006804967137311),(378,46691668915620048241965111134101348372),(379,7379269648765816537155),(392,11953868503918762827785),(396,14906410433264178700305),(404,16710942750),(407,194072057126932),(412,136905305366640),(413,1148550411634393271),(420,103372308125991632708026399),(429,9408979014206778736845),(432,119687825583426245512011807),(435,12101951365465422479368),(438,1153054011127627949),(444,13577884612119143186529),(446,1139532216055480524),(449,1013398437380734992),(455,15053020595190753755202),(458,1950094376336465940),(464,8322211925),(471,1711436586065436741),(478,1148544913941913775),(487,16711598182),(493,4685981958111276752969),(500,54504919637412299927881258994663759942),(502,1144050651304042549),(521,1769950940997263366),(522,2271892346101135253292025345753104),(533,72845344589573134576918664),(539,3837283095438648590344),(562,8892303538159263228040),(563,124832438029156795909070921),(565,1148550411634393254),(572,4612122919274464075846),(602,563003285842878534),(604,170158797820741757707687475590031625846792),(611,68725987065947),(684,1148554259522642124),(722,15385147560757058314260),(753,121510330744989),(772,1148550411634614491),(789,633901773527655908451873431700),(790,13503584176538181550126),(837,1878068121400131634),(867,153935184723973),(874,1117016417478811854),(876,9335137992517186986129),(903,1008906380478423093),(920,35737349308436),(921,1769950938648330244),(922,2040001),(925,1823994134176776196),(926,3547417),(935,21763099804354644795244548),(955,3910970977696532979718),(959,3547421),(960,3383583),(961,3547423),(967,89168609702059237611552774),(970,1842008535035191302),(971,16913473660),(973,436896997308620808),(981,3547445),(991,3547457),(993,563009333559525456),(994,3252549),(1000,14942340130748496445506),(1005,3481929),(1018,9445818445962918887597),(1037,6247244621162274576897000062631940),(1040,2039915),(1042,3481957),(1045,4686036006804967432230),(1048,3481959),(1060,3481969),(1061,136354073264332),(1067,1153061709319733421),(1071,8032705751221024315005589015511069),(1076,1441214010481057857),(1086,29140413759508),(1124,9298240002969432629444),(1132,436896997912944662),(1151,1581238),(1152,1927609366165757972),(1162,9798992004),(1249,12618036868861838114889),(1252,2892057),(1255,3416421),(1256,279807698323500494243930701892),(1258,423386198426435604),(1259,423386198426435592),(1260,1787965337157812228),(1261,1540284404713701407),(1264,3383639),(1267,563012082338472009),(1276,51682885140499),(1279,126034501659974902866935813),(1280,51682885574663),(1283,3383679),(1285,4686035995259021303839),(1289,3121521),(1292,169330361147421),(1303,1148557009375428796),(1304,3579082729298824781846),(1307,140204713124056),(1310,226505905651792),(1313,272378244514564324466885181462),(1315,3416405),(1319,3514721),(1335,1148557008301686972),(1338,1013427027905683604),(1343,3514653),(1350,3416373),(1352,3579091736498750930966),(1362,3383655),(1373,10478313637148706897932),(1374,109957001838615),(1381,16711745608),(1389,100062068465751),(1390,3800421132487480287254),(1395,423386197285584916),(1398,1585329197751574557),(1400,3449161),(1402,34155991763780352061521928),(1403,31435650401713008532832264),(1409,38387564200843729930035217),(1410,139104932864213),(1413,76776087731462880390602822),(1414,11990861078954968186946),(1428,1878069770264682516),(1429,3121495),(1431,9335025395925070274581),(1435,8377269068686498840691419730460694),(1438,208915733127260),(1447,16711598144),(1451,423386197285658653),(1453,1585329197751697481),(1459,127008962560166),(1461,122414069741461539915972614),(1468,563017030878896190),(1469,563017030878896176),(1489,124825428261900238379884582),(1497,136902621012040),(1503,68725986992181),(1504,1783483730447679532),(1510,14610298737421724516418),(1529,572025877991792671),(1531,123314603042287727034376258),(1548,423386197285642262),(1556,1117003218305491076),(1558,18790662149),(1568,990910679572783251),(1577,11953868506667541897220),(1578,13134568226422474448964),(1580,136352864796681),(1583,47525620721578902731620967330032566290),(1594,16711991398),(1606,35738288832532),(1610,3837283095438514372616),(1612,37783101295547713229389892),(1619,572025878663102551),(1621,77078356174462719247114385),(1623,138004683088038),(1631,1585335794821480477),(1633,2515281262251981731506388558430236),(1639,66498779337646440900501652),(1654,4686022494356415168604),(1656,1148557009375371469),(1663,60450460408816211336028227),(1670,1585320401457192977),(1673,4686036006804967432254),(1677,9445872513900143747292),(1684,3579091739247999860758),(1689,111225344855152483302383633),(1691,34155954870289455863029782),(1696,4612122919274464075798),(1700,129757876101284),(1709,963856087936049173),(1718,9445818463006959935664),(1721,13134590746619634556964),(1722,563003285842878486),(1731,8117540287063193264261),(1735,9445881521099398504670),(1751,391858252255772692),(1752,1544801748974714930),(1757,124832438029156795909070918),(1758,8449622214436684669076),(1770,153936527015953),(1777,67798660490777699302040510613112242205),(1809,140754200305877),(1817,1010265462141191375150966825026),(1823,563017030140936221),(1826,77077913344508114606137545),(1834,9445746392766927315089),(1836,188022797295635),(1857,188574633771116),(1859,4612194980717128286281),(1861,139104932864201),(1863,77380144799411771899814089),(1865,15237506058024617959431),(1868,139652338819167),(1872,1148557009912447198),(1878,188022595969055),(1882,1022438075987951764),(1883,153937466613768),(1884,193520556818509),(1897,2150173130585465956269840052797468),(1898,1121515616441466952),(1901,119687567288493311217205314),(1903,1585335794821365789),(1908,99136086636478846428848196),(1911,77379554490085665703985309),(1914,423386199433322527),(1915,124826276812127629019258942),(1921,279808000370424893023302664236),(1922,15237474523479968129046),(1929,1720444884026400827),(1931,594280739471172763566899650624),(1933,1842020080779714564),(1938,13577312605488242360365),(1943,14905541226988472623148),(1959,42539859942131093882787773411338928148),(1962,14610298723676822274079),(1965,1585388572453380169),(1971,1878069770264682532),(1974,123151745474583),(1975,153937466613780),(1981,85767745667095),(1982,7342241041083630084118),(1983,1540282755446259743),(1985,1117024664284897353),(1988,14611262516537202147359),(1998,153948271599636),(2001,136345952182359),(2002,136354475008087),(2006,136347965448279),(2013,1117016417478754461),(2017,900773258164101192),(2021,4169428084752130891798),(2023,238050106138632),(2025,140204444491992),(2028,16643710999),(2036,69521204585161854402232454),(2037,262470492369526738817313333252),(2073,140754200207561),(2074,139102583947446),(2075,4685981958111478079561),(2083,2211045119104011747347490360803356),(2084,37783101264017566357430308),(2090,1441291535378817055),(2114,9187469457737461080260),(2121,4612194981816908029988),(2127,17047691390),(2150,13134644792563942072388),(2153,1387168612170965012),(2155,1787969188669833225),(2165,3911029531088892821543),(2173,9408839397670124757139),(2179,15385147566807795408964),(2180,37783101322569309785497668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2599041 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5406f8a0b117d 0x44c389bf000a 0x5600081e0800b 0x4332012c0871b79) (w 0x1d9c4e789ff05d2 0x6d2013c5ed023e 0x188478188630d4a 0x17b462a89d1104a)) (q (w 0x1d9c363402b8b36 0xa4174831113fe 0xae2f682bd0056 0x3152013cfcb004d) (w 0x35c014803d104e 0x9e7e585ed004e 0x2b9a016cd37117d 0x280446c838f0f2a))) (q (q (w 0x13847d18fd9005f 0x44c389ab12a6 0x3522018c9b713ce 0x1f0c4cd81810bd6) (w 0x10240188e872092 0x66c4de89b712ca 0xb5a018c001130e 0x17b401491070f6e)) (q (w 0x2a441ec81f08067 0xce2f6803307fa 0x2a4440e80471f9d 0x278402740378aea) (w 0xbbc5bd87b50d02 0xe3c3ca80370cb2 0x3f3a01ecae7026a 0xb0c01b881d0e9e)))) (q (q (q (w 0x22fc019803d07fa 0x254c57380e501ae 0x17b409a835f1356 0x2efc4bb801d1336) (w 0x44c389bd034a 0x13c40f08fd9136e 0x44c3819b137a 0x3dc4d2803101be)) (q (w 0xc400e899b0bda 0x66c4de8bbf12ee 0x44c389b7134a 0x261c7ec802c8063) (w 0xb64b289b70002 0x1ac3ca82f5023d 0x12d446c8437071e 0x1e5425c4033866e))) (q (q (w 0x14dc76d838f21ae 0x35ca01bc337096a 0x47c128857510d2 0x1cf44e7868b1022) (w 0x201c3ff89e10f7e 0x330c26184c10096 0xf660c8fcb0b36 0x22c39e87ab0241)) (q (w 0x1a242218445103a 0xf40048d290ae2 0x3964699874e8013 0x27844248123185a) (w 0x204440b833f0e7a 0x101475c8a91103a 0x254c00a80090bde 0x115400089871356))))) (q (q (q (q (w 0xd7c2dd89b70196 0x26016801d1336 0xf605f83fd1479 0x44c38fd90011) (w 0x350427880268013 0x4d44d58953002a 0xfe00089870bda 0x5e405f84f10051)) (q (w 0x204c40887c3220e 0xfc78d8e3317ee 0x17b48498135030e 0xd7c00e899b0012) (w 0x254c22a80cb005a 0x44c389b71356 0x2efc1d040098b76 0x261c018800912ee))) (q (q (w 0x2592004c0df0002 0x290c06983370c56 0x166c000898715ce 0x156406e835b1336) (w 0x22430d810b0a5e 0x215c05a88bf0192 0x1c1c28a89a50196 0x26dc00089870336)) (q (w 0x244c980df05ca 0x64a014c0051252 0x21f46468731047e 0x152c1d9800e805b) (w 0x2a340bc8b290a8a 0x3e070805315ce 0x14c0bb85f302f1 0x1d9c0c48f668063)))) (q (q (q (w 0x1e2415b90d71d6e 0x3c3e88ed3179a 0x152c01880d701ca 0x6a42e6403f8a8a) (w 0x52407340478b3a 0xef431e80cd0016 0x1674012804716ce 0x3f3c43340258352)) (q (w 0x3b4c5e686c321ae 0x32543db8242808f 0x11c2018305220e 0x944cd8f830bda) (w 0x152c01880d301ae 0x244c980050a8a 0xb94007892908aa 0x259445f89531356))) (q (q (w 0x26dc06f8029137a 0x3dfa018c001130e 0x140419986c31656 0xbba025c80d071e) (w 0x44243db862d043a 0xe2c2018305220e 0xd845bc404f8bda 0x13c02586a316f6)) (q (w 0x20fc4cd8f830bda 0x1cec3ca89d9004a 0x280406980e501ae 0x22fc007803115ce) (w 0x26dc4c389ab12a6 0x417280050dba 0x24a422a80091326 0x269406f8029137a)))))) (q (q (q (q (q (w 0x44c38fd912ca 0x5e43b38f9c804b 0x46c4cd80d30bda 0x26dc4c38025003a) (w 0x244c98001000a 0x3c12012c029137a 0x3dbc43e87650d12 0xc600089870216)) (q (w 0x3d545e086a516f1 0x435c0308221043a 0x1a8c741404b886e 0x100c01f80470106) (w 0x42c00783370096 0x254c4d58001130e 0x13e4b2803101ae 0x201c4ec87bf1f11))) (q (q (w 0x17d401f80831402 0x42c4d589530be6 0x35c0728001130e 0x13a01fc9650062) (w 0x254c01f804b07f6 0x261c19b810b1356 0x259401880d70002 0x110c6d88eac807f)) (q (w 0x100c1fd80470d46 0x17b4849804b04a2 0xc406b803f0b36 0x254c4b28337001e) (w 0x44c3810b1356 0x3dbc0bc8766801f 0x46c4cd80d30bda 0x32c45f800f003a)))) (q (q (q (w 0x26dc4c380250b76 0x264c00080df000a 0xa44de84550012 0xe840f588be800b) (w 0x26dc06f800512ee 0x44c389ab12a6 0x37544e48d0c800b 0x278450c89c28013)) (q (w 0x3e3b38765151a 0x20441ca8f2f1ded 0x2dac86b885f103a 0x38429c800f024a) (w 0x3e56e8107021a 0x1e5403782f50d8d 0x13c41c7802f1e36 0x14e4653807b1402))) (q (q (w 0x80404c401d8d42 0x330c262815d02be 0x254c46c8a311d72 0xba012c53b1356) (w 0x1d640128d751d72 0x1c420987831022 0x3bd44ea880713c2 0x2d5c4ed879b1402)) (q (w 0xcdc45f810b0a76 0x261c4d58953134a 0x964c9800112ca 0x6a42788f7d08d5) (w 0x131c49489bf005e 0x22fc085853b17e6 0x254c012819b137a 0x259400289871356))))) (q (q (q (q (w 0x9606f89930002 0x38427a80b90249 0xfe05d89288053 0x2b744df889f14de) (w 0x1445f810b0a9a 0x94133851512ca 0x261c4de819b134a 0x156482a40478002)) (q (w 0x1b640b382370856 0x201c0338c590f7e 0x2d5c1a489d7113e 0x9406f88bf0216) (w 0x66c4d28337000a 0x25940008987137a 0x6a46574047808e 0x269431887111b1e))) (q (q (w 0x22fc5f98031137e 0x261c44f80e11252 0x940008965000a 0xc629780df008e) (w 0xd9a025ceef096d 0x18140a485b907ee 0xcdc0ff899b06da 0x11aa027c64d12a6)) (q (w 0x6a43188609039a 0x344117804f134a 0x3adc3b587db1252 0x26fc388810b12ca) (w 0x44c380df17e6 0x13e0128005008e 0x59c025c04b0b29 0x1c440278c590866)))) (q (q (q (w 0xc445f8bf3137e 0x940028001130e 0xc629780df008e 0x1a8459e90470d79) (w 0x269419d8928809f 0x275c4df8331066e 0x261c45f810b17e6 0x11c0008965000a)) (q (w 0x261a029c03101be 0x37c02380010026 0x11e5ab88be8027 0xc40008987113e) (w 0x10ac2ac804a8063 0x26fc388803102ce 0x316421982370026 0x4012805300ce))) (q (q (w 0x1c747474013800a 0x261a012c2670a2a 0x3e92018c0011f5a 0x44c38025804a) (w 0x12e2978013000a 0x3b7c02883ab0829 0x29fc52787b71576 0x13d401489011652)) (q (w 0x14607085310a6e 0x4472281310da9 0x1d9c52382b912ee 0x140008987024a) (w 0x1bf2029c0e10026 0x212c0e186b104de 0x35b43fa813103da 0x344216822f06da))))))) (q (q (q (q (q (q (w 0x14c03380578e22 0x264c00280131252 0x26fc02589bd00a2 0x26ac4a9889f0062) (w 0x143268001130e 0x14bc009835f01be 0x261c01289bc8097 0x13c409c40258a5e)) (q (w 0x1460348795071e 0x3eec42590fb1851 0x8bc09887f500fe 0x344216805706da) (w 0x1ae429789290e22 0x14009804b004a 0x264c01889bf0002 0x145c7224015802a))) (q (q (w 0x227c00a8046804b 0x28ba018c001130e 0x2a34869403f807e 0xc6410f87b7058a) (w 0x1b44ec873b1782 0x41188986808f 0xfb406f404b802a 0x2a441ff805080a7)) (q (w 0x1a9c3548c5e80a3 0xb443da80eb0f02 0x21fc3b883190216 0x39544ec873b117e) (w 0x254c055871d0082 0x25dc09b89871356 0x15c5f989bc80af 0x26fc0298993117e)))) (q (q (q (w 0x37c0028001130e 0x34c01880150026 0x12c07480d701ca 0x14291803e80a7) (w 0x12c07489770062 0x333c75a403f80a6 0x6a423585cd0d26 0x1444eb40578c62)) (q (w 0x13c46a04051898e 0xcc419d89a50116 0x171202cc4c71356 0x20c402b89a50b36) (w 0x13c420a83d3008a 0x1443a7880309ba 0x275c2418a311522 0x19344d5895300b2))) (q (q (w 0x35c07280d306be 0x266c00a84c700a6 0x12c07489770022 0x24a408580050026) (w 0x261c01f89bd117e 0x156401240158002 0x14c00a899314ea 0x12c06980e912ee)) (q (w 0x1600280130062 0x226445190371121 0x42c0a74013913a 0x92c4cb40159186) (w 0x31d2012c99112ba 0x40498007206e 0xce449d4031800a 0x268c4a889a9001e))))) (q (q (q (q (w 0x404980070062 0x40498013000a 0x22c2009c005000e 0x4c5d98f170092) (w 0x1400380010126 0x25a474c80148027 0x1c00989a71376 0x9400280010126)) (q (w 0x1400380010126 0x2bd433f817c8027 0x10242ec826916b6 0x1e3a00ac4f5066e) (w 0x20744088dbb0e7a 0x53c2ba8107021a 0x248456d83370bb2 0x249c2048913000e))) (q (q (w 0x9600080050126 0x94018c2030009 0x20447ad80fe804b 0x1c0c0a78b370a5e) (w 0xfe2ec83370d56 0x1c44c889d1ef6 0x9400280010126 0x2af460c40138026)) (q (w 0x24c00988911f86 0x1401d80050002 0x10241308ede8027 0x44c28d5b1312) (w 0x248400a892a804b 0x1c4898025124e 0x560188013000a 0x2efc4f380551101)))) (q (q (q (w 0x223425a87351116 0x1c44c83371136 0x22740028001112a 0x5600980151142) (w 0x96c09f80230005 0x4bc3d5877f0ee6 0x1a94083810d0216 0x350401a881d0d06)) (q (w 0x3f0c65f84c71c7e 0x44ad894301c2 0x544b3889109ea 0x3db456e40038026) (w 0x25f444b8007131a 0xc002800112ba 0x4e000891a8007 0x14e449640158062))) (q (q (w 0x47c05487648047 0xd647f8910804b 0x1162b8832f19d9 0x421423a844b01f5) (w 0x247c4ec831d0032 0x244c01e800d179a 0x246400389211246 0x137449582070742)) (q (w 0x109420d800a801b 0x247c18e8389210a 0x13cc271800d0baa 0x21ec040804509ba) (w 0x30640d280d5021a 0x2464103861d006a 0x38449689211256 0x8c00280070742)))))) (q (q (q (q (q (w 0x364938003002a 0x40ca00ccb4f0009 0x8e49589190e06 0xc00683a1000a) (w 0x27646f14003802a 0x2bb408681071e36 0xe0188002801b 0xd627a8ca71259)) (q (w 0xb455d801b0019 0x204c53f8923124e 0x240405c80291ede 0x244c27a80e10b4a) (w 0xc01a80190dba 0x12001c031002a 0xe001800d818e 0xe001803b0009))) (q (q (w 0x6600282030031 0x245c000805b15b9 0x1400380131242 0x3a2c002401b8062) (w 0x6c00280030f2e 0x2ca43db82a08053 0x25c18e84dd002e 0x45c19f881a802f)) (q (w 0x7d4491892d1616 0x5e40c387b7105a 0x17542f69093057a 0x3844908017123e) (w 0x3f4c00989130d72 0x1400184b1000e 0x5e00c80290036 0x3f4c49682d31231)))) (q (q (q (w 0x1400b80130962 0x80c493801b0006 0x2b2a001c00d000a 0x3600f803b206e) (w 0x7c496805b007d 0x40028093001a 0xec0028203122e 0x360028797000a)) (q (w 0x4dc0128b2f02c9 0x244c84f89230332 0x24742578a370406 0x1410180010126) (w 0x421434988c8802f 0x6e257831d0712 0x7c00680170f2d 0x1cca006c0050006))) (q (q (w 0x1e2c77484450042 0x27842338af11386 0x15d40218811102a 0x10242ec833715ee) (w 0x25e41019034802f 0x400280930742 0x36002812d001a 0x340028b050f2d)) (q (w 0x1404983a1013e 0xebc586400d8002 0x1a84774865b07d2 0x150c2ec83370c3a) (w 0x1f5442d83db0a92 0x5c0a740219086 0x3fa41a585e2802f 0xe403c801b070a))))) (q (q (q (q (w 0x6e2578007063a 0x152012c0011169 0x252422a80250a6a 0x14003897f1302) (w 0x34000895b13ce 0x15445a40258032 0x256c4f38025098e 0x1c4a4898112fe)) (q (w 0x640068455000a 0xca400240258002 0xda014c0250a76 0xb60198107021a) (w 0xc615d8a1306f1 0x279c01888af0059 0x14ec00685d90812 0x94014853b1162))) (q (q (w 0x42c45d40298032 0x253c4d0895f005e 0xb040128005000e 0xb60068029098e) (w 0xb467f80171595 0x5e00280250052 0x61c2b68c531931 0x166c2ea90930056)) (q (w 0x244c76d87c5123e 0x9629b85310582 0xf401381871fd5 0x131c48f85d52126) (w 0xb044908923004a 0x80c00d89130026 0x1c000801706be 0x115435c8003000a)))) (q (q (q (w 0x4b4002803b001a 0xb2c8754013800a 0x3c943bb4017859e 0x21242e182251e26) (w 0x218c5528a071d26 0x176419b804f0042 0xf6c2a485430c3a 0x163c1fb82f71042)) (q (w 0xf6c17983830a5e 0x862b581371606 0x7c0108fd3213d 0x115428b8019002a) (w 0x1400984ad0006 0x7e0028acb001a 0x344c41582bd002d 0x248c48f892d1616))) (q (q (w 0x1cd47e989111242 0x1c00082030036 0x12b400686b90006 0x4b400f80050026) (w 0x27c0024003800a 0x7ac45540038006 0xc10189131246 0x540068019000a)) (q (w 0x2752001c005025a 0xcdc29c800100b6 0x247400280071242 0x2f4177400d802a) (w 0x175c5d187b5103e 0x13468d40138b36 0x43c7978013123e 0x104c39d878b02ea)))))))) (q (q (q (q (w 0x8a400680e501ae 0x222429180b703e6 0x244c0018a01001e 0x6449180071242) (w 0x5448e8539000a 0x348198916801b 0x18dc1be400d800a 0x3e6788ea10192)) (q (w 0x21ec1fb8cab0181 0x30640048a911112 0xcdc007852f0332 0x24b401186ab122e) (w 0x2464001892b001a 0x247400280071242 0x27e40234009802a 0x3e56d8014801b))) (q (q (w 0x11e4278805b005d 0x245c19b84b5001e 0x248449180092066 0x244c000891d1232) (w 0x260028007002a 0x2448c8e230009 0xe82004c0050406 0x36ba007c0150e1e)) (q (w 0x10f4000833700b6 0x24003892101d2 0x3d3a000c005002a 0x245c76a842d0332) (w 0x3a421e80030002 0x1400783a1177e 0x1410180150012 0x1e1e780048003)))) (q (q (q (w 0x2619b84b50039 0x329c278800d0971 0x14e404282cb059e 0xe3c1e6800a801b) (w 0x34069879508de 0x1194020805d10f6 0x361c6208079122a 0x13c448b84af0022)) (q (w 0x2444484c709ba 0x247401a8539194e 0x244c38589191246 0x1c5c38f892b001e) (w 0x1400a80030002 0x1c2c49680070032 0x80c00180050002 0xe0808001800a))) (w 0xc49480010409 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h20 h27 h28 h30 h44 h58 h59 h64 h79 h92 h116 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2599041 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1143 21),Z2022,Z2790⟩,⟨⟨Z186,(R Z3940 u79 79),Z186,Z186⟩,(R u92 Z1427 92),(R (R Z2194 u44 44) u59 59),(R u57 Z2924 57)⟩,⟨⟨(R Z511 u76 76),Z4038,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1712,Z2351,(R Z3263 u123 123)⟩,⟨⟨Z883,Z4127,Z883,Z883⟩,Z1866,Z2469,Z3460⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1197,Z2048,Z2813⟩,⟨⟨Z353,Z3959,Z353,Z353⟩,(R u85 Z1488 85),Z2251,(R u57 Z3106 57)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z4058 u27 27),(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1754,Z2373,Z3308⟩,⟨⟨(R (R Z957 u20 20) u27 27),Z4148,(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,(R u101 (R Z1904 u69 69) 101),Z2541,Z3546⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,(R u57 Z1245 57),(R u57 Z2074 57),Z2851⟩,⟨⟨(R u65 Z437 65),(R Z3979 u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1548,(R u37 Z2281 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z698,Z4078,Z698,Z698⟩,Z1787,Z2392,Z3328⟩,⟨⟨(R u92 Z1032 92),Z4167,(R u92 Z1032 92),(R u92 Z1032 92)⟩,(R u101 Z1937 101),(R Z2618 u59 59),Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1317 92),(R (R Z2143 u44 44) u58 58),(R Z2884 u64 64)⟩,⟨⟨(R u12 Z471 12),(R Z4019 u20 20),(R u12 Z471 12),(R u12 Z471 12)⟩,Z1597,Z2332,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z748 u16 16),Z4108,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1825,(R Z2430 u79 79),Z3427⟩,⟨(R u85 Z1103 85),Z1983,(R u37 (R u21 Z2720 21) 37),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1158 85),Z2028,Z2794⟩,⟨⟨(R Z270 u5 5),(R Z3945 u27 27),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1438 92),Z2201,(R u57 Z2928 57)⟩,⟨⟨(R u12 Z517 12),Z4046,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1727,Z2358,Z3294⟩,⟨⟨(R Z906 u20 20),Z4131,(R Z906 u20 20),(R Z906 u20 20)⟩,(R Z1870 u116 116),Z2477,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1215,Z2052,Z2824⟩,⟨⟨Z396,(R Z3964 u79 79),Z396,Z396⟩,Z1530,Z2257,(R u57 Z3118 57)⟩,⟨⟨Z621,(R (R Z4062 u27 27) u60 60),Z621,Z621⟩,Z1758,Z2377,Z3314⟩,⟨⟨Z971,Z4154,Z971,Z971⟩,(R u37 Z1908 37),(R Z2563 u58 58),Z3569⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3829,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u121 Z1277 121),(R u121 Z2096 121),Z2856⟩,⟨⟨(R u65 Z446 65),(R Z3985 u27 27),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1556,(R u37 Z2296 37),Z3193⟩,⟨⟨Z714,Z4083,Z714,Z714⟩,Z1797,Z2399,Z3337⟩,⟨(R u85 Z1060 85),(R u101 Z1941 101),Z2639,Z3641⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3880,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u92 Z1368 92),Z2158,Z2889⟩,⟨⟨(R u12 Z475 12),(R Z4023 u20 20),(R u12 Z475 12),(R u12 Z475 12)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2339,Z3239⟩,⟨⟨Z819,Z4113,Z819,Z819⟩,(R Z1842 u44 44),(R Z2434 u79 79),Z3434⟩,⟨(R u85 Z1107 85),(R u101 Z1988 101),(R u101 (R u85 Z2746 85) 101),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1168 85),Z2032,Z2798⟩,⟨⟨Z293,Z3949,Z293,Z293⟩,(R u21 Z1458 21),Z2211,(R u121 Z2941 121)⟩,⟨⟨(R Z538 u27 27),(R Z4050 u27 27),(R Z538 u27 27),(R Z538 u27 27)⟩,Z1734,Z2365,Z3298⟩,⟨⟨Z925,Z4137,Z925,Z925⟩,(R u101 Z1889 101),Z2484,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1223,Z2056,Z2837⟩,⟨⟨Z403,(R Z3969 u79 79),Z403,Z403⟩,Z1538,Z2266,(R u121 Z3143 121)⟩,⟨⟨Z651,Z4067,Z651,Z651⟩,Z1765,Z2383,Z3318⟩,⟨⟨Z983,Z4159,Z983,Z983⟩,(R u37 Z1912 37),(R (R Z2588 u116 116) u122 122),Z3612⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3835,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1296,(R u121 Z2109 121),Z2863⟩,⟨⟨Z455,Z3998,Z455,Z455⟩,Z1563,(R u101 Z2313 101),Z3204⟩,⟨⟨Z722,Z4095,Z722,Z722⟩,Z1801,Z2409,Z3357⟩,⟨(R u85 Z1068 85),(R u37 Z1960 37),(R (R Z2645 u116 116) u123 123),Z3649⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3884,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u92 Z1373 92),(R Z2167 u122 122),Z2901⟩,⟨⟨Z492,(R Z4027 u20 20),Z492,Z492⟩,(R u37 (R u1 Z1666 1) 37),Z2343,Z3247⟩,⟨⟨(R (R Z828 u76 76) u79 79),Z4118,(R (R Z828 u76 76) u79 79),(R (R Z828 u76 76) u79 79)⟩,Z1846,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3445⟩,⟨(R u85 Z1112 85),(R u101 Z1998 101),Z2766,Z3707⟩⟩⟩,⟨⟨⟨⟨Z35,Z3762,Z35,Z35⟩,Z1182,Z2043,Z2804⟩,⟨⟨(R Z323 u5 5),Z3954,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1478 85),(R Z2220 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4054 u27 27),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1750,Z2369,Z3302⟩,⟨⟨Z931,Z4141,Z931,Z931⟩,(R u101 Z1894 101),Z2488,Z3522⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1229,Z2060,Z2841⟩,⟨⟨(R u1 Z417 1),(R Z3973 u79 79),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1544,(R Z2274 u76 76),Z3158⟩,⟨⟨Z678,Z4072,Z678,Z678⟩,Z1774,Z2388,Z3323⟩,⟨⟨(R u92 Z1023 92),Z4163,(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u101 Z1933 101),(R (R Z2593 u116 116) u122 122),Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2138 u44 44) u58 58),Z2878⟩,⟨⟨(R u12 Z463 12),(R Z4012 u60 60),(R u12 Z463 12),(R u12 Z463 12)⟩,Z1583,(R u101 Z2322 101),(R Z3209 u122 122)⟩,⟨⟨Z740,Z4103,Z740,Z740⟩,Z1813,Z2416,Z3384⟩,⟨(R u21 Z1077 21),(R u37 Z1970 37),Z2653,Z3654⟩⟩,⟨⟨⟨Z177,(R Z3900 u20 20),Z177,Z177⟩,(R u92 Z1421 92),Z2183,Z2909⟩,⟨⟨Z505,(R (R Z4031 u20 20) u60 60),Z505,Z505⟩,(R u101 (R u65 Z1692 65) 101),Z2347,(R Z3258 u123 123)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4122,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1855,Z2462,Z3452⟩,⟨(R u21 Z1132 21),Z2016,Z2771,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3721,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1144 21),Z2023,Z2791⟩,⟨⟨(R Z188 u76 76),Z3942,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u92 Z1429 92),(R (R Z2195 u44 44) u59 59),(R u57 Z2925 57)⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,Z1723,Z2353,Z3291⟩,⟨⟨Z900,Z4128,Z900,Z900⟩,(R Z1867 u116 116),Z2472,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1202,Z2049,Z2814⟩,⟨⟨Z372,Z3960,Z372,Z372⟩,(R u85 Z1490 85),Z2252,(R u57 Z3111 57)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z4059 u27 27),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1755,Z2374,Z3309⟩,⟨⟨Z967,Z4150,Z967,Z967⟩,Z1905,Z2554,Z3563⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u121 Z1265 121),(R u57 Z2076 57),Z2852⟩,⟨⟨(R u65 Z440 65),(R Z3980 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1549,(R u37 Z2284 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z700,Z4079,Z700,Z700⟩,Z1788,Z2394,Z3331⟩,⟨(R Z1038 u116 116),(R u101 Z1938 101),(R Z2619 u59 59),Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1325 92),Z2145,(R Z2885 u64 64)⟩,⟨⟨(R u12 Z472 12),(R Z4020 u20 20),(R u12 Z472 12),(R u12 Z472 12)⟩,(R Z1600 u79 79),Z2333,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z749 u16 16),Z4110,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1831,(R Z2431 u79 79),Z3428⟩,⟨(R u85 Z1104 85),(R u101 Z1985 101),(R u101 (R u85 Z2736 85) 101),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1159 85),Z2029,Z2795⟩,⟨⟨(R Z272 u5 5),Z3946,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u92 (R Z1441 u76 76) 92),Z2203,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u12 Z519 12),(R Z4047 u60 60),(R u12 Z519 12),(R u12 Z519 12)⟩,Z1728,Z2359,Z3295⟩,⟨⟨Z921,Z4132,Z921,Z921⟩,(R u37 Z1873 37),Z2479,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1218,Z2053,Z2829⟩,⟨⟨Z400,(R (R Z3965 u27 27) u79 79),Z400,Z400⟩,Z1532,Z2260,(R u121 Z3132 121)⟩,⟨⟨Z622,(R Z4063 u27 27),Z622,Z622⟩,Z1760,Z2379,Z3315⟩,⟨⟨Z972,(R Z4156 u60 60),Z972,Z972⟩,(R u37 Z1909 37),(R Z2565 u58 58),Z3570⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u121 Z1280 121),(R u121 Z2100 121),Z2858⟩,⟨⟨(R u65 Z447 65),(R Z3986 u27 27),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1557,(R u101 Z2304 101),Z3194⟩,⟨⟨Z718,Z4084,Z718,Z718⟩,Z1798,Z2400,Z3339⟩,⟨(R u85 Z1062 85),Z1957,(R (R Z2641 u116 116) u123 123),Z3642⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3881,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u92 Z1369 92),Z2161,Z2893⟩,⟨⟨Z476,(R Z4024 u20 20),Z476,Z476⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2340,Z3240⟩,⟨⟨Z823,Z4114,Z823,Z823⟩,(R Z1843 u44 44),Z2435,Z3436⟩,⟨(R u85 Z1108 85),(R u101 Z1995 101),Z2753,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1169 85),Z2033,Z2799⟩,⟨⟨(R Z296 u69 69),Z3950,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1461 21),Z2214,(R u121 Z2942 121)⟩,⟨⟨Z554,(R Z4051 u27 27),Z554,Z554⟩,Z1735,Z2366,Z3299⟩,⟨⟨Z927,(R Z4138 u60 60),Z927,Z927⟩,(R u101 Z1890 101),Z2485,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3791,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1224,Z2057,Z2838⟩,⟨⟨Z404,(R Z3970 u79 79),Z404,Z404⟩,Z1541,Z2270,(R u121 Z3144 121)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4068,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1770,Z2385,Z3319⟩,⟨⟨Z985,Z4160,Z985,Z985⟩,(R u37 Z1913 37),(R (R Z2589 u116 116) u122 122),Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1309 u28 28) u30 30),Z2112,Z2869⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,Z1569,(R u101 Z2316 101),(R Z3205 u122 122)⟩,⟨⟨Z723,(R Z4097 u60 60),Z723,Z723⟩,Z1808,Z2411,Z3372⟩,⟨(R u85 Z1073 85),(R u37 Z1961 37),(R Z2646 u123 123),Z3651⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3885,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u92 Z1375 92),(R Z2168 u122 122),(R Z2906 u116 116)⟩,⟨⟨Z495,(R Z4028 u20 20),Z495,Z495⟩,(R u37 (R u1 Z1672 1) 37),Z2344,Z3251⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4119,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1848,(R (R Z2459 u16 16) u64 64),Z3446⟩,⟨Z1129,(R u101 Z2000 101),Z2767,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1190,Z2044,Z2806⟩,⟨⟨Z332,Z3955,Z332,Z332⟩,(R u85 Z1481 85),(R Z2221 u123 123),(R u92 Z3097 92)⟩,⟨⟨(R u12 Z567 12),(R Z4055 u27 27),(R u12 Z567 12),(R u12 Z567 12)⟩,Z1751,Z2370,Z3303⟩,⟨⟨Z932,(R Z4145 u60 60),Z932,Z932⟩,(R u101 Z1895 101),(R u57 Z2490 57),Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1230,Z2064,Z2842⟩,⟨⟨(R u1 Z421 1),(R Z3974 u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1545,(R Z2275 u76 76),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4075,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1775,Z2389,Z3325⟩,⟨⟨(R u92 Z1026 92),Z4164,(R u92 Z1026 92),(R u92 Z1026 92)⟩,(R u101 Z1934 101),Z2594,Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2140 u44 44) u58 58),(R Z2880 u64 64)⟩,⟨⟨Z465,Z4016,Z465,Z465⟩,Z1586,Z2325,(R Z3210 u122 122)⟩,⟨⟨Z743,Z4104,Z743,Z743⟩,Z1814,Z2420,Z3395⟩,⟨(R u21 Z1080 21),(R u37 Z1971 37),Z2659,Z3656⟩⟩,⟨⟨⟨Z179,(R Z3902 u27 27),Z179,Z179⟩,(R u92 Z1422 92),Z2188,(R Z2910 u116 116)⟩,⟨⟨(R Z506 u76 76),(R Z4032 u20 20),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u101 (R u65 Z1698 65) 101),Z2348,(R Z3259 u123 123)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4123,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1859,Z2464,Z3454⟩,⟨(R u21 Z1133 21),Z2017,Z2776,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),Z2025,Z2792⟩,⟨⟨(R Z191 u76 76),(R Z3943 u20 20),(R Z191 u76 76),(R Z191 u76 76)⟩,(R u92 Z1433 92),Z2197,(R u57 Z2926 57)⟩,⟨⟨(R u12 Z513 12),Z4042,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1724,Z2354,Z3292⟩,⟨⟨Z901,Z4129,Z901,Z901⟩,(R Z1868 u116 116),Z2473,Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1205 u20 20),Z2050,Z2815⟩,⟨⟨(R Z375 u16 16),(R Z3961 u79 79),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1493 85),Z2254,(R u57 Z3112 57)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4060 u27 27),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1756,Z2375,Z3310⟩,⟨⟨Z969,(R Z4151 u60 60),Z969,Z969⟩,(R u37 Z1906 37),Z2560,Z3564⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u121 Z1271 121),(R u57 Z2080 57),Z2853⟩,⟨⟨(R u65 Z441 65),(R Z3981 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1552,(R u37 Z2285 37),Z3186⟩,⟨⟨Z708,Z4081,Z708,Z708⟩,Z1791,Z2395,Z3333⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),(R Z2620 u59 59),Z3635⟩⟩,⟨⟨⟨Z139,Z3878,Z139,Z139⟩,(R u92 Z1328 92),Z2152,Z2887⟩,⟨⟨(R u12 Z473 12),(R Z4021 u20 20),(R u12 Z473 12),(R u12 Z473 12)⟩,Z1606,Z2335,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z817,(R Z4111 u60 60),Z817,Z817⟩,(R Z1839 u44 44),(R Z2432 u79 79),Z3432⟩,⟨(R u85 Z1105 85),(R u101 Z1986 101),(R u101 (R u85 Z2742 85) 101),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1166 85),Z2030,Z2796⟩,⟨⟨Z284,Z3947,Z284,Z284⟩,(R u92 (R Z1443 u76 76) 92),Z2205,(R u121 Z2939 121)⟩,⟨⟨(R u12 Z521 12),Z4048,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1729,Z2361,Z3296⟩,⟨⟨Z922,Z4134,Z922,Z922⟩,(R u37 Z1879 37),Z2482,Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1220,Z2054,Z2830⟩,⟨⟨Z401,(R Z3966 u79 79),Z401,Z401⟩,Z1533,Z2261,(R u121 Z3137 121)⟩,⟨⟨(R Z643 u5 5),(R Z4064 u27 27),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1761,Z2380,Z3316⟩,⟨⟨Z980,(R Z4157 u60 60),Z980,Z980⟩,(R u37 Z1910 37),(R Z2567 u58 58),Z3609⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3831,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1282,(R u121 Z2102 121),Z2859⟩,⟨⟨(R u65 Z449 65),Z3992,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1561,(R u101 Z2307 101),Z3198⟩,⟨⟨Z719,Z4085,Z719,Z719⟩,Z1799,Z2401,Z3341⟩,⟨(R u85 Z1064 85),Z1958,(R (R Z2642 u116 116) u123 123),Z3644⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3882,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u92 Z1370 92),(R Z2164 u122 122),Z2899⟩,⟨⟨Z478,(R Z4025 u20 20),Z478,Z478⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2341,Z3245⟩,⟨⟨(R (R Z824 u76 76) u79 79),Z4115,(R (R Z824 u76 76) u79 79),(R (R Z824 u76 76) u79 79)⟩,(R Z1844 u44 44),Z2437,Z3437⟩,⟨(R u85 Z1109 85),(R u101 Z1996 101),Z2764,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1170 85),Z2034,Z2802⟩,⟨⟨(R Z297 u69 69),Z3951,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1467 21),(R Z2217 u123 123),(R u121 Z2943 121)⟩,⟨⟨Z558,(R Z4052 u27 27),Z558,Z558⟩,Z1737,Z2367,Z3300⟩,⟨⟨Z929,Z4139,Z929,Z929⟩,(R u101 Z1891 101),Z2486,Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3792,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1226,Z2058,Z2839⟩,⟨⟨Z405,(R Z3971 u79 79),Z405,Z405⟩,Z1542,(R Z2271 u76 76),(R u121 Z3150 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4069,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1771,Z2386,Z3321⟩,⟨⟨(R u92 Z1017 92),Z4161,(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u37 Z1915 37),(R (R Z2591 u116 116) u122 122),Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2117,Z2872⟩,⟨⟨(R u12 Z460 12),Z4010,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1573,(R u101 Z2317 101),(R Z3206 u122 122)⟩,⟨⟨Z736,(R Z4098 u60 60),Z736,Z736⟩,Z1810,Z2413,Z3375⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1962 37),Z2648,Z3652⟩⟩,⟨⟨⟨Z173,Z3886,Z173,Z173⟩,Z1379,(R Z2169 u122 122),(R Z2907 u116 116)⟩,⟨⟨Z503,(R Z4029 u20 20),Z503,Z503⟩,(R u37 (R u1 Z1677 1) 37),Z2345,Z3252⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4120,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1849,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3447⟩,⟨(R u21 Z1130 21),Z2009,Z2768,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1191,Z2045,Z2811⟩,⟨⟨Z333,Z3957,Z333,Z333⟩,(R u85 Z1482 85),(R Z2222 u123 123),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4056 u27 27),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,Z1752,Z2371,Z3304⟩,⟨⟨Z933,Z4146,Z933,Z933⟩,(R u101 Z1896 101),(R u121 Z2516 121),Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,(R u57 Z2067 57),Z2849⟩,⟨⟨Z429,(R Z3977 u79 79),Z429,Z429⟩,Z1546,Z2276,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4076 u60 60),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1782,Z2390,Z3326⟩,⟨⟨Z1027,(R Z4165 u60 60),Z1027,Z1027⟩,(R u101 Z1935 101),(R Z2615 u59 59),Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2141 u44 44) u58 58),(R Z2881 u64 64)⟩,⟨⟨Z469,(R Z4017 u20 20),Z469,Z469⟩,Z1588,Z2329,Z3211⟩,⟨⟨(R Z746 u16 16),Z4105,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1817,Z2425,Z3401⟩,⟨(R u21 Z1083 21),(R u37 Z1972 37),(R u37 (R u21 Z2710 21) 37),Z3658⟩⟩,⟨⟨⟨Z180,Z3906,Z180,Z180⟩,(R u92 Z1424 92),(R (R Z2191 u44 44) u59 59),(R Z2911 u116 116)⟩,⟨⟨(R Z508 u76 76),(R Z4033 u20 20),(R Z508 u76 76),(R Z508 u76 76)⟩,(R u101 (R u65 Z1703 65) 101),Z2349,(R Z3260 u123 123)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4124,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1862,Z2466,Z3456⟩,⟨(R u21 Z1140 21),Z2019,Z2777,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1157 85),Z2026,Z2793⟩,⟨⟨Z247,Z3944,Z247,Z247⟩,(R u92 Z1435 92),Z2198,(R u57 Z2927 57)⟩,⟨⟨(R u12 Z516 12),Z4045,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1726,Z2356,Z3293⟩,⟨⟨Z903,(R Z4130 u60 60),Z903,Z903⟩,(R Z1869 u116 116),Z2474,Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1214,Z2051,Z2823⟩,⟨⟨Z393,(R (R Z3963 u20 20) u79 79),Z393,Z393⟩,Z1496,Z2255,(R u57 Z3117 57)⟩,⟨⟨Z619,(R Z4061 u27 27),Z619,Z619⟩,Z1757,Z2376,Z3312⟩,⟨⟨Z970,Z4153,Z970,Z970⟩,(R u37 Z1907 37),(R Z2562 u58 58),Z3566⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1274 121),(R u121 Z2093 121),Z2855⟩,⟨⟨(R u65 Z443 65),(R Z3982 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1553,(R u37 Z2287 37),Z3187⟩,⟨⟨Z709,Z4082,Z709,Z709⟩,Z1796,Z2398,Z3335⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),Z2636,Z3639⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,(R Z1339 u122 122),Z2154,Z2888⟩,⟨⟨(R u12 Z474 12),(R Z4022 u20 20),(R u12 Z474 12),(R u12 Z474 12)⟩,(R (R (R Z1627 u16 16) u28 28) u30 30),Z2336,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z818,Z4112,Z818,Z818⟩,(R Z1840 u44 44),(R Z2433 u79 79),Z3433⟩,⟨(R u85 Z1106 85),(R u101 Z1987 101),(R u101 (R u85 Z2745 85) 101),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1167 85),Z2031,Z2797⟩,⟨⟨Z288,Z3948,Z288,Z288⟩,(R u92 (R Z1446 u76 76) 92),Z2207,(R u121 Z2940 121)⟩,⟨⟨Z530,Z4049,Z530,Z530⟩,Z1732,Z2362,Z3297⟩,⟨⟨Z924,Z4135,Z924,Z924⟩,(R u37 (R Z1888 u5 5) 37),Z2483,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1221,Z2055,Z2832⟩,⟨⟨Z402,(R Z3967 u79 79),Z402,Z402⟩,Z1536,Z2263,(R u121 Z3138 121)⟩,⟨⟨(R Z644 u5 5),Z4065,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1763,Z2382,Z3317⟩,⟨⟨Z982,Z4158,Z982,Z982⟩,(R u37 Z1911 37),Z2586,Z3610⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3832,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1288,(R u121 Z2106 121),Z2862⟩,⟨⟨(R u65 Z450 65),Z3996,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1562,(R u101 Z2310 101),Z3199⟩,⟨⟨Z720,Z4089,Z720,Z720⟩,Z1800,Z2402,Z3351⟩,⟨(R u85 Z1066 85),(R u37 Z1959 37),(R (R Z2644 u116 116) u123 123),Z3645⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3883,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u92 Z1372 92),(R Z2166 u122 122),Z2900⟩,⟨⟨Z479,(R Z4026 u20 20),Z479,Z479⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2342,Z3246⟩,⟨⟨(R (R Z826 u76 76) u79 79),Z4117,(R (R Z826 u76 76) u79 79),(R (R Z826 u76 76) u79 79)⟩,Z1845,(R (R Z2456 u44 44) u64 64),Z3439⟩,⟨(R u85 Z1111 85),(R u101 Z1997 101),Z2765,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3761,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1171 85),Z2042,Z2803⟩,⟨⟨(R Z298 u69 69),Z3952,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1475 85),(R Z2219 u123 123),(R u121 Z2944 121)⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4053 u27 27),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1749,Z2368,Z3301⟩,⟨⟨Z930,Z4140,Z930,Z930⟩,(R u101 Z1892 101),Z2487,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1227,Z2059,Z2840⟩,⟨⟨Z406,(R Z3972 u79 79),Z406,Z406⟩,Z1543,(R Z2273 u76 76),Z3155⟩,⟨⟨Z671,Z4070,Z671,Z671⟩,Z1773,Z2387,Z3322⟩,⟨⟨(R u92 Z1020 92),(R Z4162 u60 60),(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R u101 Z1932 101),(R Z2592 u122 122),Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2135,Z2875⟩,⟨⟨(R u12 Z462 12),(R Z4011 u60 60),(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1579 u27 27),(R u101 Z2320 101),(R Z3207 u122 122)⟩,⟨⟨Z737,Z4101,Z737,Z737⟩,Z1811,Z2414,Z3378⟩,⟨Z1076,(R u37 Z1969 37),Z2650,Z3653⟩⟩,⟨⟨⟨Z174,(R Z3897 u79 79),Z174,Z174⟩,(R Z1393 u123 123),Z2170,(R Z2908 u116 116)⟩,⟨⟨Z504,(R Z4030 u20 20),Z504,Z504⟩,(R u37 (R u1 Z1678 1) 37),Z2346,Z3257⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4121 u60 60),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1851,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3449⟩,⟨(R u21 Z1131 21),Z2011,Z2770,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1196,Z2046,Z2812⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z3958 u60 60),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1484 85),Z2250,Z3105⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z4057 u27 27),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z1753,Z2372,Z3307⟩,⟨⟨Z934,Z4147,Z934,Z934⟩,(R u101 Z1898 101),Z2537,Z3545⟩⟩,⟨⟨⟨Z87,Z3824,Z87,Z87⟩,(R u57 Z1242 57),(R u57 Z2070 57),Z2850⟩,⟨⟨(R u65 Z434 65),(R (R Z3978 u60 60) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1547,(R u37 Z2278 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4077,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1785,Z2391,Z3327⟩,⟨⟨(R u92 Z1029 92),(R Z4166 u60 60),(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u101 Z1936 101),(R Z2616 u59 59),Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1316 92),(R Z2142 u58 58),(R Z2883 u64 64)⟩,⟨⟨(R u12 Z470 12),(R (R Z4018 u20 20) u27 27),(R u12 Z470 12),(R u12 Z470 12)⟩,Z1592,Z2330,Z3231⟩,⟨⟨(R Z747 u16 16),Z4107,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1818,Z2429,Z3425⟩,⟨(R u21 Z1086 21),(R u37 Z1974 37),(R u37 (R u21 Z2716 21) 37),Z3660⟩⟩,⟨⟨⟨Z183,(R Z3915 u60 60),Z183,Z183⟩,(R u92 Z1425 92),(R (R Z2193 u44 44) u59 59),(R u57 Z2923 57)⟩,⟨⟨(R Z509 u76 76),(R Z4034 u27 27),(R Z509 u76 76),(R Z509 u76 76)⟩,(R u101 (R u65 Z1704 65) 101),Z2350,(R Z3262 u123 123)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4126,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1865 u116 116),Z2468,Z3458⟩,⟨(R u21 Z1142 21),Z2020,Z2778,Z3718⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
