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
private def s2599041 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14228570196) (lf 155653) (lf 155653)) (lf 33538661720085) (lf 999917878962176150) (lf 1153060608667254972)) (node (node (lf 95118293082253) (lf 139653278580836) (lf 95118293082253) (lf 95118293082253)) (lf 140200686117047) (lf 121510330736797) (lf 3490073)) (node (lf 18790662164) (lf 1646665) (lf 15369543845) (lf 3424597)) (node (lf 11879653513) (lf 62127843434569) (lf 110620845065368920025317422) (lf 3441023))) (node (node (node (lf 4630585349) (lf 125357211287616) (lf 4630585349) (lf 4630585349)) (lf 16711606453) (lf 1117015867454554312) (lf 141304359002353)) (node (lf 1204243) (lf 581699) (lf 69825498701855) (lf 3309863)) (node (lf 10478164998020038606868) (lf 1794253) (lf 15503794345) (lf 3408225)) (node (lf 12685025453) (lf 123709085556937) (lf 13577312605488510795824) (lf 1490974))) (node (node (node (lf 4764803079) (lf 2031811) (lf 4764803079) (lf 4764803079)) (lf 35738222026805) (lf 68725718605909) (lf 9482761497348356702400)) (node (lf 3557007381) (lf 97926681079912863791333380) (lf 1144037465621479638) (lf 3277119)) (node (lf 10551960982613777367054) (lf 14027432077) (lf 1941739) (lf 3506535)) (node (lf 11879702671) (lf 5839151123) (lf 2056419) (lf 1597603))) (node (node (node (lf 4899020807) (lf 16644735060) (lf 4899020807) (lf 4899020807)) (lf 139100905971885) (lf 105181121531399715726917660) (lf 3178761)) (node (lf 2080563219) (lf 47833655336967) (lf 141302345474209) (lf 3408201)) (node (lf 55528894275589) (lf 7449862223) (lf 139104396091597) (lf 3359091)) (node (lf 97318390276241) (lf 990910679573217476) (lf 17114833147) (lf 15302197348)))) (node (node (node (node (lf 1335429) (lf 15436529766) (lf 1335429) (lf 1335429)) (lf 1387137825643986964) (lf 123709622509781) (lf 1720444884832075838)) (node (node (lf 9961593105863934074886) (lf 139653412798566) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 864796144299327662) (lf 8265136760400524181660) (lf 3326235)) (node (lf 17044376608787) (lf 1477224663142154248) (lf 1612349146651181094) (lf 3359063)) (node (lf 10994736881380318609442) (lf 62127843418185) (lf 140203907735759) (lf 9663922192))) (node (node (node (lf 4630683653) (lf 16644571200) (lf 4630683653) (lf 4630683653)) (lf 16711590057) (lf 8255152219) (lf 141304358969569)) (node (lf 10134659219) (lf 1630403) (lf 69825364418639) (lf 3244331)) (node (lf 88521223348365) (lf 1053962173398220994) (lf 16711983273) (lf 3514795)) (node (lf 15906349229) (lf 123709085556881) (lf 17248952559) (lf 14227767326))) (node (node (node (lf 4764917767) (lf 117661166649416) (lf 4764917767) (lf 4764917767)) (lf 35738221977645) (lf 68725987057749) (lf 3227907)) (node (lf 5704687637) (lf 125908377215173) (lf 1843297) (lf 3440961)) (node (lf 105563922071696) (lf 15906611405) (lf 1941613) (lf 3342701)) (node (lf 12819226767) (lf 14698602707) (lf 1859763) (lf 2031651))) (node (node (node (lf 92918464454791) (lf 14362173526) (lf 92918464454791) (lf 92918464454791)) (lf 9298023808194401697948) (lf 139103322218715) (lf 3293453)) (node (lf 5838659591) (lf 98530627489893313900199942) (lf 9445746397716005126304) (lf 3539273)) (node (lf 1368103) (lf 14966989007) (lf 139104127590573) (lf 3187075)) (node (lf 8855301943827497320616) (lf 990910679573102740) (lf 17114816699) (lf 16107503728)))) (node (node (node (node (lf 1597575) (lf 2031798) (lf 1597575) (lf 1597575)) (lf 846776247694688404) (lf 136904298930391) (lf 141304358756543)) (node (node (lf 1187857) (lf 17046683755) (lf 1187857) (lf 1187857)) (lf 1441187619047702576) (lf 53332690034775) (lf 3522845)) (node (lf 10404369013426501148690) (lf 13490495625) (lf 1071983720075411622) (lf 3490135)) (node (lf 1053944579064430754) (lf 62127843385361) (lf 140203773255855) (lf 139647641436176))) (node (node (node (lf 10000375941) (lf 14227767363) (lf 10000375941) (lf 10000375941)) (lf 136352328220840) (lf 14967087323) (lf 141304224751857)) (node (lf 10403111059) (lf 46734412161093) (lf 123710025195735) (lf 3178801)) (node (lf 8117414157133615890572) (lf 6241755205) (lf 16174882985) (lf 3424613)) (node (lf 3288719399) (lf 132506252353681) (lf 9445818464107209818288) (lf 15435874334))) (node (node (node (lf 13355786375) (lf 131954818023496) (lf 13355786375) (lf 13355786375)) (lf 68723839311901) (lf 68725987057693) (lf 3318163)) (node (lf 117108525670547) (lf 117111747289221) (lf 1585320401457348688) (lf 3547567)) (node (lf 319523) (lf 1695823) (lf 68727060930637) (lf 3342703)) (node (lf 35737416622097) (lf 51132995510293) (lf 17249018073) (lf 1491112))) (node (node (node (lf 110510650499205) (lf 139652339056726) (lf 110510650499205) (lf 110510650499205)) (lf 69823350956091) (lf 139103053766813) (lf 3358995)) (node (lf 118209782145171) (lf 127007486189767) (lf 6913040483) (lf 3260747)) (node (lf 100616656707719) (lf 16040714439) (lf 69826572574823) (lf 3416479)) (node (lf 12550840499) (lf 1540282755446358038) (lf 1711436586065690684) (lf 12215287860)))) (node (node (node (node (lf 1089541) (lf 109964048269376) (lf 1089541) (lf 1089541)) (lf 105015642742935) (lf 136903762026697) (lf 1153061709118423230)) (node (node (lf 7674638247921714299016) (lf 16913465468) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 175926223011888) (lf 69825498701911) (lf 3227941)) (node (lf 119859250946194) (lf 745551) (lf 16175128777) (lf 3293533)) (node (lf 7315267629) (lf 123709085573321) (lf 62129856716849) (lf 116558702215196))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 12819341499) (lf 1810525) (lf 141304224555201)) (node (lf 3556941843) (lf 55530236715013) (lf 140202833862863) (lf 3424565)) (node (lf 52231030431767) (lf 7315496973) (lf 1080990369708572840) (lf 3359079)) (node (lf 4228243495) (lf 5839167571) (lf 811091) (lf 1376291))) (node (node (node (lf 13355901063) (lf 126458065109076) (lf 13355901063) (lf 13355901063)) (lf 139100906021045) (lf 68725718491165) (lf 3449251)) (node (lf 117110136283269) (lf 1630279) (lf 141302345490649) (lf 3211591)) (node (lf 1859747) (lf 5436465167) (lf 110016382146554406048989228) (lf 3457393)) (node (lf 11216124826914795126800) (lf 12544200348022960848916) (lf 8389615707) (lf 13423149128))) (node (node (node (lf 9887797121270329483268) (lf 131956428636256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 69823216705567) (lf 139103322218701) (lf 3375385)) (node (lf 117659959222406) (lf 127008023109831) (lf 1603340847750594628) (lf 3178833)) (node (lf 8486285992611741450374) (lf 16040714383) (lf 69826572574767) (lf 3539325)) (node (lf 1482805) (lf 122610110881991) (lf 1153060609606910172) (lf 12886392896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362787926) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11363464594523139899412) (lf 972895731106496662) (lf 2089087)) (node (node (lf 112710479126669) (lf 15435915366) (lf 112710479126669) (lf 112710479126669)) (lf 140200686117039) (lf 139103053717661) (lf 3522841)) (node (lf 153933104447496) (lf 44535120453641) (lf 1062975421309026468) (lf 3473749)) (node (lf 1450153) (lf 62128917192783) (lf 110621361578709332567638062) (lf 3473791))) (node (node (node (lf 2483134469) (lf 126456722931776) (lf 2483134469) (lf 2483134469)) (lf 12953510057) (lf 1794139) (lf 141304359002337)) (node (lf 1812127763) (lf 680003) (lf 69825364451415) (lf 3326247)) (node (lf 10478164998020038557708) (lf 1695939) (lf 16712081637) (lf 3440993)) (node (lf 11879686285) (lf 132505178579145) (lf 1657386792661942320) (lf 12885426206))) (node (node (node (lf 1543626759) (lf 17046683715) (lf 1543626759) (lf 1543626759)) (lf 35738222026781) (lf 51133398294557) (lf 3162371)) (node (lf 5704491029) (lf 97926681115943859833552900) (lf 1144037465621479630) (lf 3350935)) (node (lf 123705863938193) (lf 14832738501) (lf 1958123) (lf 3539303)) (node (lf 16040468655) (lf 14430150867) (lf 2056403) (lf 14228414548))) (node (node (node (lf 4899020805) (lf 138552693194836) (lf 4899020805) (lf 4899020805)) (lf 139100905971869) (lf 105181121517887267174711324) (lf 3293449)) (node (lf 5838659603) (lf 56629748359175) (lf 9445746397716005191888) (lf 3424585)) (node (lf 10773348923200854310916) (lf 7449731087) (lf 139104396091565) (lf 3391859)) (node (lf 132503030833321) (lf 990910679573217428) (lf 16980599003) (lf 15436415078)))) (node (node (node (node (lf 1597573) (lf 1491051) (lf 1597573) (lf 1597573)) (lf 11363464594523139899412) (lf 119311441764553) (lf 1720444884831944766)) (node (node (lf 96216999387271) (lf 16107044971) (lf 96216999387271) (lf 96216999387271)) (lf 1144019871287689390) (lf 9298167940976811278492) (lf 3391773)) (node (lf 32437673631771) (lf 1477224663142137864) (lf 1612345298024710182) (lf 3408215)) (node (lf 1433773) (lf 62128917192781) (lf 140203907735727) (lf 11275468816))) (node (node (node (lf 4630814725) (lf 138551351017536) (lf 4630814725) (lf 4630814725)) (lf 16711688361) (lf 6241869851) (lf 141304358969537)) (node (lf 10403094675) (lf 1728707) (lf 52232641437727) (lf 3260715)) (node (lf 103914654638229) (lf 1679437) (lf 15369576617) (lf 3539297)) (node (lf 15906218125) (lf 132505178579089) (lf 17248952557) (lf 14362001438))) (node (node (node (lf 4765048839) (lf 123158724870216) (lf 4765048839) (lf 4765048839)) (lf 35738221977629) (lf 53332555767837) (lf 3252619)) (node (lf 29139004465157) (lf 117111478853765) (lf 53332690051153) (lf 3473729)) (node (lf 123158188531868) (lf 14832738445) (lf 68727060930661) (lf 3211631)) (node (lf 16040583343) (lf 14430134419) (lf 1728691) (lf 2031779))) (node (node (node (lf 110510650499207) (lf 15772336214) (lf 110510650499207) (lf 110510650499207)) (lf 9298023808193998979228) (lf 123709890977949) (lf 3211535)) (node (lf 47830836371475) (lf 98531217785703672605851654) (lf 9445746397715736690848) (lf 3162443)) (node (lf 1324083581831888902) (lf 16040730831) (lf 8855504637150434525356) (lf 3219847)) (node (lf 1466419) (lf 1761367) (lf 2072701) (lf 2031784)))) (node (node (node (node (lf 1335443) (lf 16912924796) (lf 1335443) (lf 1335443)) (lf 12282388631) (lf 136903762043081) (lf 140203773386943)) (node (node (lf 10035389073414974177288) (lf 17047576702) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1441187619047702576) (lf 69825498701915) (lf 3359007)) (node (lf 120407060603027) (lf 7969930299079227113608) (lf 16711999717) (lf 3539287)) (node (lf 1417261) (lf 62128917192721) (lf 8855513644349823500462) (lf 11275567132))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (lf 4094124059) (lf 14967070931) (lf 141304224751841)) (node (lf 12013723795) (lf 55530505183301) (lf 140202833862875) (lf 3211569)) (node (lf 34636696870935) (lf 7315497029) (lf 16711753897) (lf 3457381)) (node (lf 4228259887) (lf 8855446076609906966728) (lf 1007715) (lf 16107044894))) (node (node (node (lf 11208351879) (lf 16644636744) (lf 11208351879) (lf 11208351879)) (lf 68723570810925) (lf 68725718556749) (lf 3326211)) (node (lf 117110136283283) (lf 125908377182341) (lf 193520556818512) (lf 3178821)) (node (lf 1351843) (lf 5436465223) (lf 68727060930605) (lf 3375473)) (node (lf 62126769446959) (lf 1531274456545771588) (lf 2040025) (lf 12886278208))) (node (node (node (lf 110512261111941) (lf 125359358771296) (lf 110512261111941) (lf 110512261111941)) (lf 35738356146207) (lf 123709890928845) (lf 3227927)) (node (lf 118209782145159) (lf 113812943986823) (lf 8634112179769926238370) (lf 3293515)) (node (lf 127005875314855) (lf 13893165199) (lf 62129856897103) (lf 3441021)) (node (lf 12148170899) (lf 1540278906820018198) (lf 1711436586065559612) (lf 12080472116)))) (node (node (node (node (lf 872488965) (lf 116561118134336) (lf 872488965) (lf 872488965)) (lf 855784546461073558) (lf 136904298930377) (lf 1153061708313116862)) (node (node (lf 7674638256168252850316) (lf 17047683198) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953575585) (lf 53332690001951) (lf 3309861)) (node (lf 1286173) (lf 12175328519692063703106) (lf 16175128745) (lf 3342685)) (node (lf 7315234853) (lf 114912858284177) (lf 62129722499121) (lf 16644276252))) (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 12685107379) (lf 53332555817045) (lf 141303956250849)) (node (lf 5704425491) (lf 55531042086981) (lf 140202699612375) (lf 3506485)) (node (lf 10551960965571011592206) (lf 14027432133) (lf 893035) (lf 3408231)) (node (lf 7449468967) (lf 6107603027) (lf 811059) (lf 1376419))) (node (node (node (lf 13356032135) (lf 14227955796) (lf 13356032135) (lf 13356032135)) (lf 139100906021021) (lf 105181121531399715726983244) (lf 3514795)) (node (lf 810733704834072708) (lf 47834058006599) (lf 123710025179297) (lf 3227975)) (node (lf 1351717) (lf 6375989319) (lf 110016824881924623630434348) (lf 3482023)) (node (lf 97318524493969) (lf 1531274456545656852) (lf 8389615675) (lf 14228455508))) (node (node (node (lf 9887797121271134789636) (lf 16644833376) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 69823216607263) (lf 123709890863261) (lf 3408153)) (node (lf 1543675913) (lf 127008023044231) (lf 1603340847750594596) (lf 3211601)) (node (lf 11342766217) (lf 8781650092566125265038) (lf 69826438291535) (lf 3359103)) (node (lf 33538661834789) (lf 122610110881943) (lf 1153060609606910140) (lf 1491011))))) (node (node (node (node (node (lf 1106053) (lf 15033876576) (lf 1106053) (lf 1106053)) (lf 1387141674136125476) (lf 999917878962077846) (lf 69826438225983)) (node (node (lf 112711552966797) (lf 131956831289446) (lf 112711552966797) (lf 112711552966797)) (lf 140200551866551) (lf 139103053652125) (lf 3244315)) (node (lf 18790662152) (lf 1477224663142154308) (lf 1892455) (lf 3490133)) (node (lf 1384585) (lf 53331750412305) (lf 110621361574202983892762670) (lf 3506559))) (node (node (node (lf 4630618117) (lf 12885778496) (lf 4630618117) (lf 4630618117)) (lf 16711688375) (lf 6376104027) (lf 141304359002305)) (node (lf 5570224147) (lf 811075) (lf 52232909938719) (lf 3162411)) (node (lf 88521223397525) (lf 1794255) (lf 16175112361) (lf 3473761)) (node (lf 15906250925) (lf 114912724066449) (lf 1657386792527724592) (lf 548894))) (node (node (node (lf 4764852231) (lf 17047249022) (lf 4764852231) (lf 4764852231)) (lf 68723839311931) (lf 68725718605853) (lf 3187075)) (node (lf 3556941829) (lf 117111747322053) (lf 1144037465621446862) (lf 3375425)) (node (lf 123708011454621) (lf 15906480325) (lf 1925347) (lf 3178861)) (node (lf 12819226791) (lf 14698586323) (lf 2056371) (lf 14362632278))) (node (node (node (lf 4899086345) (lf 139652204838996) (lf 4899086345) (lf 4899086345)) (lf 139100905906333) (lf 105181121531399715324264476) (lf 3178765)) (node (lf 2080563207) (lf 56630687948871) (lf 8302034753247350751392) (lf 3457353)) (node (lf 125905692598437) (lf 100949364644900102929432590) (lf 132507057627309) (lf 3252619)) (node (lf 132503030833297) (lf 972894631594852500) (lf 16980598971) (lf 1376363)))) (node (node (node (node (lf 1204359) (lf 1925302) (lf 1204359) (lf 1204359)) (lf 1387141674136010772) (lf 136903762043093) (lf 1720444884026638398)) (node (node (lf 113809185431687) (lf 2031723) (lf 113809185431687) (lf 113809185431687)) (lf 1581121) (lf 9298154428528259072156) (lf 3440925)) (node (lf 50029859676187) (lf 13490512069) (lf 1612349146650951718) (lf 3424599)) (node (lf 1532077) (lf 62128917192777) (lf 140203773452495) (lf 12214992912))) (node (node (node (lf 10000343173) (lf 139650862661696) (lf 10000343173) (lf 10000343173)) (lf 105565331554472) (lf 6376087635) (lf 141304358904033)) (node (lf 12013707411) (lf 1859779) (lf 69825364418591) (lf 3309867)) (node (lf 121506840682645) (lf 6241787981) (lf 16712081609) (lf 3375461)) (node (lf 8707709976289488437388) (lf 132506252353737) (lf 16175177937) (lf 15033171998))) (node (node (node (lf 9597689991) (lf 126457259802696) (lf 9597689991) (lf 9597689991)) (lf 68723839311925) (lf 68725987057741) (lf 3260675)) (node (lf 46732801187861) (lf 125907571875973) (lf 1585320401457348688) (lf 3506497)) (node (lf 123158188531856) (lf 15906480269) (lf 62129722662989) (lf 3285391)) (node (lf 16040452239) (lf 14698569875) (lf 137454121795762) (lf 17046986878))) (node (node (node (lf 110512261111943) (lf 131955757547606) (lf 110512261111943) (lf 110512261111943)) (lf 1564735) (lf 139103053766869) (lf 3293455)) (node (lf 47830836371463) (lf 98531217821735768159698950) (lf 9445746396616225063072) (lf 3195211)) (node (lf 100617059377319) (lf 14027448463) (lf 9298226494919463764140) (lf 3375485)) (node (lf 3959857203) (lf 52232641470487) (lf 68726792364093) (lf 16912810108)))) (node (node (node (node (lf 1597587) (lf 17047142526) (lf 1597587) (lf 1597587)) (lf 12819292311) (lf 123709622493385) (lf 1153061709118554334)) (node (node (lf 6493974569610265067656) (lf 16644964464) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 175926223028284) (lf 53332690034719) (lf 3522847)) (node (lf 102265051635858) (lf 647245) (lf 15504023721) (lf 3178845)) (node (lf 3288703013) (lf 101553901350691461298487368) (lf 9372022478413690945710) (lf 12215091228))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (lf 4228341787) (lf 16846151899) (lf 141304224751809)) (node (lf 7748434236364146507923) (lf 55531042054213) (lf 123710025162959) (lf 3375413)) (node (lf 52228882915351) (lf 5167947789) (lf 1117024664420122824) (lf 3506533)) (node (lf 3288719375) (lf 8855378520966094717072) (lf 1007699) (lf 2031646))) (node (node (node (lf 13355835527) (lf 139651399532616) (lf 13355835527) (lf 13355835527)) (lf 68723570810909) (lf 51132995575837) (lf 3350935)) (node (lf 117108525670533) (lf 8412634141899923931268) (lf 193520556802128) (lf 3227973)) (node (lf 1368227) (lf 6376005711) (lf 68726792429645) (lf 3408241)) (node (lf 62126769446957) (lf 1531274456545771540) (lf 2056315) (lf 1376323))) (node (node (node (lf 110512261177481) (lf 126458870415456) (lf 110512261177481) (lf 110512261177481)) (lf 69823350956079) (lf 139103322218709) (lf 3277079)) (node (lf 100065692762246) (lf 127008023060679) (lf 1876069) (lf 3342667)) (node (lf 6715398561535624495238) (lf 16040845519) (lf 62129856897071) (lf 3473789)) (node (lf 12550856883) (lf 1540282755446259734) (lf 14020088513050138345532) (lf 131953475846196)))) (node (node (node (node (lf 1409359877) (lf 117660629778496) (lf 1409359877) (lf 1409359877)) (lf 12953510069) (lf 1117012018962530504) (lf 1148555359906676926)) (node (node (lf 7674638256168252850312) (lf 139654889193596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953559201) (lf 69825498701903) (lf 3211559)) (node (lf 51129237069845) (lf 1695949) (lf 16711999689) (lf 3318163)) (node (lf 7315365933) (lf 132506252353743) (lf 1657386792662171728) (lf 138548935098396))) (node (node (node (lf 1543577607) (lf 16107044931) (lf 1543577607) (lf 1543577607)) (lf 12685107355) (lf 68725987057755) (lf 9482770506747171700928)) (node (lf 29139004465171) (lf 55531042021381) (lf 140202699579599) (lf 3522869)) (node (lf 10551960982613777399830) (lf 14832771277) (lf 909419) (lf 3424615)) (node (lf 4228243471) (lf 5704933395) (lf 679987) (lf 1490979))) (node (node (node (lf 7305658333200028598407) (lf 15772319828) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 139101174472877) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 954862087049461892) (lf 56630151028807) (lf 123709890961569) (lf 3293511)) (node (lf 29140078338053) (lf 7449731143) (lf 110016824868412175078228012) (lf 3506545)) (node (lf 132503030849705) (lf 121510330785989) (lf 8523833435) (lf 14362673238))) (node (node (node (lf 86321394720901) (lf 139653010145376) (lf 86321394720901) (lf 86321394720901)) (lf 11732696719070832476190) (lf 139103322218653) (lf 3424537)) (node (lf 153933104447496) (lf 8486430125394151096454) (lf 1603336999258325028) (lf 3375445)) (node (lf 1384615) (lf 1712209) (lf 69826438291503) (lf 3383707)) (node (lf 33538661834773) (lf 122609976631447) (lf 1153060609606779068) (lf 1597622))))) (node (node (node (node (node (lf 1204357) (lf 15302312036) (lf 1204357) (lf 1204357)) (lf 1387141674136125460) (lf 999917328870719638) (lf 1720444884832075870)) (node (node (lf 918828892453707908) (lf 16644882534) (lf 918828892453707908) (lf 918828892453707908)) (lf 140200551833775) (lf 9298167940976811344076) (lf 3293467)) (node (lf 18790645768) (lf 1477220814650114056) (lf 1612349146651181126) (lf 3539285)) (node (lf 385069) (lf 53331750395977) (lf 140203907735783) (lf 3539327))) (node (node (node (lf 2483200005) (lf 131954281152576) (lf 2483200005) (lf 2483200005)) (lf 16711606441) (lf 6241869907) (lf 141304358969585)) (node (lf 82814444134824463330082835) (lf 1614019) (lf 69825364451359) (lf 3195179)) (node (lf 103914654638235) (lf 1794243) (lf 16711983305) (lf 3490145)) (node (lf 15906218149) (lf 132506252353741) (lf 16175194349) (lf 13422362654))) (node (node (node (lf 2617434119) (lf 116561655005256) (lf 2617434119) (lf 2617434119)) (lf 68723570860085) (lf 53332555767885) (lf 3195139)) (node (lf 5704425477) (lf 112713432342661) (lf 1144036915530088654) (lf 3408193)) (node (lf 123708011454609) (lf 13758931085) (lf 2056427) (lf 3309933)) (node (lf 16040452263) (lf 14295916691) (lf 1859795) (lf 1925283))) (node (node (node (lf 9740205138888510980100) (lf 126458199326806) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7084401006900703232156) (lf 123709890978005) (lf 3244301)) (node (lf 5838725143) (lf 56630687883271) (lf 9445746397716005191840) (lf 3490121)) (node (lf 8412526037914533249156) (lf 14027448519) (lf 139104127590605) (lf 3449251)) (node (lf 132503030800529) (lf 990909030104334484) (lf 17114816731) (lf 1925288)))) (node (node (node (node (lf 1335431) (lf 16107618416) (lf 1335431) (lf 1335431)) (lf 12685058197) (lf 123709622509769) (lf 141304358887647)) (node (node (lf 113261375774854) (lf 2031851) (lf 113261375774854) (lf 113261375774854)) (lf 35738356260913) (lf 1826911) (lf 3490077)) (node (lf 10404369013426366930962) (lf 13490512009) (lf 16040911047) (lf 3473751)) (node (lf 1532079) (lf 53331750363153) (lf 140203773452463) (lf 16644177936))) (node (node (node (lf 13221568645) (lf 13422362691) (lf 13221568645) (lf 13221568645)) (lf 136352328237236) (lf 8255135771) (lf 141304358772929)) (node (lf 14161191059) (lf 1613893) (lf 69825364353055) (lf 3326251)) (node (lf 8117288054694580748428) (lf 7315529805) (lf 16712081577) (lf 3391845)) (node (lf 1433647) (lf 123709085524113) (lf 16175177905) (lf 15301640222))) (node (node (node (lf 10134560903) (lf 13422649416) (lf 10134560903) (lf 10134560903)) (lf 68723839311917) (lf 53332555702301) (lf 3293443)) (node (lf 46732801122309) (lf 125908377247941) (lf 193520556818524) (lf 3522881)) (node (lf 303139) (lf 8707854109071898083468) (lf 62129722662957) (lf 3309935)) (node (lf 1450033) (lf 1744981) (lf 2105593) (lf 12080971828))) (node (node (node (lf 92918464454789) (lf 16644751446) (lf 92918464454789) (lf 92918464454789)) (lf 35738356244511) (lf 121510733455517) (lf 3457297)) (node (lf 10256777031044682629126) (lf 118211393167559) (lf 1859683) (lf 3244363)) (node (lf 127005338443943) (lf 14966972615) (lf 1957999) (lf 3391869)) (node (lf 3557187603) (lf 1540282755446358086) (lf 1711436586065690716) (lf 17047027838)))) (node (node (node (node (lf 873787397950718084) (lf 12885450816) (lf 873787397950718084) (lf 873787397950718084)) (lf 105015642841239) (lf 136904298930389) (lf 1153061709118554302)) (node (node (lf 7674566190327676371080) (lf 139654083887216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 175926223028272) (lf 53332690001999) (lf 3178789)) (node (lf 119859250954395) (lf 745549) (lf 16712081639) (lf 3277149)) (node (lf 4094042157) (lf 101553310987325458780586000) (lf 1974385) (lf 105563585773596))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 8254873627) (lf 9224371956933029675162) (lf 141304224686305)) (node (lf 1220629) (lf 46734143692805) (lf 140202833862871) (lf 3391797)) (node (lf 52231030431771) (lf 7315628109) (lf 1117024664420122792) (lf 3539301)) (node (lf 7449485359) (lf 1728595) (lf 1007667) (lf 17046683678))) (node (node (node (lf 11208417415) (lf 123159530176596) (lf 11208417415) (lf 11208417415)) (lf 95509714816837451367415836) (lf 68725718556701) (lf 3416479)) (node (lf 117110136348821) (lf 8412670172895966150788) (lf 141302345490653) (lf 3162439)) (node (lf 1466531) (lf 7449747535) (lf 68726792429613) (lf 3441009)) (node (lf 62126769446929) (lf 1531270608053633044) (lf 8523849851) (lf 1597608))) (node (node (node (lf 900812293645844612) (lf 15033262176) (lf 900812293645844612) (lf 900812293645844612)) (lf 69823350956063) (lf 123709890928797) (lf 3293463)) (node (lf 117659959222418) (lf 118210990497927) (lf 59930162274341) (lf 3359055)) (node (lf 8486322024707362447522) (lf 14966972559) (lf 69826572574799) (lf 3506557)) (node (lf 12282388627) (lf 12617996332616565440534) (lf 1711436585126035516) (lf 16644472884)))) (node (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (lf 12282405033) (lf 1117015867454570696) (lf 141304359002361)) (node (lf 7674638256168252833928) (lf 565315) (lf 53332689936415) (lf 3227943)) (node (lf 10478020865789331144716) (lf 1679555) (lf 16711999657) (lf 3375457)) (node (lf 7315234829) (lf 123709085573265) (lf 1657386792662171696) (lf 1376286))) (node (node (node (lf 2617319431) (lf 2031683) (lf 2617319431) (lf 2617319431)) (lf 1548349) (lf 53332555816989) (lf 9482770504547611443392)) (node (lf 46732801122323) (lf 97926090784102505085681668) (lf 1008928926708973774) (lf 3326269)) (node (lf 10551960982613777399822) (lf 15906513101) (lf 1007723) (lf 3457383)) (node (lf 7449600047) (lf 6107619411) (lf 1666398938913718322) (lf 1491107))) (node (node (node (lf 1122313) (lf 131955623329876) (lf 1122313) (lf 1122313)) (lf 139101174472861) (lf 105181121531399715726983196) (lf 3383707)) (node (lf 1237015) (lf 56630687899719) (lf 123709890896033) (lf 3375433)) (node (lf 55528894341157) (lf 5302181903) (lf 139104396091621) (lf 3539313)) (node (lf 132503030849681) (lf 119311307415701) (lf 8523833403) (lf 15033761888))) (node (node (node (lf 95117487743109) (lf 16644866148) (lf 95117487743109) (lf 95117487743109)) (lf 140200686117051) (lf 139103053717709) (lf 3473689)) (node (lf 153933104447496) (lf 8486466157489704943750) (lf 15906676933) (lf 3391829)) (node (lf 1384613) (lf 53331750412361) (lf 69826438094895) (lf 3408255)) (node (lf 29140480991253) (lf 999917878962176198) (lf 1139548160517701820) (lf 13423263816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfba44fc2df07dd 0x1e6a450c2e5092e 0x8fc12585ff0906 0x86c1fe84be9147) (w 0x1c8a1fec5cb0866 0x182a219c67d0ece 0xee41f848a58bae 0x9fc1418190914f)) (q (w 0x22a62da860a84ff 0x1d54397c7710e5d 0x197c38483f49157 0x22be08288ad8cf2) (w 0x126c1fa48b18936 0x22d606482069167 0x1c2245bc4bd07fd 0x22ee36f88b98efa))) (q (q (w 0x1c8445ec7710edd 0x230626785ef117f 0x262461c5710c11 0x23161948087011a) (w 0xb52463c5c30c29 0xf841f1855f006e 0x23261e285e30bf2 0x49609280ab0229)) (q (w 0x4bc098823d0231 0x4be45c86788233 0x19408288cb87e2 0x233e2de83f0919b) (w 0x23462fc85c307c5 0xf52469c5e10bf1 0x1df43bd48d58772 0x182c46cc76d11af)))) (q (q (q (w 0x236e2eb84ad0be6 0x237625a82ef0809 0x17bc46fc8bd0ea9 0x30410348e18b3a) (w 0x23962de824b11c7 0x234a459c0e71165 0x13c428348e78c3e 0x1a2e3b8868a91d3)) (q (w 0x23ae2f086250bf9 0xfbc384877d0df9 0x1ae43b3868c91db 0x80e101812311df) (w 0x1d8632f87610b7d 0x17f2478c7710d8d 0x1df438f48f38bc2 0x134c47bc77b11eb))) (q (q (w 0x23ee3b386b891f3 0x23f632d872709a5 0x1d6c38748ff8d9a 0x161c30b49018e7e) (w 0x24163b886fe9207 0x23d438449078e42 0x195c39084d491eb 0x1dec30649098dfe)) (q (w 0x1c9a485c71f0cbe 0x243636687278e52 0x1342487c8f10d6d 0x442488c7850e4e) (w 0x100a088c42f046e 0x175c303423785ea 0x244e3b38700885f 0x1a3609183d90d1a))))) (q (q (q (q (w 0x1c1432d86bb0411 0x245e2da8606922b 0x23e4305491987de 0x247616283e09237) (w 0x17ea48fc5d70c11 0x1df436249218bc2 0x249631188f29247 0x1dec32f86c5052d)) (q (w 0xfa2494c609124f 0x181c13e492b858a 0x1d4a496c5b703da 0x194433b492f8efa) (w 0x19de32d868e8ca3 0xc6c356871d0de5 0x162c0c8468f8312 0xd8c48c49318a86))) (q (q (w 0xbdc00b435f86be 0x62432a86ae86c7 0x19ce3b286728d5f 0xf8a48cc5710c19) (w 0x1dc435b49338906 0x1f2c4208016926b 0x12142b086009083 0x24e639486ba926f)) (q (w 0x24541eb493b8e0a 0x1ccc3ad8702922b 0xfa249ec4fd07ae 0x24fe162848101a2) (w 0x1dea4a0c2850321 0x249c30649239246 0x251648483da9287 0xd8a4a3c7290e09)))) (q (q (q (w 0x172c20143638552 0x252e2a486009293 0x182a39cc77d0e71 0x178c21b494d8bba) (w 0x254623c84e2929f 0x6224a9c5bd07ad 0x11d449246ad8d5a 0x1dee497877a92ab)) (q (w 0xdbc21883430651 0x10da497c4eb09da 0x230a089c3cd0226 0x114409143cd924e) (w 0x23ee47d877292af 0x114412a85f3040e 0x1d9c3b949598182 0x257647d85f292b7))) (q (q (w 0x89c3ec495f841a 0x120449549618ffe 0x23c6478876e92c7 0x16f41034965852a) (w 0x1c363b3870c92cf 0x25ae1f789698f02 0x1b8a4b6c277052d 0x25c6391896f8ece)) (q (w 0x18524b9c4d30612 0x1d9432449758bc2 0x25e600186a912ef 0x96612c82610321) (w 0xc6c00189770ddd 0x25ee45f85f292ef 0x1d94377497d89aa 0x26062d984fa92ff)))))) (q (q (q (q (q (w 0x6424c1c49907dd 0x182a4c2c25b04ca 0x128448d498791ee 0x1954329491b84ee) (w 0x7ce0f980b48ca7 0x1db232ac5b909f1 0x1ca438849899172 0x197c38f84ce8e23)) (q (w 0x262e1f7865f8e12 0x263622580cd07a9 0x13524c7c5d70be5 0x243414a4991917e) (w 0x8ac3e84993899e 0x152c40749958ff2 0x243c14a4997900e 0xe3426a490f840e))) (q (q (w 0x25ee4bd84ce9333 0x17c24cdc5e90321 0x93414c899d91e2 0x268611287d0933f) (w 0x22c24d1c5530be1 0x1ca437348b181ce 0x269624d87b68dcf 0xf4a341c65d0d05)) (q (w 0x244c3b949a7856a 0x17cc2da83d49227 0x196c3b987051353 0x196e35c86bb0cb2) (w 0x192632586490005 0x16f432c870107a9 0x196c2f982070ee6 0x19664d087d28c97)))) (q (q (q (w 0x1f3c35cc2210fa1 0x324126864a8e03 0x26ae06f81008e0b 0x26b640382b50ffd) (w 0x642199c3330bdd 0x197435e416f82de 0x25e64bc81888d7b 0x1fa24d7c2250fa5)) (q (w 0x196c10349b1871a 0x3244d9c5b70cb7 0x1f3c382c705049a 0xe3418249b58fa6) (w 0x1aa63548188936f 0x13e24dcc91307a9 0x1bbc18d49bb8b66 0x23c647885f68ddf))) (q (q (w 0x1c943acc75b0eb1 0x26fe4b88304937b 0xad418249c189aa 0x27160c682889387) (w 0x19ea4e3c05f020d 0x1b824e4c6b70ee2 0x254c10449cb8e5e 0x195c35b86ff139b)) (q (w 0x169432e875e8dff 0x12843cf465d8d9e 0x27460648208939f 0x19fc372c75b0dc9) (w 0x27564e1810113a7 0x1e2a4ebc08f0131 0x10cc26a49d980ca 0x182a4eec10713b7))))) (q (q (q (q (w 0x241433d49df8b6e 0xf4a4f1c3d713c3 0x190c00149e5888e 0x151c4cd46438c8a) (w 0x19164f081008a8f 0x5cc3e9499b87aa 0x19f63b3867c93cf 0x27ae08089e98d92)) (q (w 0x2dc08049ed852e 0x27c62f0861693df 0x1e524c1c3b91305 0x23944c649f38896) (w 0x27de07387a093eb 0x10024fcc22b1341 0x9dc3d049fb8786 0x195c35b820693fb))) (q (q (w 0x28062de83f293ff 0x17ca501c0c5020d 0x1dbc502c2070b6e 0x1c8432bc6570d6e) (w 0x1dbe36382948d6f 0x24e63408939040d 0x23d42694a078202 0x274c0824a0987ea)) (q (w 0x2836073879e9417 0x283e3ee84990fdd 0x1fb24f3c9e70ff1 0x1f3a508c813044e) (w 0x1c02509c7f1044e 0x1aec5024a15844e 0xe345044a178eee 0x2541a083b29433)))) (q (q (q (w 0x24244c64341813a 0x196a484c3b90896 0x17ba32dc255019a 0x94c2f84a1b8a96) (w 0x23d42664a1d8aa6 0x28862cd8298943f 0x26923cbc2550f2d 0x63413549a58932)) (q (w 0x1dec2cf426984d2 0xabc1f4426b8c0e 0x27ae4f582989447 0x196a512c2510531) (w 0x1df4396465b88ae 0x12b413b860a944f 0x28ae2dd84fa9453 0x115c46a89130be5))) (q (q (w 0x141a516c255019a 0x28c61f98a2f8b72 0x181a519c3910611 0x115c1ea4a358ae2) (w 0x42c086868e946f 0x4363b387808217 0xa2e0c5818d0515 0x17c44adc95b0e61)) (q (w 0x28ee25a83fe9473 0x28f61e484b107fd 0x3c451fc3cb0805 0x290e07888409483) (w 0x175c22b89b90be5 0x123427149b98186 0x291e4e58306948b 0x29262bd857d0d1d))))))) (q (q (q (q (q (q (w 0x167a3abc7670ead 0x16cc2834a4b9156 0x1cc63b38730949b 0x1cfa086c10d0e79) (w 0x12d4275473f8eb6 0x11ac2734a4f873a 0x152c2f84a518962 0x295616c851094a7)) (q (w 0x1b8a399c75b0e65 0x10244fd46e38eae 0x86402b81748eaf 0x157c2fd4175838a) (w 0x13f45138708838b 0x13c416f82b507e6 0x1c261c8830a8433 0xa4fdc33f09d9))) (q (q (w 0x12dc20246538ca6 0x236e13b88da944f 0x17ca4a0c2871281 0x1b8c1844a5788ae) (w 0x29661c885710b46 0x100252dc4f10a11 0x1b443674a5d896e 0xb7c278850a8d9f)) (q (w 0x28a44b483f094bf 0x26e24b4c5d7095a 0x3407b4a618772 0x43430640f781f2) (w 0x1cf63b3873c81f3 0x1a523b3c47507c5 0x175c51446958da2 0x18642c5854694c7)))) (q (q (q (w 0x25fc36a4a658c36 0x299e160897f8636 0x249e5318277124d 0x5da0bac15502e9) (w 0x150c2ca417782aa 0xbfe15482fe8b2b 0xbf22a1c5430b25 0xab427942fd8552)) (q (w 0xb5e15382d6855b 0x237216ac2a705a9 0x5540bc44f3881e 0x15ae2a0856a82f3) (w 0x59a2a0c5410ad9 0x14ec2ae415382a6 0x156e29d855a82cf 0x5aa2acc53b0ab1))) (q (q (w 0xa7c161415182a2 0xb0614f82c082d7 0xbb2161c2a105d1 0xa8417542e98542) (w 0xbb629e858285d7 0x161215fc29f057d 0x14f42c0455d8a7a 0x53e0a781628adb)) (q (w 0x23220b1c2a7125d 0x12a41af4581864e 0x160e29e8a4886bf 0xa2c2c0111189) (w 0x191c00145938c9e 0xe32680028c8f 0x622053c671014d 0x1a9c0c4464d8d4a))))) (q (q (q (q (w 0x62635581888c9f 0xc6a338c6eb0635 0x1bc418d46a58dda 0x1aae379831a8d4f) (w 0xd9218dc6f50635 0x1d8c2df43658dee 0x1a4e3be86928b7f 0xd92053c77d014d)) (q (w 0x1dc42df43658efa 0x19be3ad866e8b7f 0x1a42340c7290d01 0x1da436b46918da2) (w 0x19363b4864c8da3 0x191a338c7690ce1 0x1dac32746478ed6 0x1a963b586a48c9f))) (q (q (w 0x1a7a34cc7650d31 0x1d9436a469f8eca 0x1b5e3b286da8dab 0x622001c74d0005) (w 0x1d3435341898e9a 0x198e38e86628d4f 0x19b2334c71d0cd1 0x1c74343466d8e3a)) (q (w 0x1b6e38e86dc8d0f 0x164a36ec71d0e31 0x1c7435545938e3a 0x1a2636186888d57) (w 0x1afa351c6c30d45 0xc8c00b46bf8d86 0xaae15580168647 0x5a153c2a7002d)))) (q (q (q (w 0xc7c00b42a98552 0xc9e1938016863f 0x5a361c7d7002d 0x211400b46eb9066) (w 0x1bc641b80168ddb 0xca200bc7fd002d 0x1f041944015802a 0x2e00583288de7)) (q (w 0x1bca008c0110651 0x56415643298f8e 0x1b0e3dd86c2855b 0x1bb2375c7c30dd5) (w 0x1f1437846ed8f9a 0x5e3df80168de3 0x16122c0c3210b01 0x15242814585800a))) (q (q (w 0xf9421c85c70bee 0x9343ce450387d2 0x7b44bc46f38496 0x5442046f583de) (w 0x1bde447800b0022 0x115c14c86570d8d 0x17f238cc0cd0496 0x1ca62b5871d8352)) (q (w 0xfa43a6c3450b86 0x1d6e23a88d107c6 0x25d430c81cb0511 0xb8432447638bc2) (w 0x1d961f883f50782 0x138a394c7290bf1 0x1dae25c8769873a 0x1dc61f083450e51)))))) (q (q (q (q (q (w 0x1df623a88d30bc2 0x29e0f78109014d 0x17ba084c6d3057d 0x1cbc45e84fb0b66) (w 0xef41dd8976857f 0x1efe06183da8f3b 0xf6a3e0c38d0615 0x1f1608387c393c2)) (q (w 0x24d44828953040d 0x192e4d9864a8f8f 0x27a3e6c5e10c31 0x124c4a647d780be) (w 0xe0c1c5831a8ffb 0x20de2a6859c9067 0x1852422c495099d 0x134a462c56f091e))) (q (q (w 0x167a302c5a30c0a 0x1d7a464c53b0a7a 0x1d7c30248dd8d06 0xc33a46058e56) (w 0x1d1c0b3400381de 0x23dc26741678d56 0x19d621d84930ffa 0x24be21d8493099d)) (q (w 0x4024a6c43b1089 0x15aa4bbc0bb01c2 0x22a41ea49798692 0x1c8438f890511ae) (w 0x12ec37b49b3899e 0x29261a3808693c3 0x17f2534c2f30625 0xbbc45b43498692)))) (q (q (q (w 0x29b623f891c94d7 0x29be27885710a0d 0x224c00580110dd9 0x29c631287cc8ddb) (w 0x29ce49085490b39 0x41a53ac38b09a9 0x12843da47d78fae 0x29e62eb8a5294ef)) (q (w 0x17ca53dc53f0bdd 0x3cc5214a7d8bb6 0x6cc0db86089487 0xa8c14f83d294ff) (w 0x2a0e05b81069503 0x14ec33887450ab5 0xffa542c1990e8b 0x102c2004a8785ea))) (q (q (w 0x18844ba4a898786 0x2a3631087cc9517 0x17da53dc53b14f5 0x91453e4a8f832e) (w 0x126024850a9523 0x2a4e0db81b114b5 0xf541ed82bb0f39 0xd842834a819502)) (q (w 0x11c0244a9586b6 0x2a5e27884f88093 0x181a54cc10f027d 0x50254dc53f0a7a) (w 0x13e254ec1b3036a 0xf0c1f34a9f866e 0x2a8e11f82949543 0x17c2552c5490bf1))))) (q (q (q (q (w 0xdfc18449bb9376 0x9141378294954f 0x2a660da8a989553 0x29605d80a507a9) (w 0x8da547c199151d 0x40211bc3c30816 0x9cc14b4aab8d02 0x2abe2ef8608955b)) (q (w 0xaa2558c62111e5 0x1d1c2ac4ab3802a 0x1d442b645598d56 0x2c00886f08e8f) (w 0xc2a378c86b002a 0x9f2435c4d312e2 0x290c200427d8d82 0xbdc079840292e3))) (q (q (w 0xe8c1628312956b 0x100c25d804f0dee 0xbdc1e18a6b07fe 0x2ade1e184068747) (w 0xabc3418a831541 0x2a0e269886b0e56 0x2ae633e86c90529 0x1bda55dc9e9020d)) (q (w 0x17fa55ec48508e2 0x1b941854abf8bca 0x4141c78ac18cfe 0x2b1615c83069587) (w 0x13e2563c8d70c15 0xf0c543495b92b6 0xd0c16a4a878816 0x263a564c3e307ca)))) (q (q (q (w 0xd54267496592ca 0x2b3600582d49597 0x2b3e1f183e50686 0x1aaa4cec99d0529) (w 0x1bba568c49d0926 0x1bb2569c49d0926 0xf8a376c893002a 0x133a449c3c3081a)) (q (w 0x187c4904ad5921a 0x2b6633e80fc95af 0x101a56dc451099d 0x10cc2694add85b2) (w 0xbdc5594adf820e 0x26f42684ab385de 0x2b8e2ec85ee95c3 0x93c2a988f10531))) (q (q (w 0xab62a282ac95cb 0xf522a2c0d307c9 0x1822483c4cf120e 0x150a573c5b711ae) (w 0x1f344ba8ae98396 0xd261a48ad695d7 0x181a1e6c5d70799 0xc4a47bc4cf11ee)) (q (w 0x11fc4694aed85ae 0x9dc4a14aef8ac2 0xd6c2694af18942 0x2ab21adc37f060a) (w 0x2a4c14b41d183a2 0xacc2aa84f89527 0x2ab61a282d48aab 0xc2c182806105d1)))))))) (q (q (q (q (q (q (q (w 0x2a5654a84d285d3 0x1352579c04b0585 0xd4c2834acb9596 0x2a5654a8af586ae) (w 0x20ba176c74b05d9 0x1d2e150829f060a 0xffa57bc49f09a5 0x31c1ed4af98976)) (q (w 0x9342f84afb857a 0x2bfe1b882fc95fb 0x126c3cf4b018a1e 0x2c161c784d29607) (w 0x2382583c39909d5 0x9aa584c5710bae 0xbfa135c5710bae 0x18dc2fc4b0b86de))) (q (q (w 0x2c3e23a83e8961b 0x26ea588c4ff0e51 0x2c0430a4b138a96 0x296616f8a58962b) (w 0xfc258bc05105f9 0x2c6e38f8b199172 0xfc2589c24d1625 0x256c2fb4b1d8b6a)) (q (w 0x133a4adc24d0a96 0x16d44bd4b1f9636 0x229e45c88a69643 0x2c7a591c3930b49) (w 0xb7c5044b258936 0xbf2593c38d0936 0x100c594c40106de 0xb742834b2b8796)))) (q (q (q (w 0x128448c4b2d8ae6 0x16d458f4b2f84ee 0x1b4c1604b3192f6 0x26442fb42c18c86) (w 0x264624d84d28da7 0x1f62599c3c30805 0x34c36144138826 0x16d458c40d981b2)) (q (w 0x246e269891b0e3e 0xfd23dfc2b50f7d 0x120c4754b1985be 0x73c2cf48eb84be) (w 0x261e4c384ce966b 0xd9259bc5770c0d 0x22e42bb82db06be 0x2404283435f91ae))) (q (q (w 0x1222480c3f506cb 0x1dec2ce4b39863a 0xf823bdc571146a 0xf0c1f04b3b855e) (w 0x2cfe15a893c967b 0x2962315c62b0c31 0x1943844a5980ca 0x22e439c8a308e13)) (q (w 0x229e45386789463 0x28ca5a0c4750c01 0x3cc5994a3380ca 0x2d1615a83da9687) (w 0x2c7a5a3c4f109f5 0x2d2621e8491077e 0x15444cc88bf0bed 0x2a3c14c48bf889a))))) (q (q (q (q (w 0xeb42754a8f849e 0x2d3655586ba9697 0x2d3e1f0803707c5 0x4025a8c7c30201) (w 0x103c2714b538182 0xb2c1f44b55875a 0xec42744b5781aa 0x18525adc63716b3)) (q (w 0x12e430d4b5d8b0e 0x2d86066820696bf 0xf92281c2c90a05 0x120c2ff4b638592) (w 0x178412e85fa96cb 0x1a640a7425d8ad2 0x2da61cf84ea96cf 0x4025b5c6bd0e6d))) (q (q (w 0xdbc201412f825e 0x10342004b6d8802 0x81c477812096df 0x2dc62df870a91df) (w 0x1d9a5b9c61f0f99 0xd0c1f24b75882e 0xbe445b4b7787c6 0x2dee25e8b6e96f3)) (q (w 0xa5a5bec3cb01e9 0x1642004b7f8d9e 0xa844db4b8187fe 0x3241eb4b83853e) (w 0xf0c2068b80970b 0x15e02b8402970f 0x22ae27c88ab0b39 0x2e1614f82a31709)))) (q (q (q (w 0x2e2646884ff161d 0x2e2e2af856105a9 0x2e3630a8ae90c31 0x29b25c7c17700b9) (w 0x8425c8c3c30816 0x170c5c0417f82fe 0x27ee4fd86009727 0xa7c15189e30201)) (q (w 0x2e5616483e893c7 0xf8a5cbc4b709c5 0x12c44a74b99878e 0xf842e185f8929f) (w 0x268a5cdc33b067e 0xe442d149a3849e 0xf245c04b9d83ae 0x1d04373874a973f))) (q (q (w 0x22ec3a54ba18a0e 0xa8c417838d113e 0xa842b88ba08e97 0x23e430642a5854a) (w 0x2e8e22487049743 0xeac5d2c083013d 0x178413181c48757 0x2e9e24d84ce838b)) (q (w 0x2cf25d4c2fd07fd 0xf242004b3d8592 0x157c31085f89757 0x10e45524bad8bc2) (w 0x7fc2df4aa589f2 0x2ec623a83e0975f 0x11d45d9c62311a5 0xa8424d83ee976b)))))) (q (q (q (q (q (w 0x7ac1034bb78546 0x2eee12682949773 0x1baa5dec0710625 0x2174008800b002a) (w 0x142c0dd81508dd7 0x261455f485d8a0e 0x33c3294abf8322 0x34c0f94bbf817e)) (q (w 0xf244a741f3878e 0xe84008494f88d2 0x25044f84bc18732 0x6a411c81909787) (w 0x81a5e2c5fd0bf2 0xf2457c46f58dea 0x2f1e239891c95f3 0x7360e683790a85))) (q (q (w 0x40210cc3b90431 0x4a404c4ab99572 0xad427e4129813a 0x22a646b88a89793) (w 0x2d8a48bc91707e1 0x27c25e5c3c30816 0x3e428445878b0e 0x235622488d481f3)) (q (w 0x1ef43e482270f71 0xd340d5856a8f73 0x1f262238a748f7b 0x13b253ac47d0bf9) (w 0x9dc14a4bcd86d2 0x2f461968462979f 0x2f4e1d6841509d9 0x18025eac37d09a5)))) (q (q (q (w 0x11e44fd4bd78ac6 0xf0c204876693f7 0x2f6e0868a3497b3 0x9725b7c3c316dd) (w 0x18842c3425d8c4a 0x18962058b3c8b0f 0x2dea3b5c62d0ed5 0xcf45cd4b3d8786)) (q (w 0x71631081c496f7 0x29a2c0c46d0b01 0x3459540a7817a 0xd262f083489657) (w 0x59a3bec6230ef9 0x102c1d141678a76 0x2b960ea8ae48747 0x246a1afc4a906bd))) (q (q (w 0xc94262491b8932 0x187c1a444c18982 0xd7e1c0835e8693 0x13163f580750f1d) (w 0xc6a51fc0a9147d 0xf5a5cdc43b088e 0x1ef40984baf975e 0x8223dec6010263)) (q (w 0x1ee41604bdd82c2 0x2f7e31189748583 0x18025acc62d16b1 0xebc2764be1868a) (w 0xf5c5df8b9a97c7 0xfca4d3c7b9134e 0x2f9616f83c101c6 0x2dae1048b6b09f9))))) (q (q (q (q (w 0x139c27483ad0839 0x229e453810097cf 0x16f42f98913146d 0x152c36949138b6e) (w 0xb7c2834be9871a 0x17325f6c4f117d7 0x10542714bef8bc2 0xfc0a84bf1875a)) (q (w 0x2fce07183f0807f 0x152c4cc82bf0e41 0x2fd616f83f2857f 0x16e4159854d09f1) (w 0x23d647a83f497ef 0x139a4c0c98114a5 0x187c4ba4bcd979a 0x6c40dd85a297f3))) (q (q (w 0x2cde2da8b3697f7 0x28d25fec4091761 0x1442024bff91f2 0xbd451e4c01809e) (w 0x2ef61658bbc9807 0x2bb6002806b15d9 0x30162ee84a30c0d 0x301e07384ad122d)) (q (w 0x302607384a507e1 0x2a45ac1ed1169 0x412605c3a9073e 0xcb42674c0d81ce) (w 0x1ee40854c0f89a6 0x160e3dc85828217 0x191a321c7b90c85 0x1ee43ce46478f72)))) (q (q (q (w 0x194e3dc86528f3b 0x164a324c7b90c91 0x1ee435645938f72 0x1abe3dc86ae8d5b) (w 0x1932354c7b90d51 0x1ee4327464d8f72 0x6263dc81888c9f 0x2a023b2c7b90ec9)) (q (w 0x1ee40014a818f72 0x1a3e3dc868e8007 0x2efa37ac7b90de9 0x34436147b98f72) (w 0x12844ef890e977f 0x1a9c38b4c1184ee 0x194a60acbd11827 0x2f409e813f0086))) (q (q (w 0x4fa05ec0cb023a 0x43c021c13d0086 0x2f45e880bf0f72 0xc6c33886890e2a) (w 0x133c2698c0f06ae 0x1c9c36286930a7a 0xa5441f80bd8d9a 0x177c3fe88a50c1a)) (q (w 0x304413b84a10c16 0x20c421c8892823b 0x2edc5c284cf106a 0x2f445c89050e4e) (w 0xa5436286c70d9a 0x177c60880b7023a 0x183445287fd0c16 0x243a05ec4a104ee))))))) (q (q (q (q (q (q (w 0x1b3c14a411d8192 0x9dc05e860b8f0e 0x13c42b880f8817b 0x19c32186608f73) (w 0x1ab43428a988cc3 0x542342c5930c92 0x168a54cc6a90d3e 0x10ec4834bb7871a)) (q (w 0x13c459f4bd18922 0x3046329831a967f 0x305e1bf82db0609 0x30661e580f10801) (w 0xc4a1a1c34317c1 0x2d3c0168be1867a 0x17e260dc2c516ee 0x3043cc4c1d8b8a))) (q (q (w 0x16dc32d47998192 0x5540b74a2d945a 0x5be52384f882ab 0x291e338871508b9) (w 0x99a60fc0e7114d 0x1bba610c18b031e 0x15b2611c4970922 0x334502456d836e)) (q (w 0x281645e893508ae 0x2d82612c9410c39 0xac46084b618496 0x1bbc36b82ea984f) (w 0x30a62eb88c285d7 0x182445284a70b05 0x2e1c1e18ba89857 0x30be2a9868e985b)))) (q (q (q (w 0xaa2618c2df0609 0x13a201bc0370156 0xf0c5fe40ab88ee 0x11d41e18b4e97fb) (w 0x30d60648c1e9867 0x30de12082490d5d 0x86a127c24f0d1d 0x17ba61cc26d01be)) (q (w 0x15a2f7c5d90882 0x1abc3a8405780b6 0x30ee02d82fc8ea3 0x1f9a2bac5750d1d) (w 0x1a3a3f3c80d044e 0x22e45fa480d83aa 0x21742c986a0987b 0x227c2dc8bea987f))) (q (q (w 0x167c14788c29883 0x22f43a9878314a6 0x152c39d87390e7e 0x1f1a621c5d70ae2) (w 0x272c1824c458192 0x2b5414c49cb89f2 0x153c2a6868e95ab 0x2aee55d8298988f)) (q (w 0x2faa4b5c96b1469 0x25ac3c085b90e7a 0x25ae16f8571146a 0xf5a02ac05505f9) (w 0x7b41024beb856a 0x12742bd86069893 0x32415a87c69897 0xacc54f84d4989b))))) (q (q (q (q (w 0x191c3594c4f870e 0x31460ec806300c2 0xa629c271155d 0xebc2724c55814a) (w 0x134c21e883298af 0x3a43294c59899e 0x91c2f84c5b81c6 0xe0c3474c5d8bb6)) (q (w 0x31862eb8a3498bf 0x134a631c1d50525 0x6642ce4c659066 0x111c26a4c678b46) (w 0x31ae19685a498d3 0x1ab2636c26d0529 0x230a637c27504e2 0x1422638c571149a))) (q (q (w 0x15c451a8c738b66 0x6e40df850898eb 0x31de0ce85a4837f 0x27d635e890513e9) (w 0x223a63cc0cf0c91 0xd542d147e78fce 0x94452b488f86c2 0x31ee31187cc94af)) (q (w 0x316c32982e707e5 0xaec54f83d298fb 0x1a9c38b8460953f 0x31fe18c84608d4f) (w 0x17c2640cc5b1735 0x16744454c838bb6 0x9240af820c990b 0x2f9e3168be6990f)))) (q (q (q (w 0x1672122c2451905 0x1832641c35306ba 0x11043774c898af2 0x91c6244c8b88a6) (w 0x9bc13986a89893 0x31fe18a8c7e991b 0xf541eb83310581 0x1a9c19b8c6a8583)) (q (w 0x29c2447c88f084a 0x7ec3b04a718502 0x31ae0f786528ec3 0x2f7a647c2810c31) (w 0x1f9c13f4c918b1e 0x6463f3819084ff 0x58a2c2c7e70b09 0x1f9c4c241638fce))) (q (q (w 0x25063f38940930b 0x2a12cc7e704b1 0x1f9c008400b8fce 0x563f380148023) (w 0x2b32567c7e7159d 0x1f9c5594acd8fce 0x2f163f38bc49567 0x2f025e1c7e71785)) (q (w 0x1f9c55f4bc18fce 0x302e3f38c0a957f 0x552612c7e71849 0x1d418941558fce) (w 0x2c00a86c280eb 0x2176024885c8fcf 0x812649c24d0bed 0x9243564c958b6e)))))) (q (q (q (q (q (w 0x9443c94c978482 0x326e64a85f29933 0x1fd264ec4f109f9 0x15bc30d47f58192) (w 0x32860738100993f 0x1a3a651c0e716a5 0xdd425f4ca584e6 0xfba653c7cd13e2)) (q (w 0xac1604ca98e22 0x32b60e982929957 0x1f9a657cc8d0529 0x39c3db47e78022) (w 0x32ce15e8c109963 0x194a613c2b7184d 0x182265ac0bb018e 0x13c454f4cb78af2))) (q (q (w 0xa4a54fc72f120a 0x15e42cf4a7f94fe 0x6e60dc81509973 0x1e6a65dc32d0609) (w 0xa1c5e24cbd8186 0x32fe4de85a2850f 0xc4a660c49b0f69 0x1ed2163c3a1058e)) (q (w 0x39c4b44cc384ee 0x12b43da49698f6a 0x331e19886a6998b 0xf5a07fc03f01fd) (w 0x187c4794cc9984e 0x29d63198a7491e7 0x1fda665c1930d1d 0x1e3a666c227043e)))) (q (q (q (w 0x11ac37b4ccf80ca 0xe7c1d486f699a3 0x19163228a3699a7 0x293251bccbd1335) (w 0xc842634a4d8ae2 0x3356367875e997b 0x335e1a4856b15ad 0x164a66cc1950b3d)) (q (w 0xb945044cdb8076 0x30ba66ec4970706 0x11ec00a4c2f8aa2 0x335414b4cdf88d6) (w 0xf4e55283d299c3 0x1e3a552c6831819 0x60c04e48cd919a 0x74c14b4183830a))) (q (q (w 0x33341148810830b 0x2b06560810499c7 0x1fc66668ce30fe1 0x3342671c0e70f69) (w 0x12e437b4cd188f6 0x24145d74ce58966 0xee45fa82190e16 0x13f210cc4f1056a)) (q (w 0x1cbc2df83d703fe 0x9d453f4baf920a 0x83464381610dea 0x1b1c3bf87070d7a) (w 0x25a253fc3d70f8e 0x32e24b4c89b0772 0x1840814cb983a6 0x1d8437e4ce781d2))))) (q (q (q (q (w 0x204a3b0c3d7127a 0xe8437b4ce9844e 0x33b6467820699d7 0x2a62677c2e11821) (w 0x22ec1824cf184ea 0x33ce24d8c1e9177 0x115c5b088fb1925 0x114c220868e99eb)) (q (w 0x33e65d387b499ef 0x287e1c68a1f113d 0xb7c44f85b306c9 0xe4c26a436592d6) (w 0x2d9e5b38c8c99f7 0x2aea67ec6491919 0x21fa67fc06503ae 0x40433d8c4d0a4a))) (q (q (w 0x1fc467180c9049a 0x1ec1ca80929a03 0x321c3c780450082 0x50c32486650df2) (w 0x2f9c645867114ce 0x7bc24784ab07e6 0x834103802b119e 0x24d43e388b90cde)) (q (w 0x19fc21c84530882 0x4044cd867b0cf2 0xf3c322879b0f6a 0x93441f83b907d6) (w 0x338c2cb887b0192 0x1164b487f11a02 0x1a3c10384ab119d 0x9cc0ea89351172)))) (q (q (q (w 0x27ac33d867904de 0x1ee07381011572 0x1c1422984410f6a 0x93441f8045112a) (w 0x1fc441480c91132 0x22643f888291746 0x24e1d384ec808b 0xe5607384ad114d)) (q (w 0x2042322c2231021 0x19140224665991e 0x2d2a337c227008b 0x39c55549698836) (w 0x2d2e29780449557 0x1e825f3c2270ff1 0x1c14229844100f6 0x9343fd80c9101e))) (q (q (w 0x2d2c33787f90fe2 0x114115804519d2 0xb9c1728c10808b 0x19be086891880f7) (w 0x305c4e182e1134d 0x270e01583d6934f 0x24d448282090582 0x1b8e371859c9697)) (q (w 0x81c1048249029d 0x305e15d8cb29823 0x322e0f081db0321 0x3192659c4f70b3d) (w 0xee412486af17a2 0x188c662889a98cb 0x1d8453f4ce9808a 0x7bc60b85bb0b6e))))))))) (q (q (q (q (q (q (q (q (w 0x29fe674887a8ec3 0x320260bc59318dd 0xee41eb83d5057a 0x34060e985a499d3) (w 0xa6253fccc114fd 0x307c3da4d0383aa 0x29fe53f87f10192 0x1c845ee8c81099d)) (q (w 0x33a438389050d7a 0x33cc3da4c818192 0x13dc68086ac99d3 0x27441eb85930482) (w 0x1d646438bdd040e 0x1c8439286bd120a 0x32041c184d30e56 0x3a407180c90772))) (q (q (w 0x11a423c86f69903 0x2c8e0eb8b229a03 0x341623e89851249 0x331a683c2771231) (w 0xf5c60f84a50956 0x4044cd867b120a 0xee408d87b501ce 0x32441f80450bd6)) (q (w 0xa1c3e64cc78fe2 0x22e45b088cf091e 0x19e421c85e1126a 0x2d4c51b889b0cf6) (w 0x1e6c3da80e7072a 0x1f2c02283b9198e 0x233e3f880c914fe 0x15dc1c188f90c0d)))) (q (q (q (w 0x2f4464085b70ec2 0x126445380e90772 0x33a446746078192 0x1d8640887f10192) (w 0x24143e38cab0419 0x88c41448cf926a 0x89c3b0c8110ec2 0x1143b08633100a)) (q (w 0x23e430f89a491f3 0xc224d2c0450ec2 0x74c5784a37871e 0x9042c986ad0af2) (w 0x29fe05e80ed0492 0x1143b086310f65 0x2d4e3f880c9072a 0x24141af8b851991))) (q (q (w 0xe3426987210e3e 0x24621afc3b917a2 0x1a8c1758c750372 0x134c60788330706) (w 0x1ce446b87211306 0x6e637e89051172 0x9044ef827518c9 0x233c5a588d70e56)) (q (w 0x41c33d86790d06 0x6e41eb82c10042 0xd7c1dc8bd10c0e 0x229c07180e916a6) (w 0x1fc447c89a50192 0xa844768b848373 0x26943f883b90372 0x6e465888a68373))))) (q (q (q (q (w 0x3243b080450c3e 0x18d45f387f1134a 0x1a9a0dcc761008a 0x15c41b242c18712) (w 0xee40978bf485d7 0x241439783d2825f 0x2fd410c870b0baa 0x86627882b50772)) (q (w 0x1cbc5d785d507a5 0x1a8442e4365920a 0x38c07485930e76 0x13c410c816106ca) (w 0x3241dc8b3f056a 0x39c097421985be 0x147c404412f8192 0x14a440343d3844e))) (q (q (w 0xf4c11387fb0432 0x6e402287610fe2 0x89c29987fe808b 0x8664c285fc8373) (w 0x1163b080450371 0xf4e2ce89bd09a5 0x9fa303c22b17cd 0xdd43e6425d84ba)) (q (w 0x309a13fc5e10c2e 0x181c32c4617853e 0x18d65f387d28c0f 0x1e7a350c5631281) (w 0x235c63a46a399e6 0x1d843f547cd8e72 0x54a3f8c607111a 0x19143f54035806a)))) (q (q (q (w 0x1d8644687608c8b 0x642453c9c90419 0x162c5e148ed8ac6 0x277a47cc98504ca) (w 0x169c5e149839246 0xe561ca879e8b4f 0x26963f5852d0fb1 0x1e7a2d3c5630b4d)) (q (w 0x2cfe34189df9942 0xad406483d70e0e 0x1f825a5c7cf0772 0x1fac4d28b4b0a46) (w 0x2f0c2c78984934b 0x2d4e2c78bc29697 0x27c25a5c2651695 0x292c5a34baf8a86))) (q (q (w 0x138c2478c1e9497 0x17e4394879f067e 0x2f4623e841b0bc2 0x2f445f3c3950fdd) (w 0xc6c15e8c7c97a3 0x29c54f83651172 0x19ec33c84a50956 0x1e7c6508c1f01ce)) (q (w 0x13c43ea87e50772 0x2f443c9851d0fc6 0x1f6435187df0fc2 0x7a21b2c9a50192) (w 0x1a8e04f80970382 0xd9430f80c917cd 0x159c24285f886cb 0xd9429387d8953f)))))) (q (q (q (q (q (w 0xf4445d43658f9e 0xee450f82df113e 0x26443cf48bb871a 0xee415a89a697a3) (w 0x25bc3908905071a 0x144c3f049a78e46 0x1f543f28bd1134e 0x7b434749a7871a)) (q (w 0x81c0d781d50ae6 0x8fc4c285a50b3a 0x17f435e87590a92 0x10ec389870f0bf2) (w 0x227c45d8439088e 0xee44d387e3143e 0x17843ea87bb0fca 0x1fc41c689090f26))) (q (q (w 0x1c3e3f487ef1606 0x2eba19fc33f0e51 0x10e45e248bb84fe 0x163c5e187d09213) (w 0x269e3dd8d050316 0x266c5b98c911211 0x1e7c61a80e7091e 0x1f7c2f087bb0772)) (q (w 0x1f8c097879e9213 0x4be3f7870f1212 0x4ba19fc33f0bf1 0x4be06483950192) (w 0xd7a1cac1d3192d 0x1e7c48d80eb01da 0x1fbc3f884990fca 0x18cc3ef838d0c3e)))) (q (q (q (w 0x246a075c7e9025e 0x33c05f879f14fe 0x1fbc3ef838d01d6 0x187c3f287d50fd2) (w 0x1f3c3f8812f0c66 0x15d2075c9a506ca 0x260c487412f8ae6 0xd9607587ea86bf)) (q (w 0x21fa2bac58d118d 0xcc524470f8ace 0x24262078c028fe3 0x25a248dc4091865) (w 0xa8c3ce49698c76 0x260e1df8c088f3b 0x23e24d2c40d1859 0x16ac2d348f98c42))) (q (q (w 0x16ae22b89128b4f 0x30ba489c29f14cd 0x14ec6234a1f8a76 0x1ee150807a9493) (w 0x223a097c53d025d 0x954502488f9192 0x28160738b249193 0x3ae3e8822101d5)) (q (w 0x23b2533c39f0fcd 0x26142fe86010bca 0x89c405804491db 0x194083404581d6) (w 0x29fe2568d0681d7 0x8fc1258a750f25 0x1143b0836494eb 0x1d862e2821a86cb))))) (q (q (q (q (w 0x1faa5d7cca10f69 0x1d242ad4be7808a 0xd9410f88108ab7 0x1572022cbe7008a) (w 0x12e4583421f8ea2 0xd7e1af829486cb 0xa223a4c0c30f25 0x1d4661088bb0472)) (q (w 0x2afa5f3c5791285 0x74c3574c038ad6 0x1faa60fc1d51813 0x39c4654c278c62) (w 0x18dc43d4c2d9942 0x30ce28b87ea985f 0x822465c8cb0201 0x2d360f780e3169a))) (q (q (w 0x2f9e6378be70d59 0x232e1e080e31195 0x2f9e120824917cd 0x402623c2770f3d) (w 0x30b43cf48ad915a 0x8340b086f498cb 0xe545f34c75990e 0x31f6637835e97cf)) (q (w 0xe345e88b3f0e55 0x32062db8cb697a3 0x1fa428e8bd10fb1 0x27ec16a4bd18fd6) (w 0x170c0a180d507c2 0x8fc1258a750f26 0x27ee23a8633082e 0x31d41038c6f1901)))) (q (q (q (w 0x235c49a8593190e 0x27ac36286c701c6 0x1843c589fb0532 0x1f943ea806500c6) (w 0x1f643f080450fb6 0x1b3462382969903 0x320664081070d02 0x40414a80e3182d)) (q (w 0x1aec49a86810d8e 0x305e031806118ea 0x81c17080e91401 0x19e449a88b918ea) (w 0x27ec60b81070cf6 0x7540e981d70f16 0x1f6c3f287d51902 0x27ee3ec87e1008a))) (q (q (w 0x1401689d70f15 0xc745bd834d03d2 0x30840d480db19fe 0x269c53a8729078e) (w 0x17845da877d124a 0x1f643ad89fb0fde 0x147420b863308ea 0x1fac3ed87df0fd2)) (q (w 0x1f3c5e8828d008a 0x178c394402d9866 0x11b423f87e6869b 0x269e28987ea8efb) (w 0x32fc269402d805a 0x3441e3893293af 0x280621c899893f7 0x207e4028225103d))))))) (q (q (q (q (q (q (w 0x1962219c4330201 0x19a4356402d805a 0xb601687ea94eb 0x1c762f0871d11a5) (w 0xe5614a8395052d 0x10545f14bd198de 0x39c11387b497c7 0x30ce2158832982f)) (q (w 0x74c13ec18904f9 0xe3429088529903 0x146c44a87b51322 0x338c08086830e56) (w 0x1ed2648c02d044e 0x32ae10385bd185a 0xb4648822710f5 0x32c60e98c749923))) (q (q (w 0x324465fc51f1021 0x24d46554c91805a 0x226a655c1010cf6 0x28a444d4cc7979e) (w 0x11d42fe89250baa 0x32aa664c04510c2 0x9b42f08619091e 0x8fc5e78ab91136)) (q (w 0x1a0446b86cd1992 0x305c3da8ca10cf2 0x305e11387f71052 0x19e2655c27706bd) (w 0x12b46508c2d1152 0x188c44d87b504ee 0x32fc1138829182e 0x2042454c02d1922)))) (q (q (q (w 0xb445482230456 0x40461c8294805b 0x305e0ea8c6e9153 0x22a61258bb91151) (w 0x188c682871d16a5 0x325c63a4bb988ea 0xa5460b82989873 0xefc5fb86ee982f)) (q (w 0xb523b2c3f10eca 0x8427e4bf78676 0x305c0c38c969923 0x32fe2c98bd197a2) (w 0x28a651484ad1639 0xa6258ec0d11081 0x3326124820d032a 0xb5210cc4830431))) (q (q (w 0xcec1b383b51816 0x2b341b585109817 0x99419d8c0b02aa 0x178c1f387bd09d2) (w 0xcfc12d85c10b86 0x302e23a84e90f7a 0x23425cac4151729 0x120c49983e90e9a)) (q (w 0x1ca418e8cbc8e9b 0x19e46678104997b 0xb644f38510999f 0x301c1fa8a290ade) (w 0x50c66788b911ae 0x1d6c20a85c11816 0xedc46649e781ce 0xd1427483e70286))))) (q (q (q (q (w 0x279c2fc8729067e 0x1442274c0e708ea 0x178c263837506de 0x96c0aa8cbd0b82) (w 0x55626d87bd04ca 0x1ed40aa84e910a5 0x13d43ad84150f36 0x30430180b707d6)) (q (w 0x145443f415588ea 0x55628d802d02aa 0xfac3a68521083d 0x33140aa887a86df) (w 0x131e060879282ab 0xa9a26dc14316b5 0xb3c1948011002a 0xaac1f342cf85a6))) (q (q (w 0x440058acd002a 0x55411844e98652 0x554022886082ab 0x132428a836e82ab) (w 0x30405b851b0f36 0x21841188155005a 0xacc6774155808a 0x1d92118c30b0612)) (q (w 0x1b1436388b90e5e 0x18417088ae8617 0x22e446b8a2886df 0xdbc2c98bd10d8a) (w 0x214c66287b501ce 0x20fc41488950a42 0xb405c80c5111a 0x17060aa8c2f0fd6)))) (q (q (q (w 0x180c264851b0c7d 0x5560aa85c10fd6 0x5522e0c2230fd5 0xdba0aac7f70c8a) (w 0xb8465f436f81d2 0x147c0aa42e18616 0x105c289875a8617 0x2dc3ef87658c66)) (q (w 0x145c1858155005a 0xb843f047bd82aa 0x12643e987e90fb2 0x2a6c05c80c50542) (w 0xfd446b891706ba 0x1e4a150c8b90932 0x144c15084191266 0x30405b83f1076e))) (q (q (w 0xa8650688b90932 0x26c4170c51d0fb1 0xa8424c871f09a6 0x1ef41858155005a) (w 0x5544d081550a2e 0xc2c02287db0616 0xc2e28b87648543 0x5561508a1302a9)) (q (w 0xa863e58bb91135 0x21ea3b2c1d51919 0x3040aa879b0542 0x1144308811005a) (w 0x10545ca875a8543 0x2e543a647bd88ea 0x8623a6c483082a 0x1784241871d16a6)))))) (q (q (q (q (q (w 0x245e47c8936919b 0x26424d8c0c10f35 0x1ed4073849b1636 0x24cc1db8895071a) (w 0x13241f58301083e 0xb415089b1016e 0x107e29087ea8543 0x11443082a110a6)) (q (w 0x188446688108543 0x5543e5889b0f36 0x2184150802d0182 0x89c3f742a1808a) (w 0x1fba3e5c1550542 0x2052115c82d0456 0x23320aac1550f96 0x187c11384c70f76))) (q (q (w 0xc7419084be898f 0x144c28b8728897f 0x17f412d8763097e 0x131c3ca848311d6) (w 0xc2c0aa85e10c3e 0xb406080b707d6 0x89c3ed402d8542 0x200401680450542)) (q (w 0x1fdc016c045005a 0xfc20aac02d1426 0x75c3c542a1877e 0x16041d387e68617) (w 0x1d1a1f8c4ed179a 0xb545d844c78d5e 0x1d1e1e283e085ab 0x23923e5c023029d)))) (q (q (q (w 0x328c616867b126a 0x22e467648eb8182 0x40433d8679126a 0x2fba4d8c0c11323) (w 0x1c7415682670476 0x8ee23683c5175a 0x279e3c7806510a5 0x56419483c50b99)) (q (w 0x8ec653415782ae 0x1df45e241598b0e 0x8b447c8c2102b2 0x2bbc0ab84c907d6) (w 0x5a11dc52f0bc2 0x5400580111282 0x17f42b1846d194e 0xfac0ab823b15ae))) (q (q (w 0x55e57785e10992 0x8ee2b181a10b61 0x23e22b1c52f0fa1 0x99c2b182270f76) (w 0xda413f82390476 0x55e0ab858917f2 0x162c2fe821902b1 0x178465389f108da)) (q (w 0x8660c589c482b3 0xc2211dc8a7020d 0x12fc39445639416 0x161e00a80da897f) (w 0xfc623a8bd307e1 0xe9c274800b0b0d 0x2f4c2768bcd0b02 0x97e23a825f053a))))) (q (q (q (q (w 0x2d722c3c5c307c1 0xa0c5af458b8966 0x23442b084e88507 0x39c4c844e98b02) (w 0x11d45a782d48e53 0xa0e2c8828285ab 0x229e20a839909c5 0xb524e2c0a901b5)) (q (w 0x17f42b08a0b8b86 0x97e23a825f1682 0xcfc14ec29d09d9 0xa741a14a298bfa) (w 0x170c16a83e116f6 0x97e23a825f1452 0x170c5d8429d8fa6 0x169e2d38bb49453))) (q (q (w 0xddc03280990f15 0x138c0b7802f0066 0x15242d782af155a 0x13a44688b0f073a) (w 0x3192019c7d908ea 0xb5427183b7091e 0x5be23a85610b5a 0x2dec0d085950b61)) (q (w 0x308416a8267063a 0x2c3409585c30bca 0xcc05b816f1682 0xfc43ec85a705be) (w 0x13c414684750f76 0x105c28b828d045a 0x282a019c5170fc6 0x5be23a833f16f6)))) (q (q (q (w 0xfc620b84751711 0x13a61c3844f09a9 0x6422cacba70f3d 0x16d417541df83be) (w 0x161c2fe42eb92d6 0x169e60984628b0f 0x4c6241813116c9 0xe961d2839b0fcd)) (q (w 0xb7c2dc885d07e9 0x10fc41945af913e 0x30124b5c4d3099e 0x9ec3064b0d8ae2) (w 0x1a7c62586ee961f 0x227c2d785b5077e 0x235c54d87391172 0x14f45f688828b5f))) (q (q (w 0x14ec29e8c849537 0x1a940dd82ec9637 0x6ee54d8bed14be 0xc24182802102d5) (w 0x31405c865282d7 0xc260e98a9885db 0x297e50181611921 0xaaa54dc72717a9)) (q (w 0x3044544b538016 0x2d6e5e7879e9153 0x2b125aec24b0529 0xb9c1fa4ac580c6) (w 0xf045f94b8981d2 0xb7c5f28c3e972b 0x2ec60a18c56975b 0x2ed607482e71461)))))))) (q (q (q (q (q (q (q (w 0x1fba5dcc1cf13d5 0x1f8c50787e905d6 0x1faa5e9c3eb0fbe 0x1a8456b46598cb2) (w 0x55e1f5815702b2 0x1c7c45c87391759 0x25cc269806100c6 0xe34581815985be)) (q (w 0x1f4427881570fd2 0x1fac3f087d50f76 0x1f7c32c87e3051a 0x76432686b082af) (w 0x57c13882750d43 0x8fc27d82950532 0x1ac62fc85fd0a92 0x4046438c5b0ab5))) (q (q (w 0xf8c15780b7152e 0x174c2788a5f07c2 0x133c21c86b10b86 0x19e435a871f0e5a) (w 0xe1c1c785af0d8a 0x283c3f784f102b2 0x1f8c3f287e10faa 0x165c1f585eb0fd6)) (q (w 0x19640ab87df17a6 0x1fac30f8bd282af 0x1f3c3ec8157184e 0x105c019829c82af) (w 0x55c31b87eb0fc2 0x1ae43f540338a72 0x1ae40aa40338066 0x1e7a019c7eb0066)))) (q (q (q (w 0x1fbc0aac24b017a 0x222c1c68b1a82af 0x156e11387e4853b 0x202a2d7c24d1339) (w 0x10241ff45d38ab6 0x2bf441246b18786 0x156c44646b98fe6 0x16be13b85ae8ab7)) (q (w 0xf523f9c38d17fd 0x324080482592ce 0x156e2ad880a941f 0x1342581c9890be1) (w 0x134258dc6af1066 0xce403c4bad893e 0x2f4e2288be88673 0x4525eac62315d5))) (q (q (w 0x17f4058823d024e 0x4562d683b48163 0xcfa093ccd50b41 0x4545f6c3ad0a4e) (w 0x11a42fc8321064a 0x2c45d541158bc6 0x253c23484e70bc6 0x4561d8811497e7)) (q (w 0x1d7c602c6cf179d 0x219c43885710b3a 0x51c289881d171a 0x4541da856b10da) (w 0x17e411f85490352 0x2fcc43787ab0bfa 0x139c2f18321064a 0x11423484e306fa))))) (q (q (q (q (w 0x253c0588400822b 0x4545f6886f0792 0x11a427184e70bc6 0x8f409240b1808a) (w 0x178c1e28767086e 0x14a43ed411588d2 0x17e427185ad067e 0x178c2fe811510c2)) (q (w 0x2c6058846909ce 0x4562de81ef119d 0x86a092ca7500f1 0x12cc647414780b6) (w 0x8f611285c08353 0xffa12fc63904bd 0x36c3b3433f85de 0xed61e184091236))) (q (q (w 0x1f722d6c2b5152d 0x103c19f45c1808a 0x152432a433f896a 0x2414397860107ae) (w 0x19564ec87d88c73 0x876111821d0f9d 0x88e20784b5160d 0x14422e0c5c10fb5)) (q (w 0xbf23e7c3ff0b8e 0x1f9a40ec3670022 0x12d45b4486d8752 0x233e25880b090e3) (w 0xa9a4a7c00501e9 0x402153c0f301e2 0x31ea00ec105003a 0xf45404a75896e)))) (q (q (q (w 0x2a0657d8101020e 0x18042ff85e10c7d 0x2bee2e58b768c7f 0xf5401e80210f39) (w 0x2c1e080810707b6 0xffa020c0410a15 0xaac1ff450b8b96 0xe2c41b42ab8552)) (q (w 0x2da624c82ea906f 0x2f2563cac70d89 0x93405e4bed8496 0x286616f8a1897e7) (w 0xfd2605c12f0b39 0x231645c8a31118a 0x15545fa842d0375 0xd5439788b90e72))) (q (q (w 0x4142b1867b0cf2 0xb7c2788505115e 0x22e44728bf48377 0x40433d8679126a) (w 0xcc465d442d8182 0x152c2cd816a91cb 0x2fd619b8a469463 0x17da613c4b717bd)) (q (w 0xabc27b83e90872 0x2bd416e830489ef 0x2fe05f8c78860b 0x101a616c3bd07a9) (w 0xd9c17e4c2f85fa 0x2ede6708bb6987f 0x2400bc227002d 0x31ba625c013001e)))))) (q (q (q (q (q (w 0x244204c5795a2 0x141a632c00f0026 0x2b8a579c50915e6 0x28ac5ee4ae3887a) (w 0x28ae0b089350e5e 0x4c3618c4b18c9 0x1d5a004c00f0012 0x2ab42c3400f896e)) (q (w 0x36c276812b1682 0x1d5e23a875b02de 0x312e258846709cd 0xa621e8c3d10bed) (w 0x10243ab4c6583ae 0x13e64a584f898f3 0x1bda4a5c41107fd 0xc7c19186c3002e))) (q (q (w 0x173200bc009064e 0xebc03a431f8426 0xc8e596868e80eb 0x2ee05d80c70b25) (w 0x2bca193c40d07c9 0x252a63dc6ef0dae 0x57c64a4c85896e 0xf82648ca1d04a6)) (q (w 0xfb40ac4c958832 0x12d45c041598b72 0x329e2588b8087db 0x2c265dc5b507e5) (w 0x2e43234cbd8c46 0x13c40df8a92997f 0x333e00580169527 0x33561d08bc1002a)))) (q (q (q (w 0x139c5e684ed0966 0x1ca2670c41b0c52 0x22f464d47298192 0xea43764c9b926a) (w 0xfc43ad46ed873e 0xd1458843f1882e 0xf8c1f488d10b86 0x234622684d48eb7)) (q (w 0x14040a94b11870e 0xd41f440398072 0x25201ac0390a4e 0x1c8201cc09f06da) (w 0xdfc50440959936 0x16dc5294153892e 0x1af43ba820506db 0x152c5a387370e66))) (q (q (w 0x152c3bc8c928a03 0xc9e1e1832694a7 0x1cd2674c2271029 0x33a43f74ced91fa) (w 0xdc41ba840499d3 0x184023810486eb 0x1204237800a808f 0x28ee17c8a3a99df)) (q (w 0x1512679c4730125 0x2cac3ab4545878e 0x8b4319852f0a3e 0x1da117c91b045e) (w 0x23c04c821b02f6 0x5240d0828b001a 0x4ac13383b51842 0x180460e81630bca))))) (q (q (q (q (w 0x2ab43b384750bf2 0xd1c19d831d1236 0x8bc2018bfd05aa 0x13e203bc3c304be) (w 0x31141eb823f0b72 0xb020b1c9050e5e 0x12c45d5417b8702 0xe7431d84e28343)) (q (w 0x97e23783e2845f 0x34e1e380d307c5 0x99e39589f50e41 0xa2e0cb81950419) (w 0x185410a850f144d 0x186a160c4b70c32 0x29746428b01042a 0x147416085c31726))) (q (q (w 0xb0625b84110c52 0xb5618e83250915 0x13e655982ef0015 0x2592287c8f11449) (w 0x18a42ba45e584ee 0xe3467685ac8aeb 0xb644a4821a8eaf 0x5a6284850702d2)) (q (w 0x23c63e48a9518f5 0x25261c789db01d5 0x2b224edc00501b5 0x3444e249f5938a) (w 0x246c03b83f118f2 0x296203bc4110c66 0xe445604a5983ae 0x2ace13b83cc94bb)))) (q (q (q (w 0x170c5c98b011909 0xb8e17183069603 0x173260ec54b152d 0x2a40568401086a) (w 0x2ce05985cc815b 0xbf2219c43309a9 0x54221acaf9173e 0x1843244047808e)) (q (w 0x231c45b415180c6 0x1fde50987f6973f 0x31e61b58367173d 0x31ee20683c307fd) (w 0x121a676c8a10d1d 0xcf4192836718f6 0x128413b860c86cf 0x97612e827e890f))) (q (q (w 0x141a684c4a109a5 0xedc2dc83ff05b2 0x34360258a989a17 0x23c25eac4b717a9) (w 0x12f454548f1925e 0xac44f24a8b8b12 0x343e17d840293cb 0x1502688cc4311d1)) (q (w 0x2a415441ab8356 0xaa663d8b8716de 0x276a2a0c4a1099d 0xdc21b49db801a) (w 0x1942b1403787c2 0x2e1e2f38b8c886f 0x1a3a169c2d31541 0x9cc127435986b2))))))) (q (q (q (q (q (q (w 0x93e55482970532 0x25d2577c62115dd 0x178430c8bc50396 0x2d3c1548892978b) (w 0x1392689c3c3081a 0xdfc57b4d158286 0x34663108bc49a2f 0x23a498c9311849)) (q (w 0x54437741c98392 0x3344b3898c9a37 0x1c84482872b0d7a 0x1cbc45e89ba92cf) (w 0x152c2ce8755131b 0xb2c15382369a3b 0x341c0868a6e846f 0xb0c36886f8821b))) (q (q (w 0x12c1a981d7072e 0x1424688877b04d6 0x175c27885711886 0x31465f426b8a96) (w 0xffc5be8a268587 0xc3c58b4353896e 0x40a187cb6d0806 0x16e442e45098caa)) (q (w 0x1ce445c83f507de 0x3840728cfc8cab 0x38407286488da3 0x9cc137864c8df3) (w 0x50c23b8be28c9b 0x16f42dc8b6a8ef7 0xc5c22f485d87ae 0x14544d3431788ca)))) (q (q (q (w 0x1196256894288bf 0x54414c87650529 0x196c06685aa8a2b 0x2184022886e8b57) (w 0x269e06487da8cb7 0x2bec1f0848113b5 0x11cc3f34a278b96 0xcbc3474afb88ce)) (q (w 0xa6414a85f70366 0x2d62197ca8f1522 0x188c5e24a918286 0x29525acc47d162f) (w 0x11cc37b44ef89de 0x18bc1414a5588ce 0x67e0cf83388507 0x136a19cc4b31979))) (q (q (w 0x10545e344db88fa 0x6a62f381a896d7 0xfc21e4c3c9194d 0x12e42ba43f18c66) (w 0x2df625e8c788aeb 0x2e7a01ac4190069 0xda41b34b9f897a 0xda612a85aa86cf)) (q (w 0x54a263c53d098d 0x2e45a6415385b6 0x2d361968c148b57 0x2972287c2510a1d) (w 0x1d441344a5d80ca 0x566151815884d3 0xcba0b1c0c902c5 0x34449542a394f6))))) (q (q (q (q (w 0x25c0e0808e865f 0x14ec35c41c1813e 0x18b42f3858a8d73 0x1d464a08a648b17) (w 0x29962ec84250be5 0x2f3a53dc4b7162d 0x31a25e3ca631246 0x15941a74be3870e)) (q (w 0x3c46174085810a 0x175c50d434f801a 0x238e12a88e28acb 0x2d0250dc4b71701) (w 0x3445cc4b418c6e 0xe7c25a84e49733 0x202411387e2982b 0x2e4c17e894a985f))) (q (q (w 0xffc1d082fc9297 0x170c18e84e31726 0x31e6617888698d3 0x2d92653c0f30435) (w 0x63c0f44b65930a 0x9dc232418d831a 0x7a65be84ea831f 0x13aa232c5c31295)) (q (w 0xb8a4a5c4e7067a 0xc14377879d02a2 0x24f2171c3bb077a 0x22623cec9150b76) (w 0x8a450949159422 0xc6c41988d08453 0x234662c84970922 0x289249ec62d17e1)))) (q (q (q (w 0x19c40844a1383ae 0x19c616d8aa68213 0x158a553c2d107d1 0x7940ef4c598722) (w 0x796250898683bf 0x7922e7c5cf1629 0xaa456441e584ee 0x9445e949878786)) (q (w 0x126c47a8ba6962b 0xdfc16e89c091eb 0x12441df898a9383 0x2f4e26585629317) (w 0x32d265ec5e10c81 0x544083810501ca 0x32d64bb831b0dde 0x32d265fc37f09a5))) (q (q (w 0x32d64a68be31a2e 0x6c60d881b70a19 0x3452688c0e707e9 0xc945c34d1f88ee) (w 0x1561b98054970f 0xcca194c32909f1 0x12e437843338662 0xfb400846f18966)) (q (w 0xa40844d218792 0x312e2048c4a8053 0x2542691c5e70c31 0x32dc2ac49518c6e) (w 0x229430483610d1e 0x1a3c0e9855886c3 0x349e03e80989a4b 0x5a4f0c4bd13c1)))))) (q (q (q (q (q (w 0x293451a4d0f9a1e 0x293625d8b86946b 0x34a606a80d1002d 0xd8a4d9c4a11365) (w 0x44e2f384bb0226 0x5160a2847709cd 0x25725d5c4bb1755 0x24aa4aec25508ae)) (q (w 0x2b2c540492b88e6 0x3cc07880169503 0x87612a821c9597 0x3c452081a109f1) (w 0x12c45aa4a41881e 0x24ae20a892a9a57 0xc6a696c19b0419 0x11c43f34d2f892a))) (q (q (w 0x49e09382989a63 0x133a699c2411169 0xdac1d94095812a 0x18cc20888ce8767) (w 0x1b1c2db89fe9a6b 0x16dc57e49ff933e 0x34e62eb85ae9a6f 0xfd269dc8fb15f9)) (q (w 0x9345f4465f8cbe 0x28ac37087c09a7b 0x1f0603182b9018a 0x2f4269fc9f71005) (w 0x16d465b4d4195a2 0x321c5f58c9718de 0x235c49a8905188a 0x350456886c50d8e)))) (q (q (q (w 0xad41c68945088e 0x2fac1de85929a87 0x18c367890517a2 0x21ac395872100c2) (w 0xad41c68d4309a6 0x21ae34189aa877b 0x5a4d5cce718e9 0x13b2673cb571732)) (q (w 0x10e431c4d438752 0x18e608387c50cf6 0x23062ec84911181 0x8846a2c51f0fa1) (w 0x1ccc3bb89ba9a8f 0x1f4a4ddc703128e 0x34ec1034d498a3e 0x34ee12685bd0b6a))) (q (q (w 0x152c15a89bb17d5 0x34de69b82069377 0x2aae3cf8aab0fb9 0x32469d89bb05c1) (w 0x1fba6a5c54b049a 0x344c3cf84b7179e 0x35344ef87dc9a9b 0x243bc86cf0d06)) (q (w 0x2aaa6a7c477049a 0x1fbc10386bb0582 0x353c57e8a790b6e 0x1e2a555c54b049a) (w 0xcec2768a5d0286 0x1e7c56687d901ce 0x105c31485750a3a 0x15d615783c508ee))))) (q (q (q (q (w 0x1fbc2eb85af0f3d 0xf8c1f487dd0aea 0x11dc55580b71126 0x152c6a587db082e) (w 0x147c6a289af0fc2 0x15d66a28a150a26 0x2bea2d7c1d31355 0x1f741e18d4d1476)) (q (w 0x1af451281d31356 0x1f9420b86cf0d06 0x26ae12a80c10faa 0x1e7c3ee86811945) (w 0xf8410383c30d76 0x324c15785b70872 0x1cdc3bc8b1315fa 0x3042a584171356))) (q (q (w 0x8943e982e104aa 0x2428987e10f26 0x1fdc2ba851f1a8a 0xda43ed49ab9a8e) (w 0x351c3fb89ab0f26 0x13b21b4c51f0aea 0x1e2c0a1887110da 0xad40b1867b01d6)) (q (w 0x11f406484111a6a 0x1e4c3ed85c10fb2 0x1fdc319851d0fc2 0xda4508851f0a26) (w 0x2d6a2bacd450442 0x1f643f78c4d0d8e 0x1fdc3f087db0fa6 0x21b412587d290db)))) (q (q (q (w 0x8843fb85c10582 0x8f428f85130aea 0xda4508851d1a8a 0x147416080768aeb) (w 0x15d401987dd0442 0x144c1b48a110a3a 0x147c3f4851f1a8a 0xda65658d0e8583)) (q (w 0x15d624189fb169e 0x8c2436c51f0fd1 0x324464042318ce2 0x2eec6068c4914f2) (w 0x1a0c35e88bd0532 0x8c437486e10d9e 0x1f04126838d0b56 0x16ae69e843d0a96))) (q (q (w 0x303453c8c5d1901 0x1a0c45e82991776 0x93437486e10d9e 0x24e407e46718a96) (w 0x8c407181ef0172 0xe342d5815f0ce2 0x10f42a587c1049a 0x302446842319a7a)) (q (w 0x1d643958c5d0b4a 0x19ec33f8683117a 0x5440a986ee8b57 0xa6207dc0b901f6) (w 0x1cac36786bd0b5e 0x9340808c5b11a2 0x321a2d7c54b0f82 0x16bc33d85ab126a)))))))))) (q (q (q (q (q (q (w 0x22fc21e823101f6 0x1fb4126854b1a7a 0x1f643ee838d005a 0x1f943ea87e10fa6) (w 0x894436851f0a26 0x14746a282210fee 0x16ae32988d08463 0x18522d7c4831125)) (q (w 0xb82338c4bd0b1a 0x19c43f343bd877a 0x2d2c1a485fd08e2 0x1fba338c61f0bc2) (w 0x1f843ed8671077a 0x147c00485130faa 0x351411087f710da 0x35221dec2310ab6))) (q (q (w 0xef2338cd45044a 0x8843fb851f134e 0x2b5a1dec6711a8a 0x266417047c18a92) (w 0x1e4c225826705c3 0x1fdc436851f0fb6 0x351411083bd0ce2 0xf0c2068574877b)) (q (w 0x147c0ab87928aeb 0xef42ba82210fee 0x147c3e98d450462 0x234a0abcd45044a) (w 0x1df45a783e1155a 0x55c30f851d16f2 0x144c1de840d0786 0x1e4a0abc2310a3e)))) (q (q (q (w 0x8dc06887d9162a 0x224c5a783e106d2 0x8de1e1840d0012 0x324c3bb872705c1) (w 0x152c3ed82370872 0x1f843e987ed1746 0x1fdc436851f0a26 0x8940ab82310442)) (q (w 0x23fc4b641579a8a 0x22f44c042318942 0x1f7a11bc54b0e5e 0x55e28f82c102ae) (w 0xb0640282270fbd 0x1e7a170cbc70f3d 0x145c0ab43bd9956 0x11c424286ea82af))) (q (q (w 0x145e11089b48a27 0x245228ec9231149 0x26ea28fc04511aa 0x3242a5824d1a76) (w 0x19c667f87908aeb 0xf82150c4910541 0x2a9a248c3c3081a 0x253a375c00b19de)) (q (w 0x16345af486d800e 0x11d40b784ec91a7 0x4400a801682df 0x235623c800b8016) (w 0x8da12fc3c504bd 0x22f42a5898d09ee 0x13de24288e6846f 0x1f6a08cc4850231))))) (q (q (q (q (w 0x2f1247fc7d9056a 0x94453049398c3e 0xe645e08b52929f 0x32643f649818742) (w 0x26ae2a5899c934f 0x5224d3c9a70fa5 0x26be275837b011a 0x27404b81a3010d)) (q (w 0x11ac0088cce810f 0x350a04bc47b19be 0x21c400541a38286 0x26ee0a181a314a2) (w 0x2e8251dc3a91a29 0x104c3ee4a5d8aee 0x29862bb8a1e8827 0x133a553c6cf18d9))) (q (q (w 0x10c4005490b9216 0x178430f83490bfa 0x11c4242800a9557 0x280c4e48bdc955b) (w 0x15fc5d049c980c6 0x272258ac37f159b 0x90448749c9818a 0x11b423f800a9697)) (q (w 0x41405c815088ff 0x32433d80ea96a7 0x2d7e0a8810496b7 0x139c5e684b30015) (w 0xd9404b4b798346 0xd9620d862919c2 0x18a430c8b010c35 0x2912580c4b70822)))) (q (q (q (w 0x2e3430a831d06d6 0x236453c4a45970e 0x32ac3d948d998c2 0x26341e8820694f3) (w 0x23a21e8c935117a 0x114c67b812f1906 0x152c2fb82450bde 0x1694196812e9783)) (q (w 0x654637412f8b3e 0x30a45a3859f0db6 0x235c398875915e6 0x1db43b9877515ea) (w 0x310c278856511c2 0x16962eb854b0ae2 0x1d1a470c4f112b5 0x18cc058474788ce))) (q (q (w 0x22f41b683d08163 0x2f3c3d9436d8a96 0x2f3c4918c2887a3 0x256e3d0892384ee) (w 0x2a5a579c1570f61 0x57c5254af5855e 0x1c4a5e6c1d50a9e 0xee450683f3167e)) (q (w 0xfce0ab87e305be 0xfce1f980c91429 0x1f9c59fc47b0345 0x3026208887114a2) (w 0x139c1d084b10fcd 0x310e111840f09da 0x178c236803707c5 0x2e84619890a806f)))))) (q (q (q (q (q (w 0x2f3c09e82330d5e 0x74c0ea86cf0d2a 0x12845978af10f0e 0x28da2f1c57104ee) (w 0x31c251bc78b13b2 0x2b0a619c7870e86 0x1f9a561c78b13b2 0x18043f64c498976)) (q (w 0x8fc21c85490bda 0x1cbc62683db0b5a 0xf82636c0c9120a 0x320657d8c71859e) (w 0xd32641c3c3067d 0x12cc5c3434d8642 0x8f43e84c9182ae 0x328e17587d89933))) (q (q (w 0x5ae2a5855102d5 0x1a0c39c872b11e1 0xd32667c5710cf2 0xb3c248434d88da) (w 0x16d447b4cdf88fe 0x22dc1b8897491ef 0x102c1974ce1897a 0x170c1f2432f8902)) (q (w 0x13b425c8afa99ef 0x12cc2734cff89d6 0x33fc1ce8afb0fce 0x336427d439d99e6) (w 0x324583454f8a9e 0xa8e53282a299b3 0x31225dfc0d5177d 0x1eec5458d1915de)))) (q (q (q (w 0x3140ca8cfc9893 0x7ac10382050172 0x88402d8ca70fee 0xa3e147826d0076) (w 0x16c404c85230355 0x55c3f541ab83be 0x1c02653c7e303bf 0x97c5334cfd849a)) (q (w 0x195616f865499ff 0x2ddc60d8a3f0d85 0x10c41d24a3f8786 0x306e20c8b4f177a) (w 0x28fc1f0804f17c1 0x29ac3f38b33058a 0x102c57c83c30816 0x9dc185894287c3))) (q (q (w 0x1f4c565879f1836 0x123c2058b330786 0x1fbc2b88c9918f6 0x1fac0ab87e307c2) (w 0x1fda51fc2d90fa2 0x17ac4d3824d01ae 0x2db43f340d78fa6 0x55c3f14be19756)) (q (w 0x1fbc3f4863d0ae2 0x30260a18c089837 0x293c3f384790125 0x31ee25a822e8127) (w 0x2bb60a48aed06a5 0x1f9c4a8c3a712a1 0x1f4a687c4b71516 0x1c043ed89a11746))))) (q (q (q (q (w 0x1ade35b84ce9a2b 0x1af45dd828f0531 0x1be45dc428f8d9e 0x2b1451b86ef0252) (w 0xa3c374872b06b6 0xc3c36182d900aa 0xa9c1578b991666 0x2d3c248879317ee)) (q (w 0x1adc21c843d08a2 0x1e7c3e882210fee 0x123c3f080b701ae 0x26942918b770fb2) (w 0x345420683c30a5a 0x55c3dd87e50faa 0xcac18e89a10fa6 0x8860f2879e8253))) (q (q (w 0x145a094c1290fd9 0xa3e3e889a10892 0x8821adcd150fd9 0xdb436342218bae) (w 0xa2c0e986f48a2f 0x18436786bd0532 0x134c56f872b00c6 0x1f644d2838d091e)) (q (w 0x1f4c0ab87e50faa 0x235c496428b9342 0x1b042ec876d12b2 0x624085868f0bee) (w 0x8d40e9859b0b32 0xe0c5728bbb0532 0x64154848f09a2 0x74c356866900f2)))) (q (q (q (w 0x2eec6328299046a 0x255c09086570d8e 0x2b943c986770e4e 0x124421c8481142e) (w 0x1f943ea828b058a 0x2dc195831d0f76 0x10341e18b7701ae 0xd6c38089a10fa6)) (q (w 0x663f681290fd2 0x2f4a03cc41912c5 0x32ec37785f302a2 0x1f943ea815307ea) (w 0x4a65f282df0656 0x19fc01586e5060d 0x5440628a030476 0x1f5418d86ef18b6))) (q (w 0x8ee126832b0fca 0x8ec450837f02b1 0x26843e9824d0252 0x1e43ec8be505be) (w 0x94c1570fc6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25994340227052891329839108),(4,163),(5,14631420108),(7,1148541614467752086),(8,119860593524871),(10,119860593524883),(11,9798992004),(12,9298280527668087947361),(14,18790662149),(20,2150158272584468679683760567369749),(22,1139537711398051893),(25,9335079439123485098071),(26,75263749797780331957649573),(27,5131999341297973902823682334802054),(28,7637744768020833730696),(31,161631296610313),(32,13208332681416278089735),(33,10551960982613777399815),(34,16979255381),(35,1324212226974138407),(36,1612345298024325127),(42,126457260597391),(43,972895731106242695),(58,68010047252095123510861969),(59,42208120932367486363338113208232247476),(60,9187437928141418635412),(61,262474421489161483201370275844),(66,72845898136035275568423069),(67,515044717463179285298995593348),(73,5192923329040788679467652812701856),(74,37782510954696407897251876),(75,123709890871453),(82,1531274456545288211),(83,124824616379946375282081811),(85,77379554490085665703985309),(86,68312389455026564260602003),(88,9335174021314206458072),(89,1126024165750661267),(93,1824004582758588422),(94,4685909879624235917343),(95,14647097636781151133702),(105,990910679572979859),(107,7859177758897701101629),(108,959366237707739270),(117,153936526999569),(123,14362787991),(124,38387453520385336395939878),(125,17614238560737193540185532362572079113),(127,10847946548528264953876),(132,2150158272584468679683760567369732),(133,2150128559605231334346751075393563),(134,314470925933374897526839713823),(136,1270082716897075218),(137,5172559208745083154613084496306308),(138,69288037731720674820661510648021286918),(140,626463553899457148871869874316),(142,3136239260595290284082),(146,262466260059102798556430442500),(147,34156213174242234870497328),(148,34714477652994525350847164437065061256518552969269),(151,61146779985817524549330004855967055916),(152,5132068672287477158941551637012628),(162,77379554490087315307241629),(163,7342659925882862485639),(167,1315106069726666756),(168,1787969188669833225),(169,436896997912944662),(170,6198678019249761853469),(171,2040039),(177,1032519373351505834279147438133),(179,307042076661112988414421516332),(180,7261637493191042687327402715832418),(181,6653432572926306143529197363601478),(183,5192923328738667936553635033972896),(186,105014636109975),(187,1035927981531660455),(188,1035923583082487942),(189,20605326109423714648438051064108302364),(191,846776247694729364),(193,936841641964216462),(194,1441214007528112175),(196,1806001728584532012),(198,1080969476235993256),(199,4685968438514355142687),(200,102266259734690),(207,1207024624592855044),(208,1013430327178879126),(209,77379554481080115515334801),(212,9445881507354026451127),(213,2854838431414886086930059986776759777337917576),(216,1612345296145489967),(220,16711491656),(221,20937876512142583823452369077993127944),(223,1612345298024652847),(224,62871743399174749788635270),(226,9408979020804116619421),(228,113262516625542),(230,131957436235919),(232,1441187618040832017),(239,1892520),(242,4686022487209253806111),(244,633902377437149884406499500192),(249,959366236768223379),(257,227799103071384261606796066828),(268,105565935550637),(270,869295341785554973),(271,311994441502579288907440308268),(272,6198678034645072445505),(273,9445746393866841956512),(276,16711491636),(277,139654687866944),(279,75264524615086170844102863),(280,4685909887870908629023),(283,1032507282617245916113484423228),(285,2286055073370972809083641257821367346646933522),(286,1581239),(290,1711436585125814331),(295,53171655395067583412431608611286155295),(300,1139514621721690274),(302,77380661434350472751751330),(303,986407079945412756),(307,13023838211936405069853),(308,5192928280498898716417396277936284),(309,172884213875438210139559112320511715639361),(318,38085074311363110877102110),(319,1153061709319626942),(321,1148541613930717359),(323,633902378470293655521213210786),(327,1121488674581389397),(334,1657456611449118793),(336,1540284404982276118),(337,63144820480370397701593158669165928508),(338,7379269648765816537155),(339,7932987261437885997188),(341,67103352950414751847989380),(342,15436906723),(351,37783101282034714921213988),(352,16711942240),(353,1769950940997263366),(355,68010047270111171421732997),(359,1031444175731146949),(361,8449599695888791535749),(362,1135030266232430748),(363,1026937276964839556),(368,6198678034644401135676),(369,3992279858616742088600209392421291999455887364),(372,812187196989031197201966637124),(373,4685981958111276752969),(374,1842008535035191302),(382,1035941177416278150),(383,1035945575865442438),(386,108210962383546307593183300),(388,279806487811053695101948977158),(389,756683909819277361),(391,8486475169637499846793),(395,12839492374438441811996),(397,15053020595190753755202),(399,1126024165750923415),(401,3991987215781190081523141789265487285484634156),(403,1121514519011033236),(404,8043748803320638677191),(407,7933059331129169125523),(409,1711436586065436741),(412,1148557008301678808),(415,1013428127752904905),(416,4868332964281059952614886513688712),(417,1153060606586691772),(420,1148557009912176828),(422,9445872508401713111253),(423,569519521387309359252769267859),(425,77077323008161509486805126),(428,2150158271677700482952799449350159),(429,1135044009523478625),(431,38386863053418398359134228),(432,34894767858756870265132534910787480476180216758316),(433,7933005284632488460420),(434,9408960997607634895005),(435,76171514123198172359172303),(436,69823436044574058253271172),(438,126035128889805807785836597),(439,51682885574663),(442,1076479072627450006),(458,122113314206249757130080309),(462,633902378027459205563952726176),(465,77078171670978891817230471),(466,981899631222128785),(469,72845344589573134576918664),(473,8855513638850856059080),(474,76472860093849494552281234),(478,50779570320183250691465236),(484,1013430327178879111),(486,38388006967746290789105712),(488,11806997140911187042364),(489,4169459615997507649616),(496,9408807868623234842792),(502,8302007728900404797575),(504,9335174029560744943764),(505,9187302799803981406281),(510,67708074096648892068585638),(521,1121515615501860936),(527,16644890825),(534,31133049917344037193621526),(535,1720444885033402462),(537,436899746758705172),(538,631418941461512557183219908808),(539,360328107061854225),(559,1892581),(562,5091501374177670058379885642629320),(575,139103053717710),(579,14093884489946423107615),(584,1121517267924459716),(607,5192923331761425220963174599852246),(608,139653010940118),(610,136352931848208),(611,33854018585804027250196524),(621,9335137992517186986129),(628,1585320400316342301),(631,1071983716048068679),(633,1013428127551529110),(635,9408979025202633089181),(636,8043748802220925706402),(640,37783101291044111051563044),(641,7707882691215480942744929978785852),(644,10331077493571463594004),(645,999917878962077875),(647,4612172457769041264669),(649,9335047913376740253780),(650,53171412006147201214881758404531077129),(651,97020909219054707592888373),(654,1445725307763671102),(655,1531277205459083284),(672,1585336894333091871),(673,1080995317645164718),(674,972894630655205523),(675,1148555905367113890),(679,111234309995293603084910637),(682,13134644785966536564809),(684,2271899778577775274351287710793772),(685,107),(686,13503584176538181550126),(689,360328107061854216),(690,14020097521898996146268),(693,1080994217999302828),(694,13503521126143398363185),(698,37783101282028116576313397),(704,77380587593325485431103688),(705,314470321470415540720478142508),(706,4422080338314117699579800034803847),(707,77380587498748243787415740),(709,1148550411634614491),(713,1823994134176776196),(714,1585359434321461335),(722,21104030014092485154350853618531893313),(723,2515281262251981731506388558430236),(725,58488567395543243858346433611403673604),(726,13134568225872584286281),(727,9335174015816043831444),(735,1878068121400131634),(736,139102583947432),(743,77078245493987831092666502),(745,2039915),(753,2576145826152975325735737513730070),(754,4686035995257544867871),(759,1711436585126027349),(770,130568674500334762670415920),(771,2039872),(773,210560839303228),(779,262470492295739760873408970758),(786,1031445275377049801),(789,9408965514402811355326),(794,16711680064),(796,633901771608636008054615343112),(799,626472622134718654160500687036),(801,1751936540138848260),(802,2031809),(803,1769950938648330244),(804,1787965337157812228),(805,4612100396326377136148),(806,14352044306644888551455),(807,1769972931565568044),(808,3318039),(809,1842008532686258180),(810,15238334719805694337097),(811,15385147558008749203476),(812,1376320),(813,139104865665236),(814,1445717610041311280),(815,3579091739247999762454),(816,21763099804354644795244548),(817,3318025),(818,9445881521099868192961),(820,3318029),(822,3318031),(823,13245334264205454065726),(824,628917065935567759768281382932),(825,3252503),(826,572010485097603134),(827,3514653),(830,3449113),(832,3514649),(833,3547417),(834,214020291254243630300654520572190951052600703864324100),(835,3318043),(836,3350811),(837,3416349),(838,227806659927749087301724176396),(839,262470492037476332793191841836),(840,3547421),(841,3383583),(842,3547423),(844,3252517),(847,3252519),(848,33853833920188962826453008),(849,4868293345967529398097962876371080),(850,14499618272979467206722),(851,2515281263158786803703400460992540),(852,1783483730447679532),(853,14942340130748496445506),(854,1819512527466643500),(855,1842030525603495980),(856,1013431976379195590),(860,14020390286112150470763),(862,3547445),(863,3350845),(865,92368775725188),(871,3547457),(872,262463238002884740210099412996),(873,4612172460519632535612),(874,3252549),(875,3252551),(877,3318087),(878,3318109),(881,1481746407194722384),(882,3481929),(883,3514697),(885,65894427121817113412665477),(886,9371959419221404950654),(887,14610298737421724516418),(888,9408852910117939150934),(889,1134992872366907445),(890,51177427936563469212387987540404125700),(891,136354073264332),(892,1787965338030366724),(895,15384967400829044949012),(896,16711483444),(898,563000536660975669),(900,1477242805083996177),(902,3449175),(903,1139547061073059940),(904,3514711),(908,4612068860133399461917),(910,1153061709319733421),(915,3514721),(916,3468379745758248083487),(919,3416421),(920,3449189),(921,3481957),(924,3383655),(926,3449191),(927,3481959),(930,307042983687519092713074475052),(931,1013430327178862788),(932,92369446412309),(933,60450460408816211336028227),(934,633901773527655908451873431700),(936,77380661380303427321823394),(939,279807093676109733194074071113),(940,3481969),(941,77380587588822435559547028),(944,1130507972356915350),(945,77380661434346623454363830),(946,119687825583426245512011807),(947,9335065929974743187604),(948,77380144799411771899838671),(949,9408924968811891458255),(951,228702781161532),(952,42540427933789595742189732397735125202),(957,9445746392766927315089),(958,1139532216055480488),(971,7084252354570109820981),(972,116558701961237),(974,30528513261094473681895444),(988,38387564200851427920691238),(990,77380587588825184137191572),(991,12544240884268099248157),(992,1148557009912037485),(993,1265562078530797588),(994,414377899525832712),(995,15384967400829514850324),(996,1585329197751640141),(997,1315106069726666765),(998,15237582624166085640230),(999,71939609662750368669941926),(1003,84632482011280210482266132),(1011,119860593524904),(1016,108313439338637),(1017,38387896287281850679541833),(1018,1080962874132307989),(1019,1474612),(1022,1720444883154198590),(1030,18777495598732707710884520403124232238),(1038,8486484173537817460935),(1039,136904230830144),(1042,102770058275970783923052564),(1049,123314603042287727034376258),(1051,13577312605488041173069),(1056,136349240836228),(1058,1585320401323122719),(1070,102762421292389724458352660),(1077,29059375124),(1078,12215050373),(1080,77379554463065167384281233),(1095,7464233777429254097189286195888156),(1097,1121517267924459668),(1103,12618036868861838114889),(1105,626473226892776360596723966005),(1106,1720444885033271358),(1107,77379554490089514330611913),(1108,792374722761754633654877200413),(1109,34156213174253781957345348),(1110,423386198426435604),(1111,423386198426435592),(1112,436896997308620808),(1113,1540284404713701407),(1114,1387155418501308469),(1115,9408812373322977894598),(1116,3383639),(1117,77380661434356521609183406),(1118,3416445),(1119,4612194978516762697788),(1120,4612172460519632625751),(1121,14093884496544566927422),(1122,1022615853111144877463259627542),(1123,1153061708313116883),(1124,1878069769794920477),(1125,51682885140499),(1126,633902378470208083279465431197),(1127,9445872500154771898583),(1128,1010265462141191375150966825026),(1129,9445881510652964102334),(1130,1139534415615705294),(1131,3383679),(1132,38388006967746293205286972),(1133,38388006873161902521286687),(1134,3023129),(1135,3121521),(1136,309519165776233375327597371445),(1137,1387177408264028189),(1138,1477231810236194886),(1139,1148557009912430812),(1140,1612349146651205702),(1141,3468379734762661863453),(1142,77380587593326032367927453),(1143,27807507699143586152136724),(1144,32705024239316114157085090618009986590564390862914),(1145,1148557009912299708),(1146,3579082729298824781846),(1147,4685968444013859799123),(1148,77078356138405333248000157),(1149,3121461),(1150,235851754487888),(1151,954873083440439365),(1152,33249260510085932839911446),(1153,9445881521099398504638),(1154,3416405),(1155,3579091739247865643028),(1156,1040455223679312073),(1157,4685968444013859799102),(1158,2892097),(1159,2398355985748044693524),(1160,1724931989905834064),(1161,262473514794756239832910438404),(1162,2064508),(1163,633902378470253114877692625053),(1164,14093884491596093440062),(1165,1139534415213011077),(1166,8117540287063797637321),(1167,1720444885033402430),(1168,1153061709319864508),(1169,38388006967746290789089311),(1170,1148557008301686972),(1171,4686035992508765700127),(1172,4686022494354267422768),(1173,1013427027905683604),(1175,1585336894333083733),(1176,631424986791600399434116333730),(1177,9335025395928627650708),(1178,3416373),(1179,9445872508949925167261),(1180,9408979025201693687970),(1181,2793781),(1182,77077913344508114606137545),(1183,7969952819276588228755),(1184,1148522920622260386),(1185,4685968442362645954608),(1186,3579082728199984545812),(1187,3514709),(1188,436899746288926737),(1189,9445746397715736666272),(1190,1585320401255964703),(1191,4686035992510108016669),(1192,9335137992517187469517),(1193,1531270607113969684),(1194,1148557008301629628),(1195,85838345315539249942134796),(1197,55010810828472432416268348),(1198,11400650854581838192669),(1199,37783433282875301464145940),(1200,16711745608),(1201,7969952819276588228756),(1202,4686035995257544884284),(1203,13023838211936069525533),(1204,9187564039927510933664),(1205,1010265461698437987236542169117),(1206,1441221704109391903),(1207,3449161),(1208,74961592143371466979074180),(1209,3579091732649990471688),(1210,1153061709319880926),(1211,153937332396051),(1212,1080994217999442092),(1213,4612235510914550038588),(1214,4612235510914415722556),(1215,11990861078954968186946),(1216,68010121084113462272213138),(1217,188022595969055),(1218,1139514621251829917),(1219,5050884559070533019411012589469828),(1220,3121495),(1221,436899747497435206),(1222,15385147566807593812028),(1223,1711437685778513980),(1224,3468379732013882720276),(1225,3579091739246523301948),(1226,16711598144),(1227,1080989267109322861),(1228,1585329197751697481),(1229,414377900465373204),(1230,4612235516959917588540),(1231,4612235516959917514800),(1232,16711688360),(1233,14020088513050473668653),(1234,75264118773201901591314632),(1235,1135012670489198653),(1236,114860497212360430753120276),(1237,37783433377473434432815164),(1238,1026930678417760325),(1239,348488692824007459322452077578986749919367),(1240,3468379732013882777622),(1241,38386973855492675073204244),(1242,7084360464604760604757),(1243,12101573072442572193860),(1244,4686035991410395021341),(1245,77379554481080116186423441),(1246,3023201),(1247,1589814653826416708),(1248,3800466178930859647044),(1249,12544168821173281521669),(1250,810733704968315012),(1251,18791604244),(1252,454903698096013317),(1253,32644723813294625893433412),(1254,102770058244436240212721684),(1255,92367500353631),(1256,1387155418031472676),(1257,2695449),(1258,30528513252090024346959892),(1259,4169459609949992255536),(1260,92368641007625),(1261,98966516703367),(1262,436899746758688776),(1263,153942902890516),(1264,1148554259388358860),(1265,46733740654612),(1266,12544222866021097775177),(1267,136352864796681),(1268,2629913),(1269,292766964349321236),(1270,292768063860949012),(1271,18791702550),(1272,1153061709319880894),(1273,819740900598718549),(1274,4624924244112600568747583270477956),(1275,12214525975),(1276,2040001),(1277,1139529467276009619),(1278,100064081485887),(1279,794795288137866580532895547412),(1280,1585388572453380169),(1281,153935184723973),(1282,436899747228958751),(1283,270245118055989268),(1284,3579091736498750930966),(1285,626473528386311963368935227592),(1286,11275001879),(1287,153937332576278),(1288,16913473660),(1289,11806479219254303629329),(1290,16711606324),(1291,15790975927630359339028),(1292,34155954870293305093595158),(1293,9408852906269715611783),(1294,14020088513050473570349),(1295,309519165997544756919495245870),(1296,11806425173860825964604),(1297,990910679572709445),(1298,1441220604597764125),(1299,65289853495511063534657671),(1300,9335183028513058496708),(1301,15385071001762416197637),(1302,562997787881807901),(1303,1612349146651058246),(1304,54504919637412299927791182603600052273),(1305,1477242805084012561),(1306,115465624213973144219402310),(1308,1607853794636169276),(1309,68010268698602297154052241),(1310,1013430327178879174),(1311,7933059328927930916935),(1312,68010010372119423368839315),(1313,1117010917370028164),(1314,348491517981192893463843736415967293112476),(1315,2150173130585465956269840052797468),(1316,279807395833728110513388732462),(1317,34156213174254881670037540),(1318,9445881515601102069975),(1319,77380144799408473029337248),(1320,77379554476576516559077533),(1321,130568600713360667660787765),(1322,1117016417478811854),(1323,14020088513048594620445),(1324,38387564200843729930035217),(1325,1612349146651205670),(1326,38387564173825980926386238),(1327,13135342843908778795013),(1328,2576175538829833561149505236582446),(1329,14093884498192089227295),(1330,1711436584253612092),(1331,8302016732800721682577),(1332,65289669037080275546341511),(1333,9408812373322977894601),(1334,9335025395928628043977),(1335,13208440776058035019846),(1336,1148557008100139191),(1337,911201249575474210252209897552),(1338,1148557008301646014),(1339,136347965464671),(1340,594249606384249343041943805972),(1341,9408979012007419895970),(1342,1711436584052031547),(1343,115457101755155196991250463),(1344,7140250064340820585500927364603924),(1345,544758604907121483520294854664),(1346,307042983687519092713074475057),(1347,1040453574143418569),(1348,999917329072070806),(1349,1148557009375387855),(1350,1148557009375445182),(1351,14020966716625669070893),(1352,77077913344508114605678737),(1353,13209309965288424874031),(1354,13209454080476299665487),(1355,1603340847884836932),(1356,3910970977696532979718),(1357,235859270705246),(1358,10551960975468025602070),(1359,9445872513899338244253),(1360,990910129817288852),(1361,175934544551998),(1362,238050106138632),(1363,238057085739068),(1364,1441220604597854239),(1365,9408979025201760682172),(1366,139103053660317),(1367,1720444884026376251),(1368,1148557009375428796),(1369,38388006967746290788991007),(1370,7969961829224622252167),(1371,999917329072046230),(1372,292768064666255380),(1373,292766964349304840),(1374,1139547059999326365),(1375,76473265944715673285705885),(1376,360328106927636488),(1377,6198754580443964145686),(1379,1445725307562344510),(1380,68916741670855888258367620),(1381,118209782145156),(1382,38386973864497126689980463),(1383,564566552341255224669725327508),(1384,122408425186410819356295234),(1385,119688342092277903713206338),(1386,3579091739246523285552),(1387,1148557009912430780),(1388,231448674205704),(1389,1585335794821480477),(1390,999917328870326343),(1391,436900846270316552),(1392,1661881595122647120),(1393,1711436585126076507),(1394,563012082002829357),(1395,1860056472474861619),(1396,1080995317645164735),(1397,77380661434356521609445582),(1398,190834482677382524894275061123811993834238298050273436),(1399,1148557009375371469),(1400,4685968444011913281567),(1401,16710942750),(1402,1603389776487833701),(1403,1585320400517718047),(1404,1148538315999994054),(1405,1013431426489106600),(1406,14020088513050138124341),(1407,1076486768202145926),(1408,9408960997608574746814),(1409,1544803399852982332),(1410,1585320401457192977),(1411,841883855432555732500256227348),(1412,38388006967749042118557776),(1413,1035950524204638342),(1414,14093884491596093415511),(1415,14093884489946221633567),(1416,1585335794821341257),(1417,940942028867029691635065167925),(1418,38386973864496576531513391),(1419,9408979012007554154658),(1420,12618036868861838041110),(1421,479136350120297425260986009463997570859052),(1422,9150544413602230616196),(1423,3579091739247999860758),(1424,4612122919274464043068),(1425,13577312604388260847633),(1426,3579082729299630088214),(1427,34155954870289455863029782),(1428,569517707998579934010404946054),(1429,8486475169636828758163),(1430,13208377720165357969481),(1431,115457101755155197662339103),(1432,37782510954696409709248534),(1433,972895731307823254),(1434,1657421977235603564),(1435,14093884491595489370191),(1436,8265136760400524206236),(1437,990910679573217349),(1438,9408960992110882447510),(1439,9445746394416463192209),(1440,9335137998564702724284),(1441,7969961830873688367239),(1442,12544240884268099248148),(1443,1603340847884836900),(1444,563003285842878486),(1445,2398355985198288879636),(1446,2515281262251981731508037960089628),(1447,990910679573217413),(1448,414377899525849108),(1449,119996218102232283177205781),(1450,77380144799411771899830473),(1451,8117540287063193264261),(1452,9408979012007553679517),(1453,1873544179129688081),(1454,1441187619047645213),(1455,14647975842557651501074),(1456,11363577191111095369757),(1457,8449581680390569533588),(1458,76473782525628771802038429),(1459,262473513872351464558487134212),(1460,4685981958111478079561),(1461,1013427028241260745),(1462,972895731106570390),(1463,1121518367436087446),(1464,1544801748974714930),(1465,1148557009912316094),(1466,9335174021313602404500),(1468,633902377437140877203553362065),(1469,9445872495206566863053),(1470,9445881502405955821775),(1471,238048629997616),(1472,999917878962176135),(1473,1477242806694649923),(1474,186922681524277),(1475,9445881515601102094555),(1476,1540287703718486023),(1477,9335137999112780685444),(1478,77380661420845722727334094),(1479,4665444488107986224187216522969223),(1480,1139528917520589001),(1481,1130525566757953671),(1482,188022797295635),(1483,77380661308244735987212496),(1485,123314344747336099095494722),(1486,13577312605486161862673),(1487,77380661366789332052598982),(1488,4685968444013859700798),(1489,563003285440045109),(1490,62871706577752443885592712),(1491,1585320401323089951),(1492,569519521424225367597751271558),(1493,1148538315999994006),(1494,12986944727638283509791),(1495,153948271599636),(1496,68010268698602296885616785),(1497,1148557009039925468),(1498,1860047126156468231),(1499,34156213124698790678741040),(1501,1441220604597878837),(1502,65289853509024612403519621),(1503,959359090143961222),(1504,284383377088762633030765248297158144730067910848266284),(1505,77380661434355418943291554),(1506,9445881522747390787746),(1507,4686035992508765798431),(1508,13134536697925339783204),(1509,1031442526463664276),(1510,34156213151735781605679149),(1511,1441221704109490207),(1512,122113314269304002955452469),(1514,77078356133924276428005582),(1515,9445872508950931800237),(1516,1139534415213011092),(1517,13245334269153927553118),(1518,11363649242107861958661),(1519,1148557009174143198),(1520,77076990962261834710974614),(1521,1585320400853246025),(1522,1540287703248609299),(1523,1000293939306801620495058313269),(1524,37783101282034714921214012),(1525,12544240880419607224340),(1526,4685909879623765975069),(1527,1148557008368713906),(1528,77380144799411771899814089),(1529,4686035998006323879967),(1530,2211045119104011747347490360803356),(1532,1148557009912447198),(1533,1657386790648406055),(1534,1139534415213011140),(1535,38387896287281850679541840),(1536,999917878961578119),(1537,5132043909859618804046894355202205),(1538,1950128462002356255),(1539,14094852773213029195807),(1540,77380439947313099471822993),(1541,61146779985817524438604509915531132972),(1542,153937466613768),(1543,193520556818509),(1544,762659319474267695125717221380),(1545,12876304794493026664514),(1546,68010194893611054184792209),(1547,122113314269304002955452476),(1548,999917878961954963),(1549,77682855991268429306069103),(1550,13134644792563942072388),(1551,15089945617330784911409),(1552,864795044384989340),(1553,119687567288493311217205314),(1554,77078245444448234050519202),(1555,1148557009174143191),(1556,14093884498193834369086),(1557,519972560685230346670207241320874834755615),(1558,1531274456545263635),(1559,16711991398),(1560,12101528030949210136644),(1561,15938558898967048405054),(1562,423386199433322527),(1563,15089914069593136472110),(1564,67132261031769992436841700808414363654),(1565,1035941177416278183),(1566,15237474523479968129046),(1567,1035942826683719814),(1568,108211478923908318638039113),(1569,77379554481079565491175584),(1570,1878047778421571637),(1571,92367500091455),(1572,77078356138422377826132136),(1573,9445746396066402181280),(1574,15385039467770274086965),(1575,107607384908447333017559113),(1576,2271810634803806764752605657825289),(1577,1720444884026400827),(1578,6896247072203837819573774380482564),(1579,2576128492272046993798201755557932),(1580,4169292961915540217864),(1581,1842020080779714564),(1582,1711436585125765173),(1583,18777495616067495222851165422361100332),(1584,14093884498193834369118),(1585,11806425149670295044141),(1586,1441214007528095761),(1587,1657386792661942317),(1588,5192918373956085552022920585994445),(1589,15089733919010300411908),(1590,8458398680801545589490658151268405),(1591,14905541226988472623148),(1592,69219120722233432773116110),(1593,1612356293946564646),(1594,51177428023221085793878941840464576518),(1595,13577312588992682000429),(1596,1884262),(1597,75264524615085071064031439),(1598,8194407948685255838305009107566612),(1599,12839492374438441771036),(1600,567044548113810799563835556008),(1601,1013428127954231497),(1602,9408960997608574828742),(1603,11363649248705133256724),(1604,14093884491595489198127),(1605,837766848812695697),(1606,14610298723676822274079),(1607,9445881521098123124919),(1608,9445881520549575532763),(1609,14020088505352482988085),(1610,9187469457737461080260),(1611,14905446628856040955950),(1612,1581224),(1613,15385147558008749203492),(1614,1603338098971279396),(1615,1153061707239112815),(1616,153937466613780),(1617,60452489658759507140657239),(1618,17614096554156082120668585983861948447),(1619,1376358),(1620,1932095923027591238),(1621,38386863053417298377564180),(1622,11806425149670295044143),(1623,119695462535472761065013279),(1624,419246653542222150748269365000684769017862),(1625,111225344864158031410495525),(1626,871594416375427377095636434975),(1627,14093884496544566591535),(1628,13577375657532561301551),(1630,77682892880257378365997248),(1631,1585320401457242185),(1632,136345952182359),(1633,136347965202495),(1634,136347965448279),(1635,11807060257823269552159),(1636,11807303351597028188180),(1637,428359293447726618612752400430),(1638,12282306612),(1639,382498484205742678106738519026304310378562),(1640,1117016417478754461),(1641,1117016417277452433),(1642,1013429776953229513),(1643,77078356174462170833584300),(1644,841883855432555732500256227381),(1645,1824032070549258244),(1646,4169428084752130891798),(1647,76473745600618178522292430),(1648,77380661434343326463181007),(1649,16643710999),(1650,1148554259522642124),(1651,8117540287063193264262),(1652,17047691390),(1653,9150598490336890831049),(1654,3813571725788089097428966604677465285943738412),(1655,995412629462950021),(1656,314468808911066865745063632902),(1657,77380144799408472895103136),(1658,37782916742518788984291357),(1659,1130522268021588116),(1660,1585403414786572375),(1661,1585329197751697425),(1662,1121488674581127229),(1663,4564077015301608681995395604316305),(1664,1139547060267884750),(1665,1441214007528095789),(1666,9408979012004332454045),(1667,115457101755155197461012511),(1668,1585336894332993567),(1669,108207052182773762571952211),(1670,3911029531088892821543),(1671,631425893485978638799280464040),(1672,1540282755446259743),(1673,9187478468785342161058),(1674,1121512866723111009),(1675,1585320400450560031),(1676,9408979020803647176866),(1677,262470492037476336642019180553),(1678,37783101322569309785456700),(1679,68010268680586249578455185),(1680,8302007728900404772999),(1681,1153061707239350462),(1682,148380726276937133354443399985792811409452),(1683,62870636581019528467644549),(1684,117108525670534),(1685,77380144799410672321093833),(1686,11363685274753373151252),(1687,1010191112170186327141122588703),(1688,9335047910078071242909),(1689,1387155418836852789),(1690,1139547610023682263),(1691,940927521757171778295085572116),(1692,4686036004053637832735),(1693,4612172452821238980628),(1694,309519165702428384634585227317),(1695,14362787863),(1696,53171695977222787670108087562583679029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2599041,get4 s2599041 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2599041 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280a0acc43d1315 0x1bbc62d828b82a2 0x125c65f42a98636 0x1bbc1548b5e860f) (w 0x1ddc3418727060e 0x1f545f281290ef2 0xb7c0ac832b0fca 0x55c3f180790fb2)) (q (w 0x40407d81048253 0xaa4071823a8553 0x22e4341871f060e 0xb7c0ac81290e26) (w 0x1f943ea80790fb2 0x1f4c0ab87e30656 0x6c32440799342 0x255c07480e31846))) (q (q (w 0x19dc080810715b6 0x195c50b867b0e42 0x33b2094c4510182 0xa642de81ed0366) (w 0x81c664843d1776 0x24d432b88b90d9a 0x93433d86790d02 0x1e405b89df0477)) (q (w 0x1f943ea81290f26 0x93419581570fc6 0x1c043ee89a10fa6 0x1fb200cc0190fda) (w 0x641ad4079851e 0x241439085948033 0x4a63ee84490a3e 0x1472147c24d0c95)))) (q (q (q (w 0x1e7c5e782770942 0xaa64d080d70fa6 0x75413981371635 0x2eec55482990242) (w 0x1b1c39086770fd2 0x269432b8a170a5a 0xb5421c84230976 0x3545a787930916)) (q (w 0x3cc06c86c30fee 0x55c3f287d50152 0xf0c3e980b70992 0x1e7c3e889a101ae) (w 0x1f6c00c82a90fde 0x1fbc5f087ed00f2 0x1e43ed83c30552 0x285203cc0190fda))) (q (q (w 0x39c24d87d11322 0x4a43ed80d70fba 0x4a63cf89a1016e 0x19ec11d844d0cad) (w 0x1e42068d14826f 0x1b4a03cc7ed0252 0x1b0a094c38b0aa2 0xbdc2f38bab0166)) (q (w 0xb2c1f082ad0fce 0x2ce1e18bcb14d6 0xaa619284bb0869 0x266416ac38d137d) (w 0x148c183c7d90fd2 0x10d620687bb130e 0x189c0d585e90c29 0xd9c3dd83071586))))) (q (q (q (q (w 0xdcc1b880df0992 0x22dc16c8435005e 0x1f9c59e84bd0786 0xabc44984390552) (w 0x103419380b30fb2 0x55c00c807906b6 0x1f4c11087ec8033 0xd6c44984391342)) (q (w 0x6600c87ef00f2 0x2ce4c880fb115d 0x25ea07dc23b020d 0x32320d5c5d9087a) (w 0x264c56a8095032a 0x2c9407680bf049a 0x256224828f0772 0x1fa41578b130fc1))) (q (q (w 0xd429683e90a06 0x1f6439788bd0832 0x1ec1fa80b30e16 0x1f943ea8439089a) (w 0x6ac0fc81570fc6 0x9344c880c50172 0x281201ac9a10fa6 0x93407380351642)) (q (w 0x1f9424d80950fb6 0x1c044d087d30faa 0x91434740358f3e 0xa64549877503aa) (w 0x2a5c363873b0e66 0x279204ac54b046e 0xd43ee40b3920a 0xd63f680790032)))) (q (q (q (w 0x1e63f18ab30f3d 0x26a205fc0c11991 0x1faa076c7070ef2 0x4cc13e41958a56) (w 0xa5408081d3046a 0x1a0c3678ae5144a 0x88612886910242 0x36a108c2110fed)) (q (w 0x7e406e40db83f2 0x83e10787f681bb 0x8b20f8c1f10fed 0x98c3fb422d83f2) (w 0x98613087f68477 0x1fda131c1f91369 0x3643fb425984b2 0x7160e287f681b3))) (q (q (w 0x30820f9c1f30fed 0x7e43fa427d83f2 0x9a60fc8268860f 0x1fda016c1f90059) (w 0x7e44e2417f82fe 0xd6e0fc83b4864f 0x1fda069c0d30fed 0x7e44fa43678a8a)) (q (w 0x1de0fc8076876b 0x289a1fac1f90d71 0x7e44ed443583f2 0xaf44a98bdc83f3) (w 0x8400f89cc857b 0x21840ab88588903 0x13463678d408917 0x140e30e8cbd0c35)))))) (q (q (q (q (q (w 0x13ca28ec29b15d9 0x147e53a8bd5042a 0xc040dc81570b82 0xfc40dc85c08a57) (w 0x11f428e45459422 0xc741cc822306e2 0x12dc5ea8c27178a 0xfc4295854514ea)) (q (w 0x18a420d85271422 0x1476004830102ae 0x309c2c68d0114f5 0x248413482588a8b) (w 0xc4c16b84ff04ba 0x12dc1a980051802 0x2f541b88399063a 0x24311840f1a0a))) (q (q (w 0x96653a8c270396 0x2641668c8b0a6d 0x524038807f0626 0x2b2c53882851282) (w 0xdc42798d0504b2 0x2f540e683990446 0x103c61381cb0a8a 0x2432d8a75096e)) (q (w 0x226431187bd0c46 0x149c0ca40718a3a 0xbc40c1853684b3 0xc4a043c087177a) (w 0x14841b9888715ea 0x1e3a043c87f010e 0x1cc43f580871426 0x17dc3bc87730d9e)))) (q (q (q (w 0x1054272843914aa 0x225443f854b1256 0x21e414879b04a2 0x295437b83c507c5) (w 0x97620a892b0307 0x252134c56f1849 0x1dd42fb8459088a 0x9442a58a970e66)) (q (w 0xdc446383e4812b 0xabc1f4831309c2 0x221c12e8351012a 0x223420a8087083e) (w 0x24ac6728895107e 0x20a43cd825910fe 0x244262408780e2 0x16dc47180d284bb))) (q (q (w 0x22f42fb85f10872 0x210450986c7126a 0x1e3c3f5807300da 0x21fc2a5841504ba) (w 0x1b6414879b04a2 0x1b404383990305 0x225412c892b082a 0x1484443406d80e2)) (q (w 0x1fac363872f152e 0xfa4157854b18ca 0x11dc5d8878f1052 0x1ce4958ce5082a) (w 0x15bc2c68a4b110d 0x14440bf8536810f 0x56c043837b00a6 0x2604008821105e6))))) (q (q (q (q (w 0x339c12f85cb0b8e 0x8fc12680d307c6 0x2ec43c781d700e6 0x24414806d08ee) (w 0x152c4958ce5082a 0x1c444a825910fe 0x1bdc0d488108023 0x17d2029c62f1256)) (q (w 0x2a5c3998775043a 0x323c46985d5110e 0x152c15788110502 0x14c45384390f36) (w 0x339420a814510fe 0x1992029c62f1256 0x18bc44a805319ee 0x444958ce5082a))) (q (q (w 0x5a008c25900e2 0xb2c18880b500ba 0x33dc1b88379022e 0x186c2e185c50bd2) (w 0xa0c14d81770c56 0x13ac18081b902ae 0x229c23b84150732 0x24ac648800b0972)) (q (w 0x7c42e640538c52 0x16445c7406d8bd2 0x7cc00b89af011a 0xc34188806d022e) (w 0x11dc0a482cb07ba 0x10541cc84eb114e 0x1ac00b406d8972 0x231c1b88bbd0626)))) (q (q (q (w 0x1b41f2836700e7 0x3dc029822d0292 0x320c18081b902ae 0x11dc20a839909d6) (w 0x324400584b9114e 0x55c15686291256 0xe640a484ea80a7 0x2c25c88a708ee)) (q (w 0x1054112892b1922 0x2543c9406d8c52 0x1f543f187e10fa6 0x21e15787e90fca) (w 0x21c1f283c700e5 0x11dc029822500da 0xd4425c8399114e 0x18a40dc8c910016))) (q (q (w 0x24ac12c801102ae 0x14e0388301082a 0x19ec2f589a70cad 0x86c02f80df01fa) (w 0x150c0e181c70132 0x1b63cc81cd15d2 0x269c3f089ab0fa5 0x1b430d826d0fd2)) (q (w 0x171450a83010372 0x10e40ab8a450baa 0x12341d0834b063a 0x106c31485eb1922) (w 0x1ce1cc8cd480db 0x138c275806d0291 0x18a420d8c9100e6 0x1f7439487da80db))))))) (q (q (q (q (q (q (w 0x12dc2f589a70f3e 0x6e450a806d091e 0x6e43e8406d8602 0x14c0368301010f) (w 0x6e43e9409580e2 0x145c63240b58602 0x9343f487e10f16 0x50c05a87010fb6)) (q (w 0xc040dc809506ca 0x1fac038c07100a6 0x75c4ff8c64812b 0x23ec5e040b5849a) (w 0x14040af85b7040e 0x9341b687550e76 0x3f401f804081ef 0x31d435480490d3e))) (q (q (w 0x2bf43bc86bd116a 0x152c14c81d301ee 0x14040af84f10192 0xdb439d867b0d8e) (w 0x33ac276403f849a 0x88c2078cd114a2 0x10241e18c708083 0x45e24c87cc81ef)) (q (w 0x1d9c0548b810555 0x3c25b83c31236 0x5d430e41458812 0x10142c685210f9e) (w 0x56e17a83ff0b86 0x24f442080a90021 0xf0c25b800f1436 0x4a622681288023)))) (q (q (q (w 0x29aa0bacb571639 0x34da0bbc3c30816 0x21ba0bfc935117a 0x60e24784b711d6) (w 0x214c07e80a702a1 0x21bc0078a8701be 0x75464681831942 0xa54512867b1a76)) (q (w 0x14fc060817f0d8e 0x175c44d883f0d6a 0x1de42fb845110f6 0x218412588e30d7a) (w 0x240a053c5b719ea 0x9b405388950c5a 0x3040bf86c7052a 0x17dc228887b0baa))) (q (q (w 0x16dc47186bd0ef2 0x29e2eb889b0496 0x186425b8ca110dd 0x1d20c1c5d50c5a) (w 0x12dc6728b0b058a 0x4417f4075882a 0x62c3f880310626 0x18740e685430132)) (q (w 0xebc26281f900ea 0x2cb4429841500a6 0x7543c7868f06a2 0x60c44a87eb18ca) (w 0x19ec08d80a7110e 0x6cc0e7826d0e76 0x5fc3638295144a 0x16cc29f85d50182))))) (q (q (q (q (w 0x116421c85db0bb2 0x21ec2eb889b107e 0x1af43bc85f708a2 0x33d4430824b11c6) (w 0x20a2008c7b50b6e 0xc61e182c5192a 0x1d644d8cab0f69 0xcbc64a80b70de6)) (q (w 0x2e44162892b0062 0x3064520848f096e 0xf0c207801301a6 0xf0c48e4013847a) (w 0x103c5a74031881e 0xf0c55a80170786 0x100a009c013081e 0x348407a81a10652))) (q (q (w 0x4c1e1840f067e 0x68400a40138062 0xc420780a909e6 0xf0c20783e30026) (w 0x562eb8c2a8027 0x119c1e1833f0015 0x2ff2009c01308e6 0x4c5a0891b1716)) (q (w 0x11602289148063 0x2ff45b681a1059d 0x7a2053c3c30812 0x241441240a9896e) (w 0x89c40140d3926a 0x114432b41838fba 0xe6c534418b84aa 0x4ce09980fc8353)))) (q (q (q (w 0x33e202cc059028d 0x51e2fb87770e4e 0x6a20dcccc110dd 0x28bc1f7406b80d6) (w 0x15cc17288b90e72 0x742d541a9892e 0x1c445c486810e4e 0x7c6357896a83d3)) (q (w 0x24d408f80230419 0x184414340238d16 0xd43f5411f8bc2 0x9b45ae8a1483e7) (w 0x90c0f8421d96e6 0xa540cb81d30e4e 0x29fc13b818f0f0a 0x1f9410e87ef0ae2))) (q (q (w 0x1f4c0ab87e30faa 0x1f4424d87eb1342 0x12bc52341f18f3e 0x2a2c3be421d894e) (w 0x285407a42239892 0x1e4c5b6800717da 0x1f4c2d78acf1592 0x148c3cf83c31342)) (q (w 0x1fac20686310b02 0x3645f68792800f 0x1fac4d087d3177e 0x8f64888d06844b) (w 0x1c21c87e9071a 0x1f8c25082251126 0x1fac4d087d302ae 0x2caa003c7d90f3e)))))) (q (q (q (q (q (w 0x2efc06c86c3064e 0xf0c0ab8b751236 0x337a06cc7eb081a 0xaa429c824399c2) (w 0x1c3f782230c3e 0xf0c0ab80d90fbe 0xd32003c7eb081a 0xf8430f84f90a4e)) (q (w 0x1034536852d0f76 0x1f8206cc3c30fd6 0x1284112810d16c6 0x1f7c51f80d90fde) (w 0x1c29680130fd2 0x26843e981570fc6 0x1e7c3f5840d0786 0xb24035877c800f))) (q (q (w 0x2bc43f0830b0c4a 0x1fbc51f8571021a 0x4c06c87e90fbe 0x1f4c0ab87e30a5a) (w 0x2e04247879f1342 0xf0c3f5840d000e 0x3661c68ba080d7 0x15c403582770fb2)) (q (w 0x123c0ab87e30fd2 0xf0c20680071702 0x1e7c3f589a10fa6 0x34d41f68c80844b) (w 0x10341e182250fbe 0x1f42112c0070fd6 0x1f8408682d91686 0x55c3f187e9044a)))) (q (q (q (w 0x123c3cf89a10fa6 0x1fac20680071702 0x3cc3e842258786 0x2e0426484c316da) (w 0x160430183c3000e 0x1ac3f5840d0c62 0x4ac1ad425d844a 0x1f7c0188093041e)) (q (w 0x148c2c08ac904ba 0x10341e182250c62 0x1c002800d0fd6 0x337c29c409380d6) (w 0x1fbc11182a9097a 0x1c5c0806b0126 0x1fac20683c302ae 0x2c0410a87d0800f))) (q (q (w 0x1f7c00987ef001e 0x1ae3f580070032 0x1f4c049c5e50f3d 0x269c21c806b0fda) (w 0x1f7c3dd8d1308ee 0x1c3f589a10032 0x229406b860a841f 0x9dc2588c81159e)) (q (w 0x83c24784b50f3e 0x10341e189a10fa6 0x643ef80130fda 0x1e3f5806b000e) (w 0x28ca00cc9230f3d 0x1f8429387d905be 0x143c364854b12de 0x55c3f1830b1426))))) (q (q (q (q (w 0x1f743f589a10fa6 0x158a035c78b000e 0xe7c107c2df13b2 0x2dec03987e70fb2) (w 0x18cc05884e306fa 0x1fac20b81570fc6 0x1e7c00387dd01ce 0x1e2c4ec8c588163)) (q (w 0x89621687008447 0xb7c11181430f26 0x1f4c0ab87e30fb2 0x1f7407387eb1342) (w 0x1fba111c7e9000e 0x269c27189230c52 0x55c3f18bb1075e 0x9763f689a10fa6))) (q (q (w 0x2e1c12fc07309c5 0xc2c49387ef0c52 0x2c43f6822304ba 0x26843e981570fd2) (w 0x1fac20b80070fba 0xec410740b18f3e 0x2fc427187d906fa 0x1f8c07380b10c76)) (q (w 0x105c00387dd02ae 0x33fa058c79f0fd6 0xc2c06b89a70752 0x9dc20b818f052a) (w 0x1f7453187870d9e 0x26843e987ed000e 0x306c3f787e90fd6 0x139c31986290c76)))) (q (q (q (w 0x105c4d080b109ca 0x1fa2058c79f0fd6 0x13ac1cf839d00d6 0x18a420b8afb0872) (w 0x1f744d38bc70fde 0x1f4c23b8793000e 0x11d43f687eb1342 0x42a035c79f0162)) (q (w 0x48c0908a93066a 0x238436786910e72 0x17dc50a87790eda 0x2dc2a587d115ca) (w 0x88c29380530fc2 0x1f8c3ea87e50fd2 0x1f745e387ef02ae 0x1fac4d087d3000e))) (q (q (w 0x8943ec410b8fda 0x39c035810b0a5a 0x11dc1a88793134e 0x2c421c8afb08ea) (w 0x1f4c0ab87e30f3e 0x1c3ee87eb1342 0x7c44868ba680d7 0x10e400387dd0f3e)) (q (w 0x2f143be85890fd2 0xd45fc861f0f76 0x2c63f5806b0fbe 0x1f4c3e881551429) (w 0x2c43f787eb1342 0x178a058c06b0fbe 0x1f543f2879f01ce 0x26843e981570fc6)))))))) (q (q (q (q (q (q (q (w 0x1e4c24189390fde 0x1fac3dd80350162 0x1ac3ef80070fba 0x148c29680328163) (w 0x1f7405880338fd2 0x1ac3ef8035000e 0x90454c406b8fd6 0x1faa058c1d30f72)) (q (w 0x23ac3cf410b8a4e 0x1c3ee89a10fa6 0x1e4c035848f0fd6 0x7c630f84c082ab) (w 0x1cb45e88a5f0b25 0x33c2107c6c50cf2 0x235c08b860d18a6 0x13c42b88bcd041e))) (q (q (w 0x178430f84be822f 0xec46581170fde 0x2dc0aa848319ce 0x26843e987d50fca) (w 0x55c3f180070fba 0x10642cb806b091e 0x13243f5810b0fc2 0x1d6c2418154822f)) (q (w 0x1ac003811703e2 0x13243f584190b2e 0x45e3f587d1142a 0x63c65582e70161) (w 0x15c45e6810d04ee 0x4ac13e88ba8163 0x2c43f78955023e 0x2dc03984ed0f3e)))) (q (q (q (w 0x11d41f88a15069a 0x1f4408b87df0c66 0x1f9420c810b0fc2 0x1f4c0ab87e30f76) (w 0x1c3ee87eb1342 0x2c62cb806b091e 0x22b43ef80b707e1 0x123c3cf80e71432)) (q (w 0x1f8c16f859700d6 0x2c43ec87eb02ae 0x1fa2058c0070fba 0x2c401941178a46) (w 0xce3f580070fba 0x6ec3c981a313b1 0x165c29687d911d6 0x55c3f187d30faa))) (q (q (w 0x28543f087ed091e 0x268430187d1082e 0x12e425987e715f6 0xd43ef879f01ce) (w 0x1f7403587eb0066 0xb1c06d40b1800e 0xfdc3bd805f05b2 0x19ec385878b01fa)) (q (w 0xedc1e3817f016a 0x152c0388b6b016e 0x39c05887e90a72 0x12e4259879f0fce) (w 0x123c0ab80070fba 0x285412687e100d6 0xd43ef84170fa2 0x1fb43f589a10fa6))))) (q (q (q (q (w 0xb843f740718066 0x1f4450a824d00e2 0x1c3ee89a10fa6 0x1c63f580330fda) (w 0x1c4058c5230fd5 0x149c62087d8816b 0x15c43c0870d0e7a 0x1f8c05a87e918c2)) (q (w 0x123c00387dd02ae 0x1fac01987ed00d6 0x22b205ac7ef00e2 0xfa416f80b701ce) (w 0x1e7c57d82cf0fb2 0x2d425c84b30a4e 0x1f740ab87e300e2 0x105c035848f000e))) (q (q (w 0x1fac01980350fbe 0x307406b8a2280e3 0x1fa426b841711b2 0x306c217877f0e5e) (w 0x18a43f7863b1342 0x123c01a87df00e2 0x1f8c01987ed00d6 0x328a05ac7eb02ae)) (q (w 0x1fa405a87e10216 0x1c4314863b0fde 0x123c01980350fbe 0x1f8c00387dd00d6) (w 0x62003c7eb02ae 0x663e987eb19fa 0x50c3cf830b12d9 0x6664c80188067)))) (q (q (q (w 0x235c035cd070f3d 0x1f7c1c68bfa80e3 0x12c20884131532 0x177c639850702d2) (w 0x1f742b887e50b66 0x5e42e880568097 0x17fc30085c30ec2 0x74c2a48293047e)) (q (w 0x15e0d782751972 0x3244e889c31821 0x16e42dd86a90d32 0x13d43f28169016b) (w 0x1c3ed80450fba 0x1fcc3ef40d7942a 0x1f743f584110826 0x47c69980d6823f))) (q (q (w 0x141450a804b00ae 0x1b3c3ee87eb0ae2 0x1dfc48287870d7a 0x1e0c3ac87810e7a) (w 0x1fb464c87d300d6 0x6400387db008a 0x1a7c07f80f88033 0x285435480b50192)) (q (w 0x2f3c0e9813d0466 0x37c3cf827712da 0x1f6c3f585710fca 0x1a5434186cf000e) (w 0x1dfc48287870d7a 0x3434283404b80d6 0x2d450a405781f2 0x24143c386bd0fd6)))))) (q (q (q (q (q (w 0x1e0439e80570efe 0x1f942b884f500d6 0x285202bc0070fb6 0x1fac00387db1a66) (w 0x2d40c28056816b 0x1b3c025801904da 0x1f4c03587870d7a 0xa4a00cc4f51932)) (q (w 0x7542cf819d188e 0x1e1c36785710032 0x1f4c03587830eb2 0x1fa200cc7d11932) (w 0x6600c804b8162 0x12f425d85670fcd 0xd449c85c111ce 0x1fbc00387bb0fd6))) (q (q (w 0x1f9a058c01900af 0x138c5be8b8d18d2 0x12dc2918411149a 0x35e28287eb016b) (w 0x35c07cc6290fd5 0x2c43ef80190fde 0x2c606480ea8033 0x149c3ec83f30fa1)) (q (w 0x643ee87eb01af 0x322200cc0070fb6 0x6465340eb84ea 0x3fe1c0859c8033) (w 0x1f7a08fc4af0f3d 0xf2417e4155939e 0x5e62088169947a 0x18cc69a8a6709c5)))) (q (q (q (w 0x287c34787ed0656 0x1e2c0cc879f094e 0x1f945ce85a30b3a 0x1f7c208848f0faa) (w 0x17f20c2c9a10fa6 0x1fb42ea86331546 0x1f4c2b88c290c12 0x235c3af86cf1342)) (q (w 0x26843e98c470ea6 0x269c49187ec833b 0x138c0a186330f3e 0x6143c5837d09ca) (w 0x1f4c08f819d173a 0x1f7c3f589a10822 0x15c400c848f139e 0xa5208fc1df0fc6))) (q (q (w 0x138c0a18633134e 0x6164d087d309ca 0xea41cf81790fcd 0x1f4c5ce878b030a) (w 0x1d643f589a10822 0x2abc3c387830d9e 0x6163f185710602 0x5540c282790f3d)) (q (w 0xf340b34155891e 0x1f4c0ce81d31972 0x1f8c27a87d51342 0xe243f5818703be) (w 0x12bc25389cf0fbe 0x55408f879f04f6 0x168a0b3c01903be 0x1f4c0ce818583a6))))) (q (q (q (q (w 0x1f7c0b387eb1342 0x15c40aa811f139e 0x660ef87e30032 0xffc2718c691039) (w 0x64025411f8b86 0x6408587d88033 0x2d202bc0570033 0x643f781df0c52)) (q (w 0x663f580570fbe 0x1fac3ed80d70fb9 0x1e200cc0070032 0x2ec43f4878b03ae) (w 0x1f4c0ab841b12d2 0x2a43f340579342 0x55c3148a4d1296 0x23745ce40798822))) (q (q (w 0x37c3c585090153 0x20743f3840510e2 0x15c43ec89a10fa6 0x55c3f180790fde) (w 0x10444a584eb0fd2 0x55c1928178816b 0x1db439c8d0a81af 0x269c2eb8a571372)) (q (w 0x35c05a86330fda 0x104403c87ef0ae2 0x26843e987e30f26 0x55c3f480070fb6) (w 0x269c11080ec80f3 0x1f742e08045129e 0x1e4c3f287e900f2 0x1c3ed89a10fa6)))) (q (q (q (w 0x114516870080f3 0x148c03c40b58fba 0x10e400387db0e92 0x2d43ed40798032) (w 0x2592076c793000e 0x235413b87ed134e 0x12dc25a879f0fde 0x6421c843101da)) (q (w 0x1192076c9a10fa6 0x24c3f7415582ae 0x123418e8155171a 0x10e400385eb04a2) (w 0x55c4d087d30f26 0x1b1c5ae409381ae 0x1f4450a824b01a6 0x1f4c00387db0186))) (q (q (w 0x26843e982771342 0x5563c980c38f3e 0x8640c68c010b09 0x85414480f50292) (w 0x33841ba81cb0796 0x5543f78b01184e 0x24c3f6847911aa 0x13844d0843901ae)) (q (w 0x1f6c05a84dd09be 0x1e42918793000e 0xc8a03cc01901da 0x1e43f54093837e) (w 0xf2c078840680f3 0x1c1f987da816b 0x1f643f587dd0fa2 0x3d638087ea81db))))))) (q (q (q (q (q (q (w 0x1c3ed828d04c6 0x1e423e87ed0872 0x7ca03cc6590032 0x55603c87df0bd6) (w 0x15bc2ce89bd1331 0x1fac56b8bf90a92 0x1f9c3f484bd071a 0x11c424281c50476)) (q (w 0x1f7c3ec80190872 0x1143ee87ed00f2 0x59e00387db02aa 0x98402f814b0d45) (w 0xd2c19e8349020e 0x293439584890d06 0x1e2c0ab85971332 0x1c3ed87491292))) (q (q (w 0x32643ef861f0872 0x1e43ec8019022e 0x55402287dd0fda 0x1fac0b380070fb6) (w 0x52e1368a8c822f 0x123c1c682950fd2 0x34c26784d50d8e 0x1f6c066824b04ce)) (q (w 0x59e64c87d3000e 0x72c2ce89850f81 0x1fac5b98bf90ade 0xe3450087250eb2) (w 0x1f9c25e8a8b0fd2 0x59c3c98471090a 0x6421c87bb022e 0x1fb43ec80790fbe)))) (q (q (q (w 0x1f6c0aa80450fba 0x2cbc3cf4117800e 0x55c4d087e30fa6 0x55638f88d70fd6) (w 0xe340aa89cf0999 0x1f6403c87df0872 0x12c00c81170fde 0xd5412682a28033)) (q (w 0x6608580188097 0x2e7a03cc52d0fd5 0x252085c4f90b12 0x56c29b8365025a) (w 0x326403c8019012e 0x138a04ac4b7081e 0x12dc207809501f2 0x242407c8b86812b))) (q (q (w 0x1e425b809500e6 0x2fe41b58ae8812b 0x1fac0ab803516e6 0x25e04a87df00f2) (w 0x1fac11f83490069 0x1cac3c586cf18ca 0x12ec26987e7074a 0xdf404b848f097a)) (q (w 0x32643e980790fd2 0x349a04bc0950fbe 0x84c361878b061e 0x173455a839303ee) (w 0x71c0e183fd07a6 0x72c2a4856f039a 0x2614473822d1786 0x2aac556823b04ca))))) (q (q (q (q (w 0x1fa43dd848f097a 0x187c04b8c9900f2 0x178400c8157055a 0xd418083eb0826) (w 0x84204bc0950fbe 0x8b44cd81a7016e 0x8541db8ad719ae 0x22dc4c2850b01be)) (q (w 0x72c1b883750872 0x2dcc5fc893915d6 0xd4209861f012e 0xfac00c87bb02ae) (w 0x1f7c64c80790602 0x1fac00387db012a 0x153c6298256812b 0x1d4c3c186bf182e))) (q (q (w 0x3244198ad10d9e 0x133c3a187390e7e 0x1f244788a8109aa 0x13c46678571125e) (w 0x1a3a04bc72f120a 0x124c24e88370a9e 0x1ac3ac8a9318a6 0x1c94367873911ae)) (q (w 0x1f543f2872b0e3e 0x15c400c87e109e2 0x132c0c2868e80d7 0x317c26940f9893a) (w 0x153c62980f901d6 0x1ce439f87530f06 0x24bc3e488f1012e 0x1f543f2872f00d6)))) (q (q (q (w 0x1f8427880070fb6 0x23c2035c5710032 0x15c403587210e76 0xd43f185eb09e2) (w 0x1f543f287eb02ae 0xfac08d80190fc2 0x1fbc03c87e90602 0x196400387db012a)) (q (w 0x123c1358ca680d7 0x1fa41f580190fc2 0x1f8c0ce812e812f 0xc2c3f587d502ae) (w 0x91422980971762 0x1f6c2b289a30bde 0x1f7c2078301000e 0x152c64c87d300d6))) (q (q (w 0x1e43f480190fc2 0x25e04a87ef0bae 0x1f8c630848f00ad 0x235c01987eb02ae) (w 0x25c3bc876d0d9e 0x1ac3ef80790fd2 0x1fbc3f68c990fa6 0x16946534057812a)) (q (w 0x1f943f680570872 0xc041f580190fc2 0x2543f780790fd2 0x1c202bcc990fa6) (w 0xcc27186c5091e 0x34d43f18c4300e6 0x1fbc3f481570c66 0x32643e9840f012a)))))) (q (q (q (q (q (w 0x1f7c02b847d00f2 0x5ea019c7eb00d6 0x33c15e4057871a 0x165c0ab853880d7) (w 0x1c63f580330032 0x25655889371a61 0x12ec3f3856109ed 0x25412d88f90ec6)) (q (w 0x1eec31380351516 0x1fac64c80710fd2 0x25e5f182e2812b 0x1cd44a380c910b9) (w 0x55c3f184f109fa 0x1c3ed80190fc2 0x1f8400388ff0e02 0x33e3f580330032))) (q (q (w 0x2a544978be30e89 0x1f5463687210e76 0x1f8427880070fb6 0x1fa431885eb0032) (w 0x3ae3f781570fc6 0x1c9c064809707ad 0x1cb439a8739128e 0x5840af80eb0b5a)) (q (w 0x1f543f280cf01ea 0x7cc00387db11fe 0x643f084f100e2 0x55c3f180330fb2) (w 0x3d204ac0950fd6 0x1f8c04a86e118da 0x7cc3f581570c62 0xcc47f87d90fb6)))) (q (q (q (w 0x1fa400c87e1000e 0x31b45ad409580e2 0x1c47f87d90fb6 0x1e2c38080190fc2) (w 0x1c43f4863b1812 0x1fac01980950fbe 0x17b41ed4033994e 0x25601980ec80e3)) (q (w 0x1f543f2803f0e01 0x1f8c02280190fc2 0x1fac4d087d302ae 0xcc3ee80070fb6) (w 0xce04a80790fd2 0x1c3ed80cd1429 0x266a03cc0330f26 0x1fac3e88079141a))) (q (q (w 0x1f6c02284570772 0x1e60198793000e 0x115c2d2806d0fdd 0x1f6c00c87e10fca) (w 0x1e40198793000e 0x26843e981570fc6 0xef2036c3010fd2 0xcc3c9824b091e)) (q (w 0x1b14573890e812b 0x92c3cf8bcf04ee 0x14ac3f78a150ae2 0x55c3f1806d0fda) (w 0x1c3ed87490fd2 0x26843e980330f26 0x2ce449c406d8fa2 0x55c30f8a4d15d6))))) (q (q (q (q (w 0x1eec24784a10fde 0x1e43ee8033000e 0x1e7c03687df006a 0x133c1338a14812f) (w 0x1f4c00387db0896 0x25c01987931342 0x1b603687df0fa2 0xcc00387490fb5)) (q (w 0x640368538812f 0x25745b0406d82ae 0x251c1ec85bd0b6a 0x269c38080cf942e) (w 0xcc3c987db0fda 0x1c47f89a10fa6 0x1fba075c0190fc2 0x1e4c0758d0f0186))) (q (q (w 0x1f7406b84110066 0xa62061c06d00f2 0x1b342d68305150a 0x1a0439787390dca) (w 0x8fc33d86790cfe 0x3ae2788639020e 0xec427180950e01 0x1f4c3ea80eb13b2)) (q (w 0x23fc3ec85971342 0x110c21c80190fc2 0x343c3f7863b08aa 0x1f6c06184570fda) (w 0x1b40198793000e 0x1e43ee80d70822 0x1f6c3a481570fc6 0x1e7a03cc033000e)))) (q (q (q (w 0x2f240cd8745129a 0xe1c39987210b5a 0x2d144a28703120a 0x112c2f589c1012e) (w 0x23fc03c87df006a 0x1c3ed87d50fb2 0x1f8c27880330f26 0x165c00c87e102ae)) (q (w 0x1e036852d00da 0x12dc311833904bd 0x1c3f54019881e 0x214c58c886e800f) (w 0xd625886f68067 0x161c2fe83431415 0x9f42fe406d88ea 0x29ba03cc5e11176))) (q (q (w 0x25e42fe409597b6 0x333400340978bf6 0x235c63988c28187 0x1a075c5710e72) (w 0x149400340ed82ca 0x3e62078bb081eb 0x1a08bc173000d 0x27cc400412d8a36)) (q (w 0x5561138006825f 0x241a0adc229000d 0x15241e9416591ee 0x5ce0648a0682cf) (w 0x1a066c0cd019d 0x14a400340cf8a62 0x5ee3b885f882f3 0x13e20c2c533000d))))))))) (q (q (q (q (q (q (q (q (w 0xbdc1e18b91006e 0x28740498c28806f 0x22f439c88d718ba 0x113421e87550ea6) (w 0x152c2788b090b3a 0x24e2b8838d0bae 0x22220b8c171000d 0x227444b8881183a)) (q (w 0x12ec25e800a831b 0x4661908118833b 0x2e5a0d1c4830a25 0x29940d541a78c5a) (w 0x7162978006837f 0x1bc20e3c2b502c5 0x105c3a341df896e 0x7ce3148c9083e3))) (q (q (w 0x1baa107c53f07e9 0x11ec51d421181aa 0x8560ab8b8c8427 0x87a111c3cb069d) (w 0x2bc056421f8a7a 0x2be29d8558815b 0xa2084c29f0211 0x50c5bc4029853e)) (q (w 0x89e0ab8502844b 0x5fa114c57914c1 0x32c011417f849a 0x32e21e88c08047) (w 0x1da116c5511461 0x66469240778026 0x31e06384808333 0x1a066c2550199)))) (q (q (q (w 0x78c00341e183c2 0x8ce290800683c7 0x1a0f3c1e7000d 0x77400341818302) (w 0x76e0ed800683bb 0x1a037c06f000d 0x5f4003406980d2 0x1e0b6800682fb)) (q (w 0xd8209bc24d026d 0x10f4422416d8a76 0x91607081508477 0xad42d680711899) (w 0x1c639789050192 0x9463898787180d 0x314081801f0411 0x2ec61685928207))) (q (q (w 0x80c2de868c8177 0x6e00f80210036 0x1354269849d1735 0x78c0ee8190803f) (w 0x1e143a08a3483bb 0x18402480fc83c7 0x19ec39d81b318ea 0x13c40bf899d133e)) (q (w 0x3f612682070b6e 0x214c43782df1a21 0x226412680748367 0xd625a80348407) (w 0x102c4998ab502e9 0x1a12104c3c30906 0x24bc50780e501c2 0x2044104886100d6))))) (q (q (q (q (w 0x1af4482872712da 0x1e1436786830d2a 0x20fc44687870efe 0x9045f9889904ee) (w 0x2fb43cd80bd0492 0x134c54e835884ab 0x95e0a0894d13da 0x329212dc621122d)) (q (w 0x1a4c26982570706 0x1a0c395894d0cf2 0x3541f342578202 0x218412ec3c305a2) (w 0x31ea12fc31d157a 0x331417542618822 0x3fe2b980fe84c7 0x13604f804d0135))) (q (q (w 0x318a132c6451051 0x33bc5ab42678492 0x2be4237811284d7 0x2012089c17704d6) (w 0xb0443d42799596 0x90e1e1824284f7 0xc9a13ecb291665 0x19bc5374283969e)) (q (w 0x2ccc5b782d9091e 0x9f61e1827c850f 0x13e02780511665 0x27ac22982731019) (w 0x12ac25281ed1572 0x1ca40b980c9051e 0x247a028c24d01ce 0x13ea0b9c2750afa)))) (q (q (q (w 0x155c51c855702be 0x12645c4415f84a6 0x12ec2388bc4851f 0x2adc21084048527) (w 0x8e404b429b85fa 0x2a04bc2890432 0x1da210cc47908d2 0x2f5c3a84239896a)) (q (w 0xa8e0ee85b08513 0xaae25b8a1b1751 0x1024358861b06e2 0x2a15ec4b70786) (w 0x10245278c4b19e6 0x2040f081ac858f 0x2d9c5ae408181da 0x164c1ca40ed9992))) (q (q (w 0x213a164c6d1035b 0x307c18d429d853a 0x31da166c24f0597 0x2bfc1ff4197832e) (w 0x186430d85c31726 0xb5e1bf8bac85a3 0x188c5ac8a9f03bd 0x23400541df8bc2)) (q (w 0x136026809d0106 0x1341d4839f0015 0x2362dc8b2c809b 0xb860ea80630da1) (w 0x2a171c1430f11 0x2f12149c2930ac2 0xa7465a42198432 0xbce2b7861c85e3)))))) (q (q (q (q (q (w 0x1ae64b806b0b25 0x1aa217ac38315ed 0x39437c866103a2 0xa220e8c0c712ee) (w 0x23e400584bb08e2 0x96e3108a8b04b6 0x33246998b8503a1 0x15a404041d18192)) (q (w 0x11ac085800a8103 0x2d54207800908f6 0x2a085c4b70c5a 0xbcc2ce4289874e) (w 0x12dc311821885e7 0x313c2b784ee8433 0x167217bc83711ca 0x17842a4856904d2))) (q (q (w 0xbf62b38bb284d3 0xbfe61383750431 0x25345f18d170d55 0x29f2185c26f0d5a) (w 0xd44347430d848e 0xc460328c50861f 0xc86034806f002d 0x2e440ce803707fd)) (q (w 0xde20580090786 0x2e3406f89ef19ed 0x2c162840b1512 0x2392191c177149a) (w 0x3542d38acb15ba 0x156c1e183cf0236 0x152459a8d26864b 0x101c5b283211596)))) (q (q (q (w 0xf0c1b88591016a 0xca62b785e10012 0xc8404181c30131 0xca4111800b0a86) (w 0x2aa416641c3839a 0x88e07082c8839b 0x2a2c68c846d0015 0x34455042c995de)) (q (w 0xbec4db8017055e 0xf0c565840705b2 0xbec0fb8016859b 0x45c56584070436) (w 0xd8c49f84f88653 0x5dc205826b0226 0x35416941778012 0x7d461d821a84d7))) (q (q (w 0x2461289310b12 0x1d840038546865f 0xed2003c009065e 0x1dac23b80f510da) (w 0x3c00983c30556 0x1bc04c432f8812 0x3d40a483b500fe 0xa144a0828103ba)) (q (w 0xaf4163800f065e 0x286c61f80550c5a 0xaac3b584770d62 0x102400983c3025a) (w 0x240a2406f8012 0x5161678aa080ff 0x43a140c24d0f2d 0x43e0a0813f0146))))) (q (q (q (q (w 0x5062c18b0f0d1d 0x95a155c1ed1695 0x1aa424f8adf048a 0x111c21d81d30596) (w 0x1c9c65a4245871a 0x1b24366867d04af 0xa5c1338244857b 0xaac0aa883f057a)) (q (w 0x5543da42458192 0xaf4664830a865f 0x19ec49a82730192 0x283c4f186830e56) (w 0x3324368430b8192 0x18c41f86cf0d7a 0x134c56f81550e56 0xcbc122830b0272))) (q (q (w 0x2252122c38d0192 0x916122830b82aa 0x67454f8757100d 0x17844048549091e) (w 0x55c47389390c3e 0x9144088815101e 0x2454004855b0872 0x15dc06c42458892)) (q (w 0xa9441d4339893a 0xcfe24e8a5c867b 0xb7400f872703c5 0x75416586af093a) (w 0x13444eb401f871a 0xe342b8801f0c0a 0x2e0a00fc27504e2 0x90439182cb12de)))) (q (q (q (w 0x2f411884d3067e 0xe3419784a104ee 0x9142ad84470876 0x41c18181b084e3) (w 0x1e0434786830e7a 0x250c306837f0f0e 0xd7c12485831742 0x1c9c17841b18556)) (q (w 0x1e0c3c286830eb2 0x9042c184870f0e 0x22143d980bd0492 0x9c441e889502ae) (w 0xc0412284470876 0x24140e88a0e84e3 0x1c8436786830d7a 0x3242698adf0e56))) (q (q (w 0x19f4063810685e3 0x1b2437c8935120a 0xb2c1ca89ed0d8e 0x32415586ab0dde) (w 0x127c1c182f08607 0x20fc2ad832f0606 0x574105433f82aa 0x1be449a8c39022a)) (q (w 0xa644f586c701ca 0x1bbc165868f186e 0x3241c188330d56 0xb2c61b89ea822b) (w 0xbc424f81391736 0xcbc1378273022a 0x111c21d80c9067e 0x9c40aa883f0ab6))))))) (q (q (q (q (q (q (w 0x15c45db415d8616 0x1fec2ad88090596 0xce4155881102ae 0x20440ab88088417) (w 0x1fec064820b003e 0x9142ad843b088e 0x7e0ae880f02ba 0x574043c0871021)) (q (w 0xac489401f803e 0x2a2c14988e68057 0x3ba0aec0090c62 0x16ec0f787390092) (w 0xa544878ab90d8a 0x2b445698c970ce6 0x1262ad81b10942 0x82e36786bd1991))) (q (q (w 0x32440a89fd0091 0x1fec1f588090ffe 0x23b40aa81af02ba 0x240ab86310a5a) (w 0x57624e8b148093 0x111c00f80491021 0x21fa122c4390876 0xa4e626827181ea)) (q (w 0x2dfa185c2950d8e 0x134c032872b03b2 0x2b441bf86b315be 0x92464b868f0c9e) (w 0x165c66182ab0616 0xcbe064883f111a 0x1e1c3c2868304ad 0xaf414b856d0c1a)))) (q (q (q (w 0x165c53b81b10f6a 0x226c19782750192 0x1aac3a7824504b6 0x7c024888d107e) (w 0x2421c843b088e 0x226c197827502ba 0x124429824504b6 0x10e421d8447003e)) (q (w 0x2f43da415d8012 0x6d434a810e8363 0x15f40a089430f0e 0x15ec5d0410f830e) (w 0x2afa0a0c49d06fe 0x2443f855f0102 0x834643802a8103 0x226a015c9350f8e))) (q (q (w 0x111c024825b1986 0x91400f84390876 0xac3b741878012 0x10ec5cd868f186e) (w 0x2bc2015c2ab088e 0xbc41ab838503b2 0x92432786b30f6a 0x165c015849d06be)) (q (w 0x96c44d883f111a 0x3240c382ab0602 0x10ec223804902ba 0x24122801f0872) (w 0x43c28c88868057 0x2e6c34487b50942 0x2234223843b0236 0xaac12d889b107e))))) (q (q (q (q (w 0x1ed2087c0090192 0xe143c7808104aa 0x12742bf8ba10c1a 0xac0d78985021e) (w 0x96c44d815d030e 0x10ec21c8049048a 0x7e004801f088e 0x2468c8aef13c1)) (q (w 0x30dc6378acc8057 0x1c6c36e81b10492 0x169c231849d06fe 0x1a82024c83f111a) (w 0xa5c58282490482 0x1e143678727052a 0x43e24987fd0f0e 0x1e3c4f3838f1505))) (q (q (w 0x2a4c040415d90a6 0x1e040d786cf0e7a 0x22343fe810f0f0e 0x4b444340818b2e) (w 0x2f411f8081021f 0x124c0ae87b504ee 0x2184429802b1136 0x2442be86a08103)) (q (w 0x5745d082490482 0x223425080bd0462 0x226c2cb87b504ee 0x131a0c3c8610056) (w 0x2e841248241036e 0x128413b80bd0462 0xc541c381870f6a 0x17ac42980810092)))) (q (q (q (w 0xac44d85970236 0x12621c801f10c2 0x124040c2091021 0x340a024c01f10c2) (w 0xe54139864d186e 0x1ed417a872b0d9e 0x118c38a871b0dba 0x223408d85eb0b4e)) (q (w 0x7c0248895107e 0xb4c1538ab6830f 0x239419282d91542 0x6c600483150872) (w 0x1d7414a82691145 0x6c437486e70d9e 0x178444a883f0bd6 0xcac4f0803710a6))) (q (q (w 0x85c30e41b58012 0x2fbc16c856f156e 0xab427889cb1156 0x221c2f083c310fe) (w 0x9b43ae82f283b3 0x17ac0d881b50dce 0x214c2f08895107e 0xcac4f08337006e)) (q (w 0x1d6439382f68363 0x1b2c366872f12de 0x20da0dac6c70d92 0xba410f86e70eba) (w 0x99c36d824103a6 0xe341ca8295052e 0x349c0a64217862a 0xbc0d28005011e)))))) (q (q (q (q (q (w 0x2d9455081310ad6 0xecc2c780d5130a 0x9b430e83290b1a 0x141408b81b5042e) (w 0xfac0d8887f03b2 0x2234264828d0872 0x20444f085e10786 0x61c1958331066e)) (q (w 0xdc44a8853071a 0x7c43080491136 0x1a41a0402f8012 0x34a409581db0116) (w 0x159c0a2863f16ca 0x1324146831d0a6a 0x2443080370bc2 0x4f40708592811f))) (q (q (w 0x70a098c3950086 0x2220a6c03706d6 0x10c09f866d03a6 0x18741368395052e) (w 0x278400587b5029a 0x17844468811011e 0x1d6439586950d9e 0x214c1c684d30e4a)) (q (w 0xdc0ae8091112a 0x87c0b3404390c2 0x99c12088a303a6 0x226c2f08295052e) (w 0x23e269872b0d9e 0x7dc28883f906d1 0x2b2c307821b0b92 0x89a048c1170652)))) (q (q (q (w 0x97c4f0800b0b1a 0x9b440888cd0122 0xa340218505011e 0x214c1c683c30992) (w 0x2254430889b006e 0x108c212842b0012 0x7c21c802f0632 0x29dc06c402f8092)) (q (w 0x330c443857110a6 0x1b6c4b782e88087 0x2f46848be70e46 0xcc43da838d0942) (w 0x46c1f583390b4e 0x1414429883f111a 0x330c2f588950086 0x10e0178049003e))) (q (q (w 0xb3402e83770985 0x35407982fb00d2 0x45c1578aa11a52 0x2f4436d881105d2) (w 0x1c8c44386cf12de 0x134c0ae8bff0e56 0xc6421184930bba 0xfac429838d0086)) (q (w 0x218444684c90872 0x180c0248895003e 0x7c4308081005e 0x27c2021c1c5005f) (w 0x134c2b7872b154e 0x217c423838d07a6 0x123c11f81850c3e 0x239c49c88f30a92))))) (q (q (q (q (w 0x2002024c00910ca 0x7c017805d82aa 0x2060aa880e803f 0x23e1c682d509a5) (w 0xb64395886b1665 0x1ffc1c6808f09a6 0x123c2068155011f 0x2dc0408185055e)) (q (w 0x7c68984911126 0x2421c802f0086 0xbe5f687b4803f 0xae3cd802b1136) (w 0x281c35d813911f9 0x304125890f040e 0x1a0c35e88a88087 0xae437c40918d9e))) (q (q (w 0xb2c36b89eb05d2 0x1ba43958d170dde 0xab428281170122 0x10c0f581ed17de) (w 0x92c41f888d10fe 0x10e40880c1071a 0x1b3c35e80ed0419 0x134c56f872b00c6)) (q (w 0x2aea048c0c10496 0x7bc0f681510596 0x9bc16540d98dde 0x1b1a076cab913d6) (w 0x1be409a82950046 0x127c37780ed0272 0x223402184f50122 0x3041c6824b107e)))) (q (q (q (w 0xf0c3cd83eb0f6a 0x225444d803710a6 0x21843cd802f0056 0x1e6c225844f087e) (w 0x4ba011c01f0872 0x5543ca402b82aa 0x7c0158022805f 0x2c15680ac8057)) (q (w 0x2db45c886250087 0xc9c0fc80db04fa 0x10344498b4f0786 0x8c0ab802b0786) (w 0x1b3200fc439003e 0x25045dd80851536 0xa8a011c00904da 0x2414286110c26))) (q (q (w 0x7dc0be821a8057 0x243c3688a06810b 0x345c4868bba8123 0x2e432486ef191a) (w 0x6444e481930122 0x86c04581eb03ea 0xec03481710132 0x79c0158085002e)) (q (w 0xcec1a3887f02ba 0x22345508145068a 0x214c44c824d107e 0x12f425d89e1091e) (w 0x345c68d402b8012 0x3843408727020e 0x7ac1038a070d76 0x8c00b81710436)))))))) (q (q (q (q (q (w 0xac05b83df01a2 0x123c4f083fb04ba 0x2264126883f111a 0x2ae2011c7b510a6) (w 0xa2c37c402b96a6 0x345c377802b01c2 0x1b24366867d0e4e 0x332a015c24d1776)) (q (w 0x2adc14d800706a2 0x57c18786f6800f 0x1c18f85d50bce 0x97443f82ad09e2) (w 0x223400280d505a6 0x1a644383c3107e 0x1d8430c85a90c39 0x290c55b800700b6))) (q (q (w 0x9b4139826f00d2 0x13243da80230056 0x10f4226883f111a 0x1144429879b10c2) (w 0x10e400f88990892 0x2640ae40079022 0x10d40ee83470676 0x154027805903ea)) (q (w 0x8445218b3304fa 0xaa424789e1097a 0x2d3c4b840238012 0x1c015826d0046) (w 0x223442988110f6a 0x1e6c21e844d107e 0x114444d88610786 0x10e400f88990892)))) (q (q (q (w 0x5d44b186f6800f 0x102c1d18a6b0226 0x1a011c0090786 0x10e444d8023025a) (w 0x11443cd844910c2 0x1ed2003c01f1132 0x7c44c800717e6 0x3fc36a822c800f)) (q (w 0x7541658c8d05ba 0x1b3c4b787590532 0x9bc39587230e4a 0x123c64f81268047) (w 0xbd42698a1f0596 0x22340118886809f 0x2e466d4055907e 0x81c12e8017004e))) (q (q (w 0x9e0f581f7040a 0x86c52183fb0421 0x20fc4f084bb004e 0xca412e86f6804f) (w 0x15408b80271a46 0x75416586ad06a2 0x1cac36786bd0532 0x9cc1378811009e)) (q (w 0x2f4015889b04da 0xf0c126883f111a 0x21844298895071a 0x290c40840278f6a) (w 0x2f444d81771666 0x102c5ab87b50816 0x1e6c0038641004e 0x934226843d10c2))))) (w 0x10e444c844908a2 0x1e00f84c9051a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,25994340227052891329839108),(3,9150553387812377862197),(4,163),(5,14631420108),(7,1148541614467752086),(8,74958013056127568376668189),(9,123709488275657),(10,63473212974265539158703144723340951583),(11,9798992004),(12,9408979012007419896009),(13,227806659116024777021059047429),(14,18790662149),(15,9335020828549473378357),(17,264157379166316118059700404210861675052952547324559391),(20,262470492258846274375459053589),(21,170158797699029965600570773317827646890015),(22,139103723774005),(23,16711385116),(24,9335137992516717682876),(25,103372308125991632708026390),(26,1117016417613045964),(27,1148557007630541001),(28,7637744768020833730696),(31,2535581006945672002912686948491317),(32,77380403053824954267336861),(33,569521334812954787342355439763),(34,8322211925),(35,1324212226974138407),(36,5132066196407103435738133769650241),(37,7708107968795214563182757821292597),(38,557138910629564697202163515527),(40,2535581006945081635034288777240607),(41,9408920465211794202772),(43,2515298597341651348065471051612188),(46,16711843924),(53,3791545929240572208237919471444606029438009350),(54,633901773084934052332917293244),(55,77077913344508114270593077),(56,126035128844769811512238133),(57,123709689569481),(58,76775939553963615659139092),(59,5152358512251890425212172022489141),(60,42540468506036443022952400717771669557),(61,262474421489161483201370275844),(63,1148557008301646037),(64,16712073328),(67,1491016),(70,13208377720164351336521),(71,35893517131680423419220470773150416916),(73,21104030014092485154350856366438498357),(74,38387896287281850947977286),(75,5192923331761425220945580266012846),(82,1531274456545288211),(83,9335083949321189236886),(84,10367579136660699881489),(85,77379554490085665703985309),(87,277331515718263861816842534956),(88,1261054629807300625),(89,15385021453372368724041),(90,999917328065290387),(93,122416283436329225825599492),(94,4685909879624235917343),(95,11807303351597028188189),(97,1499188),(99,12545173125540526235653),(101,563009333559517271),(102,37782326446710080351412253),(103,1974473),(105,15384998935372755279892),(107,1121520016971981000),(108,1260136398395951854123616256547834270014922772),(109,702643465285042229),(110,954845044417790005),(117,15237582624166085378086),(118,153825243944818341567565991143492013965332),(122,1974501),(123,69219305198682468769243342),(124,68010268698601747129802897),(125,170158797820741757707687475590031625846792),(126,419248647424793037913666970924488692506644),(129,11364455386441161293829),(132,262470492258846274375459053572),(133,9408924968811555791005),(134,314470925933374897526839713823),(135,16644972646),(136,1270082716897075218),(138,84566322259472694372942767886255173143478270834360351),(139,15503646887),(140,76472121976357778191696012),(142,3136239260595290284082),(143,42540387319448252842171766540045312200),(146,262466260059102798556430442500),(148,563012082338471996),(150,1974503),(152,3568508533570152864880517866036967879582367748),(153,10330460425098115579912),(155,46691668915620048241965111134101348372),(160,4685936918815461417022),(163,74958012988567528464375868),(165,1148557009375445055),(167,1315106069726666756),(168,1787969188669833225),(169,436896997912944662),(170,2039991),(171,2040039),(172,563003285842878534),(173,2039860),(177,1032519373351505834279147438133),(178,38387453493361539474432020),(180,69521536649081426923864264),(181,6653432572926306143529197363601478),(182,4259615217133407014784872632749628052252082220),(183,5192923328738667936553635033972896),(185,14093884498193162969135),(188,2040037),(189,5192923331761425220960975106777298),(191,15385147566805177770004),(192,1450121),(193,16711860310),(194,2040009),(196,1806001728584532012),(197,15385147560757058314260),(198,881490084058976288200092270660),(199,4685968438514355142687),(202,16644874441),(203,1657386790648520749),(204,18112881625602677411431079099828224049),(206,140202699579596),(207,1207024624592855044),(208,1013430327178879126),(209,1139532215585316948),(211,77077913344507014826090704),(212,15237519568273341603919),(213,563003286044237884),(214,53171412006145085557790430008010915844),(217,103372308125991632708026399),(220,136353803935839),(221,20937876512142583823452369077993127944),(223,1711436584387829820),(224,62871743399174749788635270),(226,2040049),(227,1032519373351505834279147479093),(228,113262516625542),(230,53171655412403580108436261442482085919),(232,3791562296360821910171569459154350048150741001),(237,11879702673),(239,77078356084381927519526998),(240,11879686289),(241,15790984946377372188742),(242,4686022487209253806111),(243,16174686353),(244,583945313115939302248051153675748200595474),(248,1121520016971964612),(249,1148554810285105371),(252,85771907293237),(257,76776087821486491204755476),(260,76473708644076886601162909),(261,1950094376336465940),(263,1711473419906539573),(265,8302034751047588880529),(266,77380661420850671200747726),(268,9408979012007084277922),(270,21103644606216729521894477578664927260),(272,8782595357054174513948396852846612),(273,435580207154340540889087120707049970778116),(274,77380661308244735986737297),(276,314474553079813667132507963450),(277,139654687866944),(279,75264524615086170844102863),(281,1892553),(283,1032507282617245916113484423228),(284,77380144799410672119767247),(285,1585335794821455903),(286,2576145825246059586599376894042143),(289,5192928284428608773088873471992021),(295,53171655395067583412431608611286155295),(296,1945624865395105823),(300,1876169),(301,77078356138419626899161245),(304,9187564039927376830671),(305,9150157079841933549641),(306,2031680),(309,8449599695888791609477),(312,16644972644),(316,1008924524165496928),(317,1835104),(318,69521204589672051367919750),(319,1153061709319626942),(320,864776898751209525),(321,544758907139085328025107210293),(323,41376602901658493032145805962541572158),(324,1085491219885859022),(327,12618144960201368461319),(329,126039667365299895740629045),(334,1657456617690325089),(336,1540284404982276118),(338,7379269648765816537155),(340,9408875425917187055816),(341,292768064599400468),(351,37783101282034714921213988),(352,16711942240),(353,1769950940997263366),(355,9445818456958974992544),(356,77078356138423477337759906),(357,2292174755704676234238833057022001),(359,1031444175731146949),(360,633902377621617325143594959038),(363,12986944727638216351775),(368,18777495556639119191880857950632468489),(369,1013398437380734992),(372,812187196989031197201966637124),(373,4685981958111276752969),(374,1842008535035191302),(382,9408979014206778736845),(383,77078356066362584764530838),(385,153825243944835673332947835662479867158559),(386,108210962383546307593183300),(387,1080925488924762133),(388,279806487811053695101948977158),(389,614091100402455688799452626997),(390,1711436584052023349),(392,277320634131324067962964557833),(395,12839492374438441811996),(397,15053020595190753755202),(400,9799082121),(401,5679708591400458306943943700029641),(403,702644564997996597),(409,1711436586065436741),(414,8486403063658440163395),(429,76472860093849492941586485),(431,38386863053418398359134228),(436,69823436044574058253271172),(439,51682885574663),(458,122113314206249757130080309),(469,72845344589573134576918664),(474,4624924244112600568734388795244597),(488,11806997140911187042364),(489,4169459615997507649616),(504,9335174029560744943764),(534,31133049917344037193621526),(537,436899746758705172),(539,360328107061854225),(559,1892581),(575,139103053717710),(581,14227914836),(584,1121517267924459716),(610,136352931848208),(621,9335137992517186986129),(628,1585320400316342301),(640,37783101291044111051563044),(650,53171412006147201214881758404531077129),(655,631425893449107672498221686967),(672,1585336894333091871),(682,13134644785966536564809),(685,107),(686,13503584176538181550126),(689,360328107061854216),(698,37783101282028116576313397),(705,314470321470415540720478142508),(709,1148550411634614491),(713,1823994134176776196),(723,2515281262251981731506388558430236),(727,9335174015816043831444),(735,1878068121400131634),(743,77078245493987831092666502),(745,2039915),(754,4686035995257544867871),(771,2039872),(779,262470492295739760873408970758),(786,1031445275377049801),(794,16711680064),(799,626472622134718654160500687036),(801,1751936540138848260),(802,2031809),(803,1769950938648330244),(804,1787965337157812228),(806,14352044306644888551455),(807,1769972931565568044),(808,3318039),(809,1842008532686258180),(810,15238334719805694337097),(811,15385147558008749203476),(813,139104865665236),(814,1445717610041311280),(815,3579091739247999762454),(816,21763099804354644795244548),(817,3318025),(820,3318029),(824,628917065935567759768281382932),(826,572010485097603134),(827,3514653),(832,3514649),(833,3547417),(835,3318043),(839,262470492037476332793191841836),(840,3547421),(842,3547423),(844,3252517),(850,14499618272979467206722),(851,2515281263158786803703400460992540),(852,1783483730447679532),(853,14942340130748496445506),(854,1819512527466643500),(862,3547445),(871,3547457),(872,262463238002884740210099412996),(873,4612172460519632535612),(878,3318109),(881,1481746407194722384),(886,9371959419221404950654),(887,14610298737421724516418),(890,51177427936563469212387987540404125700),(891,136354073264332),(892,1787965338030366724),(895,15384967400829044949012),(898,563000536660975669),(900,1477242805083996177),(902,3449175),(903,1139547061073059940),(908,4612068860133399461917),(910,1153061709319733421),(915,3514721),(919,3416421),(921,3481957),(924,3383655),(926,3449191),(933,60450460408816211336028227),(934,633901773527655908451873431700),(940,3481969),(946,119687825583426245512011807),(949,9408924968811891458255),(972,116558701961237),(974,30528513261094473681895444),(988,38387564200851427920691238),(991,12544240884268099248157),(993,1265562078530797588),(994,414377899525832712),(996,1585329197751640141),(997,1315106069726666765),(1003,84632482011280210482266132),(1039,136904230830144),(1049,123314603042287727034376258),(1051,13577312605488041173069),(1095,7464233777429254097189286195888156),(1097,1121517267924459668),(1103,12618036868861838114889),(1105,626473226892776360596723966005),(1109,34156213174253781957345348),(1110,423386198426435604),(1111,423386198426435592),(1112,436896997308620808),(1113,1540284404713701407),(1115,9408812373322977894598),(1116,3383639),(1118,3416445),(1119,4612194978516762697788),(1121,14093884496544566927422),(1122,1022615853111144877463259627542),(1124,1878069769794920477),(1127,9445872500154771898583),(1128,1010265462141191375150966825026),(1131,3383679),(1132,38388006967746293205286972),(1133,38388006873161902521286687),(1135,3121521),(1136,309519165776233375327597371445),(1137,1387177408264028189),(1138,1477231810236194886),(1140,1612349146651205702),(1141,3468379734762661863453),(1142,77380587593326032367927453),(1143,27807507699143586152136724),(1146,3579082729298824781846),(1148,77078356138405333248000157),(1152,33249260510085932839911446),(1154,3416405),(1157,4685968444013859799102),(1159,2398355985748044693524),(1164,14093884491596093440062),(1165,1139534415213011077),(1167,1720444885033402430),(1169,38388006967746290789089311),(1170,1148557008301686972),(1172,4686022494354267422768),(1178,3416373),(1180,9408979025201693687970),(1181,2793781),(1184,1148522920622260386),(1185,4685968442362645954608),(1186,3579082728199984545812),(1190,1585320401255964703),(1192,9335137992517187469517),(1194,1148557008301629628),(1197,55010810828472432416268348),(1199,37783433282875301464145940),(1200,16711745608),(1203,13023838211936069525533),(1206,1441221704109391903),(1207,3449161),(1208,74961592143371466979074180),(1209,3579091732649990471688),(1210,1153061709319880926),(1211,153937332396051),(1214,4612235510914415722556),(1215,11990861078954968186946),(1217,188022595969055),(1220,3121495),(1222,15385147566807593812028),(1223,1711437685778513980),(1224,3468379732013882720276),(1226,16711598144),(1227,1080989267109322861),(1228,1585329197751697481),(1230,4612235516959917588540),(1231,4612235516959917514800),(1238,1026930678417760325),(1240,3468379732013882777622),(1241,38386973855492675073204244),(1243,12101573072442572193860),(1245,77379554481080116186423441),(1251,18791604244),(1253,32644723813294625893433412),(1256,1387155418031472676),(1257,2695449),(1258,30528513252090024346959892),(1262,436899746758688776),(1267,136352864796681),(1268,2629913),(1270,292768063860949012),(1275,12214525975),(1276,2040001),(1277,1139529467276009619),(1278,100064081485887),(1280,1585388572453380169),(1283,270245118055989268),(1284,3579091736498750930966),(1287,153937332576278),(1288,16913473660),(1289,11806479219254303629329),(1291,15790975927630359339028),(1292,34155954870293305093595158),(1293,9408852906269715611783),(1295,309519165997544756919495245870),(1296,11806425173860825964604),(1298,1441220604597764125),(1300,9335183028513058496708),(1301,15385071001762416197637),(1310,1013430327178879174),(1315,2150173130585465956269840052797468),(1316,279807395833728110513388732462),(1321,130568600713360667660787765),(1324,38387564200843729930035217),(1325,1612349146651205670),(1337,911201249575474210252209897552),(1338,1148557008301646014),(1340,594249606384249343041943805972),(1341,9408979012007419895970),(1351,14020966716625669070893),(1352,77077913344508114605678737),(1353,13209309965288424874031),(1355,1603340847884836932),(1356,3910970977696532979718),(1359,9445872513899338244253),(1362,238050106138632),(1372,292768064666255380),(1376,360328106927636488),(1379,1445725307562344510),(1381,118209782145156),(1383,564566552341255224669725327508),(1384,122408425186410819356295234),(1388,231448674205704),(1392,1661881595122647120),(1393,1711436585126076507),(1394,563012082002829357),(1401,16710942750),(1409,1544803399852982332),(1411,841883855432555732500256227348),(1414,14093884491596093415511),(1416,1585335794821341257),(1419,9408979012007554154658),(1423,3579091739247999860758),(1425,13577312604388260847633),(1427,34155954870289455863029782),(1430,13208377720165357969481),(1432,37782510954696409709248534),(1433,972895731307823254),(1435,14093884491595489370191),(1437,990910679573217349),(1439,9445746394416463192209),(1441,7969961830873688367239),(1443,1603340847884836900),(1444,563003285842878486),(1446,2515281262251981731508037960089628),(1447,990910679573217413),(1448,414377899525849108),(1453,1873544179129688081),(1455,14647975842557651501074),(1456,11363577191111095369757),(1460,4685981958111478079561),(1462,972895731106570390),(1464,1544801748974714930),(1470,9445881502405955821775),(1476,1540287703718486023),(1482,188022797295635),(1489,563003285440045109),(1490,62871706577752443885592712),(1495,153948271599636),(1496,68010268698602296885616785),(1498,1860047126156468231),(1501,1441220604597878837),(1505,77380661434355418943291554),(1506,9445881522747390787746),(1507,4686035992508765798431),(1510,34156213151735781605679149),(1511,1441221704109490207),(1512,122113314269304002955452469),(1516,1139534415213011092),(1519,1148557009174143198),(1523,1000293939306801620495058313269),(1524,37783101282034714921214012),(1525,12544240880419607224340),(1526,4685909879623765975069),(1530,2211045119104011747347490360803356),(1533,1657386790648406055),(1537,5132043909859618804046894355202205),(1538,1950128462002356255),(1541,61146779985817524438604509915531132972),(1542,153937466613768),(1543,193520556818509),(1545,12876304794493026664514),(1546,68010194893611054184792209),(1548,999917878961954963),(1550,13134644792563942072388),(1553,119687567288493311217205314),(1555,1148557009174143191),(1559,16711991398),(1560,12101528030949210136644),(1561,15938558898967048405054),(1562,423386199433322527),(1564,67132261031769992436841700808414363654),(1566,15237474523479968129046),(1570,1878047778421571637),(1574,15385039467770274086965),(1577,1720444884026400827),(1578,6896247072203837819573774380482564),(1579,2576128492272046993798201755557932),(1581,1842020080779714564),(1586,1441214007528095761),(1587,1657386792661942317),(1589,15089733919010300411908),(1591,14905541226988472623148),(1594,51177428023221085793878941840464576518),(1596,1884262),(1598,8194407948685255838305009107566612),(1599,12839492374438441771036),(1602,9408960997608574828742),(1603,11363649248705133256724),(1606,14610298723676822274079),(1609,14020088505352482988085),(1611,14905446628856040955950),(1613,15385147558008749203492),(1614,1603338098971279396),(1616,153937466613780),(1620,1932095923027591238),(1621,38386863053417298377564180),(1622,11806425149670295044143),(1623,119695462535472761065013279),(1624,419246653542222150748269365000684769017862),(1625,111225344864158031410495525),(1627,14093884496544566591535),(1632,136345952182359),(1634,136347965448279),(1635,11807060257823269552159),(1640,1117016417478754461),(1641,1117016417277452433),(1644,841883855432555732500256227381),(1646,4169428084752130891798),(1648,77380661434343326463181007),(1649,16643710999),(1650,1148554259522642124),(1651,8117540287063193264262),(1652,17047691390),(1661,1585329197751697425),(1665,1441214007528095789),(1667,115457101755155197461012511),(1670,3911029531088892821543),(1672,1540282755446259743),(1673,9187478468785342161058),(1678,37783101322569309785456700),(1679,68010268680586249578455185),(1684,117108525670534),(1685,77380144799410672321093833),(1686,11363685274753373151252),(1687,1010191112170186327141122588703),(1689,1387155418836852789),(1692,4686036004053637832735),(1694,309519165702428384634585227317),(1695,14362787863),(1696,53171695977222787670108087562583679029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2599041 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10340aa808f101d 0x124468982af091e 0x6140048893016e 0x8c26940278872) (w 0x8e1c6824d0056 0xb2c50f865d049d 0xac24f827304de 0x172011c38d0046)) (q (w 0x284400380270892 0x1c0e28007003e 0x187c54f819c800f 0x5ec00485e11272) (w 0x10341e185e10c3e 0x9cc1378114803f 0x21ca013c3830606 0x9e4143404f80ee))) (q (q (w 0x21e42b88bcd18de 0x1dc027887d10ee 0x10345a7801f02f2 0x7e0ab8c790786) (w 0x172027c4b71271 0xc5c36e81c5003e 0x46c00384390bd6 0x15665587ae803f)) (q (w 0x16631d8d2b01ad 0x93402a405b8512 0x32ac3d84055891e 0x93402a8a7911b2) (w 0x1af407e4055891e 0x21540c6854b0e6e 0x225c44088911086 0x12dc16780551112)))) (q (q (q (w 0x9ec00984b50962 0x124444982af016e 0x2450881571a26 0x93449187a880ab) (w 0x2df408f821480d3 0x7cc25b84e300e6 0x1a443280858c52 0x122c42f88570822)) (q (w 0x28440e2815700aa 0x7e0038439003e 0xb0202ac0a90161 0x1543c64069800e) (w 0x13a045c57112c2 0x203c04588150012 0x18cc4dd8155030a 0x31e40e280690822))) (q (q (w 0x13e00f81570872 0x5b2045cac70529 0x23e362855311ae 0x9342eb89fd0115) (w 0x69c271848f102a 0x1640058155074e 0x16620882610c76 0x235c49a8d2d0029)) (q (w 0x2f3c15586c50d8e 0xc1c3d982771a72 0x256a00ac24d107a 0x93400a809182aa) (w 0xaac2a5808e802b 0x32413b8d39179e 0x5441d88850f62 0x16412681570bae))))) (q (q (q (q (w 0x10440ab8084802b 0x16400a8ce9010b 0x2844220845300d2 0x5621c801f009e) (w 0x2db431282c50085 0x7e419380db04fa 0x12442068893169e 0x7e02e81570786)) (q (w 0x32ac25780d9121d 0x8bc02d404384ee 0x18a425b808509c6 0xc14355404f8822) (w 0x1b1c370873b17a2 0x26b43ff84f1038e 0x11542ad8809100e 0x10e440787950886))) (q (q (w 0x5e40c288150ff6 0x284431981c502aa 0x10e4160804f02ae 0x16422b802e80b3) (w 0x540038439003e 0x18dc09582c6802b 0x87200fcbd90062 0x9dc69c808b066e)) (q (w 0x93441f888d0f6a 0xda440840318bae 0x10241e1891b13f6 0x1c00a887b10c2) (w 0xb64086887e80b3 0x2d0c3da80a7091e 0x10241e18acb12e2 0x225403f889b1236)))) (q (q (q (w 0x164443881100b7 0x246c4fd801f002e 0x1c43d88610812 0x46c0184059802a) (w 0x5402c8899000e 0x286c69483e28063 0x1024018889b00b3 0x21ec21c88610786)) (q (w 0x2d6a018c015000e 0x33c43f8853038e 0x1bdc59f878f01ea 0x1a631b88cf0472) (w 0x79c01a89c70755 0x2c43c784db0286 0x58c33d407f8192 0x3d443f82b500fe))) (q (q (w 0x18dc034840f10a6 0x73c34187d6810b 0x123c48c89430f0e 0x334c37b84e50106) (w 0x1e3c0a18c1502d2 0x324282857100aa 0x1a54098408b90a6 0x1e7438381610d9e)) (q (w 0x117c43f82b517d6 0x1b7423083bb0856 0xd41af832b17ce 0x2234003887b091e) (w 0x22542f580c9107e 0x23e00a885304ee 0x68416c80df13a9 0x1394005837d147a)))))) (q (q (q (q (q (w 0x1c2204cc1430426 0x262054c0b113a6 0x2a43c78143182a 0x23c22f887f056a) (w 0x46c429808b110e 0x22543da82770192 0x1c43d8031010a 0x2e92045c0150872)) (q (w 0x75c262878f0286 0xd44a18073039e 0x1682039c48f0962 0x1d64353832d066e) (w 0x250c3658425095e 0x3e43c781d712da 0x223443d843900e6 0x26613b811b107e))) (q (q (w 0x2642b88233110d 0x22542f587b50116 0x1c43d8031010a 0x1c3a045c0150872) (w 0x8fc3bf8601038e 0x13643da8cab1a0e 0x221c064848f006a 0x230a01ac40f10a6)) (q (w 0x1f400b40998b6a 0x5e0a18039009a 0x250c3658759111d 0x5a01cc27712da) (w 0x1a0c61940178642 0x2d40a882d9020e 0x20c005404d8142 0x50c6698017013e)))) (q (q (q (w 0x11c075407d8642 0x16743af87530d06 0x108c02b86a7066e 0x1a7463f804d00fa) (w 0x62432786a90e2e 0xe40e781d503a6 0x1ed413b82ab1022 0x15c402a878f006a)) (q (w 0x46c41f888d110e 0x21444a85eb0192 0x103c42984390062 0x54003887b0116) (w 0x76c0f08c02806b 0xbe405a801708be 0x37200bc0090dee 0xc8408c81c1000a))) (q (q (w 0x26a002c083063a 0x70410d81810392 0x1400680f103ee 0x334c00b831d0106) (w 0x402002c143022e 0x1b8451586830df2 0x31fc1748a490dd2 0x193c35487170db2)) (q (w 0x15c0ea81d30312 0x24140358c4c801b 0x15e407280e1126a 0x25b401c89ed0d8e) (w 0x117c43f82b5001a 0x20fc44683eb0846 0x46c28288530bd6 0x225406482770556))))) (q (q (q (q (w 0x22c20780350f6a 0x10e4003887b010a 0x25b2006c0150062 0x1e3c0eb80b113d2) (w 0x23c408800d000a 0x103c42980350f6a 0x10e404288950116 0xf3c08d800710f6)) (q (w 0x214a002c0150062 0x2bc4438c4d0a32 0x247c106819b0b06 0x1b1436388d7126a) (w 0x34e45e782ab095e 0x165c3da807504ee 0x93430180c9107e 0x226401884530882))) (q (q (w 0x247a006c015000a 0xaac362822911ae 0x1ed413b8d39179e 0x934220800d112a) (w 0x32441f80051132 0x9c2002c0150062 0x204412d889900e2 0x2c433d812d110e)) (q (w 0x42c54888530f1e 0x226a006c009096e 0x1c43d800514f6 0x5e00480150872) (w 0xa6408082e1020d 0xd6363867b052a 0x190c32680e51571 0xadc0f7814f0d2e)))) (q (q (q (w 0x3114103820d0aa6 0x15d401a893502fe 0x32441f888d10a6 0x96443f4039849a) (w 0xe41198887007e 0x3444a80171132 0xc4002889b0f6a 0x2234003887b0872)) (q (w 0x1d2002c015107e 0x304125848f096e 0x8e4005400d8f36 0x5e31b8951119e) (w 0x100436480df15b1 0x30412587b5179e 0xf0c003887b001a 0x143cd845710c2))) (q (q (w 0x31ac18d4031802a 0x80c13b84af121e 0xc403180610f6a 0x4c03788531136) (w 0x115c222845910c2 0x20fc44680171132 0x343cd80c10496 0x54003887b000a)) (q (w 0x1b1c5e740178872 0xc2a01cc24b0526 0xe444d8a7504da 0x214c22b88990f6a) (w 0x5c204840f10c2 0x21ec002879b0496 0xf8a00bc015000e 0x117c43f40398506))))))) (q (q (q (q (q (q (w 0x1a3c4438c87007f 0x34cc2db8cb71186 0xd6c4308455023a 0x12bc46b89351832) (w 0x1b143638811084a 0x1ed413b8bcf1956 0x304125883f111a 0x21ec002800d0f36)) (q (w 0x5400b8895000e 0x243c0f78150808f 0x12bc13b88530dde 0x80c3da8149075e) (w 0x116401884e709c6 0x11c44c863d088a 0x92c41f888d051a 0x14006879b0182))) (q (q (w 0x180c21c800710f6 0x1ed2018c015002e 0x214c22184550086 0xc4204840f10c2) (w 0x304125883f111a 0x1c43d80050f36 0x5e00a8017112a 0x3a018c009162d)) (q (w 0x21841e184090072 0x226c018889908ae 0x21ec21c800d002e 0x54002879b000e) (w 0x2c2c582a8800b 0x69c3b583ad074e 0x9940028606800f 0x25c44084005800a)))) (q (q (q (w 0x12c425a80f68017 0xf0c135800a801f 0x2b8c605400b8812 0x18c11187b4802b) (w 0x10cc1058107007a 0x266439586cf0d06 0x20a44298895071a 0x14446883f10f6)) (q (w 0x41407287b4802f 0x325c681403980c2 0xe543da8273191a 0x2e401c85930c92) (w 0x1b3c3418017018a 0x214c44a89990e56 0x223441f887b1052 0x8845294017800a))) (q (q (w 0x2fb444d80371132 0x140ca887f0f6a 0xde0608895111a 0x6c38386bd0de9) (w 0x33640ea81d3007a 0xe0c14c8101020e 0x1f2426a86c70cf6 0xdc430896701a6)) (q (w 0x2234002824b0182 0x226a00dc895107e 0x8cc2478d410646 0x1b3c3418727099e) (w 0x1b4c3bc87770716 0x21fc126854b1926 0x8240ca88990c82 0x225441f888d000a))))) (q (q (q (q (w 0x133a01bc87b1052 0x1cac5e887c915a2 0xe634086830d9a 0x19c482872119f5) (w 0x19440778001014a 0x3152021c03d0cc6 0x1b1c49a8905018e 0x283c01e804317a2)) (q (w 0xe60648039020e 0x32401c82771365 0x13544a680268073 0x74408340278f92) (w 0x1a0c35e8905141e 0x9c39587210d9e 0x218406487b5004f 0xc0400d879b006e))) (q (q (w 0x1444a8811002e 0x1914414883f111a 0x13a462b401790f6 0x1cac05f8295099e) (w 0x1a0434189350d9a 0x23ba00dc24b0cf6 0x18c00181ef0146 0x6c0808107007a)) (q (w 0xe060824b17da 0x2264267848f0591 0x19ec341818b0e56 0x34ba00dc009000a) (w 0xde26784e905ae 0x1b3c10586d10529 0x38432980370e56 0x41c01e80630f6a)))) (q (q (q (w 0xc44d801b0202 0x20fc446800507d6 0x6e41480c10496 0xc2c44d848f0295) (w 0x141f58003099e 0x92c4b3883f111a 0x6c4308ba31132 0x21ec32288290f36)) (q (w 0x1352001c853002e 0x1b3439584cf0096 0x19ec3408683117a 0x6dc07083108037) (w 0x1a0c14b8101020e 0x924485872b0d9e 0x2f413b84a10a82 0x165c41f80050f6a))) (q (q (w 0x1be4082403790a6 0x25b40db83110d52 0x242c39586cf0d06 0x12842a082490482) (w 0x2e43da80bd04ee 0x22340028037018a 0x165c43d8829107e 0x4e43da403790a6)) (q (w 0x1b1c3908bbb099e 0x6c12686570202 0x2d7a021c005107e 0x8ec01586ef0272) (w 0x6c2678b1105ae 0xc4436881048057 0x2eec14c8a8f04e6 0x1cac39086cf117a)))))) (q (q (q (q (q (w 0x31405c87b50056 0x2264126801b0086 0x1401b889b04b6 0x21ec414883f111a) (w 0x2440888530b2e 0x33c32280170006 0x244a04003802e 0x6e0048bc2802f)) (q (w 0x23e2015c00911d9 0x245e240378012 0x11e00489388087 0x862025c00903bd) (w 0x2417f404d8012 0x246c19380a68013 0x24ec05d405597b2 0xa640ea81d30dea))) (q (q (w 0x15e06986c717a2 0xdac26e81e10139 0xc40048379002e 0x12dc5ef8a75009a) (w 0x18c02b89e71136 0x41c06f805f00c2 0x2184069867b0202 0x2234002881100aa)) (q (w 0x22544298003107e 0x9943cd824b0182 0x18c09981108013 0x257c008819f0002) (w 0x19a434386990f96 0x74c11a86ad0d52 0x48c5098a25052a 0x1a0433b86c70242)))) (q (q (q (w 0x226450b865715ca 0x223400284f50012 0x92c060889510a6 0x1002000c2650f36) (w 0x102448d83b5001a 0x99400188610786 0x18403180568013 0x1400482b50f8a)) (q (w 0x304429883f111a 0x21fc132879b0496 0x1846588290801b 0x1c1c3e286c70d7a) (w 0x9b43df82b5189a 0x3444d8a750012 0xc41f888d000a 0x1e6c12580c110a6))) (q (q (w 0x4ca006c87f04ca 0x1af463a87b500c2 0x26743bc81d30242 0x324c4cf86810cee) (w 0x22642a58a170022 0x92c000887f001a 0x2234002879b0182 0x22544298265107e)) (q (w 0x2e007800a8003 0x36001847d10c2 0x1406980350f69 0x324132883f111a) (w 0x235c04c83d4801f 0x4633d8679120a 0x129c25786170dfd 0x2f445f3814f0d8e))))) (q (q (q (q (w 0x18403185930d36 0x924064810712ee 0x4422f8886809b 0x3c3da8277009a) (w 0x99441f888d000a 0x3406484f5112a 0x12a006c8530002 0x3444d400f87d6)) (q (w 0x360008003001e 0x20441b4805b110d 0x2f6448d89fb1a52 0x99400183c30812) (w 0x38403181ac801f 0x2d443e286cf01ca 0xf6c3da870704ee 0x3c43080c9056a))) (q (q (w 0x99441f888d000a 0x21fc000889510a6 0x12dc018400d801a 0xc23e800d1136) (w 0x1c14430400d8002 0xc23b800a801f 0x26ec02c863c8017 0x1de43678c650f1e)) (q (w 0x2c43f854b1926 0x3c1e1840908ee 0x40068899049a 0xa340018005112a) (w 0x2e07a800184ca 0x14006c5e50f69 0xc6132879b0496 0xc444d84b700dd)))) (q (q (q (w 0x67c54b40318006 0x5440968667110e 0x1945b0812303de 0x1af4348873300c6) (w 0xad438387030f8a 0x304429883f0f7e 0xc444c404b8496 0x21fc02588610012)) (q (w 0x994002879b0016 0x1f0c03f40098002 0x7c43080c9056a 0x226a00fc003000a) (w 0x102423b8007001a 0x9941268003000a 0x21fc00f8899001e 0x1400080090016))) (q (q (w 0x964000c85304ca 0xf6415d868e800f 0x24d44828cb7190e 0x12bc2db85bd11ae) (w 0x47436286c7094e 0x9dc5e78cab0556 0x223400287b50192 0x40098861107e)) (q (w 0x9943cd824b0006 0x26003887f112a 0x2444d82330a3d 0x33c00180011022) (w 0xcd409240098002 0x4840918235004a 0x74c3638677052a 0x3344648a1703ae)))))))) (q (q (q (q (q (q (q (w 0x223444a8ae50e32 0x2406788990496 0x32413280050f36 0xc000801310c2) (w 0x274465983d88013 0x1b2c49a89050eb2 0xa5c2db85b50d8e 0x2ec43c781d71252)) (q (w 0x8cc443857100e6 0x2184064840f000a 0x2400180010026 0x9dc003887f04ca) (w 0x11f400c889b0f6a 0x24001800104ca 0xabc4704007912a 0x964177887f0626))) (q (q (w 0x8cc5d8888719a2 0xebc020863d096e 0x31943c784c50286 0x226412686570d8e) (w 0xa340028895000e 0x2184064840f04ca 0x2400180010026 0x103c23e8068800f)) (q (w 0xc000801310c2 0x32005c0070012 0x226c0058899049a 0x1400480070216) (w 0x6001800104ca 0xe0bd8ce108fd 0x8f2003c0b7046d 0x2cc34740098942)))) (q (q (q (w 0x5042da87210afa 0x133c48582490482 0x2f413b81e50cea 0x12840b2400b8942) (w 0x55c41185710f46 0x27e440d88270192 0x8ac208881f081a 0x2c1c6a08b36801b)) (q (w 0x241446b855b07aa 0x1c8438f86cf0d06 0x251426a82b10e56 0x1ea2007c38d067a) (w 0x217c423838d0012 0x10340ab800510b2 0x32400740098002 0x213c01c400f82ae))) (q (q (w 0x3e1f5800f105e 0x222c428800b0f65 0x240078885107a 0x260008157000a) (w 0x41c026806100ad 0x20e43d682770022 0x3240ab887510ee 0x2e208840d10ae)) (q (w 0x2c15b80630f89 0x104420688570192 0x2f345498d0c8017 0x34cc2b888e914b6) (w 0x1bf436786bd0e72 0xad4007c3db0e0e 0x21d443c80c90016 0x2443b884b10ae))))) (q (q (q (q (w 0x10442068157000a 0x23466c40098002 0x241439c82b107aa 0x1c8438f89450d06) (w 0x2664064838d0e56 0x224444b885510ca 0x34004888910fa 0x10442068157000a)) (q (w 0x53c4e840098002 0x2ec0cb85bd0d36 0x2414069875907aa 0x1c8439280610d7a) (w 0xa7c15a82b70e56 0xe344a2899913ba 0x14006c05d0017 0x420680810002))) (q (q (w 0x15bc11f8a728023 0x12f41368975052a 0x68c367875904fe 0x2664024872b0e4a) (w 0x180c30f89f91036 0x2fa2009c85f071a 0xa6200cc2bf0402 0x6fc2d98b2d0332)) (q (w 0x93464988bf12fa 0xc3400c89f91036 0x1c7c36788bd0e72 0x21644cc872b0e42) (w 0x32442d883102ae 0x4c00cc863071a 0x443cc80c910be 0x24000840d000a)))) (q (q (q (w 0x464fc80008013 0x4440c80270f4d 0x2144427882f000a 0x420688470192) (w 0x104416040098012 0x201a004c0010012 0x30ba009c8150126 0x2cec4db401f82ae)) (q (w 0x2ccc5b682d908fe 0x10cc39180df12de 0x1741e1838d1332 0x2002012c001000a) (w 0x3040aa87950b5e 0x40048025016e 0x2e064800a804b 0x40408005004a))) (q (q (w 0x5540098812804b 0x4e1c6855b054a 0x22744408d3d1059 0x940bc80810026) (w 0x440008005003e 0x17841e180028027 0x204c12686568007 0x22da013c9990e42)) (q (w 0xb3c018c9b705b2 0x9c05b83e5055e 0x18d44cc872312de 0xe64fc81550786) (w 0x1401c800b00b9 0x55c00480130552 0x52005c0250002 0x1cbc45e87590aaa)))))) (q (q (q (q (q (w 0x1c84392824704a6 0x13c41c6899917d2 0x208c41588210a96 0x9a00ac157102e) (w 0xabc018402782aa 0x9c05b83e5159e 0x544cc872312de 0x560ab82a90786)) (q (w 0x5400680c90031 0x4002800b0022 0x20401280130012 0x187c121400b8002) (w 0x2c4b08000801b 0x5e403b82c08017 0x187c00680028023 0xe0ab80110552))) (q (q (w 0x26b43fc80c9001d 0x156c4008815100e 0xc0bc801f13f2 0x24005800502aa) (w 0x72c04b40038002 0x20142f08a75184e 0xc30f817902aa 0x2c00089f90102)) (q (w 0x1fe412680908007 0x27e40aa8809102a 0xf42006ca1102ae 0x9344c787790d9e) (w 0x3444b89f9104e 0x17544ce400d9422 0xa044cb87f904da 0x55416881790b9e)))) (q (q (q (w 0x18a450d8c8508ee 0x55c13d804f096e 0x344fc83c31422 0x14004800b0006) (w 0x1c143fc40098002 0x28444fc81551002 0x240008003000a 0x40aa80868007)) (q (w 0x2001c0030602 0x2392000c003038a 0xe19b832d0dc6 0x2d3419b83311155) (w 0xcb445540058b4e 0x304c22d40098662 0xc21284a90017 0x214c5b482df05d6))) (q (q (w 0x21bc022888d107e 0xcdc00440038ae2 0x109424c800a8013 0x30463e400b808a) (w 0x2400286ab0496 0x296c5498a98800b 0x1b3c2df873d03da 0x1e1c3bf878105ce)) (q (w 0x17742138b0d012a 0x2f34022800b000a 0x162b884f10012 0x2540f185b51951) (w 0x14004c2e50952 0x221c001819510fe 0x223441f8899005a 0xe44d800110de))))) (q (q (q (q (w 0x93406080d911c5 0x2e5e387b4800b 0x4437889b049a 0xe44a82650006) (w 0xbb432481610419 0x1af4386828f172a 0x3624c87870f02 0x3e1c58ae1106d)) (q (w 0xb4443826310a5 0x21bc44a889b1132 0xbb448740118002 0x24a436285b7176a) (w 0x4e2b881d718ca 0x2e245fd82ed1871 0x1af43868759072e 0x1e1c3c08783001a))) (q (q (w 0x4c66289190f72 0x1aac18d86fb18de 0x223441f86ef0d4a 0x65443f8bcd0602) (w 0x4437889b0ae2 0x346628be6801b 0x24446883f0d56 0x21bc44d819510fe)) (q (w 0x301412840098002 0xc243dc400d8f6a 0xec3da8277031e 0x3c43d841519ce) (w 0x92c3cd8483198a 0x2234004800d0482 0x196c0ca887f179a 0xb4443889b0ae2)))) (q (q (q (w 0xc008800110de 0x2613288951132 0x3654c82751959 0x18fc45184151451) (w 0x32742418549055e 0x92c0fd879b168e 0xb9c0f6800d047e 0x2f3404a8a5b0b7e)) (q (w 0x1cf40ca887f09e2 0x1e0442986cf0e5e 0x2c3417587870efe 0x242ee84a3077e) (w 0x221c2b88265051a 0x223444c802d0cb6 0x4437889b112a 0x93446d87b48013))) (q (q (w 0x226c001800904ca 0x6e2001c00110de 0x42460e40098002 0x40433d872f1456) (w 0x2a5a006ccdd0a96 0x2e401481e90e6a 0x3666e854b001a 0x2642007cb270f69)) (q (w 0xdbc0a9831b05da 0x10f46608ce30023 0x4437888d107e 0x4e1268895117e) (w 0x214c0098d3d007d 0x21bc0168899112a 0x732009c2650002 0x152c014898d0d8e))))))) (q (q (q (q (q (q (w 0x28241ae83d2802b 0x1ed42a580150706 0xc04446883f1322 0x65443f854b0196) (w 0x21bc44c824d1746 0x6e467188950002 0x21bc0168899089a 0x221c00982650002)) (q (w 0x65443f854b028e 0xb444c824d0026 0x44378895110e 0x338c007401384ca) (w 0x214c44a800110de 0xbb409b8100801f 0x54c2b1831b00c2 0x3ea00ac2df02b2))) (q (q (w 0x308c18d815105da 0x6616f8159092e 0x2d1a012c24b1361 0x7fc0fe84d31442) (w 0x1cbc2df871f0202 0x1c2c45c86cf0d06 0x10a421382a10e26 0x9466e84f10b4e)) (q (w 0x1a0c35e8102804b 0xefc1e0872b00f6 0x197c58f84cf0b7a 0x2c8c3304025804a) (w 0x1d64082801d172a 0x1c9417386831172 0x303c504872b0e3e 0x24012854d0716)))) (q (q (q (w 0x4437888d107e 0x21fc1808895079e 0x21bc671800f032a 0x1134006401d8002) (w 0x223441f80091662 0x21bc2a580cb049a 0x113401440098002 0x1b4c4c6817f0352)) (q (w 0x234441987210e3e 0x32c0b0800918b6 0x74126854b0a02 0x3c180819510fe) (w 0x2254446883f079e 0x112004c00110de 0x4c00488611746 0x26132800110de))) (q (q (w 0x2dc16f874d10a5 0x443789911202 0x1e417e887f09e2 0x15bc073848f19ca) (w 0x8fc3da8043002e 0x11d4443871d0036 0x21bc016862312aa 0x21ec132828d0002)) (q (w 0x3600188110012 0x129425583370009 0x264449a817f0cae 0x1612680c1006a) (w 0xd4076855102fd 0x53c64d400f849a 0x2b940a88c0d0cf6 0x1aac52386ef0d36))))) (q (q (q (q (w 0x2e40628005049a 0x4e25284ab001e 0x17dc0a88aa50ef1 0x145200bca470dde) (w 0xacc4c68ac10d8e 0x21fc2a580170712 0x12ac00780b908be 0x141e78009094a)) (q (w 0x214c3da883f111a 0x9940068899049a 0x3e000886f112a 0xb6c2fb89891a21) (w 0x6e38d831b08ba 0x1b1c2ae81d30531 0xe24159898d1a3a 0x267200ec54b062a))) (q (q (w 0x6c2ec899f0eca 0x1d3c43f854b003a 0x164c176864908be 0x26441b780c50172) (w 0x20fc3da8005001e 0x180c44a886f111a 0xf3c00480010006 0x9940068899049a)) (q (w 0x21bc6718853110e 0x19ec5d7400f8002 0x21fc05b854b02fe 0x21bc007819500a6) (w 0x41328003112a 0x3444c800910f6 0x19e42de8c3c801f 0x39c1268ca1140e)))) (q (q (q (w 0xa6200dc00110de 0x176c4ce401d8cba 0x7540e98c8d0d52 0x762b18151003a) (w 0x5c01985d91605 0x93400e83890026 0x21bc073800505be 0x2e441f888d0002)) (q (w 0x32ba012c8530036 0xdbc38986490d9e 0x15442a980130066 0x39c126888d107e) (w 0x2e4062800110de 0x92009c8530036 0x20fc009801d0702 0xb7c073824d111a))) (q (q (w 0x6c05c800110de 0x2dc44c1401390a6 0xe0400b85d9077e 0x140400e81ff0712) (w 0x2e400984f10a96 0x214c16f80050036 0x39c126888d107e 0x19ea002c00110de)) (q (w 0x2dc2a58ca102fe 0x140ca805310fe 0x2254437800f0f6a 0x21ec00082650006) (w 0x3444c83cf0012 0x11402887b48007 0x2254132800310c2 0x4437888d107e)))))) (q (q (q (q (q (w 0x4f40de80888007 0x303c2d3842b0276 0x223441f815311ea 0x303c00840058936) (w 0x19ac002824d1692 0x19416186950e3e 0x30d445687131172 0x23ac45988b106de)) (q (w 0xb7c3da80e70936 0x21bc446883f110e 0x99443d800110a6 0x2042002c003025a) (w 0x226c3cd8925006e 0x1ed407384ad085a 0x11d442982650006 0xb444380050cb6))) (q (q (w 0x26000886f1132 0x6bc6728c97198d 0x50c0f383ab0b26 0x2e401586cf09b6) (w 0x1c4c02f89e700c6 0xdbc45788ad0f36 0x1ed407388eb0366 0x11d4132888d107e)) (q (w 0xc00286370cb6 0x2264016888705be 0x24429800110de 0x1ed400d810e8013) (w 0x214c001879b0182 0x1072006c2650012 0x6ec138400f8156 0x214c0878597107e)))) (q (q (q (w 0x9941268bc701ce 0xc004800110de 0x3e00784ea8027 0x4c4f383b10286) (w 0x1ed45e3889b0c5a 0xc000886f001a 0x994004824d000a 0x2fd42f84013891e)) (q (w 0x43a00bc5d7131e 0x1ed407388af05be 0x4429800310de 0x2c43740138026) (w 0x994004824d0002 0xeac672800e8013 0x226c316800d0286 0x279c1d881e70012))) (q (q (w 0x4002801300be 0x33c00140058006 0x160aa8003800a 0x123c38f8a01008d) (w 0x178430f8a19118a 0x4401400985be 0xa006c0050017 0x2654001400f830a)) (q (w 0x6e01780028027 0x4e00181550025 0x1ffc0008d3f0859 0xc0ab800b1012) (w 0x6c00780050026 0xb045b48960800b 0x34fc004400b803e 0x60c005801f102a))))) (q (q (q (q (w 0x5543ff80010006 0x284400182c10006 0x191a004c00f0006 0x1a7461883c10042) (w 0x22e432a896f113e 0x134c01e871f0e46 0x2e1c682df12e6 0x2600180090101)) (q (w 0x5e4036812b02dd 0xfc420b8633030a 0x240018a11000a 0xc0c1804500ba) (w 0xccc4bf40098002 0x175c618859d02d6 0x12a425182df0ae2 0x1d4c36f876d05d6))) (q (q (w 0x2e0058a188037 0x8a00ec0010f55 0x20d41e7801d092a 0xc0ab886710d2) (w 0x9340008849117e 0x1eaa00ec0130012 0x22fc00e81ab0046 0x20d443488671092)) (q (w 0x9341e7800302ae 0x600080130012 0x424d8af30005 0x38c0748018803b) (w 0x237c14e4015802a 0x1e9400a4019841e 0xa341c688bf0032 0x1e9c24d8009049a)))) (q (q (q (w 0x4c000801d0936 0x4407387b0802b 0x55c41d8883109a 0x6ac09480010006) (w 0x24009824d002a 0x1d2c00589608023 0xc00080150022 0xc1608003030a)) (q (w 0x10da000c0030102 0x319c54c400b8722 0x1d64286817318a6 0x1dd439c88d7176a) (w 0x15c416f80170036 0x174c17584a90946 0x123c272837d054a 0x2964175892305c6))) (q (q (w 0x201a008c4c90236 0x19c200ac17902aa 0x7c41f486ed016e 0x105c1be89cb055e) (w 0x1940738562802f 0x347c3c887b70722 0x22b4003870a8033 0x123c3db80e71a22)) (q (w 0x13c416f80170032 0x7c00880150a96 0x11dc009824d001a 0x420b8005079e) (w 0x2a003c0090006 0x8940aa878d13ee 0x11dc16f80070c52 0x420b800d003e))))))))) (q (q (w 0xc4b08003000a 0x60018081001e 0x6000805d0005 0x1fec40580510f41) (w 0x4c001800102aa 0xc040800d0012 0x30c000c003038a 0x2044000815a8007)) (w 0x6 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h20 h27 h28 h44 h58 h59 h64 h79 h92 h116 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2599041 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4054 u27 27),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1305,(R Z2219 u123 123),(R Z3210 u122 122)⟩,⟨⟨Z287,Z4147,Z287,Z287⟩,Z1586,Z2373,Z3437⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1818,(R u116 Z2583 116),Z3710⟩,⟨(R u92 Z1032 92),Z2017,Z2829,Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4071,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1424 92),(R Z2275 u76 76),Z3292⟩,⟨Z406,(R u37 (R u1 Z1672 1) 37),Z2392,Z3505⟩,⟨(R Z694 u16 16),(R u101 Z1891 101),(R u116 Z2683 116),Z3759⟩,⟨(R u85 Z1104 85),Z2048,(R Z2883 u64 64),(R (R Z3965 u27 27) u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4098 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1501,Z2335,Z3316⟩,⟨(R u12 Z471 12),Z1735,(R Z2431 u79 79),Z3610⟩,⟨(R Z749 u16 16),(R u101 Z1935 101),(R u101 (R u85 Z2736 85) 101),Z3791⟩,⟨(R u85 Z1158 85),(R u57 Z2080 57),(R u121 Z2939 121),Z3992⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4121 u60 60),(R u12 Z150 12),(R u12 Z150 12)⟩,Z1544,Z2353,Z3351⟩,⟨(R u12 Z513 12),Z1774,Z2477,Z3653⟩,⟨Z903,(R u37 Z1972 37),Z2793,Z3833⟩,⟨Z1220,(R Z2164 u122 122),(R u121 Z3132 121),(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4058 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1312 u28 28) u58 58),Z2250,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4153,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1600 u79 79),Z2377,Z3449⟩,⟨Z619,(R (R Z1843 u44 44) u52 52),(R (R Z2616 u52 52) u59 59),Z3716⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2023,Z2840,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4076 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1435 92),(R u37 Z2284 37),Z3296⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1698 65) 101),Z2399,Z3521⟩,⟨Z708,(R u101 (R Z1904 u69 69) 101),(R u116 Z2688 116),Z3763⟩,⟨(R u85 Z1111 85),Z2052,(R u116 Z2890 116),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4104,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1511,Z2341,Z3321⟩,⟨(R u12 Z475 12),Z1752,Z2435,Z3616⟩,⟨(R (R Z824 u76 76) u79 79),(R u101 Z1939 101),Z2753,Z3817⟩,⟨(R u85 Z1169 85),(R u121 Z2102 121),(R u121 Z2943 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨Z173,Z4127,Z173,Z173⟩,Z1549,Z2358,Z3378⟩,⟨(R u12 Z521 12),Z1787,Z2485,Z3660⟩,⟨Z936,(R u101 Z1986 101),Z2797,Z3866⟩,⟨Z1230,(R Z2169 u122 122),(R u121 Z3144 121),(R Z4030 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4062 u27 27) u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1339 u122 122),Z2255,Z3247⟩,⟨⟨Z353,Z4160,Z353,Z353⟩,(R (R Z1627 u16 16) u28 28),Z2383,Z3458⟩,⟨(R Z644 u5 5),(R u116 Z1860 116),(R Z2646 u123 123),Z3722⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2030,Z2852,Z3917⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4081,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 (R Z1446 u76 76) 92),(R u101 Z2304 101),Z3301⟩,⟨(R u65 Z443 65),Z1723,Z2409,Z3545⟩,⟨Z723,(R u37 Z1910 37),(R u116 Z2692 116),Z3778⟩,⟨(R u21 Z1130 21),Z2057,Z2909,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4110,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1516,Z2345,Z3326⟩,⟨Z492,Z1756,(R (R Z2459 u16 16) u64 64),Z3620⟩,⟨(R u21 (R u1 Z842 1) 21),Z1958,Z2767,Z3825⟩,⟨Z1190,Z2135,(R u92 Z3097 92),(R (R Z4018 u20 20) u27 27)⟩⟩,⟨⟨⟨Z180,Z4132,Z180,Z180⟩,Z1557,Z2365,Z3401⟩,⟨Z554,Z1797,(R u57 Z2490 57),Z3666⟩,⟨Z970,(R u101 Z1996 101),Z2811,Z3875⟩,⟨(R u121 Z1268 121),(R (R Z2193 u44 44) u59 59),(R (R Z3180 u58 58) u64 64),(R Z4034 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4067,Z35,Z35⟩,Z1384,Z2263,(R Z3260 u123 123)⟩,⟨⟨Z402,(R Z4165 u60 60),Z402,Z402⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2388,Z3491⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1879 37),(R u116 Z2679 116),Z3747⟩,⟨(R u21 Z1080 21),Z2042,Z2869,Z3950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1475 85),Z2329,Z3306⟩,⟨(R u12 Z462 12),Z1728,Z2416,Z3566⟩,⟨Z743,(R u37 Z1915 37),(R u116 Z2696 116),Z3784⟩,⟨(R u21 Z1140 21),(R u57 Z2067 57),(R u57 Z2926 57),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4117,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1533,Z2349,Z3333⟩,⟨Z505,Z1765,Z2467,Z3644⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1962 37),Z2776,Z3829⟩,⟨(R Z1205 u20 20),(R Z2142 u58 58),(R u57 Z3111 57),(R Z4022 u20 20)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4137,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1569,Z2369,Z3432⟩,⟨(R (R Z563 u76 76) u79 79),Z1808,(R (R Z2562 u52 52) u58 58),Z3689⟩,⟨Z985,(R u101 Z2000 101),Z2815,Z3879⟩,⟨Z1288,Z2201,(R Z3205 u122 122),(R Z4050 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4055 u27 27),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1309 u28 28),(R Z2220 u123 123),Z3211⟩,⟨⟨Z288,Z4148,Z288,Z288⟩,Z1588,Z2374,Z3439⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1825,(R Z2592 u122 122),Z3712⟩,⟨(R u116 (R u92 Z1033 92) 116),Z2019,Z2830,Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4072,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u92 Z1425 92),Z2276,Z3293⟩,⟨(R u1 Z417 1),(R u37 (R u1 Z1677 1) 37),Z2394,Z3506⟩,⟨(R Z697 u16 16),(R u101 Z1894 101),(R u116 Z2684 116),Z3760⟩,⟨(R u85 Z1105 85),Z2049,(R (R Z2884 u52 52) u64 64),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4101,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1503,Z2336,Z3317⟩,⟨(R u12 Z472 12),Z1737,(R Z2432 u79 79),Z3613⟩,⟨Z818,(R u101 Z1936 101),(R u101 (R u85 Z2742 85) 101),Z3792⟩,⟨(R u85 Z1159 85),(R u121 Z2093 121),(R u121 Z2940 121),Z3996⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4122,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1545,Z2354,Z3357⟩,⟨(R u12 Z516 12),Z1775,Z2482,Z3654⟩,⟨(R Z906 u20 20),(R u37 Z1974 37),Z2794,Z3835⟩,⟨Z1221,(R Z2166 u122 122),(R u121 Z3137 121),(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4059 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1313 u58 58),Z2251,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z332,Z4154,Z332,Z332⟩,(R Z1603 u79 79),Z2379,Z3452⟩,⟨Z621,(R (R Z1844 u44 44) u52 52),(R (R Z2618 u52 52) u59 59),Z3718⟩,⟨(R u85 Z1060 85),Z2025,Z2841,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4077,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1438 92),(R u37 Z2285 37),Z3297⟩,⟨(R u65 Z437 65),(R u101 (R u65 Z1703 65) 101),Z2400,Z3522⟩,⟨Z709,Z1905,(R u116 Z2689 116),Z3764⟩,⟨(R u85 Z1112 85),Z2053,(R u116 Z2896 116),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4105,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1512,Z2342,Z3322⟩,⟨Z476,Z1753,Z2437,Z3617⟩,⟨(R (R Z826 u76 76) u79 79),(R u101 Z1940 101),Z2764,Z3820⟩,⟨(R u85 Z1170 85),(R u121 Z2106 121),(R u121 Z2944 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨Z174,Z4128,Z174,Z174⟩,Z1552,Z2359,Z3384⟩,⟨Z525,Z1788,Z2486,Z3661⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1987 101),Z2802,Z3868⟩,⟨Z1235,Z2170,Z3158,(R (R Z4031 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4063 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1370 92),Z2257,Z3257⟩,⟨⟨(R Z375 u16 16),Z4161,(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R Z1628 u28 28) u64 64),Z2385,Z3460⟩,⟨Z651,Z1866,(R u116 Z2675 116),Z3724⟩,⟨Z1076,Z2031,Z2855,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1455 21),(R u101 Z2313 101),Z3302⟩,⟨(R u65 Z446 65),Z1724,Z2411,Z3546⟩,⟨Z736,(R u37 Z1911 37),(R u116 Z2693 116),Z3780⟩,⟨(R u21 Z1131 21),Z2058,(R u57 Z2923 57),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4111 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1518,Z2346,Z3327⟩,⟨Z495,Z1758,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3632⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1959 37),Z2768,Z3826⟩,⟨Z1191,(R (R Z2138 u44 44) u58 58),(R u116 (R u92 Z3098 92) 116),(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z183,Z4133,Z183,Z183⟩,Z1561,Z2366,Z3425⟩,⟨Z558,Z1798,Z2537,Z3668⟩,⟨Z971,(R u101 Z1997 101),Z2812,Z3876⟩,⟨(R u121 Z1271 121),(R (R Z2194 u44 44) u59 59),(R (R Z3181 u58 58) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4068,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1393 u123 123),Z2266,(R Z3262 u123 123)⟩,⟨⟨Z403,(R Z4166 u60 60),Z403,Z403⟩,(R u92 Z1638 92),Z2389,Z3495⟩,⟨Z671,(R u37 (R Z1888 u5 5) 37),(R u116 Z2680 116),Z3749⟩,⟨(R u21 Z1083 21),Z2044,Z2875,(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,(R u85 Z1478 85),Z2330,Z3307⟩,⟨(R u12 Z463 12),Z1729,Z2420,Z3569⟩,⟨(R Z746 u16 16),(R u101 Z1932 101),(R u37 (R u21 Z2710 21) 37),Z3786⟩,⟨(R u21 Z1142 21),(R u57 Z2070 57),(R u57 Z2927 57),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1536,Z2350,Z3337⟩,⟨(R Z506 u76 76),Z1770,Z2468,Z3645⟩,⟨Z883,(R u37 Z1969 37),Z2777,Z3830⟩,⟨Z1214,(R (R Z2143 u44 44) u58 58),(R u57 Z3112 57),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4138 u60 60),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1573,Z2370,Z3433⟩,⟨(R u12 Z567 12),Z1811,(R (R Z2563 u52 52) u58 58),Z3690⟩,⟨(R u92 Z1023 92),Z2009,Z2823,Z3880⟩,⟨Z1293,Z2203,(R Z3206 u122 122),(R Z4051 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4056 u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1310 u28 28) u58 58),(R Z2221 u123 123),Z3231⟩,⟨⟨Z293,Z4150,Z293,Z293⟩,Z1592,Z2375,Z3445⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z1839 u44 44) u52 52),Z2594,Z3713⟩,⟨(R u116 (R u92 Z1035 92) 116),Z2020,Z2832,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4073,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u92 Z1427 92),(R u37 Z2278 37),Z3294⟩,⟨(R u1 Z421 1),(R u37 (R u1 Z1678 1) 37),Z2395,Z3517⟩,⟨Z698,(R u101 Z1895 101),(R u116 Z2686 116),Z3761⟩,⟨(R u85 Z1106 85),Z2050,(R (R Z2885 u52 52) u64 64),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4102,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1504,Z2339,Z3318⟩,⟨(R u12 Z473 12),Z1749,(R Z2433 u79 79),Z3614⟩,⟨Z819,(R u101 Z1937 101),(R u101 (R u85 Z2745 85) 101),Z3810⟩,⟨(R u85 Z1166 85),(R u121 Z2096 121),(R u121 Z2941 121),Z3998⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4123,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1546,Z2355,Z3372⟩,⟨(R u12 Z517 12),Z1782,Z2483,Z3656⟩,⟨Z922,Z1983,Z2795,Z3854⟩,⟨Z1224,(R Z2167 u122 122),(R u121 Z3138 121),(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4060 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1314 u28 28) u58 58),Z2252,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z333,(R Z4156 u60 60),Z333,Z333⟩,Z1606,Z2380,Z3454⟩,⟨Z622,(R u116 Z1847 116),(R (R Z2619 u52 52) u59 59),Z3719⟩,⟨(R u85 Z1062 85),Z2028,Z2849,(R Z3902 u27 27)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 (R Z1441 u76 76) 92),(R u37 Z2287 37),Z3298⟩,⟨(R u65 Z440 65),(R u101 (R u65 Z1704 65) 101),Z2401,Z3524⟩,⟨Z710,(R u37 Z1907 37),(R u116 Z2690 116),Z3775⟩,⟨Z1128,Z2054,(R u116 Z2897 116),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4107,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1513,Z2343,Z3323⟩,⟨Z478,Z1754,(R (R Z2456 u44 44) u64 64),Z3618⟩,⟨(R (R Z828 u76 76) u79 79),(R u101 Z1941 101),Z2765,Z3823⟩,⟨(R u85 Z1171 85),(R u121 Z2109 121),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4016⟩⟩,⟨⟨⟨Z177,Z4129,Z177,Z177⟩,Z1553,Z2361,Z3388⟩,⟨Z530,Z1791,Z2487,Z3663⟩,⟨Z967,(R u101 Z1988 101),Z2804,Z3873⟩,⟨(R u57 Z1242 57),Z2183,Z3178,(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4064 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1373 92),Z2260,(R Z3258 u123 123)⟩,⟨⟨Z400,(R Z4162 u60 60),Z400,Z400⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2386,Z3467⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1873 37),(R u116 Z2677 116),Z3742⟩,⟨(R u21 Z1077 21),Z2032,Z2858,(R Z3945 u27 27)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1461 21),(R u101 Z2316 101),Z3303⟩,⟨Z455,Z1726,Z2413,Z3563⟩,⟨Z737,(R u37 Z1912 37),(R u116 Z2694 116),Z3782⟩,⟨(R u21 Z1132 21),Z2060,(R u57 Z2924 57),(R (R Z3978 u60 60) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4113,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1519,Z2347,Z3328⟩,⟨Z503,Z1761,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3635⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1960 37),Z2770,Z3827⟩,⟨Z1197,(R (R Z2140 u44 44) u58 58),Z3105,(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z186,Z4134,Z186,Z186⟩,Z1562,Z2367,Z3427⟩,⟨(R (R Z559 u76 76) u79 79),Z1799,Z2541,Z3670⟩,⟨Z983,(R u101 Z1998 101),Z2813,Z3877⟩,⟨(R u121 Z1274 121),(R (R Z2195 u44 44) u59 59),(R Z3183 u58 58),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4069,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1421 92),(R Z2273 u76 76),(R Z3263 u123 123)⟩,⟨⟨Z404,Z4167,Z404,Z404⟩,(R u92 Z1644 92),Z2390,Z3500⟩,⟨Z678,(R u101 Z1889 101),(R u116 Z2681 116),Z3756⟩,⟨(R u21 Z1085 21),Z2045,(R (R Z2880 u52 52) u64 64),Z3959⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4095,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1481 85),Z2332,Z3312⟩,⟨Z465,Z1732,Z2425,Z3570⟩,⟨(R Z747 u16 16),(R u101 Z1933 101),(R u37 (R u21 Z2716 21) 37),Z3787⟩,⟨(R u21 Z1143 21),(R u57 Z2074 57),(R u57 Z2928 57),(R Z3985 u27 27)⟩⟩,⟨⟨⟨Z139,Z4119,Z139,Z139⟩,Z1541,Z2351,Z3339⟩,⟨(R Z509 u76 76),Z1771,Z2474,Z3649⟩,⟨Z900,(R u37 Z1970 37),Z2778,Z3831⟩,⟨Z1215,Z2148,(R u57 Z3117 57),(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z284,Z4140,Z284,Z284⟩,(R Z1579 u27 27),Z2371,Z3434⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1814,(R (R Z2565 u52 52) u58 58),Z3707⟩,⟨(R u116 (R u92 Z1024 92) 116),Z2011,Z2824,Z3881⟩,⟨Z1294,Z2209,(R Z3207 u122 122),(R Z4052 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4057 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1311 u28 28) u58 58),(R Z2222 u123 123),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z298 u69 69),(R Z4151 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1597,Z2376,Z3447⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z1842 u44 44) u52 52),(R (R Z2615 u52 52) u59 59),Z3715⟩,⟨(R u21 Z1044 21),Z2022,Z2837,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4075,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1429 92),(R u37 Z2281 37),Z3295⟩,⟨Z429,(R u101 (R u65 Z1692 65) 101),Z2398,Z3519⟩,⟨Z700,(R u101 Z1898 101),(R u116 Z2687 116),Z3762⟩,⟨(R u85 Z1109 85),Z2051,(R u116 Z2886 116),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4103,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1507,Z2340,Z3319⟩,⟨(R u12 Z474 12),Z1751,(R Z2434 u79 79),Z3615⟩,⟨Z823,(R u101 Z1938 101),(R u101 (R u85 Z2746 85) 101),Z3816⟩,⟨(R u85 Z1168 85),(R u121 Z2100 121),(R u121 Z2942 121),Z4008⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4126,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1547,Z2356,Z3375⟩,⟨(R u12 Z519 12),Z1785,Z2484,Z3658⟩,⟨Z933,(R u101 Z1985 101),Z2796,Z3861⟩,⟨Z1227,(R Z2168 u122 122),(R u121 Z3143 121),(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4061 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1326 92),Z2254,Z3245⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4157 u60 60),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1608,Z2382,Z3456⟩,⟨(R Z643 u5 5),(R u116 Z1854 116),(R u116 Z2626 116),Z3721⟩,⟨(R u85 Z1066 85),Z2029,Z2850,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 (R Z1443 u76 76) 92),(R u37 Z2296 37),Z3300⟩,⟨(R u65 Z441 65),Z1712,Z2402,Z3525⟩,⟨Z719,(R u37 Z1908 37),(R u116 Z2691 116),Z3776⟩,⟨Z1129,Z2055,(R u116 Z2898 116),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4108,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1515,Z2344,Z3325⟩,⟨Z479,Z1755,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3619⟩,⟨(R u21 (R u1 Z836 1) 21),Z1957,Z2766,Z3824⟩,⟨Z1182,Z2117,(R u116 (R u92 Z3096 92) 116),(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4130 u60 60),Z179,Z179⟩,Z1556,Z2362,Z3395⟩,⟨(R Z538 u27 27),Z1796,Z2488,Z3665⟩,⟨Z969,(R u101 Z1995 101),Z2806,Z3874⟩,⟨(R u57 Z1245 57),(R (R Z2191 u44 44) u59 59),(R (R Z3179 u58 58) u64 64),(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4065,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1379,Z2261,(R Z3259 u123 123)⟩,⟨⟨Z401,Z4164,Z401,Z401⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2387,Z3488⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1875 37),(R u116 Z2678 116),Z3746⟩,⟨(R u21 Z1078 21),Z2033,Z2859,Z3946⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1467 21),Z2325,Z3304⟩,⟨Z459,Z1727,Z2414,Z3564⟩,⟨Z740,(R u37 Z1913 37),(R u116 Z2695 116),Z3783⟩,⟨(R u21 Z1133 21),Z2064,(R u57 Z2925 57),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4115,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1525,Z2348,Z3331⟩,⟨Z504,Z1763,Z2464,Z3642⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1961 37),Z2771,Z3828⟩,⟨Z1202,(R (R Z2141 u44 44) u58 58),(R u57 Z3106 57),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4135,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1563,Z2368,Z3428⟩,⟨(R (R Z561 u76 76) u79 79),Z1800,Z2560,Z3680⟩,⟨Z984,(R u101 Z1999 101),Z2814,Z3878⟩,⟨(R u121 Z1277 121),(R Z2196 u59 59),(R (R Z3184 u58 58) u64 64),(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4070,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1422 92),(R Z2274 u76 76),Z3291⟩,⟨Z405,(R u37 (R u1 Z1666 1) 37),Z2391,Z3501⟩,⟨(R Z692 u16 16),(R u101 Z1890 101),(R u116 Z2682 116),Z3758⟩,⟨(R u21 Z1086 21),Z2046,(R (R Z2881 u52 52) u64 64),(R (R Z3963 u20 20) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4097 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1500,Z2333,Z3315⟩,⟨Z469,Z1734,(R Z2430 u79 79),Z3604⟩,⟨(R Z748 u16 16),(R u101 Z1934 101),(R u37 (R u21 Z2720 21) 37),Z3789⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3986 u27 27)⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,Z1542,Z2352,Z3341⟩,⟨Z512,Z1773,Z2476,Z3652⟩,⟨Z901,(R u37 Z1971 37),Z2790,Z3832⟩,⟨Z1218,Z2158,(R u57 Z3118 57),(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z285,(R Z4145 u60 60),Z285,Z285⟩,Z1583,Z2372,Z3436⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z1817,(R u116 Z2579 116),Z3708⟩,⟨(R u116 (R u92 Z1030 92) 116),Z2016,Z2826,Z3882⟩,⟨Z1296,(R Z2217 u123 123),(R Z3209 u122 122),(R Z4053 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
